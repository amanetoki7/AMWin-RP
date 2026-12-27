using Meziantou.Framework.Win32;
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Net;
using System.Net.Http;
using System.Net.Http.Headers;
using System.Text.Json;
using System.Threading;
using System.Threading.Tasks;

namespace AMWin_RichPresence {
    /// <summary>
    /// Pushes the Apple Music playback state to a webhook, so that a web page can show what is playing right now
    /// (written for folita's "api/music_push" endpoint).
    ///
    /// One HTTP POST per notification, authenticated with a bearer token:
    ///
    ///   POST {WebhookUrl}
    ///   Authorization: Bearer {token}
    ///   Content-Type: application/json
    ///
    ///   { "event": "playing" | "paused" | "stopped",
    ///     "track": { "title", "artist", "album", "artists": [..], "durationMs", "image", "url", "artistUrl" },   (not sent with "stopped")
    ///     "positionMs": playback position when the app was read (omitted if unknown),
    ///     "progress":   the same as a fraction of the song (0..1, omitted if unknown),
    ///     "ageMs":      time since the app was read,
    ///     "region":     Apple Music region, "client": "AMWin-RP/x.y.z" }
    ///
    /// When notifications are sent:
    ///   - right away when the song, the play/pause state or the song's metadata (duration, cover, links) changes
    ///   - while playing: on every refresh (Constants.RefreshPeriod), which doubles as a heartbeat
    ///   - while paused: every PausedHeartbeat
    ///   - "stopped": once, when there has been no song for StoppedAfterRefreshes refreshes in a row, and when the app exits
    /// The receiver treats the playback as over when the notifications stop coming, so nothing is queued or replayed:
    /// a failed notification is simply followed by a newer one (with a back-off while the endpoint keeps failing).
    /// </summary>
    internal class AppleMusicWebhookClient {
        private static readonly TimeSpan PausedHeartbeat = TimeSpan.FromSeconds(30);
        private static readonly TimeSpan RequestTimeout = TimeSpan.FromSeconds(10);
        private static readonly TimeSpan MaxInfoAge = TimeSpan.FromSeconds(3 * Constants.RefreshPeriod);   // older than this = the scraper is failing; say nothing
        private static readonly TimeSpan MaxBackoff = TimeSpan.FromSeconds(60);
        private static readonly TimeSpan RejectedBackoff = TimeSpan.FromMinutes(5);                       // the token was rejected
        private const int StoppedAfterRefreshes = 2;   // a single refresh without a song is usually a transition between two songs

        // redirects are not followed: the bearer token is only ever sent to the configured URL
        private static readonly HttpClient Http = new(new SocketsHttpHandler { AllowAutoRedirect = false, PooledConnectionLifetime = TimeSpan.FromMinutes(10) }) {
            Timeout = Timeout.InfiniteTimeSpan   // each request has its own timeout
        };

        /// <summary>What is sent in one notification (a copy: AppleMusicInfo keeps changing while a request is in flight).</summary>
        private sealed class Snapshot {
            public string Event = "stopped";
            public string Signature = "stopped";   // a different signature = something changed = notify right away
            public string Title = "";
            public string Artist = "";
            public string Album = "";
            public List<string>? Artists;
            public long? DurationMs;
            public string? Image;
            public string? Url;
            public string? ArtistUrl;
            public long? PositionMs;
            public double? Progress;
            public DateTime ScrapedAt = DateTime.UtcNow;
            public string Region = "";
        }

        public readonly record struct Result(bool Ok, string Detail);

        private readonly Logger? logger;
        private readonly object gate = new();
        private string token = "";

        // song duration, decided once per song (so that it does not flip between the two sources)
        private string durationKey = "";
        private long? durationMs;
        private bool durationFromApp;

        private Snapshot latest = new();          // the state at the last refresh (also used by the connection test)
        private Snapshot? pending;                // waiting to be sent (only the newest is kept)
        private bool sending;
        private int refreshesWithoutSong;
        private string? deliveredEvent;           // last notification the endpoint accepted (null = none yet)
        private string deliveredSignature = "";
        private DateTime deliveredAt = DateTime.MinValue;
        private DateTime nextAttemptAt = DateTime.MinValue;
        private int failures;

        public AppleMusicWebhookClient(Logger? logger = null) {
            this.logger = logger;
            ReloadCredentials();
        }

        private static bool Enabled => Properties.Settings.Default.WebhookEnable;

        public static string ClientName => $"AMWin-RP/{Constants.ProgramVersion.TrimStart('v')}";

        /// <summary>Reads the token from the Windows Credential Manager (call again after it was changed).</summary>
        public void ReloadCredentials() {
            var value = ReadToken();
            lock (gate) {
                token = value;
                nextAttemptAt = DateTime.MinValue;   // try the new token on the next refresh
            }
        }

        public static string ReadToken() {
            try {
                return CredentialManager.ReadCredential(applicationName: Constants.WebhookCredentialTargetName)?.Password?.Trim() ?? "";
            } catch {
                return "";
            }
        }

        public static void WriteToken(string value) {
            value = value.Trim();
            if (value == "") {
                try {
                    CredentialManager.DeleteCredential(applicationName: Constants.WebhookCredentialTargetName);
                } catch {
                    // there was nothing to delete
                }
                return;
            }
            CredentialManager.WriteCredential(
                applicationName: Constants.WebhookCredentialTargetName,
                userName: "",
                secret: value,
                persistence: CredentialPersistence.LocalMachine);
        }

        /// <summary>The configured endpoint, or null if it may not be used (https only; plain http is accepted for this computer alone).</summary>
        private static Uri? Endpoint() {
            var url = Properties.Settings.Default.WebhookUrl?.Trim() ?? "";
            if (!Uri.TryCreate(url, UriKind.Absolute, out var uri)) {
                return null;
            }
            return uri.Scheme == Uri.UriSchemeHttps || (uri.Scheme == Uri.UriSchemeHttp && uri.IsLoopback) ? uri : null;
        }

        /// <summary>Called on every refresh of the scraper with the current song (null = Apple Music is closed or has no song).</summary>
        public void Update(AppleMusicInfo? info) {
            var now = DateTime.UtcNow;
            lock (gate) {
                if (info != null && now - info.ScrapedAt > MaxInfoAge) {
                    return;   // the scraper could not read the app lately: this is old data, not the current state
                }
                if (info != null && string.IsNullOrWhiteSpace(info.SongName)) {
                    info = null;
                }
                refreshesWithoutSong = info == null ? refreshesWithoutSong + 1 : 0;
                var snapshot = Capture(info);
                latest = snapshot;
                if (!Enabled || token == "" || Endpoint() == null) {
                    deliveredEvent = null;   // start over when it is enabled again
                    pending = null;
                    return;
                }
                if (now < nextAttemptAt || !ShouldSend(snapshot, now)) {
                    return;
                }
                pending = snapshot;
                if (sending) {
                    return;   // the running sender picks it up
                }
                sending = true;
            }
            _ = Task.Run(SendPendingAsync);
        }

        private bool ShouldSend(Snapshot snapshot, DateTime now) {
            switch (snapshot.Event) {
                case "playing":
                    return true;
                case "paused":
                    return deliveredEvent != "paused" || deliveredSignature != snapshot.Signature || now - deliveredAt >= PausedHeartbeat;
                default:
                    return deliveredEvent != null && deliveredEvent != "stopped" && refreshesWithoutSong >= StoppedAfterRefreshes;
            }
        }

        private Snapshot Capture(AppleMusicInfo? info) {
            if (info == null) {
                return new Snapshot();
            }
            var key = $"{info.SongName}\u001f{info.SongArtist}\u001f{info.SongAlbum}";
            if (key != durationKey) {
                (durationKey, durationMs, durationFromApp) = (key, null, false);
            }
            // the duration shown in the app belongs to the song that is really playing; the one from the web is a search result
            if (!durationFromApp && info.UiDuration is > 0) {
                (durationMs, durationFromApp) = (info.UiDuration.Value * 1000L, true);
            } else if (durationMs == null && info.SongDuration is > 0) {
                durationMs = info.SongDuration.Value * 1000L;
            }

            long? position = null;
            if (info.ProgressFraction is double fraction && durationMs != null) {
                position = (long)Math.Round(fraction * durationMs.Value);
            } else if (info.UiCurrentTime is >= 0) {
                position = info.UiCurrentTime.Value * 1000L;
            }

            var snapshot = new Snapshot {
                Event = info.IsPaused ? "paused" : "playing",
                Title = info.SongName,
                Artist = info.SongArtist ?? "",
                Album = info.SongAlbum ?? "",
                Artists = info.ArtistList is { Count: > 0 } ? [.. info.ArtistList] : null,
                DurationMs = durationMs,
                Image = info.CoverArtUrl,
                Url = info.SongUrl,
                ArtistUrl = info.ArtistUrl,
                PositionMs = position,
                Progress = info.ProgressFraction,
                ScrapedAt = info.ScrapedAt,
                Region = Properties.Settings.Default.AppleMusicRegion ?? "",
            };
            // while paused, the position is part of the signature (seeking while paused is a change worth sending)
            snapshot.Signature = string.Join('\u001f',
                snapshot.Event, key, snapshot.DurationMs, snapshot.Image, snapshot.Url, snapshot.ArtistUrl,
                snapshot.Artists == null ? "" : string.Join('\u001e', snapshot.Artists),
                info.IsPaused ? (snapshot.PositionMs / 1000)?.ToString() ?? "" : "");
            return snapshot;
        }

        private async Task SendPendingAsync() {
            while (true) {
                Snapshot snapshot;
                lock (gate) {
                    if (pending == null) {
                        sending = false;
                        return;
                    }
                    (snapshot, pending) = (pending, null);
                }
                await SendAsync(snapshot);
            }
        }

        /// <summary>Sends one notification and records the outcome (what was delivered, or when to try again).</summary>
        private async Task<Result> SendAsync(Snapshot snapshot) {
            Uri? endpoint;
            string bearer;
            lock (gate) {
                endpoint = Endpoint();
                bearer = token;
            }
            if (endpoint == null) {
                return new Result(false, "The URL must start with https://");
            }
            if (bearer == "") {
                return new Result(false, "No token");
            }

            var status = 0;
            TimeSpan? retryAfter = null;
            string detail;
            try {
                using var request = new HttpRequestMessage(HttpMethod.Post, endpoint);
                request.Headers.Authorization = new AuthenticationHeaderValue("Bearer", bearer);
                request.Headers.TryAddWithoutValidation("User-Agent", ClientName);
                request.Content = new ByteArrayContent(Serialize(snapshot));
                request.Content.Headers.ContentType = new MediaTypeHeaderValue("application/json") { CharSet = "utf-8" };
                using var timeout = new CancellationTokenSource(RequestTimeout);
                using var response = await Http.SendAsync(request, HttpCompletionOption.ResponseHeadersRead, timeout.Token);
                status = (int)response.StatusCode;
                retryAfter = response.Headers.RetryAfter?.Delta;
                detail = $"HTTP {status}";
            } catch (OperationCanceledException) {
                detail = "Timed out";
            } catch (Exception ex) {
                detail = ex.InnerException?.Message ?? ex.Message;
            }

            var ok = status >= 200 && status < 300;
            var now = DateTime.UtcNow;
            lock (gate) {
                if (ok) {
                    if (failures > 0) {
                        logger?.Log("[Webhook] Notifications are being delivered again");
                    }
                    (deliveredEvent, deliveredSignature, deliveredAt) = (snapshot.Event, snapshot.Signature, now);
                    (failures, nextAttemptAt) = (0, DateTime.MinValue);
                } else {
                    failures++;
                    TimeSpan wait;
                    if (status == (int)HttpStatusCode.Unauthorized || status == (int)HttpStatusCode.Forbidden) {
                        wait = RejectedBackoff;
                    } else if (retryAfter is { } delta && delta > TimeSpan.Zero) {
                        wait = delta < RejectedBackoff ? delta : RejectedBackoff;
                    } else {
                        // 5 s, 10 s, 20 s, 40 s, 60 s, ... (the first retry is the next refresh)
                        wait = TimeSpan.FromSeconds(Math.Min(MaxBackoff.TotalSeconds, Constants.RefreshPeriod * Math.Pow(2, Math.Min(failures - 1, 6))));
                        wait -= TimeSpan.FromSeconds(1);   // the refresh timer is not exact: do not miss the refresh that falls on the boundary
                    }
                    nextAttemptAt = now + wait;
                    logger?.Log($"[Webhook] Could not deliver \"{snapshot.Event}\": {detail}");
                }
            }
            return new Result(ok, detail);
        }

        private static byte[] Serialize(Snapshot snapshot) {
            using var stream = new MemoryStream();
            using (var json = new Utf8JsonWriter(stream)) {
                json.WriteStartObject();
                json.WriteString("event", snapshot.Event);
                if (snapshot.Event != "stopped") {
                    json.WriteStartObject("track");
                    json.WriteString("title", snapshot.Title);
                    json.WriteString("artist", snapshot.Artist);
                    json.WriteString("album", snapshot.Album);
                    if (snapshot.Artists != null) {
                        json.WriteStartArray("artists");
                        foreach (var artist in snapshot.Artists) {
                            json.WriteStringValue(artist);
                        }
                        json.WriteEndArray();
                    }
                    if (snapshot.DurationMs != null) {
                        json.WriteNumber("durationMs", snapshot.DurationMs.Value);
                    }
                    if (!string.IsNullOrEmpty(snapshot.Image)) {
                        json.WriteString("image", snapshot.Image);
                    }
                    if (!string.IsNullOrEmpty(snapshot.Url)) {
                        json.WriteString("url", snapshot.Url);
                    }
                    if (!string.IsNullOrEmpty(snapshot.ArtistUrl)) {
                        json.WriteString("artistUrl", snapshot.ArtistUrl);
                    }
                    json.WriteEndObject();
                    if (snapshot.PositionMs != null) {
                        json.WriteNumber("positionMs", snapshot.PositionMs.Value);
                    }
                    if (snapshot.Progress != null) {
                        json.WriteNumber("progress", Math.Round(snapshot.Progress.Value, 5));
                    }
                    json.WriteNumber("ageMs", Math.Max(0, (long)(DateTime.UtcNow - snapshot.ScrapedAt).TotalMilliseconds));
                    if (snapshot.Region != "") {
                        json.WriteString("region", snapshot.Region);
                    }
                }
                json.WriteString("client", ClientName);
                json.WriteEndObject();
            }
            return stream.ToArray();
        }

        /// <summary>Sends the current state right now, ignoring the back-off (the "Save and test" button of the settings window).</summary>
        public async Task<Result> TestAsync() {
            Snapshot snapshot;
            lock (gate) {
                snapshot = latest;
                nextAttemptAt = DateTime.MinValue;
            }
            return await SendAsync(snapshot);
        }

        /// <summary>Says that the playback is over (the app is exiting). Waits for the request, but not for long.</summary>
        public void Stop() {
            lock (gate) {
                if (!Enabled || deliveredEvent == null || deliveredEvent == "stopped") {
                    return;
                }
                pending = null;
            }
            try {
                Task.Run(() => SendAsync(new Snapshot())).Wait(TimeSpan.FromSeconds(3));
            } catch {
                // exiting anyway: the receiver notices that the notifications stopped
            }
        }
    }
}
