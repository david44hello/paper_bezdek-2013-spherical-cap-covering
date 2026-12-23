# Cryptographic Timestamp Proof — paper_bezdek-2013-spherical-cap-covering (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bezdek-2013-spherical-cap-covering (v4)`
- **Proof Package Generated:** `2026-12-23 03:42:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `882fecad15f8cc3f7321ffee31ecf5009f03b9c3286c6f0ea330f776c4afe031`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:42:33 UTC** (signed by DigiCert, serial `0xA635891AED39AE24B104797A16EC21BF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bezdek_cap_covering_focused_v4_frozen.pdf` | 728,066 | `baa3677dd48fa2d0845a18e6891246cc291a6f91be67ad4e0cb0cde2e8948df3` |
| `bezdek_cap_covering_focused_v4.tex` | 93,531 | `df2dba31fa93664949843cc31e57d931128666e7f216285bc460e57ae82f7225` |
| `bezdek_cap_covering_focused_v4_source.zip` | 29,484 | `7ae6c436d6fe2ea9ff7217b63f629db3a01d9b050557bbcbee9aadfa1d6ac49f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `882fecad15f8cc3f7321ffee31ecf5009f03b9c3286c6f0ea330f776c4afe031`) at **`2026-12-23 03:42:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bezdek_cap_covering_focused_v4_frozen.pdf.tsr` certifies `bezdek_cap_covering_focused_v4_frozen.pdf` (SHA-256 `baa3677dd48fa2d0845a18e6891246cc291a6f91be67ad4e0cb0cde2e8948df3`) at **`2026-12-23 03:42:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `882fecad15f8cc3f7321ffee31ecf5009f03b9c3286c6f0ea330f776c4afe031`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bezdek_cap_covering_focused_v4_frozen.pdf.ots` certifies `bezdek_cap_covering_focused_v4_frozen.pdf` (SHA-256 `baa3677dd48fa2d0845a18e6891246cc291a6f91be67ad4e0cb0cde2e8948df3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550738
- **GitHub:** https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550738`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bezdek_cap_covering_focused_v4_frozen.pdf` and `bezdek_cap_covering_focused_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
