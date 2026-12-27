# Cryptographic Timestamp Proof — paper_bezdek-2013-spherical-cap-covering (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bezdek-2013-spherical-cap-covering (v5)`
- **Proof Package Generated:** `2026-12-27 08:11:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `90461c443aa956fde6820c56ec61dda003f406bfb616732df746c94b28473b62`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 08:11:07 UTC** (signed by DigiCert, serial `0x02D5743B5B3BEC340703539D79D55881`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 08:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bezdek_cap_covering_focused_v5.pdf` | 647,996 | `1db1707232204b8a0f32a467f1f93ed6c5270d40670979914af8902bc3a5a485` |
| `bezdek_cap_covering_focused_v5.tex` | 82,794 | `24c4e4cac76292834f5dc5059d1d11cc875140b3c0f76c86b52ebecac3c0e5aa` |
| `bezdek_cap_covering_focused_v5_source.zip` | 25,892 | `b5063515cb73bc8ebe32792c55c98d25ed76f9feac824137e62717fa5d2cb82b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `90461c443aa956fde6820c56ec61dda003f406bfb616732df746c94b28473b62`) at **`2026-12-27 08:11:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bezdek_cap_covering_focused_v5.pdf.tsr` certifies `bezdek_cap_covering_focused_v5.pdf` (SHA-256 `1db1707232204b8a0f32a467f1f93ed6c5270d40670979914af8902bc3a5a485`) at **`2026-12-27 08:11:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `90461c443aa956fde6820c56ec61dda003f406bfb616732df746c94b28473b62`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bezdek_cap_covering_focused_v5.pdf.ots` certifies `bezdek_cap_covering_focused_v5.pdf` (SHA-256 `1db1707232204b8a0f32a467f1f93ed6c5270d40670979914af8902bc3a5a485`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25678764
- **GitHub:** https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25678764`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bezdek-2013-spherical-cap-covering`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bezdek_cap_covering_focused_v5.pdf` and `bezdek_cap_covering_focused_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
