# Cryptographic Timestamp Proof — paper_bezdek-2013-spherical-cap-covering (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bezdek-2013-spherical-cap-covering (expanded-v3)`
- **Proof Package Generated:** `2026-12-23 15:05:01 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ab82010175b7c8629c28d326214a77f8eda69fcc6a1a0eba6cebbbc43ad11131`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:04:59 UTC** (signed by DigiCert, serial `0x4F05A70599DB1010EEC437FE17AA9A6E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bezdek_cap_covering_expanded_v3.pdf` | 957,492 | `bac959b398e4fc994e878814648f8d968eee568d1e8621ea890ef90c88022d84` |
| `bezdek_cap_covering_expanded_v3_source.zip` | 56,382 | `77401e3bcb9cb9f42015226954e8930abf78623c38fc5e7942f11d6e506b5b7c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ab82010175b7c8629c28d326214a77f8eda69fcc6a1a0eba6cebbbc43ad11131`) at **`2026-12-23 15:04:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bezdek_cap_covering_expanded_v3.pdf.tsr` certifies `bezdek_cap_covering_expanded_v3.pdf` (SHA-256 `bac959b398e4fc994e878814648f8d968eee568d1e8621ea890ef90c88022d84`) at **`2026-12-23 15:04:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ab82010175b7c8629c28d326214a77f8eda69fcc6a1a0eba6cebbbc43ad11131`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bezdek_cap_covering_expanded_v3.pdf.ots` certifies `bezdek_cap_covering_expanded_v3.pdf` (SHA-256 `bac959b398e4fc994e878814648f8d968eee568d1e8621ea890ef90c88022d84`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bezdek_cap_covering_expanded_v3.pdf` and `bezdek_cap_covering_expanded_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
