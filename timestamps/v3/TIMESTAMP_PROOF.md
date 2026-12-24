# Cryptographic Timestamp Proof — paper_catalans-constant-and-its-cousins-are-transcendental (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_catalans-constant-and-its-cousins-are-transcendental (v3)`
- **Proof Package Generated:** `2026-12-24 01:00:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cd9c8e4455e5e169e99360451ea46c9926eade1f2e4ad08fa85fced06d49af8c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 01:00:15 UTC** (signed by DigiCert, serial `0xFE8EC74AEEA11383DFD4120F109CC566`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 01:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf` | 856,285 | `ae3a56ca4e2c4238a37cac3ce277df234564d30d5e669c026fb863a0d5c83a4b` |
| `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_source.zip` | 33,748 | `628de79d0fb03ce270db773ddb1051f2277d49dc26d2addeacf84d0bc0480bbe` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cd9c8e4455e5e169e99360451ea46c9926eade1f2e4ad08fa85fced06d49af8c`) at **`2026-12-24 01:00:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf.tsr` certifies `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf` (SHA-256 `ae3a56ca4e2c4238a37cac3ce277df234564d30d5e669c026fb863a0d5c83a4b`) at **`2026-12-24 01:00:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cd9c8e4455e5e169e99360451ea46c9926eade1f2e4ad08fa85fced06d49af8c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf.ots` certifies `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf` (SHA-256 `ae3a56ca4e2c4238a37cac3ce277df234564d30d5e669c026fb863a0d5c83a4b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25454585
- **GitHub:** https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25454585`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_catalans-constant-and-its-cousins-are-transcendental (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf` and `Goel_catalans_constant_and_its_cousins_are_transcendental_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
