# Cryptographic Timestamp Proof — paper_effective-bogomolov (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_effective-bogomolov (v2)`
- **Proof Package Generated:** `2026-12-23 17:02:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2a1cc35c9db68529f8674ff5e5339bfcdab52ea1b2603026e6591c58ab4bb03b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 17:02:29 UTC** (signed by DigiCert, serial `0x3100F2BB4F12E3F5E83BF5D276E04FF9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `effective_bogomolov_v2_frozen.pdf` | 573,374 | `1b10d2dde03e5f5977f093659ae76b56349434a25062bdd9026b17fc84862794` |
| `effective_bogomolov_v2_source.zip` | 25,704 | `edd0490696a94f5bbf8079da18790c008ca8fc6465dc8ba013b607a3af873a67` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2a1cc35c9db68529f8674ff5e5339bfcdab52ea1b2603026e6591c58ab4bb03b`) at **`2026-12-23 17:02:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `effective_bogomolov_v2_frozen.pdf.tsr` certifies `effective_bogomolov_v2_frozen.pdf` (SHA-256 `1b10d2dde03e5f5977f093659ae76b56349434a25062bdd9026b17fc84862794`) at **`2026-12-23 17:02:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2a1cc35c9db68529f8674ff5e5339bfcdab52ea1b2603026e6591c58ab4bb03b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `effective_bogomolov_v2_frozen.pdf.ots` certifies `effective_bogomolov_v2_frozen.pdf` (SHA-256 `1b10d2dde03e5f5977f093659ae76b56349434a25062bdd9026b17fc84862794`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25573739
- **GitHub:** https://github.com/david44hello/paper_effective-bogomolov/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25573739`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_effective-bogomolov/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_effective-bogomolov`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_effective-bogomolov (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `effective_bogomolov_v2_frozen.pdf` and `effective_bogomolov_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
