# Cryptographic Timestamp Proof — paper_bolsinov-kozlov-fomenko-1995-2-torus (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bolsinov-kozlov-fomenko-1995-2-torus (v5)`
- **Proof Package Generated:** `2026-12-23 02:32:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0bbcae82383f387eec556e71f35740fd7cf5dff2af1f1961ee631881611db836`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:32:12 UTC** (signed by DigiCert, serial `0x907F44144021E83DAFC4C04346E5E31D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:32 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf` | 833,627 | `35dd8101f9face24a88a4d5a39945a78da8aa6a847cf840864e71bb0fb0f2f6e` |
| `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5.tex` | 121,004 | `8c787271a1b754f144c21d59613de8bbc0962183f3ce21f3f438aaeddb3e8244` |
| `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_source.zip` | 44,877 | `e92cde7e70823c86c122255d057986483748dfe0e37df535aee09daa0a7d9928` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0bbcae82383f387eec556e71f35740fd7cf5dff2af1f1961ee631881611db836`) at **`2026-12-23 02:32:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf.tsr` certifies `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf` (SHA-256 `35dd8101f9face24a88a4d5a39945a78da8aa6a847cf840864e71bb0fb0f2f6e`) at **`2026-12-23 02:32:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0bbcae82383f387eec556e71f35740fd7cf5dff2af1f1961ee631881611db836`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf.ots` certifies `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf` (SHA-256 `35dd8101f9face24a88a4d5a39945a78da8aa6a847cf840864e71bb0fb0f2f6e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549394
- **GitHub:** https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549394`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf` and `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
