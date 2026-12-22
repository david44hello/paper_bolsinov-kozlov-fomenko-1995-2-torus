# Cryptographic Timestamp Proof — paper_bolsinov-kozlov-fomenko-1995-2-torus (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bolsinov-kozlov-fomenko-1995-2-torus (v4)`
- **Proof Package Generated:** `2026-12-22 14:47:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `616ddae338ccea758e7134d89f855b693cebcd447646744fd2c6e24ae78bd97f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 14:47:16 UTC** (signed by DigiCert, serial `0xA06109DDABB1D72A694E6D2DFA519377`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 14:47 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf` | 833,580 | `28a066636e937e08f91d1a2e66cd8625d551de9f0ac0ee929c699c23699cf7b3` |
| `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.tex` | 120,785 | `cf20385bc8a91416c4f310296a6ab473cbfc9b10f35a04bf0e99d59724a9fbd0` |
| `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_source.zip` | 44,843 | `c7e24e095c7a0b4d13f8544d14eeb990542fed9390a80a366632fc5d5b6cd76c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `616ddae338ccea758e7134d89f855b693cebcd447646744fd2c6e24ae78bd97f`) at **`2026-12-22 14:47:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf.tsr` certifies `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf` (SHA-256 `28a066636e937e08f91d1a2e66cd8625d551de9f0ac0ee929c699c23699cf7b3`) at **`2026-12-22 14:47:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `616ddae338ccea758e7134d89f855b693cebcd447646744fd2c6e24ae78bd97f`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf.ots` certifies `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf` (SHA-256 `28a066636e937e08f91d1a2e66cd8625d551de9f0ac0ee929c699c23699cf7b3`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25530242
- **GitHub:** https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25530242`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bolsinov-kozlov-fomenko-1995-2-torus (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf` and `Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
