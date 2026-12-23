# Cryptographic Timestamp Proof — paper_bolsinov-kozlov-fomenko-1995-2-torus (expanded-v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bolsinov-kozlov-fomenko-1995-2-torus (expanded-v4)`
- **Proof Package Generated:** `2026-12-23 02:54:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `179ef775965ff264f48e1f0dd33a78f28e711d5550c733d3d2b5d61d724ae2f6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:54:26 UTC** (signed by DigiCert, serial `0xFA4871357DBCED6785915F42B3EE0363`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf` | 952,231 | `aaeebfd012bf9d5ec973fed269c242821636534028043f252b10f9b3ef9adc1f` |
| `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.tex` | 200,462 | `6f400ae446a1fa2154a955dbc9090d254acc482686ffb5b2c6248282db8f0171` |
| `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_source.zip` | 55,466 | `3b9a9ec396237592dedf75807e8d76b006a6ef26f57365637dab6c089a62d388` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `179ef775965ff264f48e1f0dd33a78f28e711d5550c733d3d2b5d61d724ae2f6`) at **`2026-12-23 02:54:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf.tsr` certifies `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf` (SHA-256 `aaeebfd012bf9d5ec973fed269c242821636534028043f252b10f9b3ef9adc1f`) at **`2026-12-23 02:54:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `179ef775965ff264f48e1f0dd33a78f28e711d5550c733d3d2b5d61d724ae2f6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf.ots` certifies `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf` (SHA-256 `aaeebfd012bf9d5ec973fed269c242821636534028043f252b10f9b3ef9adc1f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549695
- **GitHub:** https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/expanded-v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549695`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/expanded-v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf` and `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
