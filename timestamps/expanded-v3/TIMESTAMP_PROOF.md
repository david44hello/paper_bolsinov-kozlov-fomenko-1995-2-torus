# Cryptographic Timestamp Proof — paper_bolsinov-kozlov-fomenko-1995-2-torus (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bolsinov-kozlov-fomenko-1995-2-torus (expanded-v3)`
- **Proof Package Generated:** `2026-12-22 20:50:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fb756bb8bd4ed2ffacbe6a056f4145ab52194c2b2a423a9caf76165a44715754`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:50:10 UTC** (signed by DigiCert, serial `0x16F46B8A4EBEFD98605917058A9C0FDE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf` | 952,175 | `105a063154faa89c31f0d4b12ac0c90f96888531011c0577034eebdcc0606b7e` |
| `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.tex` | 200,234 | `3558e7a87c45988636f2a6e825e9e1b73e2ccfc63f1f2f7f3864e4adae4bba3f` |
| `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3_source.zip` | 55,436 | `54c3d65e05245ed9f2adea10b1f66f88cfb4d894240824e448e72697b4283664` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fb756bb8bd4ed2ffacbe6a056f4145ab52194c2b2a423a9caf76165a44715754`) at **`2026-12-22 20:50:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf.tsr` certifies `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf` (SHA-256 `105a063154faa89c31f0d4b12ac0c90f96888531011c0577034eebdcc0606b7e`) at **`2026-12-22 20:50:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fb756bb8bd4ed2ffacbe6a056f4145ab52194c2b2a423a9caf76165a44715754`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf.ots` certifies `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf` (SHA-256 `105a063154faa89c31f0d4b12ac0c90f96888531011c0577034eebdcc0606b7e`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542576
- **GitHub:** https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/expanded-v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542576`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/expanded-v3`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf` and `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
