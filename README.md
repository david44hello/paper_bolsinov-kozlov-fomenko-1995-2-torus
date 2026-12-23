# The Bolsinov–Kozlov–Fomenko (1995) conjecture on the 2-torus is false

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Licensing

- Preprints (`paper/`, `tex/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (Focused `v5`, Expanded `v4`)

- Focused paper (`v5`, 27 pp.): [Hexagon](https://hexagonmath.org/2612.00314) · [Zenodo (`v5`)](https://doi.org/10.5281/zenodo.25549394) · [MathPreprints](https://mathpreprints.org/QESID.PWAZV) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.24770088)
- Expanded version (`v4`, 36 pp., its Sections 7–9 are not covered by Lean): [Hexagon](https://hexagonmath.org/2612.00313) · [Zenodo (`v4`)](https://doi.org/10.5281/zenodo.25549695) · [MathPreprints](https://mathpreprints.org/HQZQR.GXHGP) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.24770082)
- Palomar Registry entry (`PALOMAR-2026-12-04-000093`, version 1): [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000093&version=1)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-04-000093` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000093&version=1 registers 17 selected statements, including Theorems 1.1 to 1.3, 2.3, 5.1, and 6.1, on tag https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/tree/v2.01/lean ). All 35 checked statements (Theorems 1.1–1.3, 2.3, 5.1, and 6.1, Lemmas 2.1, 2.2, 3.1, 3.2, and 4.1, Propositions 4.2, 5.2, and 6.2, and supporting statements) are proved unconditionally using only Lean's three standard axioms (Lemma 3.2(1) formalizes existence, uniqueness, and the norm bounds rather than the strict contraction property).

## Contents

- `paper/` — frozen PDF of the focused paper (`Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v5.pdf`).
- `tex/short/` — public LaTeX source for the focused paper (`v5`, `main.tex`).
- `paper/expanded/` — expanded version (`v4`): `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.pdf` and its LaTeX source `Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v4.tex`.
- `lean/` — Lean 4 statements and proofs of Theorems 1.1–1.3, 2.3, 5.1, and 6.1, Lemmas 2.1, 2.2, 3.1, 3.2(2), and 4.1, the existence, uniqueness, and norm bounds of Lemma 3.2(1), the lattice quasiperiodicity of Propositions 4.2, 5.2, and 6.2, the 2D Myers–Steenrod existence implication on conformal 2-tori, and supporting results (all 35 mapped declarations in `lean/` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` alone, with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/`). See [lean/README.md](lean/README.md), [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- `comparator/` — `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 35 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/v3/SHA256SUMS.txt) (43 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:05:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 14:47:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:32:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus/blob/main/timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:54:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
