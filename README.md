# The Bolsinov–Kozlov–Fomenko (1995) conjecture on the 2-torus is false

Author: Dave Goel

## Licensing

- Preprints (`paper/`, `tex/`): Copyright (C) Dave Goel 2026--now. All rights reserved.
- Lean 4 formalization and comparator (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Papers (v2.00)

- Focused paper (v2.00, 27 pp.): [Hexagon](https://hexagonmath.org/2612.00314) · [Zenodo](https://doi.org/10.5281/zenodo.24770088)
- Expanded version (v2.00, 36 pp.): [Hexagon](https://hexagonmath.org/2612.00313) · [Zenodo](https://doi.org/10.5281/zenodo.24770082)
- Palomar Registry entry (`PALOMAR-2026-12-04-000093`, version 1): [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000093&version=1)

## Contents

- `paper/` — frozen PDFs of the focused paper (`Goel_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v2.00.pdf`) and expanded version (`Goel_Expanded_Bolsinov_Kozlov_Fomenko_1995_conjecture_2-torus_v2.00.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded version.
- `lean/` — Lean 4 statements and proofs of Theorems 1.1–1.3, 2.3, 5.1, and 6.1, Lemmas 2.1, 2.2, 3.1, 3.2(2), and 4.1, the existence, uniqueness, and norm bounds of Lemma 3.2(1), the lattice quasiperiodicity of Propositions 4.2, 5.2, and 6.2, the 2D Myers–Steenrod existence implication on conformal 2-tori, and supporting results (all 35 mapped declarations in `lean/` proved unconditionally from Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` alone, with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/`). See [lean/README.md](lean/README.md), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md), [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv), and [lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md).
- `comparator/` — `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 35 formal declarations against `lean/`. See [comparator/README.md](comparator/README.md).
