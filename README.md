# The Bolsinov--Kozlov--Fomenko (1995) Conjecture on the 2-Torus Is False (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.01`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the links below).

## Papers

- **Focused paper (v1.20):** *The Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus is false*
  - Hexagon: https://hexagonmath.org/2612.00314
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24770088
- **Expanded companion (v1.20):** *Expanded Version of "The Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus is false"*
  - Hexagon: https://hexagonmath.org/2612.00313
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24770082

## Contents

- [lean/](lean/) — Lean 4.35.0 formalization (library `BKFTorus`, built on Mathlib) proving unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/BKFTorus/`, all 35 mapped declarations covering Theorems 1.1–1.3 (minimal-degree 3, 4, and 6 real-analytic counterexamples on the hexagonal and square 2-tori, Morse--Bott families of 12, 16, and 24 disjoint critical circles, and unconditional Gromov--Hausdorff topological embeddings of $B_N^{\mathrm{MB}}$ into `GromovHausdorff.GHSpace`), Theorems 2.3, 5.1, and 6.1, Lemmas 2.1, 2.2, 3.1, 3.2(2), and 4.1, the existence, uniqueness, and norm bounds of Lemma 3.2(1), the lattice quasiperiodicity of Propositions 4.2, 5.2, and 6.2, the 2D Myers--Steenrod existence implication on conformal 2-tori, the smooth-category refutation, and the $n = 5$ rational-slope flat background, together with the Palomar Registry metadata (`formalization.yaml`), standalone Mathlib-only challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator configuration (`comparator.json`). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- [comparator/](comparator/) — 35-target companion `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 35 frozen declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
