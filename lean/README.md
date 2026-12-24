<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-04-000093](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000093&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 4, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bolsinov-kozlov-fomenko-1995-2-torus/
<!-- LIVE-LINKS-END -->

# The Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus is false

The paper's link (`v2.00`) is on the [front page of this repository](https://github.com/david44hello/paper_bolsinov-kozlov-fomenko-1995-2-torus), and the formalization is registered on the Palomar Registry ([PALOMAR-2026-12-04-000093](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000093&version=1)).

These Lean 4 proofs establish, unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external hypotheses, and zero proof holes in `lean/`, the real-analytic counterexamples to the Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus at minimal integral degrees 3, 4, and 6 (Theorems 1.1, 1.2, and 1.3): the $D_6$- and $D_4$-invariant real-analytic conformal metrics on $\mathbb{T}^2_{\mathrm{hex}}$ and $\mathbb{T}^2_{\mathrm{sq}}$, non-flat Gaussian curvature of both signs, that every lower-degree $C^1$ polynomial first integral is a polynomial in $H$ (with no nonzero homogeneous linear integral / Killing field), functionally independent homogeneous integrals of minimal degree $3, 4, 6$, Morse--Bott families of $12, 16, 24$ disjoint real-analytic critical circles on every positive energy surface, continuous maps and topological embeddings (`Topology.IsEmbedding`) of the $N$-dimensional parameter cubes $B_N^{\mathrm{MB}}$ into Gromov--Hausdorff space (`GromovHausdorff.GHSpace`) via a self-contained proof that metric-space isometric $C^2$ conformal 2-tori on the same lattice admit a $C^1$ Riemannian isometry, the smooth-category refutation, the $n=5$ rational-slope flat background, and the supporting results in Sections 2–7 (Theorems 2.3, 5.1, and 6.1, Lemmas 2.1, 2.2, 3.1, 3.2(2), and 4.1, the existence, uniqueness, and norm bounds of Lemma 3.2(1), and the lattice quasiperiodicity of Propositions 4.2, 5.2, and 6.2; see the guide and claim map for the exact scope of each mapped declaration).

The [guide](WHAT_TO_READ.md) identifies the precise statements, proof structure, and verification checks.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [../LICENSE](../LICENSE).
