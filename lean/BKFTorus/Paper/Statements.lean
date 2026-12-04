module

/-
BKFTorus/Paper/Statements.lean — frozen theorem statements for the paper
"The Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus is false" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import BKFTorus.Defs.TorusMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import BKFTorus.Proofs.Theorem11Cubic
import BKFTorus.Proofs.Theorem12Quartic
import BKFTorus.Proofs.Theorem13Sextic
import BKFTorus.Proofs.MyersSteenrod2D

@[expose] public section

namespace BKFTorus.Paper

open scoped ContDiff ComplexConjugate
open BKFTorus

/-! ### Non-vacuity witnesses for key definition structures -/

/-- `g(ξ) = cos ξ` is an `AdmissibleProfile` (explicit non-vacuity witness). -/
theorem nonvacuity_admissible_cos :
    ∃ g : AdmissibleProfile, ∀ z ∈ stripOne, g z = Complex.cos z := by
  exact BKFTorus.Proofs.nonvacuity_admissible_cos_proved

/-- For every `N ≥ 1`, the compact parameter cube `B_N^{MB}` is nonempty and compact. -/
theorem nonvacuity_BMB (N : ℕ) (hN : 1 ≤ N) : (BMB N).Nonempty ∧ IsCompact (BMB N) := by
  exact BKFTorus.Proofs.nonvacuity_BMB_proved N hN

/-- For every `d ≥ 2`, `C0 ≥ 0`, `ε ≥ 0`, there exists a `CompatibleTS d C0 ε` (zero system). -/
theorem nonvacuity_CompatibleTS (d : ℕ) (C0 ε : ℝ) (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) :
    Nonempty (CompatibleTS d C0 ε) := by
  refine ⟨{
    Γcoef := fun _ _ _ => 0
    cCoef := fun _ _ _ => 0
    holo_Γ := fun _ _ _ => differentiableOn_const 0
    holo_c := fun _ _ _ => differentiableOn_const 0
    bound_Γ := fun _ _ _ _ _ => by simpa using mul_nonneg hC0 hε
    bound_c := fun _ _ _ _ _ => by norm_num
    compat_offdiag := fun _ _ _ _ _ _ ξ _ => by simp
    compat_diag := fun _ _ _ _ _ _ ξ _ => by simp
  }⟩

/-! ### Section 2: Setup, lattice duality, Lemma 2.1, Lemma 2.2, and Theorem 2.3 -/

/-- Section 2, equation (2): Complex Poisson bracket identity for `H = |p|² / (2 Λ)`. -/
theorem eq_PB_complex_poisson_bracket
    (Λ : ℂ → ℝ) (G : ℂ × ℂ → ℝ) (z p : ℂ)
    (hΛ : ContDiff ℝ 1 Λ) (hΛ_ne : Λ z ≠ 0) (hG : ContDiff ℝ 1 G) :
    ((Λ z : ℂ) ^ 2) * (PoissonBracket (Hamiltonian Λ) G (z, p) : ℂ) =
      (Λ z : ℂ) * (p * wirtingerZ2 (fun q => (G q : ℂ)) (z, p) +
        starRingEnd ℂ p * wirtingerZBar2 (fun q => (G q : ℂ)) (z, p)) +
      ((p.re ^ 2 + p.im ^ 2 : ℝ) : ℂ) *
        (wirtingerZBar (fun w => (Λ w : ℂ)) z * wirtingerP (fun q => (G q : ℂ)) (z, p) +
         wirtingerZ (fun w => (Λ w : ℂ)) z * wirtingerPBar (fun q => (G q : ℂ)) (z, p)) := by
  exact BKFTorus.Proofs.eq_PB_complex_poisson_bracket_proved Λ G z p hΛ hΛ_ne hG

/-- Section 2.1: Hexagonal and square lattice duality, `D_6`/`D_4` preservation, and
shortest nonzero lattice vectors (`4π/√3` for `Γ_hex`, and `(±2π, 0), (0, ±2π)` of length `2π`
for `Γ_sq`). -/
theorem sec2_1_lattice_duality_hex_sq :
    (∀ k : ℂ, GammaHex.dualMem k ↔ ∃ a b : ℤ, k = (a : ℂ) + (b : ℂ) * omegaHex) ∧
    (∀ k : ℂ, GammaSq.dualMem k ↔ ∃ a b : ℤ, k = ⟨(a : ℝ), (b : ℝ)⟩) ∧
    (∀ γ, GammaHex.mem γ → GammaHex.mem (rot120 γ) ∧ GammaHex.mem (reflX γ) ∧ GammaHex.mem (reflY γ)) ∧
    (∀ k, GammaHex.dualMem k → GammaHex.dualMem (rot120 k) ∧ GammaHex.dualMem (reflX k) ∧ GammaHex.dualMem (reflY k)) ∧
    (∀ γ, GammaHex.mem γ → γ ≠ 0 → 4 * Real.pi / Real.sqrt 3 ≤ ‖γ‖) ∧
    (∃ γ, GammaHex.mem γ ∧ ‖γ‖ = 4 * Real.pi / Real.sqrt 3) ∧
    (∀ γ, GammaSq.mem γ → GammaSq.mem (reflY γ) ∧ GammaSq.mem (reflXY γ)) ∧
    (∀ k, GammaSq.dualMem k → GammaSq.dualMem (reflY k) ∧ GammaSq.dualMem (reflXY k)) ∧
    (∀ γ, GammaSq.mem γ → γ ≠ 0 → 2 * Real.pi ≤ ‖γ‖) ∧
    (∀ γ, GammaSq.mem γ → (‖γ‖ = 2 * Real.pi ↔
      γ = ⟨2 * Real.pi, 0⟩ ∨ γ = ⟨-(2 * Real.pi), 0⟩ ∨
      γ = ⟨0, 2 * Real.pi⟩ ∨ γ = ⟨0, -(2 * Real.pi)⟩)) := by
  exact BKFTorus.Proofs.sec2_1_lattice_duality_hex_sq_proved

/-- Lemma 2.1 (Universal Riemann-invariant equivalence): `C¹` regularity of the critical-angle
branches `θ_i` and Riemann invariants `r_i`, and pointwise 1-jet equivalence between
`{H, F_n}(z, p) = 0` for all `p` and the transport system
`cos θ_i ∂_x r_i + sin θ_i ∂_y r_i = 0` (`i = 1, ..., n`). -/
theorem lemma_2_1_riemann_invariant_equiv
    {n : ℕ} (hn : 2 ≤ n) (Γ : Lattice2D)
    (Λ : ℂ → ℝ) (hΛ_c1 : ContDiff ℝ 1 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (c0 : Fin (n + 1) → ℝ)
    (Q : Fin (n - 2 + 1) → ℂ → ℝ) (hQ_c1 : ∀ j, ContDiff ℝ 1 (Q j)) (hQ_per : ∀ j, IsLatticePeriodic Γ (Q j))
    (θ : Fin n → ℂ → ℝ)
    (hθ_cont : ∀ i, Continuous (θ i))
    (hθ_per : ∀ i z (m k : ℤ), ∃ l : ℤ,
      θ i (z + (m : ℝ) • Γ.e1 + (k : ℝ) • Γ.e2) = θ i z + 2 * Real.pi * (l : ℝ))
    (hθ_crit : ∀ i z, deriv (riemannGn n c0 Q z) (θ i z) = 0)
    (hθ_nondeg : ∀ i z, deriv (deriv (riemannGn n c0 Q z)) (θ i z) ≠ 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ z, Real.sin (θ j z - θ i z) ≠ 0) :
    let r : Fin n → ℂ → ℝ := fun i z => (Λ z) ^ ((n : ℝ) / 2) * riemannGn n c0 Q z (θ i z)
    (∀ i, ContDiff ℝ 1 (θ i)) ∧
    (∀ i, ContDiff ℝ 1 (r i) ∧ IsLatticePeriodic Γ (r i)) ∧
    (∀ z : ℂ,
      (∀ p : ℂ, PoissonBracket (Hamiltonian Λ) (riemannFn n c0 Q) (z, p) = 0) ↔
      (∀ i : Fin n, Real.cos (θ i z) * partialX (r i) z + Real.sin (θ i z) * partialY (r i) z = 0)) := by
  exact BKFTorus.Proofs.lemma_2_1_riemann_invariant_equiv_proved hn Γ Λ hΛ_c1 hΛ_per hΛ_pos c0 Q hQ_c1 hQ_per θ hθ_cont hθ_per hθ_crit hθ_nondeg hθ_dist

/-- Lemma 2.2(1) (Universal all-degrees Tsarev compatibility): for every `n ≥ 3` and any
normal-form homogeneous degree-`n` momentum polynomial parametrized real-analytically by its
signed Riemann invariants on `realPolydisk R0 δ0` complexified to `complexPolydisk R0 δ0`,
the Tsarev coefficients `β_{ij} = ∂_{R_j} μ_i / (μ_j - μ_i)` satisfy equation (4) on
`complexPolydisk R0 δ0`. -/
theorem lemma_2_2_tsarev_compatibility_part1
    {n : ℕ} (hn : 3 ≤ n) (c : ℂ) (hc : c ≠ 0)
    (R0 : Fin n → ℝ) (δ0 : ℝ) (hδ0 : 0 < δ0)
    (Λp : (Fin n → ℝ) → ℝ) (Ap : (Fin n → ℝ) → ℂ)
    (Q4p : (Fin n → ℝ) → Fin (n - 4 + 1) → ℝ)
    (hΛp_an : AnalyticOnNhd ℝ Λp (realPolydisk R0 δ0))
    (hΛp_pos : ∀ R ∈ realPolydisk R0 δ0, 0 < Λp R)
    (hΛp_der : ∀ i, ∀ R ∈ realPolydisk R0 δ0, fderiv ℝ Λp R (Pi.single i 1) ≠ 0)
    (hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ0))
    (hQ4p_an : ∀ j, AnalyticOnNhd ℝ (fun R => Q4p R j) (realPolydisk R0 δ0))
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (θ : Fin n → (Fin n → ℂ) → ℂ)
    (hθ_holo : ∀ i, DifferentiableOn ℂ (θ i) (complexPolydisk R0 δ0))
    (hθ_real : ∀ i, ∀ R ∈ realPolydisk R0 δ0, (θ i (fun j => (R j : ℂ))).im = 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ j R - θ i R) ≠ 0)
    (h_normal : ∀ R ∈ realPolydisk R0 δ0, ∀ i : Fin n,
      let g_R : ℝ → ℝ := tsarevNormalG n c (Ap R) (Q4p R)
      let θi : ℝ := (θ i (fun j => (R j : ℂ))).re
      deriv g_R θi = 0 ∧ deriv (deriv g_R) θi ≠ 0 ∧
      s i * (Λp R) ^ ((n : ℝ) / 2) * g_R θi = R i)
    (θ0 : ℝ) (hθ0 : ∀ i, ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ i R - (θ0 : ℂ)) ≠ 0) :
    let μ : Fin n → (Fin n → ℂ) → ℂ := fun i R =>
      Complex.cos (θ i R - (θ0 : ℂ)) / Complex.sin (θ i R - (θ0 : ℂ))
    let β : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j R =>
      fderiv ℂ (μ i) R (Pi.single j 1) / (μ j R - μ i R)
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ R ∈ complexPolydisk R0 δ0,
      fderiv ℂ (β i j) R (Pi.single k 1) = fderiv ℂ (β i k) R (Pi.single j 1) ∧
      fderiv ℂ (β i j) R (Pi.single k 1) =
        β i j R * β j k R + β i k R * β k j R - β i j R * β i k R := by
  exact BKFTorus.Proofs.lemma_2_2_tsarev_compatibility_part1_proved hn c hc R0 δ0 hδ0 Λp Ap Q4p hΛp_an hΛp_pos hΛp_der hAp_an hQ4p_an s hs θ hθ_holo hθ_real hθ_dist h_normal θ0 hθ0

/-- Lemma 2.2(2) (Identical compatibility of the linear support-function system `(TS_n)`):
independently of `θ₀`, for any normal-angle signs `φ_i = θ_i ± π/2` and any holomorphic
unfolding `R_j(ξ_j)` into `complexPolydisk R0 δ0`, the resulting `(TS_n)` coefficients satisfy
both mixed-partial compatibility identities on `S_{1/2}^{(n)}`. -/
theorem lemma_2_2_tsarev_compatibility_part2
    {n : ℕ} (hn : 3 ≤ n) (c : ℂ) (hc : c ≠ 0)
    (R0 : Fin n → ℝ) (δ0 : ℝ) (hδ0 : 0 < δ0)
    (Λp : (Fin n → ℝ) → ℝ) (Ap : (Fin n → ℝ) → ℂ)
    (Q4p : (Fin n → ℝ) → Fin (n - 4 + 1) → ℝ)
    (hΛp_an : AnalyticOnNhd ℝ Λp (realPolydisk R0 δ0))
    (hΛp_pos : ∀ R ∈ realPolydisk R0 δ0, 0 < Λp R)
    (hΛp_der : ∀ i, ∀ R ∈ realPolydisk R0 δ0, fderiv ℝ Λp R (Pi.single i 1) ≠ 0)
    (hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ0))
    (hQ4p_an : ∀ j, AnalyticOnNhd ℝ (fun R => Q4p R j) (realPolydisk R0 δ0))
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (θ : Fin n → (Fin n → ℂ) → ℂ)
    (hθ_holo : ∀ i, DifferentiableOn ℂ (θ i) (complexPolydisk R0 δ0))
    (hθ_real : ∀ i, ∀ R ∈ realPolydisk R0 δ0, (θ i (fun j => (R j : ℂ))).im = 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ j R - θ i R) ≠ 0)
    (h_normal : ∀ R ∈ realPolydisk R0 δ0, ∀ i : Fin n,
      let g_R : ℝ → ℝ := tsarevNormalG n c (Ap R) (Q4p R)
      let θi : ℝ := (θ i (fun j => (R j : ℂ))).re
      deriv g_R θi = 0 ∧ deriv (deriv g_R) θi ≠ 0 ∧
      s i * (Λp R) ^ ((n : ℝ) / 2) * g_R θi = R i)
    (snorm : Fin n → ℝ) (hsnorm : ∀ i, snorm i = 1 ∨ snorm i = -1)
    (Runf : Fin n → ℂ → ℂ)
    (hRunf_holo : ∀ j, DifferentiableOn ℂ (Runf j) stripHalf)
    (hRunf_maps : ∀ ξ ∈ stripD n, (fun j => Runf j (ξ j)) ∈ complexPolydisk R0 δ0) :
    let φ : Fin n → (Fin n → ℂ) → ℂ := fun i ξ =>
      θ i (fun j => Runf j (ξ j)) + (snorm i : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
    let Γcoef : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j ξ =>
      fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)
    let cCoef : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j ξ =>
      Complex.cos (φ j ξ - φ i ξ)
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ ξ ∈ stripD n,
      (fderiv ℂ (Γcoef i j) ξ (Pi.single k 1) =
        Γcoef i k ξ * Γcoef k j ξ +
        Γcoef i j ξ * Γcoef j k ξ * cCoef j k ξ -
        Γcoef i j ξ * Γcoef i k ξ * cCoef i k ξ) ∧
      (fderiv ℂ (fun η => Γcoef i j η * cCoef i j η) ξ (Pi.single k 1) =
        fderiv ℂ (fun η => Γcoef i k η * cCoef i k η) ξ (Pi.single j 1)) := by
  exact BKFTorus.Proofs.lemma_2_2_tsarev_compatibility_part2_proved hn c hc R0 δ0 hδ0 Λp Ap Q4p hΛp_an hΛp_pos hΛp_der hAp_an hQ4p_an s hs θ hθ_holo hθ_real hθ_dist h_normal snorm hsnorm Runf hRunf_holo hRunf_maps

/-- Theorem 2.3(1): Isothermal Gaussian curvature formula `K_g = -Δ(log Λ) / (2 Λ)`,
and `K_g` takes both strictly positive and strictly negative values whenever `Λ ∈ C²`
is positive, `Γ`-periodic, and satisfies the three-distinct-lines Fourier support hypothesis. -/
theorem theorem_2_3_part1_curvature_signs
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0) :
    (∀ z, gaussianCurvature Λ z = -laplacian (fun w => Real.log (Λ w)) z / (2 * Λ z)) ∧
    (∃ zpos : ℂ, 0 < gaussianCurvature Λ zpos) ∧
    (∃ zneg : ℂ, gaussianCurvature Λ zneg < 0) := by
  exact BKFTorus.Proofs.theorem_2_3_part1_curvature_signs_proved Γ Λ hΛ_c2 hΛ_per hΛ_pos k₁ k₂ k₃ hk_dual hk_lines hk_nz

/-- Theorem 2.3(2): Under the three-distinct-lines Fourier support hypothesis, there is no
nonzero `C¹` first integral linear in the momenta (no nonzero Killing vector field). -/
theorem theorem_2_3_part2_no_linear_integral
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0)
    (a b : ℂ → ℝ) (ha_c1 : ContDiff ℝ 1 a) (hb_c1 : ContDiff ℝ 1 b)
    (ha_per : IsLatticePeriodic Γ a) (hb_per : IsLatticePeriodic Γ b)
    (hInt : IsFirstIntegral Λ (fun q => a q.1 * q.2.re + b q.1 * q.2.im)) :
    (∀ z, a z = 0) ∧ (∀ z, b z = 0) := by
  exact BKFTorus.Proofs.theorem_2_3_part2_no_linear_integral_proved Γ Λ hΛ_c2 hΛ_per hΛ_pos k₁ k₂ k₃ hk_dual hk_lines hk_nz a b ha_c1 hb_c1 ha_per hb_per hInt

/-- Theorem 2.3(3): Under the three-distinct-lines Fourier support hypothesis, every `C¹`
polynomial first integral (homogeneous or inhomogeneous) of degree `≤ 2` has the form
`c₂ H + c₀`. -/
theorem theorem_2_3_part3_deg_le_2_reduction
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0)
    (F : C1MomPoly 2 Γ) (hInt : IsFirstIntegral Λ F.eval) :
    ∃ c2 c0 : ℝ, ∀ z p : ℂ, F.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0 := by
  exact BKFTorus.Proofs.theorem_2_3_part3_deg_le_2_reduction_proved Γ Λ hΛ_c2 hΛ_per hΛ_pos k₁ k₂ k₃ hk_dual hk_lines hk_nz F hInt

/-- Theorem 2.3(4): Any homogeneous degree-`n` (`n ≥ 3`) momentum polynomial
`F_n = Re(c p^n) + |p|² Q_{n-2}` (`c ≠ 0`) is functionally independent of `H` on every
positive energy surface `H = E > 0`. -/
theorem theorem_2_3_part4_functional_independence
    {n : ℕ} (hn : 3 ≤ n) (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c1 : ContDiff ℝ 1 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (c : ℂ) (hc : c ≠ 0)
    (Q : Fin (n - 2 + 1) → ℂ → ℝ) (hQ_c1 : ∀ j, ContDiff ℝ 1 (Q j)) (hQ_per : ∀ j, IsLatticePeriodic Γ (Q j))
    (E : ℝ) (hE : 0 < E) :
    let Fn : ℂ × ℂ → ℝ := fun q =>
      (c * q.2 ^ n).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom (n - 2) Q q
    FunctionallyIndependentOnEnergy Λ Fn E := by
  exact BKFTorus.Proofs.theorem_2_3_part4_functional_independence_proved hn Γ Λ hΛ_c1 hΛ_per hΛ_pos c hc Q hQ_c1 hQ_per E hE

/-- Theorem 2.3(5): Any `C¹` Riemannian isometry between two `Aut(Γ)`-invariant conformal metrics
on `Γ_hex` or `Γ_sq` preserves the moduli `|Λ̂(k)|` of all Fourier coefficients `k ∈ Γ*`. -/
theorem theorem_2_3_part5_isometry_fourier_invariant
    (Γ : Lattice2D) (hΓ : Γ = GammaHex ∨ Γ = GammaSq)
    (Λ₁ Λ₂ : ℂ → ℝ)
    (hΛ₁_c2 : ContDiff ℝ 2 Λ₁) (hΛ₁_per : IsLatticePeriodic Γ Λ₁) (hΛ₁_pos : ∀ z, 0 < Λ₁ z)
    (hΛ₂_c2 : ContDiff ℝ 2 Λ₂) (hΛ₂_per : IsLatticePeriodic Γ Λ₂) (hΛ₂_pos : ∀ z, 0 < Λ₂ z)
    (hΛ₁_aut : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, Λ₁ (A z) = Λ₁ z)
    (hΛ₂_aut : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, Λ₂ (A z) = Λ₂ z)
    (φ : C1RiemannianIsometry Γ Λ₁ Λ₂) :
    ∀ k : ℂ, Γ.dualMem k → ‖torusFourierCoeffR Γ Λ₁ k‖ = ‖torusFourierCoeffR Γ Λ₂ k‖ := by
  exact BKFTorus.Proofs.theorem_2_3_part5_isometry_fourier_invariant_proved Γ hΓ Λ₁ Λ₂ hΛ₁_c2 hΛ₁_per hΛ₁_pos hΛ₂_c2 hΛ₂_per hΛ₂_pos hΛ₁_aut hΛ₂_aut φ

/-! ### Section 3: Unified linear Tsarev--Goursat machinery on the half-width strip -/

/-- Section 3 (running text): `φ₀(z) = z` (on `S_{1/2}`) belongs to `H^{∞,odd}_{1/10}` with
`‖φ₀‖_{1/10} < 12`. -/
theorem sec3_id_mem_HInftyOdd :
    ∃ φ0 : HInftyAlpha,
      (∀ z ∈ stripHalf, φ0 z = z) ∧ IsOddOnStrip φ0 ∧ φ0.weightedNorm < 12 := by
  exact BKFTorus.Proofs.sec3_id_mem_HInftyOdd_proved

/-- Lemma 3.1 (Explicit zero-strip-loss holomorphic inverse to `Δ_T` on `H^∞_{1/10}`):
boundedness (uniform `≤ 12` on `[2π/√3, 2π]` and exact bounds `8, 10, 12` for both `I^{(T)}`
and `I_{odd}^{(T)}`), linearity on `S_{1/2}`, nearest poles of `(1 + e^{±z/2})⁻¹` at
`Im z = ±2π`, and right-inverse / odd-symmetric inversion identities. -/
theorem lemma_3_1_difference_inverse
    (T : ℝ) (hT : 2 * Real.pi / Real.sqrt 3 ≤ T ∧ T ≤ 2 * Real.pi) :
    -- Nearest poles of `(1 + e^{±z/2})⁻¹` lie at `Im z = ±2π`
    ((∀ z : ℂ, |z.im| < 2 * Real.pi →
        1 + Complex.exp (-z / 2) ≠ 0 ∧ 1 + Complex.exp (z / 2) ≠ 0) ∧
     1 + Complex.exp (-(2 * Real.pi * Complex.I) / 2) = 0 ∧
     1 + Complex.exp ((2 * Real.pi * Complex.I) / 2) = 0) ∧
    -- Linearity on `S_{1/2}`
    (∀ F G : HInftyAlpha, ∀ a b : ℝ, ∀ z ∈ stripHalf,
      diffInverseOp T (fun w => (a : ℂ) * F w + (b : ℂ) * G w) z =
        (a : ℂ) * diffInverseOp T F z + (b : ℂ) * diffInverseOp T G z ∧
      diffInverseOddOp T (fun w => (a : ℂ) * F w + (b : ℂ) * G w) z =
        (a : ℂ) * diffInverseOddOp T F z + (b : ℂ) * diffInverseOddOp T G z) ∧
    -- Boundedness and inversion for every `F ∈ H^∞_{1/10}`
    (∀ F : HInftyAlpha,
      ∃ IF IoddF : HInftyAlpha,
        (∀ z ∈ stripHalf, IF z = diffInverseOp T F z) ∧
        (∀ z ∈ stripHalf, IoddF z = diffInverseOddOp T F z) ∧
        IsOddOnStrip IoddF ∧
        IF.weightedNorm ≤ 12 * F.weightedNorm ∧
        IoddF.weightedNorm ≤ 12 * F.weightedNorm ∧
        (T = 2 * Real.pi →
          IF.weightedNorm ≤ 8 * F.weightedNorm ∧ IoddF.weightedNorm ≤ 8 * F.weightedNorm) ∧
        (T = Real.sqrt 2 * Real.pi →
          IF.weightedNorm ≤ 10 * F.weightedNorm ∧ IoddF.weightedNorm ≤ 10 * F.weightedNorm) ∧
        (T = 2 * Real.pi / Real.sqrt 3 →
          IF.weightedNorm ≤ 12 * F.weightedNorm ∧ IoddF.weightedNorm ≤ 12 * F.weightedNorm) ∧
        (∀ z ∈ stripHalf, IF (z + (T : ℂ)) - IF z = F z) ∧
        ((∀ z ∈ stripHalf, F (-z - (T : ℂ)) = F z) →
          ∀ z ∈ stripHalf, IoddF (z + (T : ℂ)) - IoddF z = F z)) := by
  exact BKFTorus.Proofs.lemma_3_1_difference_inverse_proved T hT

/-- Lemma 3.2(1) (2D Darboux contraction on `Ω_{2π}` for `d = 3`, with on-domain uniqueness). -/
theorem lemma_3_2_part1_darboux_2d
    (C0 ε : ℝ) (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hsmall : 33 * C0 * ε ≤ 1 / 2)
    (sys : CompatibleTS 3 C0 ε) (φ₁ φ₃ : HInftyAlpha) :
    let IsDarbouxSol (UV : (ℂ × ℂ → ℂ) × (ℂ × ℂ → ℂ)) : Prop :=
      DifferentiableOn ℂ UV.1 omega2Pi ∧
      DifferentiableOn ℂ UV.2 omega2Pi ∧
      (∃ M : ℝ, ∀ p ∈ omega2Pi,
        Real.exp (-alphaWeight * |p.1.re|) * max ‖UV.1 p‖ ‖UV.2 p‖ ≤ M) ∧
      (∀ p ∈ omega2Pi,
        UV.1 p = φ₁ p.1 + ∫ t in (0 : ℝ)..1,
          sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
          (UV.2 (p.1, (t : ℂ) * p.2) -
            sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)) * p.2) ∧
      (∀ p ∈ omega2Pi,
        UV.2 p = φ₃ p.2 + ∫ t in (0 : ℝ)..1,
          sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2] *
          (UV.1 ((t : ℂ) * p.1, p.2) -
            sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2] * UV.2 ((t : ℂ) * p.1, p.2)) * p.1)
    (∃ UV, IsDarbouxSol UV ∧
      (∀ p ∈ omega2Pi,
        Real.exp (-alphaWeight * |p.1.re|) * max ‖UV.1 p‖ ‖UV.2 p‖ ≤
          2 * max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm))) ∧
    (∀ UV₁ UV₂, IsDarbouxSol UV₁ → IsDarbouxSol UV₂ →
      ∀ p ∈ omega2Pi, UV₁.1 p = UV₂.1 p ∧ UV₁.2 p = UV₂.2 p) ∧
    (2 * max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm) ≤
      4 * max φ₁.weightedNorm φ₃.weightedNorm) := by
  exact BKFTorus.Proofs.lemma_3_2_part1_darboux_2d_proved C0 ε hC0 hε hsmall sys φ₁ φ₃

/-- Lemma 3.2(2) (Global `d`-dimensional Goursat lift, on-domain uniqueness without slab-bound
assumption, unified slab bounds `A_d(R) = 2^{d-1} e^{α R}`, and concrete bounds
`A_3(2π) < 8`, `A_4(2π) < 16`, `A_6(5π/2) < 96`). -/
theorem lemma_3_2_part2_global_volterra_lift
    {d : ℕ} (hd : 2 ≤ d) (C0 ε R : ℝ)
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε)
    (hR : 2 * Real.pi ≤ R ∧ R ≤ 5 * Real.pi / 2)
    (hsmall : 33 * C0 * ε ≤ 1 / 2)
    (sys : CompatibleTS d C0 ε) (φ : Fin d → HInftyAlpha) :
    (∃ S : (Fin d → ℂ) → (Fin d → ℂ),
      IsTSSolution sys S ∧
      (∀ m : Fin d, ∀ z ∈ stripHalf, S (Pi.single m z) m = φ m z) ∧
      (∀ k : Fin d, ∀ ξ ∈ slabD d k R, ∀ m : Fin d,
        Real.exp (-alphaWeight * |(ξ k).re|) * ‖S ξ m‖ ≤
          ((2 : ℝ) ^ (d - 1) * Real.exp (alphaWeight * R)) *
            (Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩, Finset.mem_univ _⟩ (fun j => (φ j).weightedNorm)))) ∧
    (∀ S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ),
      IsTSSolution sys S₁ → IsTSSolution sys S₂ →
      (∀ m : Fin d, ∀ z ∈ stripHalf, S₁ (Pi.single m z) m = S₂ (Pi.single m z) m) →
      ∀ ξ ∈ stripD d, S₁ ξ = S₂ ξ) ∧
    ((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi)) < 8) ∧
    ((2 : ℝ) ^ 3 * Real.exp (alphaWeight * (2 * Real.pi)) < 16) ∧
    ((2 : ℝ) ^ 5 * Real.exp (alphaWeight * (5 * Real.pi / 2)) < 96) := by
  exact BKFTorus.Proofs.lemma_3_2_part2_global_volterra_lift_proved hd C0 ε R hC0 hε hR hsmall sys φ

/-! ### Section 4: Cubic disproof (`n = 3` on `𝕋²_hex`) -/

/-- Lemma 4.1 (Local holomorphic inversion of `Ψ₃`, Jacobian determinant `-9√3/4` identified
with `fderiv`, first-order expansion (6), and exact `D_6` symmetries (7)). -/
theorem lemma_4_1_psi3_inversion :
    ∃ (δ0 : ℝ) (_ : 0 < δ0 ∧ δ0 < 1 / 4)
      (uInv vInv ΛInv : (Fin 3 → ℂ) → ℂ)
      (θInv φInv : Fin 3 → (Fin 3 → ℂ) → ℂ),
      let QC : Set (Fin 3 → ℂ) := {R | ∀ j, ‖R j - 1‖ ≤ δ0}
      let Qint : Set (Fin 3 → ℂ) := {R | ∀ j, ‖R j - 1‖ < δ0}
      let Qreal : Set (Fin 3 → ℝ) := {R | ∀ j, |R j - 1| ≤ δ0}
      let J3 : Matrix (Fin 3) (Fin 3) ℝ :=
        ![![(1 : ℝ), 0, 3 / 2],
          ![-(1 / 2), -(Real.sqrt 3 / 2), 3 / 2],
          ![-(1 / 2), Real.sqrt 3 / 2, 3 / 2]]
      -- Jacobian determinant at flat background equals `-9√3/4` and matches `fderiv` of `Ψ₃⁻¹`
      (Matrix.det J3 = -(9 * Real.sqrt 3 / 4)) ∧
      (∀ w : Fin 3 → ℂ,
        (J3.map Complex.ofReal).mulVec
          (fderiv ℂ (fun R => ![uInv R, vInv R, ΛInv R]) (fun _ => 1) w) = w) ∧
      -- Basepoint normalization at `(1, 1, 1)`
      (uInv (fun _ => 1) = 0 ∧ vInv (fun _ => 1) = 0 ∧ ΛInv (fun _ => 1) = 1) ∧
      (θInv 0 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧
       θInv 1 (fun _ => 1) = (Real.pi / 6 : ℝ) ∧
       θInv 2 (fun _ => 1) = (5 * Real.pi / 6 : ℝ)) ∧
      -- Exact critical-angle & Riemann-invariant defining equations of `Ψ₃⁻¹` + reality on `Qreal`
      (∀ R ∈ QC, ∀ i : Fin 3, deriv (g3Profile (uInv R) (vInv R)) (θInv i R) = 0) ∧
      (∀ R ∈ Qreal,
        let rc : Fin 3 → ℂ := fun j => (R j : ℂ)
        (uInv rc).im = 0 ∧ (vInv rc).im = 0 ∧ (ΛInv rc).im = 0 ∧ 1 / 2 < (ΛInv rc).re ∧
        (∀ i : Fin 3, (θInv i rc).im = 0 ∧ (φInv i rc).im = 0) ∧
        ((ΛInv rc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv rc) (vInv rc) (θInv 0 rc)).re = R 0 ∧
        -((ΛInv rc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv rc) (vInv rc) (θInv 1 rc)).re = R 1 ∧
        -((ΛInv rc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv rc) (vInv rc) (θInv 2 rc)).re = R 2) ∧
      (∀ R ∈ QC,
        φInv 0 R = θInv 0 R - (Real.pi / 2 : ℝ) ∧
        φInv 1 R = θInv 1 R + (Real.pi / 2 : ℝ) ∧
        φInv 2 R = θInv 2 R + (Real.pi / 2 : ℝ)) ∧
      -- Holomorphic inverse on `Q_{δ₀}^ℂ`
      DifferentiableOn ℂ uInv Qint ∧ DifferentiableOn ℂ vInv Qint ∧ DifferentiableOn ℂ ΛInv Qint ∧
      (∀ i, DifferentiableOn ℂ (θInv i) Qint ∧ DifferentiableOn ℂ (φInv i) Qint) ∧
      -- First-order expansion eq. (6)
      (∃ C : ℝ, ∀ R ∈ QC,
        ‖ΛInv R - (1 + (2 / 9 : ℂ) * ((R 0 - 1) + (R 1 - 1) + (R 2 - 1)))‖ ≤
          C * (‖R 0 - 1‖ + ‖R 1 - 1‖ + ‖R 2 - 1‖) ^ 2) ∧
      -- Normal-angle separation `|sin(φ_j - φ_i)| ≥ 1/2`
      (∀ i j, i ≠ j → ∀ R ∈ QC, (1 / 2 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖) ∧
      -- `S_3`-invariance of `Λ` and exact `D_6` angle symmetries eq. (7)
      (∀ σ : Equiv.Perm (Fin 3), ∀ R ∈ QC, ΛInv (R ∘ σ) = ΛInv R) ∧
      (∀ R ∈ QC,
        φInv 0 ![R 0, R 2, R 1] = -φInv 0 R ∧
        φInv 1 R = φInv 0 ![R 1, R 2, R 0] + (2 * Real.pi / 3 : ℝ) ∧
        φInv 2 R = φInv 0 ![R 2, R 0, R 1] + (4 * Real.pi / 3 : ℝ)) := by
  exact BKFTorus.Proofs.lemma_4_1_psi3_inversion_proved

/-- Section 4.2 & Proposition 4.2: Strict `1/2`-contraction `L` on `H^{∞,odd}_{1/10}` (with
`4608 C₀ ε₀ ≤ 1`), unique odd fixed point `φ_*` obeying `‖φ_* - φ₀‖_α ≤ 4608 C₀ ε ‖φ₀‖_α`,
and exact global `Γ_hex`-quasiperiodicity (8) on `S_{1/2}^{(3)}` for the holomorphic unfolded
`(TS_3)` system from `Ψ₃⁻¹(1 + ε g(ξ_j))`. -/
theorem sec4_2_contraction_and_prop_4_2_quasiperiodicity_n3
    (g : AdmissibleProfile) :
    ∃ (ε0 C0 : ℝ) (_ : 0 < ε0) (_ : 0 < C0) (_ : 4608 * C0 * ε0 ≤ 1),
      ∀ ε ∈ Set.Ioc 0 ε0,
        ∃ (sys : CompatibleTS 3 C0 ε) (L : HInftyAlpha → HInftyAlpha) (φstar : HInftyAlpha)
          (S : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (uInv vInv ΛInv : (Fin 3 → ℂ) → ℂ)
          (φang : Fin 3 → (Fin 3 → ℂ) → ℂ),
          let φ0base : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
          -- Holomorphy, branch pinning, and non-vanishing angle separation on `S_{1/2}^{(3)}`
          DifferentiableOn ℂ uInv (stripD 3) ∧
          DifferentiableOn ℂ vInv (stripD 3) ∧
          DifferentiableOn ℂ ΛInv (stripD 3) ∧
          (∀ i, DifferentiableOn ℂ (φang i) (stripD 3)) ∧
          (∀ i, ∀ ξ ∈ stripD 3, ‖φang i ξ - (φ0base i : ℂ)‖ < Real.pi / 12) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3, Complex.sin (φang j ξ - φang i ξ) ≠ 0) ∧
          -- Pinned to the unfolded `Ψ₃` equations & `(TS_3)` coefficients
          (∀ ξ ∈ stripD 3, ∀ i : Fin 3,
            let θi := if i = 0 then φang 0 ξ + (Real.pi / 2 : ℝ) else φang i ξ - (Real.pi / 2 : ℝ)
            deriv (g3Profile (uInv ξ) (vInv ξ)) θi = 0) ∧
          (∀ ξ : Fin 3 → ℝ,
            let ξc : Fin 3 → ℂ := fun j => (ξ j : ℂ)
            (ΛInv ξc).im = 0 ∧ 1 / 2 < (ΛInv ξc).re ∧
            ((ΛInv ξc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv ξc) (vInv ξc) (φang 0 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (g (ξ 0)).re ∧
            -((ΛInv ξc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv ξc) (vInv ξc) (φang 1 ξc - (Real.pi / 2 : ℝ))).re =
              1 + ε * (g (ξ 1)).re ∧
            -((ΛInv ξc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv ξc) (vInv ξc) (φang 2 ξc - (Real.pi / 2 : ℝ))).re =
              1 + ε * (g (ξ 2)).re) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
            sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ) ∧
            sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)) ∧
          -- Strict `1/2`-contraction `L` on `H^{∞,odd}_{1/10}`, unique fixed point `φ_*`, and eq. (F1)
          (∀ φ : HInftyAlpha, IsOddOnStrip φ → IsOddOnStrip (L φ)) ∧
          (∀ φ₁ φ₂ : HInftyAlpha, IsOddOnStrip φ₁ → IsOddOnStrip φ₂ →
            weightedDiffNorm (L φ₁) (L φ₂) ≤ (1 / 2 : ℝ) * weightedDiffNorm φ₁ φ₂) ∧
          (∀ φ : HInftyAlpha, IsOddOnStrip φ →
            ∃ Sφ : (Fin 3 → ℂ) → (Fin 3 → ℂ),
              IsTSSolution sys Sφ ∧
              (∀ m : Fin 3, ∀ z ∈ stripHalf, Sφ (Pi.single m z) m = φ z) ∧
              (∀ z ∈ stripHalf,
                let G3 (a : ℂ) := Sφ ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - Sφ ![a + 2 * Real.pi, 0, 0] 0
                (L φ) (z + 2 * Real.pi) - (L φ) z =
                  (2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (G3 z + G3 (-z - 2 * Real.pi)))) ∧
          IsOddOnStrip φstar ∧ L φstar = φstar ∧
          (∀ ψ : HInftyAlpha, IsOddOnStrip ψ → L ψ = ψ → ψ = φstar) ∧
          (∃ φ0 : HInftyAlpha, (∀ z ∈ stripHalf, φ0 z = z) ∧
            weightedDiffNorm φstar φ0 ≤ 4608 * C0 * ε * φ0.weightedNorm) ∧
          -- Global lift & exact `Γ_hex`-quasiperiodicity eq. (8)
          IsTSSolution sys S ∧
          (∀ m : Fin 3, ∀ z ∈ stripHalf, S (Pi.single m z) m = φstar z) ∧
          (∀ ξ ∈ stripD 3, ∀ i : Fin 3,
            let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ)
            let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)
            S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - 2 * Real.pi] i - S ξ i = U1 ∧
            S ![ξ 0 + 2 * Real.pi, ξ 1 - 2 * Real.pi, ξ 2] i - S ξ i = U2) := by
  exact BKFTorus.Proofs.sec4_2_contraction_and_prop_4_2_quasiperiodicity_n3_proved g

/-- Section 4.3 (Morse--Bott profile lemma): on `B_N^{MB}`, `g_c'(ξ) = 0` iff `ξ ∈ πℤ`,
and `|g_c''(ξ)| > 1/8` at all critical points (using `4 N³ - 3 N² - N + 6 > 0`). -/
theorem sec4_3_BMB_profile_critical_points (N : ℕ) (hN : 1 ≤ N)
    (c : Fin N → ℝ) (hc : c ∈ BMB N) :
    let gc : ℝ → ℝ := fun x => (profileGc N c x).re
    (∀ x : ℝ, deriv gc x = 0 ↔ ∃ k : ℤ, x = k * Real.pi) ∧
    (∀ x : ℝ, deriv gc x = 0 → (1 / 8 : ℝ) < |deriv (deriv gc) x|) := by
  exact BKFTorus.Proofs.sec4_3_BMB_profile_critical_points_proved N hN c hc

/-- Theorem 1.1 (Real-analytic Morse--Bott disproof for `n = 3` on `𝕋²_hex` — unconditional core,
profile/amplitude-bound witnesses, Morse--Bott 12 critical circles, GH continuity, and pairwise
`C¹` non-isometry). -/
theorem theorem_1_1_cubic_disproof :
    (∀ g : AdmissibleProfile,
      ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
        ∃ (Λ : ConformalFactor GammaHex) (cF : Fin 4 → ℂ → ℝ),
          IsCubicCounterexampleFor g ε Λ cF) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
        ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 4 → ℂ → ℝ),
          (∀ c : BMB N,
            IsCubicCounterexampleFor (profileGc N c.1) ε (Λfam c) (Ffam c) ∧
            (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 3 (Ffam c)) E 12)) ∧
          Continuous (fun c : BMB N => toGHSpaceConformal GammaHex (Λfam c)) ∧
          (∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry GammaHex (Λfam c₁) (Λfam c₂)) → c₁ = c₂)) := by
  exact BKFTorus.Proofs.theorem_1_1_cubic_disproof_proved

/-- Theorem 1.1 (Unconditional Gromov--Hausdorff topological embedding of `B_N^{MB}` into
`GHSpace`, using our proved 2D Myers--Steenrod theorem `myers_steenrod_torus`). -/
theorem theorem_1_1_cubic_gh_embedding
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 4 → ℂ → ℝ),
        (∀ c : BMB N,
          IsCubicCounterexampleFor (profileGc N c.1) ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 3 (Ffam c)) E 12)) ∧
        Topology.IsEmbedding (fun c : BMB N => toGHSpaceConformal GammaHex (Λfam c)) := by
  exact BKFTorus.Proofs.theorem_1_1_cubic_gh_embedding_proved
    (BKFTorus.Proofs.myers_steenrod_torus GammaHex) N hN

/-! ### Section 5: Quartic disproof (`n = 4` on `𝕋²_sq`) -/

/-- Section 5.1: Local holomorphic inversion of `Ψ₄` (`det DΨ₄(0,0,0,1) = +16` identified with
`fderiv`), first-order expansion `Λ - 1 = (1/8) ∑ δR̃_j + O(|δR̃|²)`, and exact `D_4`
parameter and angle symmetries. -/
theorem sec5_1_psi4_inversion :
    ∃ (δ0 : ℝ) (_ : 0 < δ0 ∧ δ0 < 1 / 4)
      (w0Inv uInv vInv ΛInv : (Fin 4 → ℂ) → ℂ)
      (θInv φInv : Fin 4 → (Fin 4 → ℂ) → ℂ),
      let QC : Set (Fin 4 → ℂ) := {R | ∀ j, ‖R j - 1‖ ≤ δ0}
      let Qint : Set (Fin 4 → ℂ) := {R | ∀ j, ‖R j - 1‖ < δ0}
      let Qreal : Set (Fin 4 → ℝ) := {R | ∀ j, |R j - 1| ≤ δ0}
      let J4 : Matrix (Fin 4) (Fin 4) ℝ :=
        ![![(1 : ℝ), 1, 0, 2],
          ![1, -1, 0, 2],
          ![-1, 0, -1, 2],
          ![-1, 0, 1, 2]]
      (Matrix.det J4 = 16) ∧
      (∀ w : Fin 4 → ℂ,
        (J4.map Complex.ofReal).mulVec
          (fderiv ℂ (fun R => ![w0Inv R, uInv R, vInv R, ΛInv R]) (fun _ => 1) w) = w) ∧
      (w0Inv (fun _ => 1) = 0 ∧ uInv (fun _ => 1) = 0 ∧ vInv (fun _ => 1) = 0 ∧ ΛInv (fun _ => 1) = 1) ∧
      (θInv 0 (fun _ => 1) = 0 ∧ θInv 1 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧
       θInv 2 (fun _ => 1) = (Real.pi / 4 : ℝ) ∧ θInv 3 (fun _ => 1) = (3 * Real.pi / 4 : ℝ)) ∧
      (∀ R ∈ QC, ∀ i : Fin 4, deriv (g4Profile (w0Inv R) (uInv R) (vInv R)) (θInv i R) = 0) ∧
      (∀ R ∈ Qreal,
        let rc : Fin 4 → ℂ := fun j => (R j : ℂ)
        (w0Inv rc).im = 0 ∧ (uInv rc).im = 0 ∧ (vInv rc).im = 0 ∧ (ΛInv rc).im = 0 ∧
        1 / 2 < (ΛInv rc).re ∧
        (∀ i : Fin 4, (θInv i rc).im = 0 ∧ (φInv i rc).im = 0) ∧
        ((ΛInv rc).re) ^ 2 * (g4Profile (w0Inv rc) (uInv rc) (vInv rc) (θInv 0 rc)).re = R 0 ∧
        ((ΛInv rc).re) ^ 2 * (g4Profile (w0Inv rc) (uInv rc) (vInv rc) (θInv 1 rc)).re = R 1 ∧
        -((ΛInv rc).re) ^ 2 * (g4Profile (w0Inv rc) (uInv rc) (vInv rc) (θInv 2 rc)).re = R 2 ∧
        -((ΛInv rc).re) ^ 2 * (g4Profile (w0Inv rc) (uInv rc) (vInv rc) (θInv 3 rc)).re = R 3) ∧
      (∀ R ∈ QC,
        φInv 0 R = θInv 0 R + (Real.pi / 2 : ℝ) ∧
        φInv 1 R = θInv 1 R - (Real.pi / 2 : ℝ) ∧
        φInv 2 R = θInv 2 R - (Real.pi / 2 : ℝ) ∧
        φInv 3 R = θInv 3 R - (Real.pi / 2 : ℝ)) ∧
      DifferentiableOn ℂ w0Inv Qint ∧ DifferentiableOn ℂ uInv Qint ∧
      DifferentiableOn ℂ vInv Qint ∧ DifferentiableOn ℂ ΛInv Qint ∧
      (∀ i, DifferentiableOn ℂ (θInv i) Qint ∧ DifferentiableOn ℂ (φInv i) Qint) ∧
      (∃ C : ℝ, ∀ R ∈ QC,
        ‖ΛInv R - (1 + (1 / 8 : ℂ) * ∑ j : Fin 4, (R j - 1))‖ ≤
          C * (∑ j : Fin 4, ‖R j - 1‖) ^ 2) ∧
      (∀ i j, i ≠ j → ∀ R ∈ QC, (1 / 2 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖) ∧
      -- Exact `D_4` symmetries (`S_y` and `S_{xy}`) on `Λ` and angles `θ`
      (∀ R ∈ QC,
        let R_Sy : Fin 4 → ℂ := ![R 0, R 1, R 3, R 2]
        let R_Sxy : Fin 4 → ℂ := ![R 1, R 0, R 2, R 3]
        ΛInv R_Sy = ΛInv R ∧ ΛInv R_Sxy = ΛInv R ∧
        θInv 0 R_Sy = -θInv 0 R ∧ θInv 1 R_Sy = (Real.pi : ℝ) - θInv 1 R ∧
        θInv 2 R_Sy = (Real.pi : ℝ) - θInv 3 R ∧ θInv 3 R_Sy = (Real.pi : ℝ) - θInv 2 R ∧
        θInv 0 R_Sxy = (Real.pi / 2 : ℝ) - θInv 1 R ∧ θInv 1 R_Sxy = (Real.pi / 2 : ℝ) - θInv 0 R ∧
        θInv 2 R_Sxy = (Real.pi / 2 : ℝ) - θInv 2 R ∧ θInv 3 R_Sxy = (3 * Real.pi / 2 : ℝ) - θInv 3 R) := by
  exact BKFTorus.Proofs.sec5_1_psi4_inversion_proved

/-- Theorem 5.1 (Minimal-degree-4 exclusion on `𝕋²_sq`): non-flatness and absence of any
nontrivial `C¹` polynomial first integral of degree `≤ 3`. -/
theorem theorem_5_1_minimal_deg4_exclusion
    (Cstar cstar : ℝ) (hC : 0 < Cstar) (hc : 0 < cstar) :
    ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
      ∀ Λ : ℂ → ℝ,
        ContDiff ℝ 2 Λ → IsLatticePeriodic GammaSq Λ → (∀ z, 0 < Λ z) →
        (∀ z, |Λ z - 1| ≤ Cstar * ε) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ 1‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ Complex.I‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ (1 + Complex.I)‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ (1 - Complex.I)‖) →
        (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧
        (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
        (∀ P : C1MomPoly 3 GammaSq, IsFirstIntegral Λ P.eval →
          ∃ c2 c0 : ℝ, ∀ z p, P.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0) := by
  exact BKFTorus.Proofs.theorem_5_1_minimal_deg4_exclusion_proved Cstar cstar hC hc

/-- Section 5.2 & Proposition 5.2: Coupled `1/2`-contraction `L_4` (`34560 C₀ ε₀ ≤ 1`), unique
odd fixed point `(φ_A^*, φ_B^*) = (id, id) + O(ε)`, and simultaneous central-inversion
zero-defect quasiperiodicity on `S_{1/2}^{(4)}` for the holomorphic unfolded `(TS_4)` system. -/
theorem sec5_2_contraction_and_prop_5_2_quasiperiodicity_n4
    (gA gB : AdmissibleProfile) :
    ∃ (ε0 C0 : ℝ) (_ : 0 < ε0) (_ : 0 < C0) (_ : 34560 * C0 * ε0 ≤ 1),
      ∀ ε ∈ Set.Ioc 0 ε0,
        ∃ (sys : CompatibleTS 4 C0 ε)
          (L4 : HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
          (φA φB : HInftyAlpha)
          (S : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (w0Inv uInv vInv ΛInv : (Fin 4 → ℂ) → ℂ)
          (φang : Fin 4 → (Fin 4 → ℂ) → ℂ),
          let φ0base : Fin 4 → ℝ := ![Real.pi / 2, 0, -(Real.pi / 4), Real.pi / 4]
          -- Holomorphy, branch pinning, and non-vanishing angle separation on `S_{1/2}^{(4)}`
          DifferentiableOn ℂ w0Inv (stripD 4) ∧
          DifferentiableOn ℂ uInv (stripD 4) ∧
          DifferentiableOn ℂ vInv (stripD 4) ∧
          DifferentiableOn ℂ ΛInv (stripD 4) ∧
          (∀ i, DifferentiableOn ℂ (φang i) (stripD 4)) ∧
          (∀ i, ∀ ξ ∈ stripD 4, ‖φang i ξ - (φ0base i : ℂ)‖ < Real.pi / 12) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4, Complex.sin (φang j ξ - φang i ξ) ≠ 0) ∧
          -- Pinned to unfolded `Ψ₄` equations & `(TS_4)` coefficients
          (∀ ξ ∈ stripD 4, ∀ i : Fin 4,
            let θi := if i = 0 then φang 0 ξ - (Real.pi / 2 : ℝ) else φang i ξ + (Real.pi / 2 : ℝ)
            deriv (g4Profile (w0Inv ξ) (uInv ξ) (vInv ξ)) θi = 0) ∧
          (∀ ξ : Fin 4 → ℝ,
            let ξc : Fin 4 → ℂ := fun j => (ξ j : ℂ)
            (ΛInv ξc).im = 0 ∧ 1 / 2 < (ΛInv ξc).re ∧
            ((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 0 ξc - (Real.pi / 2 : ℝ))).re =
              1 + ε * (gA (ξ 0)).re ∧
            ((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 1 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (gA (ξ 1)).re ∧
            -((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 2 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (gB (Real.sqrt 2 * ξ 2)).re ∧
            -((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 3 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (gB (Real.sqrt 2 * ξ 3)).re) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
            sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ) ∧
            sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)) ∧
          -- Strict `1/2`-contraction `L_4`, unique odd fixed point, and `O(ε)` closeness to `φ₀`
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L4 p).1 ∧ IsOddOnStrip (L4 p).2) ∧
          (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
            max (weightedDiffNorm (L4 p).1 (L4 q).1) (weightedDiffNorm (L4 p).2 (L4 q).2) ≤
              (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
          (∀ p : HInftyAlpha × HInftyAlpha, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
            ∃ Sp : (Fin 4 → ℂ) → (Fin 4 → ℂ),
              IsTSSolution sys Sp ∧
              (∀ z ∈ stripHalf, Sp (Pi.single 0 z) 0 = p.1 z ∧ Sp (Pi.single 1 z) 1 = p.1 z ∧
                                Sp (Pi.single 2 z) 2 = p.2 z ∧ Sp (Pi.single 3 z) 3 = p.2 z) ∧
              (∀ z ∈ stripHalf,
                let GA (b : ℂ) := Sp ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
                                  Sp ![0, b + 2 * Real.pi, 0, 0] 1
                let GB (c : ℂ) := Sp ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
                                  Sp ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2
                (L4 p).1 (z + 2 * Real.pi) - (L4 p).1 z =
                  (2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (GA z + GA (-z - 2 * Real.pi)) ∧
                (L4 p).2 (z + (Real.sqrt 2 * Real.pi : ℂ)) - (L4 p).2 z =
                  (Real.sqrt 2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (GB z + GB (-z - (Real.sqrt 2 * Real.pi : ℂ))))) ∧
          IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L4 (φA, φB) = (φA, φB) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L4 p = p → p = (φA, φB)) ∧
          (∃ φ0 : HInftyAlpha, (∀ z ∈ stripHalf, φ0 z = z) ∧
            max (weightedDiffNorm φA φ0) (weightedDiffNorm φB φ0) ≤ 34560 * C0 * ε * φ0.weightedNorm) ∧
          -- Global lift & exact `Γ_sq`-quasiperiodicity
          IsTSSolution sys S ∧
          (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                            S (Pi.single 2 z) 2 = φB z ∧ S (Pi.single 3 z) 3 = φB z) ∧
          (∀ ξ ∈ stripD 4, ∀ i : Fin 4,
            S ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
              S ξ i = (2 * Real.pi : ℂ) * Complex.cos (φang i ξ) ∧
            S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
              S ξ i = (2 * Real.pi : ℂ) * Complex.sin (φang i ξ)) := by
  exact BKFTorus.Proofs.sec5_2_contraction_and_prop_5_2_quasiperiodicity_n4_proved gA gB

/-- Theorem 1.2 (Real-analytic minimal-degree-4 Morse--Bott disproof on `𝕋²_sq` — unconditional
core, profile/amplitude-bound witnesses, Morse--Bott 16 critical circles, GH continuity, and
pairwise `C¹` non-isometry). -/
theorem theorem_1_2_quartic_disproof :
    (∀ gA gB : AdmissibleProfile,
      ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
        ∃ (Λ : ConformalFactor GammaSq) (cF : Fin 5 → ℂ → ℝ),
          IsQuarticCounterexampleFor gA gB ε Λ cF) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
        ∃ (Λfam : BMB N → ConformalFactor GammaSq) (Ffam : BMB N → Fin 5 → ℂ → ℝ),
          (∀ c : BMB N,
            IsQuarticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
            (∀ E > 0, IsMorseBottCriticalCircles GammaSq (Λfam c) (evalHomogMom 4 (Ffam c)) E 16)) ∧
          Continuous (fun c : BMB N => toGHSpaceConformal GammaSq (Λfam c)) ∧
          (∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry GammaSq (Λfam c₁) (Λfam c₂)) → c₁ = c₂)) := by
  exact BKFTorus.Proofs.theorem_1_2_quartic_disproof_proved

/-- Theorem 1.2 (Unconditional Gromov--Hausdorff topological embedding of `B_N^{MB}` into
`GHSpace`, using our proved 2D Myers--Steenrod theorem `myers_steenrod_torus`). -/
theorem theorem_1_2_quartic_gh_embedding
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaSq) (Ffam : BMB N → Fin 5 → ℂ → ℝ),
        (∀ c : BMB N,
          IsQuarticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaSq (Λfam c) (evalHomogMom 4 (Ffam c)) E 16)) ∧
        Topology.IsEmbedding (fun c : BMB N => toGHSpaceConformal GammaSq (Λfam c)) := by
  exact BKFTorus.Proofs.theorem_1_2_quartic_gh_embedding_proved
    (BKFTorus.Proofs.myers_steenrod_torus GammaSq) N hN

/-! ### Section 6: Sextic disproof (`n = 6` on `𝕋²_hex`) -/

/-- Section 6.1: Local holomorphic inversion of `Ψ₆` (`|det DΨ₆(0,...,0,1)| = 162` identified
with `fderiv`), first-order expansion `Λ - 1 = (1/18) ∑ δR̃_j + O(|δR̃|²)`, and exact `D_6`
parameter and angle symmetries. -/
theorem sec6_1_psi6_inversion :
    ∃ (δ0 : ℝ) (_ : 0 < δ0 ∧ δ0 < 1 / 4)
      (w0Inv u2Inv v2Inv u4Inv v4Inv ΛInv : (Fin 6 → ℂ) → ℂ)
      (θInv φInv : Fin 6 → (Fin 6 → ℂ) → ℂ),
      let QC : Set (Fin 6 → ℂ) := {R | ∀ j, ‖R j - 1‖ ≤ δ0}
      let Qint : Set (Fin 6 → ℂ) := {R | ∀ j, ‖R j - 1‖ < δ0}
      let Qreal : Set (Fin 6 → ℝ) := {R | ∀ j, |R j - 1| ≤ δ0}
      let J6 : Matrix (Fin 6) (Fin 6) ℝ :=
        ![![(-1 : ℝ), 1, 0, -1, 0, 3],
          ![-1, -(1 / 2), -(Real.sqrt 3 / 2), 1 / 2, -(Real.sqrt 3 / 2), 3],
          ![-1, -(1 / 2), Real.sqrt 3 / 2, 1 / 2, Real.sqrt 3 / 2, 3],
          ![1, 1, 0, 1, 0, 3],
          ![1, -(1 / 2), -(Real.sqrt 3 / 2), -(1 / 2), Real.sqrt 3 / 2, 3],
          ![1, -(1 / 2), Real.sqrt 3 / 2, -(1 / 2), -(Real.sqrt 3 / 2), 3]]
      (|Matrix.det J6| = 162) ∧
      (∀ w : Fin 6 → ℂ,
        (J6.map Complex.ofReal).mulVec
          (fderiv ℂ (fun R => ![w0Inv R, u2Inv R, v2Inv R, u4Inv R, v4Inv R, ΛInv R]) (fun _ => 1) w) = w) ∧
      (w0Inv (fun _ => 1) = 0 ∧ u2Inv (fun _ => 1) = 0 ∧ v2Inv (fun _ => 1) = 0 ∧
       u4Inv (fun _ => 1) = 0 ∧ v4Inv (fun _ => 1) = 0 ∧ ΛInv (fun _ => 1) = 1) ∧
      (θInv 0 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧ θInv 1 (fun _ => 1) = (Real.pi / 6 : ℝ) ∧
       θInv 2 (fun _ => 1) = (5 * Real.pi / 6 : ℝ) ∧ θInv 3 (fun _ => 1) = 0 ∧
       θInv 4 (fun _ => 1) = (2 * Real.pi / 3 : ℝ) ∧ θInv 5 (fun _ => 1) = (Real.pi / 3 : ℝ)) ∧
      (∀ R ∈ QC, ∀ i : Fin 6,
        deriv (g6Profile (w0Inv R) (u2Inv R) (v2Inv R) (u4Inv R) (v4Inv R)) (θInv i R) = 0) ∧
      (∀ R ∈ Qreal,
        let rc : Fin 6 → ℂ := fun j => (R j : ℂ)
        let gval (i : Fin 6) : ℝ :=
          (g6Profile (w0Inv rc) (u2Inv rc) (v2Inv rc) (u4Inv rc) (v4Inv rc) (θInv i rc)).re
        (w0Inv rc).im = 0 ∧ (u2Inv rc).im = 0 ∧ (v2Inv rc).im = 0 ∧
        (u4Inv rc).im = 0 ∧ (v4Inv rc).im = 0 ∧ (ΛInv rc).im = 0 ∧ 1 / 2 < (ΛInv rc).re ∧
        (∀ i : Fin 6, (θInv i rc).im = 0 ∧ (φInv i rc).im = 0) ∧
        -((ΛInv rc).re) ^ 3 * gval 0 = R 0 ∧
        -((ΛInv rc).re) ^ 3 * gval 1 = R 1 ∧
        -((ΛInv rc).re) ^ 3 * gval 2 = R 2 ∧
        ((ΛInv rc).re) ^ 3 * gval 3 = R 3 ∧
        ((ΛInv rc).re) ^ 3 * gval 4 = R 4 ∧
        ((ΛInv rc).re) ^ 3 * gval 5 = R 5) ∧
      (∀ R ∈ QC,
        φInv 0 R = θInv 0 R - (Real.pi / 2 : ℝ) ∧
        φInv 1 R = θInv 1 R + (Real.pi / 2 : ℝ) ∧
        φInv 2 R = θInv 2 R + (Real.pi / 2 : ℝ) ∧
        φInv 3 R = θInv 3 R + (Real.pi / 2 : ℝ) ∧
        φInv 4 R = θInv 4 R + (Real.pi / 2 : ℝ) ∧
        φInv 5 R = θInv 5 R - (Real.pi / 2 : ℝ)) ∧
      DifferentiableOn ℂ w0Inv Qint ∧ DifferentiableOn ℂ u2Inv Qint ∧
      DifferentiableOn ℂ v2Inv Qint ∧ DifferentiableOn ℂ u4Inv Qint ∧
      DifferentiableOn ℂ v4Inv Qint ∧ DifferentiableOn ℂ ΛInv Qint ∧
      (∀ i, DifferentiableOn ℂ (θInv i) Qint ∧ DifferentiableOn ℂ (φInv i) Qint) ∧
      (∃ C : ℝ, ∀ R ∈ QC,
        ‖ΛInv R - (1 + (1 / 18 : ℂ) * ∑ j : Fin 6, (R j - 1))‖ ≤
          C * (∑ j : Fin 6, ‖R j - 1‖) ^ 2) ∧
      (∀ i j, i ≠ j → ∀ R ∈ QC, (1 / 4 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖) ∧
      -- Exact `D_6` symmetries on `Λ` and angles `θ` (under `σ_C` and `S_y`)
      (∀ R ∈ QC,
        let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
        let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
        let R_Sy : Fin 6 → ℂ := ![R 0, R 2, R 1, R 3, R 5, R 4]
        ΛInv R_C = ΛInv R ∧ ΛInv R_Sy = ΛInv R ∧
        θInv 1 R = θInv 0 R_C - (Real.pi / 3 : ℝ) ∧
        θInv 2 R = θInv 0 R_C2 + (Real.pi / 3 : ℝ) ∧
        θInv 4 R = θInv 3 R_C + (2 * Real.pi / 3 : ℝ) ∧
        θInv 5 R = θInv 3 R_C2 + (Real.pi / 3 : ℝ) ∧
        φInv 0 R_Sy = -φInv 0 R ∧ φInv 3 R_Sy = (Real.pi : ℝ) - φInv 3 R) := by
  exact BKFTorus.Proofs.sec6_1_psi6_inversion_proved

/-- Theorem 6.1 (Minimal-degree-6 exclusion on `𝕋²_hex`): non-flatness and every `C¹`
polynomial first integral of degree `≤ 5` is a polynomial `c₄ H² + c₂ H + c₀` in `H` alone. -/
theorem theorem_6_1_minimal_deg6_exclusion
    (Cstar cstar : ℝ) (hC : 0 < Cstar) (hc : 0 < cstar) :
    ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
      ∀ Λ : ℂ → ℝ,
        ContDiff ℝ 2 Λ → IsLatticePeriodic GammaHex Λ → (∀ z, 0 < Λ z) →
        (∀ z, |Λ z - 1| ≤ Cstar * ε) →
        (∀ z, Real.sqrt (partialX Λ z ^ 2 + partialY Λ z ^ 2) ≤ Cstar * ε) →
        let k1 : ℂ := 1
        let k2 : ℂ := omegaHex
        let k3 : ℂ := omegaHex ^ 2
        let k4 : ℂ := ⟨0, Real.sqrt 3⟩
        let k5 : ℂ := 1 + omegaHex
        let k6 : ℂ := omegaHex - 2
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k1‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k2‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k3‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k4‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k5‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k6‖) →
        (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧
        (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
        (∀ P : C1MomPoly 5 GammaHex, IsFirstIntegral Λ P.eval →
          ∃ c4 c2 c0 : ℝ, ∀ z p,
            P.eval (z, p) = c4 * (Hamiltonian Λ (z, p)) ^ 2 + c2 * Hamiltonian Λ (z, p) + c0) := by
  exact BKFTorus.Proofs.theorem_6_1_minimal_deg6_exclusion_proved Cstar cstar hC hc

/-- Section 6.2 & Proposition 6.2: Coupled `1/2`-contraction `L_6` (`6048 A_6 C₀ ε₀ ≤ 1`), unique
odd fixed point `(φ_A^*, φ_B^*) = (id, id) + O(ε)`, and global `Γ_hex`-quasiperiodicity on
`S_{1/2}^{(6)}` via central inversion and the `C_3`-cocycle identity (13). -/
theorem sec6_2_contraction_and_prop_6_2_quasiperiodicity_n6
    (gA gB : AdmissibleProfile) :
    let TA : ℝ := 2 * Real.pi
    let TB : ℝ := 2 * Real.pi / Real.sqrt 3
    let A6 : ℝ := (2 : ℝ) ^ 5 * Real.exp (alphaWeight * (5 * Real.pi / 2))
    ∃ (ε0 C0 : ℝ) (_ : 0 < ε0) (_ : 0 < C0) (_ : 6048 * A6 * C0 * ε0 ≤ 1),
      ∀ ε ∈ Set.Ioc 0 ε0,
        ∃ (sys : CompatibleTS 6 C0 ε)
          (L6 : HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
          (φA φB : HInftyAlpha)
          (S : (Fin 6 → ℂ) → (Fin 6 → ℂ))
          (w0Inv u2Inv v2Inv u4Inv v4Inv ΛInv : (Fin 6 → ℂ) → ℂ)
          (φang : Fin 6 → (Fin 6 → ℂ) → ℂ),
          let φ0base : Fin 6 → ℝ :=
            ![0, 2 * Real.pi / 3, 4 * Real.pi / 3, Real.pi / 2, 7 * Real.pi / 6, -(Real.pi / 6)]
          -- Holomorphy, branch pinning, and non-vanishing angle separation on `S_{1/2}^{(6)}`
          DifferentiableOn ℂ w0Inv (stripD 6) ∧
          DifferentiableOn ℂ u2Inv (stripD 6) ∧
          DifferentiableOn ℂ v2Inv (stripD 6) ∧
          DifferentiableOn ℂ u4Inv (stripD 6) ∧
          DifferentiableOn ℂ v4Inv (stripD 6) ∧
          DifferentiableOn ℂ ΛInv (stripD 6) ∧
          (∀ i, DifferentiableOn ℂ (φang i) (stripD 6)) ∧
          (∀ i, ∀ ξ ∈ stripD 6, ‖φang i ξ - (φ0base i : ℂ)‖ < Real.pi / 24) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6, Complex.sin (φang j ξ - φang i ξ) ≠ 0) ∧
          -- Pinned to unfolded `Ψ₆` equations & `(TS_6)` coefficients
          (∀ ξ ∈ stripD 6, ∀ i : Fin 6,
            let θi := if (i = 0 ∨ i = 5) then φang i ξ + (Real.pi / 2 : ℝ) else φang i ξ - (Real.pi / 2 : ℝ)
            deriv (g6Profile (w0Inv ξ) (u2Inv ξ) (v2Inv ξ) (u4Inv ξ) (v4Inv ξ)) θi = 0) ∧
          (∀ ξ : Fin 6 → ℝ,
            let ξc : Fin 6 → ℂ := fun j => (ξ j : ℂ)
            let θval (i : Fin 6) : ℂ :=
              if (i = 0 ∨ i = 5) then φang i ξc + (Real.pi / 2 : ℝ) else φang i ξc - (Real.pi / 2 : ℝ)
            let gval (i : Fin 6) : ℝ :=
              (g6Profile (w0Inv ξc) (u2Inv ξc) (v2Inv ξc) (u4Inv ξc) (v4Inv ξc) (θval i)).re
            (ΛInv ξc).im = 0 ∧ 1 / 2 < (ΛInv ξc).re ∧
            -((ΛInv ξc).re) ^ 3 * gval 0 = 1 + ε * (gA (ξ 0)).re ∧
            -((ΛInv ξc).re) ^ 3 * gval 1 = 1 + ε * (gA (ξ 1)).re ∧
            -((ΛInv ξc).re) ^ 3 * gval 2 = 1 + ε * (gA (ξ 2)).re ∧
            ((ΛInv ξc).re) ^ 3 * gval 3 = 1 + ε * (gB (Real.sqrt 3 * ξ 3)).re ∧
            ((ΛInv ξc).re) ^ 3 * gval 4 = 1 + ε * (gB (Real.sqrt 3 * ξ 4)).re ∧
            ((ΛInv ξc).re) ^ 3 * gval 5 = 1 + ε * (gB (Real.sqrt 3 * ξ 5)).re) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
            sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ) ∧
            sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)) ∧
          -- Strict `1/2`-contraction `L_6`, unique odd fixed point, and `O(ε)` closeness to `φ₀`
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L6 p).1 ∧ IsOddOnStrip (L6 p).2) ∧
          (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
            max (weightedDiffNorm (L6 p).1 (L6 q).1) (weightedDiffNorm (L6 p).2 (L6 q).2) ≤
              (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
          (∀ p : HInftyAlpha × HInftyAlpha, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
            ∃ Sp : (Fin 6 → ℂ) → (Fin 6 → ℂ),
              IsTSSolution sys Sp ∧
              (∀ z ∈ stripHalf, Sp (Pi.single 0 z) 0 = p.1 z ∧ Sp (Pi.single 1 z) 1 = p.1 z ∧
                                Sp (Pi.single 2 z) 2 = p.1 z ∧ Sp (Pi.single 3 z) 3 = p.2 z ∧
                                Sp (Pi.single 4 z) 4 = p.2 z ∧ Sp (Pi.single 5 z) 5 = p.2 z) ∧
              (∀ z ∈ stripHalf,
                let GA (a : ℂ) := Sp ![a + (TA : ℂ), 0, -(TA : ℂ), (TB : ℂ), -((2 * TB : ℝ) : ℂ), (TB : ℂ)] 0 -
                                  Sp ![a + (TA : ℂ), 0, 0, 0, 0, 0] 0
                let GB (d : ℂ) := Sp ![(TA : ℂ), 0, -(TA : ℂ), d + (TB : ℂ), -((2 * TB : ℝ) : ℂ), (TB : ℂ)] 3 -
                                  Sp ![0, 0, 0, d + (TB : ℂ), 0, 0] 3
                (L6 p).1 (z + (TA : ℂ)) - (L6 p).1 z =
                  (TA : ℂ) - (1 / 2 : ℂ) * (GA z + GA (-z - (TA : ℂ))) ∧
                (L6 p).2 (z + (TB : ℂ)) - (L6 p).2 z =
                  (TB : ℂ) - (1 / 2 : ℂ) * (GB z + GB (-z - (TB : ℂ))))) ∧
          IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L6 (φA, φB) = (φA, φB) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L6 p = p → p = (φA, φB)) ∧
          (∃ φ0 : HInftyAlpha, (∀ z ∈ stripHalf, φ0 z = z) ∧
            max (weightedDiffNorm φA φ0) (weightedDiffNorm φB φ0) ≤ 6048 * A6 * C0 * ε * φ0.weightedNorm) ∧
          -- Global lift & exact `Γ_hex`-quasiperiodicity
          IsTSSolution sys S ∧
          (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                            S (Pi.single 2 z) 2 = φA z ∧ S (Pi.single 3 z) 3 = φB z ∧
                            S (Pi.single 4 z) 4 = φB z ∧ S (Pi.single 5 z) 5 = φB z) ∧
          (∀ ξ ∈ stripD 6, ∀ i : Fin 6,
            let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ)
            let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)
            S ![ξ 0 + TA, ξ 1, ξ 2 - TA, ξ 3 + TB, ξ 4 - 2 * TB, ξ 5 + TB] i - S ξ i = U1 ∧
            S ![ξ 0 + TA, ξ 1 - TA, ξ 2, ξ 3 - TB, ξ 4 - TB, ξ 5 + 2 * TB] i - S ξ i = U2) := by
  exact BKFTorus.Proofs.sec6_2_contraction_and_prop_6_2_quasiperiodicity_n6_proved gA gB

/-- Theorem 1.3 (Real-analytic minimal-degree-6 Morse--Bott disproof on `𝕋²_hex` — unconditional
core, profile/amplitude-bound witnesses, Morse--Bott 24 critical circles, GH continuity, and
pairwise `C¹` non-isometry). -/
theorem theorem_1_3_sextic_disproof :
    (∀ gA gB : AdmissibleProfile,
      ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
        ∃ (Λ : ConformalFactor GammaHex) (cF : Fin 7 → ℂ → ℝ),
          IsSexticCounterexampleFor gA gB ε Λ cF) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
        ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 7 → ℂ → ℝ),
          (∀ c : BMB N,
            IsSexticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
            (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 6 (Ffam c)) E 24)) ∧
          Continuous (fun c : BMB N => toGHSpaceConformal GammaHex (Λfam c)) ∧
          (∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry GammaHex (Λfam c₁) (Λfam c₂)) → c₁ = c₂)) := by
  exact BKFTorus.Proofs.theorem_1_3_sextic_disproof_proved

/-- Theorem 1.3 (Unconditional Gromov--Hausdorff topological embedding of `B_N^{MB}` into
`GHSpace`, using our proved 2D Myers--Steenrod theorem `myers_steenrod_torus`). -/
theorem theorem_1_3_sextic_gh_embedding
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 7 → ℂ → ℝ),
        (∀ c : BMB N,
          IsSexticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 6 (Ffam c)) E 24)) ∧
        Topology.IsEmbedding (fun c : BMB N => toGHSpaceConformal GammaHex (Λfam c)) := by
  exact BKFTorus.Proofs.theorem_1_3_sextic_gh_embedding_proved
    (BKFTorus.Proofs.myers_steenrod_torus GammaHex) N hN

/-! ### Section 1.1 & Section 7 (Discussion) running-text mathematical claims -/

/-- Section 1.1: Every real-analytic (`C^ω`) function on `ℝ²` is smooth (`C^∞`, using `∞`,
not `⊤`), so Theorems 1.1--1.3 immediately refute the conjectures in the `C^∞` category as well. -/
theorem sec1_1_smooth_category_refutation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (hf : AnalyticOnNhd ℝ f Set.univ) :
    ContDiff ℝ ∞ f := by
  exact BKFTorus.Proofs.sec1_1_smooth_category_refutation_proved f hf

/-- Section 7 (Discussion): The quintic flat background
`g₅^{(0)}(θ) = sin(5θ) + (11/3) sin(3θ) + 16 sin θ` has exactly five simple critical directions
modulo `π`, with rational slopes `{∞, ±1, ±2}`, and an invertible `5 × 5` Vandermonde Jacobian. -/
theorem sec7_n5_flat_background_rational_slopes :
    let θs : Fin 5 → ℝ :=
      ![Real.pi / 2, Real.arctan 1, Real.arctan (-1), Real.arctan 2, Real.arctan (-2)]
    (∀ i, deriv g5Flat (θs i) = 0 ∧ deriv (deriv g5Flat) (θs i) ≠ 0) ∧
    (∀ θ : ℝ, deriv g5Flat θ = 0 → ∃ i : Fin 5, Real.sin (θ - θs i) = 0) ∧
    (∀ i j, i ≠ j → Real.sin (θs j - θs i) ≠ 0) ∧
    (Matrix.det (Matrix.of fun i : Fin 5 =>
      ![Real.cos (θs i), Real.sin (θs i), Real.cos (3 * θs i), Real.sin (3 * θs i),
        g5Flat (θs i)]) ≠ 0) := by
  exact BKFTorus.Proofs.sec7_n5_flat_background_rational_slopes_proved

/-- Unconditional 2D Myers--Steenrod theorem on conformal 2-tori `(ℝ²/Γ, Λ|dz|²)`: every
metric-space isometry `TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂` between `C²` conformal
torus metrics is induced by a `C¹` Riemannian isometry `C1RiemannianIsometry Γ Λ₁.toFun Λ₂.toFun`. -/
theorem myers_steenrod_torus (Γ : Lattice2D) : MyersSteenrodTorus Γ := by
  exact BKFTorus.Proofs.myers_steenrod_torus Γ

end BKFTorus.Paper
