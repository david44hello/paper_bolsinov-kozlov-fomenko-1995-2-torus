module

/-
BKFTorus/Proofs/HoloVolterraCore.lean — multivariable complex analysis on `Fin d → ℂ`
(total differential, Cauchy derivative formula, Weierstrass convergence, `fderiv` holomorphicity,
Schwarz symmetry, and complex straight-line / L-path Volterra integrals).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import BKFTorus.Proofs.StripDifferenceInverse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace BKFTorus.Proofs

open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 1. Basic coordinate update and total differential on `Fin d → ℂ` -/

lemma isOpen_stripD (d : ℕ) : IsOpen (stripD d) := by
  unfold stripD
  have heq : {ξ : Fin d → ℂ | ∀ j, |(ξ j).im| < 1 / 2} =
      ⋂ j : Fin d, {ξ : Fin d → ℂ | |(ξ j).im| < 1 / 2} := by ext ξ; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply j))) continuous_const

/-- `j`-th coordinate slice `w ↦ Function.update ξ j w`. -/
def coordSlice {d : ℕ} (ξ : Fin d → ℂ) (j : Fin d) (w : ℂ) : Fin d → ℂ :=
  Function.update ξ j w

lemma hasDerivAt_coordSlice {d : ℕ} (ξ : Fin d → ℂ) (j : Fin d) (w : ℂ) :
    HasDerivAt (coordSlice ξ j) (Pi.single j (1 : ℂ)) w := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun z : ℂ => fun i : Fin d => coordSlice ξ j z i)
      (ContinuousLinearMap.pi fun i => if i = j then ContinuousLinearMap.id ℂ ℂ else 0) w := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases h : i = j
    · subst h
      have heq : (fun z => coordSlice ξ i z i) = id := by ext z; simp [coordSlice]
      simp only [↓reduceIte, heq]
      exact hasFDerivAt_id (𝕜 := ℂ) w
    · have hconst : (fun z => coordSlice ξ j z i) = fun _ => ξ i := by
        ext z; exact Function.update_of_ne h z ξ
      simp only [h, ↓reduceIte, hconst]
      exact hasFDerivAt_const (𝕜 := ℂ) (ξ i) w
  convert hpi using 1
  apply ContinuousLinearMap.ext; intro x; ext i
  by_cases h : i = j
  · subst h; simp [ContinuousLinearMap.smulRight_apply]
  · simp [ContinuousLinearMap.smulRight_apply, h, Pi.single_eq_of_ne h]

lemma fderiv_apply_single_eq_deriv_slice {d : ℕ} {f : (Fin d → ℂ) → ℂ} {ξ : Fin d → ℂ}
    (hf : DifferentiableAt ℂ f ξ) (j : Fin d) :
    fderiv ℂ f ξ (Pi.single j 1) = deriv (fun w => f (coordSlice ξ j w)) (ξ j) := by
  have h1 : HasFDerivAt f (fderiv ℂ f ξ) (coordSlice ξ j (ξ j)) := by
    simpa [coordSlice] using hf.hasFDerivAt
  have h2 : HasDerivAt (coordSlice ξ j) (Pi.single j (1 : ℂ)) (ξ j) :=
    hasDerivAt_coordSlice ξ j (ξ j)
  exact (h1.comp_hasDerivAt (ξ j) h2).deriv.symm

lemma fderiv_apply_eq_sum_partials {d : ℕ} {f : (Fin d → ℂ) → ℂ} {ξ : Fin d → ℂ}
    (v : Fin d → ℂ) :
    fderiv ℂ f ξ v = ∑ j : Fin d, v j * fderiv ℂ f ξ (Pi.single j 1) := by
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Total differential theorem on `Fin d → ℂ`: if every complex partial derivative exists on
an open neighborhood of `ξ₀` and is continuous at `ξ₀`, then `f` is `ℂ`-differentiable at `ξ₀`
with `fderiv ℂ f ξ₀ v = ∑ j, v j * g j ξ₀`. -/
lemma hasFDerivAt_of_continuous_partials_fin {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {g : Fin d → (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} {ξ₀ : Fin d → ℂ}
    (hU : IsOpen U) (hξ₀ : ξ₀ ∈ U)
    (hpart : ∀ j, ∀ ξ ∈ U, HasDerivAt (fun w => f (coordSlice ξ j w)) (g j ξ) (ξ j))
    (hcont : ∀ j, ContinuousAt (g j) ξ₀) :
    HasFDerivAt f
      (∑ j : Fin d, g j ξ₀ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j) ξ₀ := by
  -- Use `Metric.mem_nhds_iff` to get a ball `ball ξ₀ r ⊆ U`.
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU ξ₀ hξ₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Choose `δ ≤ r` so `‖g j η - g j ξ₀‖ ≤ c / (d + 1)` on `ball ξ₀ δ`.
  have hδ_ex : ∃ δ > 0, δ ≤ r ∧ ∀ j : Fin d, ∀ η ∈ ball ξ₀ δ, ‖g j η - g j ξ₀‖ ≤ c / (d + 1 : ℝ) := by
    have hball_j : ∀ j : Fin d, ∃ δj > 0, ∀ η ∈ ball ξ₀ δj, ‖g j η - g j ξ₀‖ ≤ c / (d + 1 : ℝ) := by
      intro j
      have hc' : 0 < c / (d + 1 : ℝ) := div_pos hc (by positivity)
      obtain ⟨δj, hδj, hgj⟩ := Metric.continuousAt_iff.mp (hcont j) (c / (d + 1 : ℝ)) hc'
      exact ⟨δj, hδj, fun η hη => le_of_lt (by simpa [dist_eq_norm] using hgj hη)⟩
    choose δj hδj_pos hδj_bd using hball_j
    let δ : ℝ := min r (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun j : Fin (d + 1) =>
      if h : (j : ℕ) < d then δj ⟨j, h⟩ else r))
    have hδ_pos : 0 < δ := by
      apply lt_min hr_pos
      refine (Finset.lt_inf'_iff _).mpr fun j _ => ?_
      by_cases h : (j : ℕ) < d
      · simp only [h, ↓reduceDIte]; exact hδj_pos _
      · simp only [h, ↓reduceDIte]; exact hr_pos
    refine ⟨δ, hδ_pos, min_le_left _ _, fun j η hη => ?_⟩
    apply hδj_bd j
    have hδ_le_j : δ ≤ δj j := by
      have h1 : δ ≤ Finset.univ.inf' _ _ := min_le_right _ _
      have h2 := Finset.inf'_le (f := fun k : Fin (d + 1) =>
        if h : (k : ℕ) < d then δj ⟨k, h⟩ else r) (Finset.mem_univ ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      have hlt : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (d + 1)).1 < d := j.2
      simp only [hlt, ↓reduceDIte, Fin.eta] at h2
      exact le_trans h1 h2
    exact Metric.ball_subset_ball hδ_le_j hη
  obtain ⟨δ, hδ_pos, hδ_le, hgj_bd⟩ := hδ_ex
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℂ) hδ_pos] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  -- Telescope `f (ξ₀ + h) - f ξ₀` coordinate by coordinate:
  let step : ℕ → (Fin d → ℂ) := fun k i => if (i : ℕ) < k then ξ₀ i + h i else ξ₀ i
  have hstep0 : step 0 = ξ₀ := by ext i; simp [step]
  have hstepd : step d = ξ₀ + h := by ext i; simp [step, i.2]
  have hstep_mem : ∀ k ≤ d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ (hk : k < d),
        coordSlice (step k) ⟨k, hk⟩ (ξ₀ ⟨k, hk⟩ + (t : ℂ) * h ⟨k, hk⟩) ∈ ball ξ₀ δ) := by
    intro k _ t ht hk
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ_pos]
    intro i
    change ‖coordSlice (step k) ⟨k, hk⟩ (ξ₀ ⟨k, hk⟩ + (t : ℂ) * h ⟨k, hk⟩) i - ξ₀ i‖ < δ
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp only [coordSlice, Function.update_self, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hhi : ‖h ⟨k, hk⟩‖ ≤ ‖h‖ := norm_le_pi_norm h ⟨k, hk⟩
      calc t * ‖h ⟨k, hk⟩‖ ≤ 1 * ‖h‖ := mul_le_mul ht.2 hhi (norm_nonneg _) zero_le_one
        _ = ‖h‖ := one_mul _
        _ < δ := hh_norm
    · rw [coordSlice, Function.update_of_ne hi]
      dsimp [step]
      by_cases hlt : (i : ℕ) < k
      · simp only [hlt, ↓reduceIte, add_sub_cancel_left]
        exact lt_of_le_of_lt (norm_le_pi_norm h i) hh_norm
      · simp only [hlt, ↓reduceIte, sub_self, norm_zero]
        exact hδ_pos
  -- Bound each coordinate increment using 1D complex mean value theorem:
  have hinc : ∀ j : Fin d,
      ‖f (step (j.1 + 1)) - f (step j.1) - g j ξ₀ * h j‖ ≤ (c / (d + 1 : ℝ)) * ‖h j‖ := by
    intro j
    let γ : ℝ → ℂ := fun t => ξ₀ j + (t : ℂ) * h j
    let φ : ℝ → ℂ := fun t => f (coordSlice (step j.1) j (γ t)) - (t : ℂ) * (g j ξ₀ * h j)
    have hφ0 : φ 0 = f (step j.1) := by
      have hupd : coordSlice (step j.1) j (ξ₀ j) = step j.1 := by
        ext i; by_cases hi : i = j
        · subst hi; simp [coordSlice, step]
        · simp [coordSlice, Function.update_of_ne hi]
      simp [φ, γ, hupd]
    have hφ1 : φ 1 = f (step (j.1 + 1)) - g j ξ₀ * h j := by
      have hupd : coordSlice (step j.1) j (ξ₀ j + h j) = step (j.1 + 1) := by
        ext i; by_cases hi : i = j
        · subst hi; simp [coordSlice, step]
        · rw [coordSlice, Function.update_of_ne hi]
          dsimp [step]
          have hne : (i : ℕ) ≠ j.1 := fun heq => hi (Fin.ext heq)
          have hiff : (i : ℕ) < j.1 ↔ (i : ℕ) < j.1 + 1 := by omega
          simp [hiff]
      simp [φ, γ, hupd]
    have hdiff_φ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((g j (coordSlice (step j.1) j (γ t)) - g j ξ₀) * h j) t := by
      intro t ht
      have hmem_δ : coordSlice (step j.1) j (γ t) ∈ ball ξ₀ δ := hstep_mem j.1 (le_of_lt j.2) t ht j.2
      have hmem_U : coordSlice (step j.1) j (γ t) ∈ U := hr_sub (Metric.ball_subset_ball hδ_le hmem_δ)
      have hp := hpart j (coordSlice (step j.1) j (γ t)) hmem_U
      have hupd_eq : (fun w => f (coordSlice (coordSlice (step j.1) j (γ t)) j w)) =
          (fun w => f (coordSlice (step j.1) j w)) := by
        ext w; simp [coordSlice]
      rw [hupd_eq, coordSlice, Function.update_self] at hp
      have hγ : HasDerivAt γ (h j) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.mul_const (h j)
        simpa [γ] using h2.const_add (ξ₀ j)
      have hcomp : HasDerivAt (fun s => f (coordSlice (step j.1) j (γ s)))
          (g j (coordSlice (step j.1) j (γ t)) * h j) t := by
        have h1 := hp.hasFDerivAt.restrictScalars ℝ
        have h2 := h1.comp_hasDerivAt t hγ
        simpa [Function.comp_def, coordSlice, smul_eq_mul, mul_comm] using h2
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * (g j ξ₀ * h j)) (g j ξ₀ * h j) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using h1.mul_const (g j ξ₀ * h j)
      have hsub := hcomp.sub hlin
      convert hsub using 1
      ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t => (g j (coordSlice (step j.1) j (γ t)) - g j ξ₀) * h j)
      (s := Set.Icc (0 : ℝ) 1) (C := (c / (d + 1 : ℝ)) * ‖h j‖)
      (fun t ht => (hdiff_φ t ht).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_mul]
        have hmem_δ := hstep_mem j.1 (le_of_lt j.2) t ht j.2
        exact mul_le_mul_of_nonneg_right (hgj_bd j _ hmem_δ) (norm_nonneg _))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [hφ1, hφ0] at hmv
    have heq : f (step (j.1 + 1)) - g j ξ₀ * h j - f (step j.1) =
        f (step (j.1 + 1)) - f (step j.1) - g j ξ₀ * h j := by ring
    rw [heq] at hmv
    simpa [Real.norm_of_nonneg zero_le_one] using hmv
  -- Sum over `j : Fin d`
  have htele : f (ξ₀ + h) - f ξ₀ = ∑ j : Fin d, (f (step (j.1 + 1)) - f (step j.1)) := by
    rw [← hstepd, ← hstep0]
    have hsum := Finset.sum_range_sub (fun k => f (step k)) d
    rw [← hsum]
    exact (Fin.sum_univ_eq_sum_range (fun k => f (step (k + 1)) - f (step k)) d).symm
  have hlin_eval : (∑ j : Fin d, g j ξ₀ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j) h =
      ∑ j : Fin d, g j ξ₀ * h j := by
    simp [sum_apply, smul_eq_mul]
  rw [hlin_eval, htele, ← Finset.sum_sub_distrib]
  calc
    ‖∑ j : Fin d, (f (step (j.1 + 1)) - f (step j.1) - g j ξ₀ * h j)‖
        ≤ ∑ j : Fin d, ‖f (step (j.1 + 1)) - f (step j.1) - g j ξ₀ * h j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (c / (d + 1 : ℝ)) * ‖h j‖ := Finset.sum_le_sum fun j _ => hinc j
    _ ≤ ∑ _j : Fin d, (c / (d + 1 : ℝ)) * ‖h‖ := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (div_nonneg (le_of_lt hc) (by positivity))
    _ = (d : ℝ) * ((c / (d + 1 : ℝ)) * ‖h‖) := by simp
    _ ≤ c * ‖h‖ := by
        have hd_le : (d : ℝ) / (d + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hnn : 0 ≤ c * ‖h‖ := mul_nonneg (le_of_lt hc) (norm_nonneg h)
        calc (d : ℝ) * ((c / (d + 1 : ℝ)) * ‖h‖) = ((d : ℝ) / (d + 1 : ℝ)) * (c * ‖h‖) := by ring
          _ ≤ 1 * (c * ‖h‖) := mul_le_mul_of_nonneg_right hd_le hnn
          _ = c * ‖h‖ := one_mul _

/-! ### 2. Multivariable Cauchy derivative formula, Weierstrass convergence, and Schwarz symmetry -/

/-- Explicit circle-average representation of `Complex.cderiv r f z`:
`cderiv r f z = (2π r)⁻¹ * ∫ θ in 0..2π, exp(-i θ) * f (z + r exp(i θ))`. -/
lemma cderiv_eq_circleAvg {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r) :
    Complex.cderiv r f z =
      ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) * f (z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold Complex.cderiv circleIntegral
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [circleMap, deriv_circleMap, smul_eq_mul]
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hsub : z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
  rw [hsub]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [← hinv]
  field_simp [hr_ne, hpi, hexp_ne, hI]
  ring

/-- Multivariable Cauchy derivative formula for `j`-th partial derivative on `Fin d → ℂ`. -/
lemma fderiv_single_eq_circleAvg {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {ξ : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall ξ r ⊆ U) (j : Fin d) :
    fderiv ℂ f ξ (Pi.single j 1) =
      ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by
  have hξ : ξ ∈ U := hball (mem_closedBall_self hr.le)
  rw [fderiv_apply_single_eq_deriv_slice (hf.differentiableAt (hU.mem_nhds hξ)) j]
  let V : Set ℂ := (coordSlice ξ j) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (by
    rw [continuous_pi_iff]
    intro i
    by_cases h : i = j
    · subst h
      have heq : (fun w => coordSlice ξ i w i) = id := by ext w; simp [coordSlice]
      rw [heq]; exact continuous_id
    · have : (fun w => coordSlice ξ j w i) = fun _ => ξ i := by ext w; exact Function.update_of_ne h w ξ
      rw [this]; exact continuous_const)
  have hV_sub : closedBall (ξ j) r ⊆ V := by
    intro w hw
    apply hball
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    change ‖coordSlice ξ j w i - ξ i‖ ≤ r
    by_cases h : i = j
    · subst h
      simpa [coordSlice, dist_eq_norm] using hw
    · rw [coordSlice, Function.update_of_ne h, sub_self, norm_zero]
      exact hr.le
  have hslice_diff : DifferentiableOn ℂ (fun w => f (coordSlice ξ j w)) V := by
    intro w hw
    have h1 := hf.differentiableAt (hU.mem_nhds hw)
    have h2 := (hasDerivAt_coordSlice ξ j w).differentiableAt
    exact (h1.comp w h2).differentiableWithinAt
  rw [← Complex.cderiv_eq_deriv hV_open hslice_diff hr hV_sub, cderiv_eq_circleAvg hr]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  congr 1
  apply congrArg f
  ext i
  by_cases h : i = j
  · subst h; simp [coordSlice]
  · simp [coordSlice, Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- Multivariable Cauchy derivative norm bound `‖∂_j f(ξ)‖ ≤ M / r`. -/
lemma norm_fderiv_single_le_of_ball {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {ξ : Fin d → ℂ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (hball : closedBall ξ r ⊆ U) (hbd : ∀ η ∈ closedBall ξ r, ‖f η‖ ≤ M) (j : Fin d) :
    ‖fderiv ℂ f ξ (Pi.single j 1)‖ ≤ M / r := by
  rw [fderiv_single_eq_circleAvg hU hf hr hball j, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
  have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(θ : ℂ) * Complex.I) *
        f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)‖ ≤
      (2 * Real.pi) * M := by
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖Complex.exp (-(θ : ℂ) * Complex.I) *
                f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity [Real.pi_pos])
      _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), M := by
            apply intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
            · have hcont : ContinuousOn (fun θ : ℝ =>
                  ‖Complex.exp (-(θ : ℂ) * Complex.I) *
                    f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)‖)
                  (Set.Icc 0 (2 * Real.pi)) := by
                have hpath_cont : Continuous (fun θ : ℝ =>
                    ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by
                  fun_prop
                have hpath_mem : ∀ θ : ℝ,
                    ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ closedBall ξ r := by
                  intro θ
                  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
                    norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                have hf_cont : ContinuousOn (fun θ : ℝ =>
                    f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))
                    (Set.Icc 0 (2 * Real.pi)) :=
                  hf.continuousOn.comp hpath_cont.continuousOn (fun θ _ => hball (hpath_mem θ))
                exact continuous_norm.comp_continuousOn ((by fun_prop : Continuous (fun θ : ℝ =>
                  Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn.mul hf_cont)
              exact hcont.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
            · exact intervalIntegrable_const
            · intro θ _
              rw [norm_mul]
              have hexp1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
                have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
              rw [hexp1, one_mul]
              apply hbd
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
                norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = (2 * Real.pi) * M := by simp [smul_eq_mul]
  calc
    (2 * Real.pi * r)⁻¹ *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)‖
        ≤ (2 * Real.pi * r)⁻¹ * ((2 * Real.pi) * M) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity [Real.pi_pos])
    _ = M / r := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi, ne_of_gt hr]

/-- Multivariable Weierstrass convergence: a locally uniform limit of `DifferentiableOn ℂ`
functions on an open set `U ⊆ Fin d → ℂ` is `DifferentiableOn ℂ` on `U`. -/
lemma tendstoUniformlyOn_differentiableOn_fin {d : ℕ} {F : ℕ → (Fin d → ℂ) → ℂ}
    {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hunif : ∀ ξ ∈ U, ∃ r > 0, closedBall ξ r ⊆ U ∧ TendstoUniformlyOn F f atTop (closedBall ξ r)) :
    DifferentiableOn ℂ f U := by
  intro ξ₀ hξ₀
  obtain ⟨R, hR_pos, hR_sub, hR_unif⟩ := hunif ξ₀ hξ₀
  let r : ℝ := R / 3
  have hr_pos : 0 < r := by dsimp [r]; positivity
  -- Define candidate partial derivative `g j ξ` via the circle average of `f` at radius `r`.
  let g : Fin d → (Fin d → ℂ) → ℂ := fun j ξ =>
    ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(θ : ℂ) * Complex.I) *
          f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)
  -- For every `ξ ∈ ball ξ₀ r`, `closedBall ξ r ⊆ closedBall ξ₀ R ⊆ U`.
  have hsub_ball : ∀ ξ ∈ ball ξ₀ r, closedBall ξ r ⊆ closedBall ξ₀ R := by
    intro ξ hξ η hη
    rw [mem_closedBall] at hη ⊢
    rw [mem_ball] at hξ
    have htri := dist_triangle η ξ ξ₀
    dsimp [r] at hξ hη
    linarith
  -- Each `F n` satisfies `fderiv ℂ (F n) ξ (Pi.single j 1) = circleAvg (F n)` on `ball ξ₀ r`,
  -- and converges uniformly on `ball ξ₀ r` to `g j ξ`.
  have hF_unif_part : ∀ j : Fin d,
      TendstoUniformlyOn (fun n ξ => fderiv ℂ (F n) ξ (Pi.single j 1)) (g j) atTop (ball ξ₀ r) := by
    intro j
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hεr : 0 < ε * r := mul_pos hε hr_pos
    have hR_m := Metric.tendstoUniformlyOn_iff.mp hR_unif (ε * r) hεr
    filter_upwards [hR_m] with n hn ξ hξ
    have hball_U : closedBall ξ r ⊆ U := (hsub_ball ξ hξ).trans hR_sub
    have hfn_eq := fderiv_single_eq_circleAvg hU (hF n) hr_pos hball_U j
    rw [dist_eq_norm, hfn_eq]
    dsimp [g]
    have hdiff : (((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) -
        (((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) =
      ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            (f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
             F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) := by
      have hf_cont : ContinuousOn f (closedBall ξ₀ R) :=
        hR_unif.continuousOn (Frequently.of_forall fun m => (hF m).continuousOn.mono hR_sub)
      have hint1 : IntervalIntegrable (fun θ : ℝ =>
          Complex.exp (-(θ : ℂ) * Complex.I) *
            f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) volume 0 (2 * Real.pi) := by
        apply ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
        have hpath : Continuous (fun θ : ℝ =>
            ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
        have hmem : ∀ θ : ℝ, ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ closedBall ξ₀ R :=
          fun θ => hsub_ball ξ hξ (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
              norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one])
        exact ((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul
          (hf_cont.comp hpath.continuousOn (fun θ _ => hmem θ))
      have hint2 : IntervalIntegrable (fun θ : ℝ =>
          Complex.exp (-(θ : ℂ) * Complex.I) *
            F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) volume 0 (2 * Real.pi) := by
        apply ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
        have hpath : Continuous (fun θ : ℝ =>
            ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
        have hmem : ∀ θ : ℝ, ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ U :=
          fun θ => hball_U (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
              norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one])
        exact ((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul
          ((hF n).continuousOn.comp hpath.continuousOn (fun θ _ => hmem θ))
      rw [← mul_sub ((2 * Real.pi * r : ℝ) : ℂ)⁻¹, ← intervalIntegral.integral_sub hint1 hint2]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _; ring
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
    have hbd_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(θ : ℂ) * Complex.I) *
          (f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
           F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖ <
        (2 * Real.pi) * (ε * r) := by
      have hf_cont : ContinuousOn f (closedBall ξ₀ R) :=
        hR_unif.continuousOn (Frequently.of_forall fun m => (hF m).continuousOn.mono hR_sub)
      have hpath : Continuous (fun θ : ℝ =>
          ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
      have hmem : ∀ θ : ℝ, ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ closedBall ξ₀ R :=
        fun θ => hsub_ball ξ hξ (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
            norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one])
      -- On the compact interval `[0, 2π]`, the continuous integrand norm is strictly `< ε * r`,
      -- so its maximum `M'` satisfies `M' < ε * r`.
      let hnorm_fn : ℝ → ℝ := fun θ =>
        ‖Complex.exp (-(θ : ℂ) * Complex.I) *
          (f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
           F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖
      have hcont_fn : ContinuousOn hnorm_fn (Set.Icc 0 (2 * Real.pi)) := by
        have h1 : ContinuousOn (fun θ : ℝ => f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))
            (Set.Icc 0 (2 * Real.pi)) :=
          hf_cont.comp hpath.continuousOn (fun θ _ => hmem θ)
        have h2 : ContinuousOn (fun θ : ℝ => F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))
            (Set.Icc 0 (2 * Real.pi)) :=
          ((hF n).continuousOn.mono hR_sub).comp hpath.continuousOn (fun θ _ => hmem θ)
        exact continuous_norm.comp_continuousOn
          (((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul (h1.sub h2))
      obtain ⟨θmax, hθmax, hmax⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, le_rfl, by positivity [Real.pi_pos]⟩ hcont_fn
      have hlt_max : hnorm_fn θmax < ε * r := by
        dsimp [hnorm_fn]
        rw [norm_mul]
        have hexp1 : ‖Complex.exp (-(θmax : ℂ) * Complex.I)‖ = 1 := by
          have : -(θmax : ℂ) * Complex.I = ((-θmax : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, one_mul]
        have := hn _ (hmem θmax)
        rwa [dist_eq_norm] at this
      calc
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-(θ : ℂ) * Complex.I) *
              (f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
               F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), hnorm_fn θ :=
              intervalIntegral.norm_integral_le_integral_norm (by positivity [Real.pi_pos])
        _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), hnorm_fn θmax :=
              intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
                (hcont_fn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]))
                intervalIntegrable_const (fun θ hθ => hmax hθ)
        _ = (2 * Real.pi) * hnorm_fn θmax := by simp [smul_eq_mul]
        _ < (2 * Real.pi) * (ε * r) := mul_lt_mul_of_pos_left hlt_max (by positivity [Real.pi_pos])
    calc
      (2 * Real.pi * r)⁻¹ *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
          < (2 * Real.pi * r)⁻¹ * ((2 * Real.pi) * (ε * r)) :=
            mul_lt_mul_of_pos_left hbd_int (by positivity [Real.pi_pos])
      _ = ε := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi, ne_of_gt hr_pos]
  -- Each `g j` is continuous at `ξ₀` (uniform limit of continuous partial derivatives `∂_j (F n)`).
  have hpart_cont : ∀ j : Fin d, ContinuousAt (g j) ξ₀ := by
    intro j
    have hcont_n : ∀ n, ContinuousOn (fun ξ => fderiv ℂ (F n) ξ (Pi.single j 1)) (ball ξ₀ r) := by
      intro n
      have hcont_on : ContinuousOn (fun ξ =>
          ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) (ball ξ₀ r) := by
        rw [Metric.continuousOn_iff]
        intro ξ hξ ε hε
        -- Uniform continuity of `F n` on compact `closedBall ξ₀ R`
        have huc : UniformContinuousOn (F n) (closedBall ξ₀ R) :=
          (isCompact_closedBall ξ₀ R).uniformContinuousOn_of_continuous ((hF n).continuousOn.mono hR_sub)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε * r) (mul_pos hε hr_pos)
        refine ⟨δ, hδ_pos, fun η hη hdist => ?_⟩
        rw [dist_eq_norm]
        have hsub_int : (((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                F n (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) -
            (((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) =
          ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                (F n (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
                 F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) := by
          have hint_of : ∀ ζ ∈ ball ξ₀ r, IntervalIntegrable (fun θ : ℝ =>
              Complex.exp (-(θ : ℂ) * Complex.I) *
                F n (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)) volume 0 (2 * Real.pi) := by
            intro ζ hζ
            apply ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
            have hpath : Continuous (fun θ : ℝ =>
                ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
            have hmem : ∀ θ : ℝ, ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ U :=
              fun θ => hR_sub (hsub_ball ζ hζ (by
                rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
                  norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]))
            exact ((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul
              ((hF n).continuousOn.comp hpath.continuousOn (fun θ _ => hmem θ))
          rw [← mul_sub ((2 * Real.pi * r : ℝ) : ℂ)⁻¹, ← intervalIntegral.integral_sub (hint_of η hη) (hint_of ξ hξ)]
          congr 1; apply intervalIntegral.integral_congr; intro θ _; ring
        rw [hsub_int, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
        have hpath_mem : ∀ ζ ∈ ball ξ₀ r, ∀ θ : ℝ,
            ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ closedBall ξ₀ R := by
          intro ζ hζ θ
          exact hsub_ball ζ hζ (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
              norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one])
        let hn_fn : ℝ → ℝ := fun θ =>
          ‖Complex.exp (-(θ : ℂ) * Complex.I) *
            (F n (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
             F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖
        have hcont_hn : ContinuousOn hn_fn (Set.Icc 0 (2 * Real.pi)) := by
          have hp1 : Continuous (fun θ : ℝ => η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
          have hp2 : Continuous (fun θ : ℝ => ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
          exact continuous_norm.comp_continuousOn
            (((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul
              ((((hF n).continuousOn.mono hR_sub).comp hp1.continuousOn (fun θ _ => hpath_mem η hη θ)).sub
               (((hF n).continuousOn.mono hR_sub).comp hp2.continuousOn (fun θ _ => hpath_mem ξ hξ θ))))
        obtain ⟨θmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by positivity [Real.pi_pos]⟩ hcont_hn
        have hlt_max : hn_fn θmax < ε * r := by
          dsimp [hn_fn]
          rw [norm_mul]
          have hexp1 : ‖Complex.exp (-(θmax : ℂ) * Complex.I)‖ = 1 := by
            have : -(θmax : ℂ) * Complex.I = ((-θmax : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, one_mul]
          have hd_eq : dist (η + ((r : ℂ) * Complex.exp ((θmax : ℂ) * Complex.I)) • Pi.single j 1)
              (ξ + ((r : ℂ) * Complex.exp ((θmax : ℂ) * Complex.I)) • Pi.single j 1) = dist η ξ := by
            simp [dist_eq_norm]
          have := hδ _ (hpath_mem η hη θmax) _ (hpath_mem ξ hξ θmax) (hd_eq.symm ▸ hdist)
          rwa [dist_eq_norm] at this
        have hint_lt : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-(θ : ℂ) * Complex.I) *
              (F n (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
               F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖ <
            (2 * Real.pi) * (ε * r) := by
          calc
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (-(θ : ℂ) * Complex.I) *
                  (F n (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
                   F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖
                ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), hn_fn θ :=
                  intervalIntegral.norm_integral_le_integral_norm (by positivity [Real.pi_pos])
            _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), hn_fn θmax :=
                  intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
                    (hcont_hn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]))
                    intervalIntegrable_const (fun θ hθ => hmax hθ)
            _ = (2 * Real.pi) * hn_fn θmax := by simp [smul_eq_mul]
            _ < (2 * Real.pi) * (ε * r) := mul_lt_mul_of_pos_left hlt_max (by positivity [Real.pi_pos])
        calc
          (2 * Real.pi * r)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                (F n (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) -
                 F n (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1))‖
              < (2 * Real.pi * r)⁻¹ * ((2 * Real.pi) * (ε * r)) :=
                mul_lt_mul_of_pos_left hint_lt (by positivity [Real.pi_pos])
          _ = ε := by field_simp [Real.pi_ne_zero, ne_of_gt hr_pos]
      exact hcont_on.congr (fun ξ hξ => fderiv_single_eq_circleAvg hU (hF n) hr_pos ((hsub_ball ξ hξ).trans hR_sub) j)
    have hcont_g : ContinuousOn (g j) (ball ξ₀ r) :=
      (hF_unif_part j).continuousOn (Frequently.of_forall hcont_n)
    exact hcont_g.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  -- For every `ξ ∈ ball ξ₀ r` and `j`, the 1D slice `w ↦ f (coordSlice ξ j w)` has derivative `g j ξ` at `ξ j`.
  have hpart_deriv : ∀ j : Fin d, ∀ ξ ∈ ball ξ₀ r,
      HasDerivAt (fun w => f (coordSlice ξ j w)) (g j ξ) (ξ j) := by
    intro j ξ hξ
    have hball_sub : ball (ξ j) r ⊆ (coordSlice ξ j) ⁻¹' (closedBall ξ₀ R) := by
      intro w hw
      apply hsub_ball ξ hξ
      rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr_pos.le]
      intro i
      change ‖coordSlice ξ j w i - ξ i‖ ≤ r
      by_cases h : i = j
      · subst h
        have hw' : ‖w - ξ i‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
        simpa [coordSlice] using le_of_lt hw'
      · rw [coordSlice, Function.update_of_ne h, sub_self, norm_zero]; exact hr_pos.le
    have hunif_slice : TendstoUniformlyOn (fun n w => F n (coordSlice ξ j w))
        (fun w => f (coordSlice ξ j w)) atTop (ball (ξ j) r) :=
      hR_unif.comp (fun w => coordSlice ξ j w) |>.mono hball_sub
    have hdiff_slice : ∀ n, DifferentiableOn ℂ (fun w => F n (coordSlice ξ j w)) (ball (ξ j) r) := by
      intro n w hw
      have h1 := (hF n).differentiableAt (hU.mem_nhds (hR_sub (hball_sub hw)))
      exact (h1.comp w (hasDerivAt_coordSlice ξ j w).differentiableAt).differentiableWithinAt
    have hf_slice : DifferentiableOn ℂ (fun w => f (coordSlice ξ j w)) (ball (ξ j) r) :=
      hunif_slice.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hdiff_slice) isOpen_ball
    have hderiv_lim := hunif_slice.tendstoLocallyUniformlyOn.deriv
      (Eventually.of_forall hdiff_slice) isOpen_ball
    have hpt1 : Tendsto (fun n => deriv (fun w => F n (coordSlice ξ j w)) (ξ j)) atTop
        (𝓝 (deriv (fun w => f (coordSlice ξ j w)) (ξ j))) :=
      hderiv_lim.tendsto_at (mem_ball_self hr_pos)
    have hpt2 : Tendsto (fun n => fderiv ℂ (F n) ξ (Pi.single j 1)) atTop (𝓝 (g j ξ)) :=
      (hF_unif_part j).tendsto_at hξ
    have heq_n : (fun n => deriv (fun w => F n (coordSlice ξ j w)) (ξ j)) =
        (fun n => fderiv ℂ (F n) ξ (Pi.single j 1)) := by
      ext n
      exact (fderiv_apply_single_eq_deriv_slice ((hF n).differentiableAt (hU.mem_nhds (hR_sub (hsub_ball ξ hξ (mem_closedBall_self hr_pos.le))))) j).symm
    rw [heq_n] at hpt1
    have hge : deriv (fun w => f (coordSlice ξ j w)) (ξ j) = g j ξ := tendsto_nhds_unique hpt1 hpt2
    rw [← hge]
    exact (hf_slice.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).hasDerivAt
  -- Conclude via `hasFDerivAt_of_continuous_partials_fin`!
  exact (hasFDerivAt_of_continuous_partials_fin isOpen_ball (mem_ball_self hr_pos)
    hpart_deriv hpart_cont).differentiableAt.differentiableWithinAt

/-- Every `DifferentiableOn ℂ` function `f` on open `U ⊆ Fin d → ℂ` has `DifferentiableOn ℂ`
partial derivatives `ξ ↦ fderiv ℂ f ξ (Pi.single j 1)` on `U`. -/
lemma differentiableOn_fderiv_single_fin {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (j : Fin d) :
    DifferentiableOn ℂ (fun ξ => fderiv ℂ f ξ (Pi.single j 1)) U := by
  intro ξ₀ hξ₀
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU ξ₀ hξ₀
  let r : ℝ := R / 4
  have hr_pos : 0 < r := by dsimp [r]; positivity
  -- On `ball ξ₀ r`, express `∂_j f(ξ)` as the circle average of `f(ξ + r e^{iθ} e_j)` and
  -- differentiate under the integral sign via `hasFDerivAt_integral_of_dominated_of_fderiv_le`!
  -- First, bound `‖f‖` on compact `closedBall ξ₀ (3 * r)` to get a uniform Cauchy bound on `‖fderiv ℂ f‖` on `closedBall ξ₀ (2 * r)`.
  have hsub3 : closedBall ξ₀ (3 * r) ⊆ U := by
    intro η hη
    apply hR_sub
    rw [mem_ball]
    rw [mem_closedBall] at hη
    dsimp [r] at hη; linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall ξ₀ (3 * r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub3)
  have hMnn : 0 ≤ max M 0 := le_max_right _ _
  have hfd_bd : ∀ η ∈ closedBall ξ₀ (2 * r), ‖fderiv ℂ f η‖ ≤ (d : ℝ) * (max M 0 / r) := by
    intro η hη
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [fderiv_apply_eq_sum_partials]
    have hball_η : closedBall η r ⊆ U := by
      intro ζ hζ
      apply hsub3
      rw [mem_closedBall] at hη hζ ⊢
      linarith [dist_triangle ζ η ξ₀]
    have hbd_η : ∀ ζ ∈ closedBall η r, ‖f ζ‖ ≤ max M 0 := by
      intro ζ hζ
      have h3 : ζ ∈ closedBall ξ₀ (3 * r) := by
        rw [mem_closedBall] at hη hζ ⊢
        linarith [dist_triangle ζ η ξ₀]
      exact le_trans (hM ζ h3) (le_max_left _ _)
    calc
      ‖∑ k : Fin d, v k * fderiv ℂ f η (Pi.single k 1)‖
          ≤ ∑ k : Fin d, ‖v k * fderiv ℂ f η (Pi.single k 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, ‖v‖ * (max M 0 / r) := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm v k)
            (norm_fderiv_single_le_of_ball hU hf hr_pos hMnn hball_η hbd_η k)
            (norm_nonneg _) (norm_nonneg _)
      _ = (d : ℝ) * (max M 0 / r) * ‖v‖ := by simp; ring
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : (Fin d → ℂ) → ℝ → ℂ := fun ξ θ =>
    Complex.exp (-(θ : ℂ) * Complex.I) *
      f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)
  let F' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] ℂ) := fun ξ θ =>
    Complex.exp (-(θ : ℂ) * Complex.I) •
      fderiv ℂ f (ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)
  have hshift_mem : ∀ ξ ∈ ball ξ₀ r, ∀ θ : ℝ,
      ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ closedBall ξ₀ (2 * r) := by
    intro ξ hξ θ
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hξ
    have htri : ‖ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 - ξ₀‖ ≤
        ‖ξ - ξ₀‖ + ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1‖ := by
      have : ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 - ξ₀ =
          (ξ - ξ₀) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 := by abel
      rw [this]; exact norm_add_le _ _
    have h2 : ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1‖ = r := by
      rw [norm_smul, Pi.norm_single, norm_one, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  have hshift_U : ∀ ξ ∈ ball ξ₀ r, ∀ θ : ℝ,
      ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1 ∈ U :=
    fun ξ hξ θ => hsub3 (Metric.closedBall_subset_closedBall (by linarith) (hshift_mem ξ hξ θ))
  have hhas : HasFDerivAt (fun ξ => ∫ θ, F ξ θ ∂μ) (∫ θ, F' ξ₀ θ ∂μ) ξ₀ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball ξ₀ r)
      (bound := fun _ => (d : ℝ) * (max M 0 / r))
      (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with ξ hξ
      have hcont : Continuous (F ξ) := by
        have hpath : Continuous (fun θ : ℝ => ξ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
        exact (by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).mul
          (hf.continuousOn.comp_continuous hpath (hshift_U ξ hξ))
      exact hcont.aestronglyMeasurable
    · have hcont : Continuous (F ξ₀) := by
        have hpath : Continuous (fun θ : ℝ => ξ₀ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
        exact (by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).mul
          (hf.continuousOn.comp_continuous hpath (hshift_U ξ₀ (mem_ball_self hr_pos)))
      exact hcont.integrableOn_Ioc
    · -- Measurability of `F' ξ₀`: each `F' ξ₀ θ` is continuous on `ℝ` because `fderiv ℂ f` is continuous on `closedBall ξ₀ (2*r)`!
      -- Even simpler: `F' ξ₀ θ` is measurable as limit of difference quotients, or directly continuous since each component `∂_k f` is continuous via `fderiv_single_eq_circleAvg`!
      -- Prove `Continuous (F' ξ₀)` directly via `ContinuousLinearMap.continuous_iff` (or `continuous_clm_apply` -> finite dim):
      have hcont_fderiv : ContinuousOn (fderiv ℂ f) (closedBall ξ₀ (2 * r)) := by
        -- On `closedBall ξ₀ (2*r)`, `fderiv ℂ f η = ∑ k, (fderiv ℂ f η (Pi.single k 1)) • proj k`.
        have heq_clm : ∀ η : Fin d → ℂ, fderiv ℂ f η =
            ∑ k : Fin d, (fderiv ℂ f η (Pi.single k 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k := by
          intro η; ext v
          rw [fderiv_apply_eq_sum_partials]
          simp [sum_apply, smul_eq_mul, mul_comm]
        have hcont_k : ∀ k : Fin d, ContinuousOn (fun η => fderiv ℂ f η (Pi.single k 1)) (closedBall ξ₀ (2 * r)) := by
          intro k
          have hball_k : ∀ η ∈ closedBall ξ₀ (2 * r), closedBall η r ⊆ closedBall ξ₀ (3 * r) := by
            intro η hη ζ hζ
            rw [mem_closedBall] at hη hζ ⊢
            linarith [dist_triangle ζ η ξ₀]
          have huc : UniformContinuousOn f (closedBall ξ₀ (3 * r)) :=
            (isCompact_closedBall ξ₀ (3 * r)).uniformContinuousOn_of_continuous (hf.continuousOn.mono hsub3)
          rw [Metric.continuousOn_iff]
          intro η hη ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε * r) (mul_pos hε hr_pos)
          refine ⟨δ, hδ_pos, fun ζ hζ hdist => ?_⟩
          rw [dist_eq_norm,
            fderiv_single_eq_circleAvg hU hf hr_pos ((hball_k ζ hζ).trans hsub3) k,
            fderiv_single_eq_circleAvg hU hf hr_pos ((hball_k η hη).trans hsub3) k]
          have hmem_p : ∀ u ∈ closedBall ξ₀ (2 * r), ∀ θ : ℝ,
              u + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1 ∈ closedBall ξ₀ (3 * r) := by
            intro u hu θ
            exact hball_k u hu (by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
                norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one])
          have hint_of : ∀ u ∈ closedBall ξ₀ (2 * r), IntervalIntegrable (fun θ : ℝ =>
              Complex.exp (-(θ : ℂ) * Complex.I) *
                f (u + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1)) volume 0 (2 * Real.pi) := by
            intro u hu
            apply ContinuousOn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos])
            have hp : Continuous (fun θ : ℝ => u + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) := by fun_prop
            exact ((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul
              ((hf.continuousOn.mono hsub3).comp hp.continuousOn (fun θ _ => hmem_p u hu θ))
          rw [← mul_sub, ← intervalIntegral.integral_sub (hint_of ζ hζ) (hint_of η hη), norm_mul,
            norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
          let hn_fn : ℝ → ℝ := fun θ =>
            ‖Complex.exp (-(θ : ℂ) * Complex.I) *
              (f (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) -
               f (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1))‖
          have hsub_eq : ∀ θ, Complex.exp (-(θ : ℂ) * Complex.I) *
              f (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) -
            Complex.exp (-(θ : ℂ) * Complex.I) *
              f (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) =
            Complex.exp (-(θ : ℂ) * Complex.I) *
              (f (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) -
               f (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1)) := fun θ => by ring
          simp_rw [hsub_eq]
          have hcont_hn : ContinuousOn hn_fn (Set.Icc 0 (2 * Real.pi)) := by
            have hp1 : Continuous (fun θ : ℝ => ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) := by fun_prop
            have hp2 : Continuous (fun θ : ℝ => η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) := by fun_prop
            exact continuous_norm.comp_continuousOn
              (((by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).continuousOn).mul
                (((hf.continuousOn.mono hsub3).comp hp1.continuousOn (fun θ _ => hmem_p ζ hζ θ)).sub
                 ((hf.continuousOn.mono hsub3).comp hp2.continuousOn (fun θ _ => hmem_p η hη θ))))
          obtain ⟨θmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by positivity [Real.pi_pos]⟩ hcont_hn
          have hlt_max : hn_fn θmax < ε * r := by
            dsimp [hn_fn]; rw [norm_mul]
            have hexp1 : ‖Complex.exp (-(θmax : ℂ) * Complex.I)‖ = 1 := by
              have : -(θmax : ℂ) * Complex.I = ((-θmax : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, one_mul]
            have hd_eq : dist (ζ + ((r : ℂ) * Complex.exp ((θmax : ℂ) * Complex.I)) • Pi.single k 1)
                (η + ((r : ℂ) * Complex.exp ((θmax : ℂ) * Complex.I)) • Pi.single k 1) = dist ζ η := by
              simp [dist_eq_norm]
            have := hδ _ (hmem_p ζ hζ θmax) _ (hmem_p η hη θmax) (hd_eq.symm ▸ hdist)
            rwa [dist_eq_norm] at this
          have hint_lt : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                (f (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) -
                 f (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1))‖ <
              (2 * Real.pi) * (ε * r) := by
            calc
              ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
                  Complex.exp (-(θ : ℂ) * Complex.I) *
                    (f (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) -
                     f (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1))‖
                  ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), hn_fn θ :=
                    intervalIntegral.norm_integral_le_integral_norm (by positivity [Real.pi_pos])
              _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), hn_fn θmax :=
                    intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
                      (hcont_hn.intervalIntegrable_of_Icc (by positivity [Real.pi_pos]))
                      intervalIntegrable_const (fun θ hθ => hmax hθ)
              _ = (2 * Real.pi) * hn_fn θmax := by simp [smul_eq_mul]
              _ < (2 * Real.pi) * (ε * r) := mul_lt_mul_of_pos_left hlt_max (by positivity [Real.pi_pos])
          calc
            (2 * Real.pi * r)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
                Complex.exp (-(θ : ℂ) * Complex.I) *
                  (f (ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1) -
                   f (η + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single k 1))‖
                < (2 * Real.pi * r)⁻¹ * ((2 * Real.pi) * (ε * r)) :=
                  mul_lt_mul_of_pos_left hint_lt (by positivity [Real.pi_pos])
            _ = ε := by field_simp [Real.pi_ne_zero, ne_of_gt hr_pos]
        have hsum_cont : ContinuousOn (fun η =>
            ∑ k : Fin d, (fderiv ℂ f η (Pi.single k 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k)
            (closedBall ξ₀ (2 * r)) :=
          continuousOn_finsetSum _ fun k _ =>
            (hcont_k k).smul (continuousOn_const (c := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k))
        exact hsum_cont.congr (fun η _ => heq_clm η)
      have hpath : Continuous (fun θ : ℝ => ξ₀ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1) := by fun_prop
      have hcont_F' : Continuous (F' ξ₀) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I))).smul
          (hcont_fderiv.comp_continuous hpath (hshift_mem ξ₀ (mem_ball_self hr_pos)))
      exact hcont_F'.aestronglyMeasurable
    · refine Eventually.of_forall fun θ ξ hξ => ?_
      dsimp [F']
      rw [norm_smul]
      have hexp1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
        have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul]
      exact hfd_bd _ (hshift_mem ξ hξ θ)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · refine Eventually.of_forall fun θ ξ hξ => ?_
      dsimp [F, F']
      have hf_at := (hf.differentiableAt (hU.mem_nhds (hshift_U ξ hξ θ))).hasFDerivAt
      have hadd : HasFDerivAt (fun ζ : Fin d → ℂ => ζ + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • Pi.single j 1)
          (ContinuousLinearMap.id ℂ (Fin d → ℂ)) ξ :=
        (hasFDerivAt_id ξ).add_const _
      have hcomp := hf_at.comp ξ hadd
      simpa using hcomp.const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
  have hmul : HasFDerivAt (fun ξ => ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ * ∫ θ, F ξ θ ∂μ)
      (((2 * Real.pi * r : ℝ) : ℂ)⁻¹ • ∫ θ, F' ξ₀ θ ∂μ) ξ₀ :=
    hhas.const_mul _
  have hev : (fun ξ => fderiv ℂ f ξ (Pi.single j 1)) =ᶠ[𝓝 ξ₀]
      (fun ξ => ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ * ∫ θ, F ξ θ ∂μ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with ξ hξ
    have hball_U : closedBall ξ r ⊆ U :=
      fun ζ hζ => hsub3 (by
        rw [mem_closedBall] at hζ ⊢; rw [mem_ball] at hξ
        linarith [dist_triangle ζ ξ ξ₀])
    rw [fderiv_single_eq_circleAvg hU hf hr_pos hball_U j,
      intervalIntegral.integral_of_le (by positivity [Real.pi_pos])]
  exact (hmul.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

/-- Schwarz's symmetry of mixed complex partial derivatives on open sets `U ⊆ Fin d → ℂ`. -/
lemma fderiv_comm_fin {d : ℕ} {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {ξ : Fin d → ℂ} (hξ : ξ ∈ U) (j k : Fin d) :
    fderiv ℂ (fun η => fderiv ℂ f η (Pi.single j 1)) ξ (Pi.single k 1) =
    fderiv ℂ (fun η => fderiv ℂ f η (Pi.single k 1)) ξ (Pi.single j 1) := by
  have hf'_diff : DifferentiableOn ℂ (fderiv ℂ f) U := by
    have heq : fderiv ℂ f = fun η =>
        ∑ m : Fin d, (fderiv ℂ f η (Pi.single m 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m := by
      ext η v
      rw [fderiv_apply_eq_sum_partials]
      simp [sum_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact DifferentiableOn.fun_sum fun m _ =>
      (differentiableOn_fderiv_single_fin hU hf m).smul (differentiableOn_const _)
  have hsym := second_derivative_symmetric_of_eventually
    (hf := by filter_upwards [hU.mem_nhds hξ] with η hη; exact (hf.differentiableAt (hU.mem_nhds hη)).hasFDerivAt)
    (hx := (hf'_diff.differentiableAt (hU.mem_nhds hξ)).hasFDerivAt)
    (Pi.single (M := fun _ : Fin d => ℂ) k (1 : ℂ)) (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ))
  have hlhs : fderiv ℂ (fun η => fderiv ℂ f η (Pi.single j 1)) ξ (Pi.single k 1) =
      fderiv ℂ (fderiv ℂ f) ξ (Pi.single k 1) (Pi.single j 1) := by
    have h1 := (hf'_diff.differentiableAt (hU.mem_nhds hξ)).hasFDerivAt
    have h2 := (ContinuousLinearMap.apply ℂ ℂ (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ))).hasFDerivAt (x := fderiv ℂ f ξ)
    have hcomp := h2.comp ξ h1
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using congrArg (fun L => L (Pi.single k 1)) hcomp.fderiv
  have hrhs : fderiv ℂ (fun η => fderiv ℂ f η (Pi.single k 1)) ξ (Pi.single j 1) =
      fderiv ℂ (fderiv ℂ f) ξ (Pi.single j 1) (Pi.single k 1) := by
    have h1 := (hf'_diff.differentiableAt (hU.mem_nhds hξ)).hasFDerivAt
    have h2 := (ContinuousLinearMap.apply ℂ ℂ (Pi.single (M := fun _ : Fin d => ℂ) k (1 : ℂ))).hasFDerivAt (x := fderiv ℂ f ξ)
    have hcomp := h2.comp ξ h1
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using congrArg (fun L => L (Pi.single j 1)) hcomp.fderiv
  rw [hlhs, hrhs, hsym]

/-! ### 3. Straight-line coordinate integral `segInt` and L-path equivalence on `stripD d` -/

/-- Straight-line complex integral `∫₀^{ξ_j} g(ξ_1, ..., t, ..., ξ_d) dt` along coordinate `j`. -/
noncomputable def segInt {d : ℕ} (j : Fin d) (g : (Fin d → ℂ) → ℂ) (ξ : Fin d → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, g (Function.update ξ j ((t : ℂ) * ξ j)) * ξ j

lemma segInt_zero {d : ℕ} (j : Fin d) (g : (Fin d → ℂ) → ℂ) (ξ : Fin d → ℂ) :
    segInt j g (Function.update ξ j 0) = 0 := by
  simp [segInt]

lemma update_mul_mem_stripD {d : ℕ} {ξ : Fin d → ℂ} (hξ : ξ ∈ stripD d) (j : Fin d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.update ξ j ((t : ℂ) * ξ j) ∈ stripD d := by
  intro i
  by_cases h : i = j
  · subst h
    simp only [Function.update_self, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [abs_mul, abs_of_nonneg ht.1]
    have hj : |(ξ i).im| < 1 / 2 := hξ i
    nlinarith [ht.2, abs_nonneg (ξ i).im]
  · rw [Function.update_of_ne h]; exact hξ i

/-- Holomorphicity and partial derivatives of `segInt j g` on `stripD d`. -/
lemma hasFDerivAt_segInt_of_holo {d : ℕ} (j : Fin d) {g : (Fin d → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (stripD d)) {ξ₀ : Fin d → ℂ} (hξ₀ : ξ₀ ∈ stripD d) :
    DifferentiableAt ℂ (segInt j g) ξ₀ ∧
    fderiv ℂ (segInt j g) ξ₀ (Pi.single j 1) = g ξ₀ ∧
    (∀ k : Fin d, k ≠ j →
      fderiv ℂ (segInt j g) ξ₀ (Pi.single k 1) =
        segInt j (fun η => fderiv ℂ g η (Pi.single k 1)) ξ₀) := by
  -- Pick `r > 0` so that the whole segment `{update ξ j (t * ξ j) | ξ ∈ closedBall ξ₀ (2*r), t ∈ [0, 1]}`
  -- lies in a compact subset `K ⊆ stripD d`.
  let δ_im : ℝ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ (fun i => (1 / 2 : ℝ) - |(ξ₀ i).im|)
  have hmargin : 0 < δ_im := by
    refine (Finset.lt_inf'_iff _).mpr fun i _ => ?_
    have hi : |(ξ₀ i).im| < 1 / 2 := hξ₀ i
    linarith
  let r : ℝ := δ_im / 4
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hK_sub : ∀ ξ ∈ closedBall ξ₀ (2 * r), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Function.update ξ j ((t : ℂ) * ξ j) ∈ stripD d := by
    intro ξ hξ t ht
    have hξ_in : ξ ∈ stripD d := by
      intro i
      have hdist : ‖ξ i - ξ₀ i‖ ≤ 2 * r :=
        le_trans (norm_le_pi_norm (ξ - ξ₀) i) (by simpa [mem_closedBall, dist_eq_norm] using hξ)
      have him_diff : |(ξ i).im - (ξ₀ i).im| ≤ 2 * r :=
        le_trans (Complex.abs_im_le_norm (ξ i - ξ₀ i)) hdist
      have hδ_le : δ_im ≤ (1 / 2 : ℝ) - |(ξ₀ i).im| :=
        Finset.inf'_le (f := fun m => (1 / 2 : ℝ) - |(ξ₀ m).im|) (Finset.mem_univ i)
      have habs : |(ξ i).im| ≤ |(ξ₀ i).im| + |(ξ i).im - (ξ₀ i).im| := by
        have := abs_add_le (ξ₀ i).im ((ξ i).im - (ξ₀ i).im)
        simpa [add_sub_cancel] using this
      change |(ξ i).im| < 1 / 2
      dsimp [r] at him_diff
      linarith
    exact update_mul_mem_stripD hξ_in j ht
  -- Compact image `K` of `closedBall ξ₀ (2*r) × [0, 1]` inside `stripD d`:
  let φmap : (Fin d → ℂ) × ℝ → (Fin d → ℂ) := fun p => Function.update p.1 j ((p.2 : ℂ) * p.1 j)
  have hφ_cont : Continuous φmap := by
    rw [continuous_pi_iff]
    intro i
    by_cases h : i = j
    · subst h; simp only [φmap, Function.update_self]; fun_prop
    · simp only [φmap, Function.update_of_ne h]; fun_prop
  let K : Set (Fin d → ℂ) := φmap '' (closedBall ξ₀ (2 * r) ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall ξ₀ (2 * r)).prod isCompact_Icc).image hφ_cont
  have hK_strip : K ⊆ stripD d := by rintro _ ⟨⟨ξ, t⟩, ⟨hξ, ht⟩, rfl⟩; exact hK_sub ξ hξ t ht
  -- Bound `‖g‖` and `‖fderiv ℂ g‖` on `K` (since `fderiv ℂ g` is continuous on open `stripD d`!).
  have hfg_cont : ContinuousOn (fderiv ℂ g) (stripD d) := by
    have heq : fderiv ℂ g = fun η =>
        ∑ m : Fin d, (fderiv ℂ g η (Pi.single m 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m := by
      ext η v
      rw [fderiv_apply_eq_sum_partials]
      simp [sum_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact continuousOn_finsetSum _ fun m _ =>
      (differentiableOn_fderiv_single_fin (isOpen_stripD d) hg m).continuousOn.smul
        (continuousOn_const (c := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m))
  obtain ⟨Mg, hMg⟩ := hK_comp.exists_bound_of_continuousOn (hg.continuousOn.mono hK_strip)
  obtain ⟨Md, hMd⟩ := hK_comp.exists_bound_of_continuousOn (hfg_cont.mono hK_strip)
  -- Apply `hasFDerivAt_integral_of_dominated_of_fderiv_le` on `ball ξ₀ r`!
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let Φ : (Fin d → ℂ) → ℝ → ℂ := fun ξ t => g (Function.update ξ j ((t : ℂ) * ξ j)) * ξ j
  let updCLM (t : ℝ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      if i = j then (t : ℂ) • ContinuousLinearMap.proj (R := ℂ) j
      else ContinuousLinearMap.proj (R := ℂ) i
  have hupd_apply : ∀ t ξ, updCLM t ξ = Function.update ξ j ((t : ℂ) * ξ j) := by
    intro t ξ; ext i; by_cases h : i = j
    · subst h; simp [updCLM, smul_eq_mul]
    · simp [updCLM, h]
  let Φ' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] ℂ) := fun ξ t =>
    ξ j • ((fderiv ℂ g (updCLM t ξ)).comp (updCLM t)) +
    g (updCLM t ξ) • ContinuousLinearMap.proj (R := ℂ) j
  let B : ℝ := (‖ξ₀ j‖ + r) * (max Md 0 * 1) + max Mg 0
  have hupd_op : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖updCLM t‖ ≤ 1 := by
    intro t ht
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul, hupd_apply, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    by_cases h : i = j
    · subst h
      simp only [Function.update_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖v i‖ ≤ 1 * ‖v‖ := mul_le_mul ht.2 (norm_le_pi_norm v i) (norm_nonneg _) zero_le_one
        _ = ‖v‖ := one_mul _
    · rw [Function.update_of_ne h]; exact norm_le_pi_norm v i
  have hΦ'_cont : ContinuousOn (Φ' ξ₀) (Set.Icc 0 1) := by
    have hpath0_cont : Continuous (fun t : ℝ => updCLM t ξ₀) := by
      have : (fun t : ℝ => updCLM t ξ₀) = fun t : ℝ => Function.update ξ₀ j ((t : ℂ) * ξ₀ j) :=
        funext fun t => hupd_apply t ξ₀
      rw [this]; exact hφ_cont.comp (continuous_const.prodMk continuous_id)
    have hpath0_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, updCLM t ξ₀ ∈ stripD d := by
      intro t ht; rw [hupd_apply]; exact hK_sub ξ₀ (mem_closedBall_self (by positivity)) t ht
    have hclm_eq : ∀ t : ℝ, Φ' ξ₀ t =
        ∑ m : Fin d, (Φ' ξ₀ t (Pi.single m 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m := by
      intro t; ext v
      have hv : v = ∑ m : Fin d, v m • Pi.single m (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      simp [sum_apply, map_smul, smul_eq_mul, mul_comm]
    have hcomp_cont : ∀ m : Fin d, ContinuousOn (fun t : ℝ => Φ' ξ₀ t (Pi.single m 1)) (Set.Icc 0 1) := by
      intro m
      have hfd_m : ContinuousOn (fun t : ℝ => fderiv ℂ g (updCLM t ξ₀) (Pi.single m 1)) (Set.Icc 0 1) :=
        (differentiableOn_fderiv_single_fin (isOpen_stripD d) hg m).continuousOn.comp
          hpath0_cont.continuousOn hpath0_mem
      have hg_m : ContinuousOn (fun t : ℝ => g (updCLM t ξ₀)) (Set.Icc 0 1) :=
        hg.continuousOn.comp hpath0_cont.continuousOn hpath0_mem
      by_cases hm : m = j
      · subst hm
        have heq : ∀ t : ℝ, Φ' ξ₀ t (Pi.single m 1) =
            ξ₀ m * ((t : ℂ) * fderiv ℂ g (updCLM t ξ₀) (Pi.single m 1)) + g (updCLM t ξ₀) := by
          intro t
          have h1 : updCLM t (Pi.single m 1) = (t : ℂ) • Pi.single m (1 : ℂ) := by
            ext i; by_cases h : i = m
            · subst h; simp [updCLM]
            · simp [updCLM, h, Pi.single_eq_of_ne h]
          simp [Φ', h1, map_smul, smul_eq_mul]
        exact ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul hfd_m)).add hg_m).congr
          (fun t _ => heq t)
      · have heq : ∀ t : ℝ, Φ' ξ₀ t (Pi.single m 1) =
            ξ₀ j * fderiv ℂ g (updCLM t ξ₀) (Pi.single m 1) := by
          intro t
          have h1 : updCLM t (Pi.single m 1) = Pi.single m (1 : ℂ) := by
            ext i; by_cases h : i = j
            · subst h; simp [updCLM, Pi.single_eq_of_ne (Ne.symm hm)]
            · simp [updCLM, h]
          simp [Φ', h1, Pi.single_eq_of_ne (Ne.symm hm), smul_eq_mul]
        exact (continuousOn_const.mul hfd_m).congr (fun t _ => heq t)
    have hsum := continuousOn_finsetSum (s := Finset.univ)
      (f := fun m : Fin d => fun t : ℝ => (Φ' ξ₀ t (Pi.single m 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m)
      (fun m _ => (hcomp_cont m).smul
        (continuousOn_const (c := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m)))
    exact hsum.congr (fun t _ => hclm_eq t)
  have hhas : HasFDerivAt (fun ξ => ∫ t, Φ ξ t ∂μ) (∫ t, Φ' ξ₀ t ∂μ) ξ₀ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball ξ₀ r)
      (bound := fun _ => (‖ξ₀ j‖ + r) * max Md 0 + max Mg 0)
      (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with ξ hξ
      have hcont : ContinuousOn (Φ ξ) (Set.Ioc 0 1) := by
        have h1 : ContinuousOn (fun t : ℝ => g (Function.update ξ j ((t : ℂ) * ξ j))) (Set.Ioc 0 1) :=
          hg.continuousOn.comp (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
            (fun t ht => hK_sub ξ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hξ)) t (Set.Ioc_subset_Icc_self ht))
        exact h1.mul continuousOn_const
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · have hcont : ContinuousOn (Φ ξ₀) (Set.Icc 0 1) := by
        have h1 : ContinuousOn (fun t : ℝ => g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j))) (Set.Icc 0 1) :=
          hg.continuousOn.comp (hφ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
            (fun t ht => hK_sub ξ₀ (mem_closedBall_self (by positivity)) t ht)
        exact h1.mul continuousOn_const
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact (hΦ'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ξ hξ => ?_
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have hmemK : updCLM t ξ ∈ K := by
        rw [hupd_apply]
        exact ⟨(ξ, t), ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hξ), htIcc⟩, rfl⟩
      have hξj_le : ‖ξ j‖ ≤ ‖ξ₀ j‖ + r := by
        have h1 : ‖ξ j - ξ₀ j‖ ≤ r := le_trans (norm_le_pi_norm (ξ - ξ₀) j) (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hξ))
        have h2 : ‖ξ j‖ ≤ ‖ξ₀ j‖ + ‖ξ j - ξ₀ j‖ := by
          simpa [add_sub_cancel] using norm_add_le (ξ₀ j) (ξ j - ξ₀ j)
        linarith
      dsimp [Φ']
      calc
        ‖ξ j • ((fderiv ℂ g (updCLM t ξ)).comp (updCLM t)) +
            g (updCLM t ξ) • ContinuousLinearMap.proj (R := ℂ) j‖
            ≤ ‖ξ j • ((fderiv ℂ g (updCLM t ξ)).comp (updCLM t))‖ +
              ‖g (updCLM t ξ) • ContinuousLinearMap.proj (R := ℂ) j‖ := norm_add_le _ _
        _ ≤ ‖ξ j‖ * (‖fderiv ℂ g (updCLM t ξ)‖ * ‖updCLM t‖) +
            ‖g (updCLM t ξ)‖ * ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j‖ := by
              rw [norm_smul, norm_smul]
              exact add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)) le_rfl
        _ ≤ (‖ξ₀ j‖ + r) * (max Md 0 * 1) + max Mg 0 * 1 := by
              have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using norm_le_pi_norm v j)
              have h1 : ‖fderiv ℂ g (updCLM t ξ)‖ ≤ max Md 0 := le_trans (hMd _ hmemK) (le_max_left _ _)
              have h2 : ‖g (updCLM t ξ)‖ ≤ max Mg 0 := le_trans (hMg _ hmemK) (le_max_left _ _)
              have h3 : ‖updCLM t‖ ≤ 1 := hupd_op t htIcc
              have hMd0 : 0 ≤ max Md 0 := le_max_right _ _
              have hMg0 : 0 ≤ max Mg 0 := le_max_right _ _
              have hA : ‖fderiv ℂ g (updCLM t ξ)‖ * ‖updCLM t‖ ≤ max Md 0 * 1 :=
                mul_le_mul h1 h3 (norm_nonneg _) hMd0
              have hB : ‖ξ j‖ * (‖fderiv ℂ g (updCLM t ξ)‖ * ‖updCLM t‖) ≤ (‖ξ₀ j‖ + r) * (max Md 0 * 1) :=
                mul_le_mul hξj_le hA (by positivity) (by positivity)
              have hC : ‖g (updCLM t ξ)‖ * ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j‖ ≤ max Mg 0 * 1 :=
                mul_le_mul h2 hproj (norm_nonneg _) hMg0
              exact add_le_add hB hC
        _ = (‖ξ₀ j‖ + r) * max Md 0 + max Mg 0 := by ring
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ξ hξ => ?_
      have hmemU : updCLM t ξ ∈ stripD d := by
        rw [hupd_apply]
        exact hK_sub ξ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hξ)) t (Set.Ioc_subset_Icc_self ht)
      have hg_at := (hg.differentiableAt ((isOpen_stripD d).mem_nhds hmemU)).hasFDerivAt
      have hcomp := hg_at.comp ξ (updCLM t).hasFDerivAt
      have hproj : HasFDerivAt (fun ζ : Fin d → ℂ => ζ j)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j) ξ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).hasFDerivAt (x := ξ)
      have hmul := hcomp.mul hproj
      have hfun_eq : (g ∘ ⇑(updCLM t) * fun ζ : Fin d → ℂ => ζ j) = (fun ζ => Φ ζ t) :=
        funext fun ζ => by simp [Φ, hupd_apply]
      rw [hfun_eq] at hmul
      convert hmul using 1
      ext v; simp [Φ', smul_eq_mul, add_comm]
  have hseg_eq : segInt j g = fun ξ => ∫ t, Φ ξ t ∂μ := by
    ext ξ; unfold segInt; rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hseg_eq]
  have hdiff_at : DifferentiableAt ℂ (fun ξ => ∫ t, Φ ξ t ∂μ) ξ₀ := hhas.differentiableAt
  have hfd_eq : fderiv ℂ (fun ξ => ∫ t, Φ ξ t ∂μ) ξ₀ = ∫ t, Φ' ξ₀ t ∂μ := hhas.fderiv
  have hΦ'_int : Integrable (Φ' ξ₀) μ :=
    hΦ'_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine ⟨hdiff_at, ?_, ?_⟩
  · -- Part 2: `∂_j (segInt j g) ξ₀ = g ξ₀` via 1D FTC on `t ↦ t * g(update ξ₀ j (t * ξ₀ j))`!
    rw [hfd_eq]
    have heval := ContinuousLinearMap.integral_apply hΦ'_int (Pi.single j (1 : ℂ))
    rw [heval, ← intervalIntegral.integral_of_le zero_le_one]
    have hintegrand : ∀ t : ℝ, Φ' ξ₀ t (Pi.single j 1) =
        (t : ℂ) * (fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) (Pi.single j 1) * ξ₀ j) +
        g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) := by
      intro t
      have h1 : updCLM t (Pi.single j 1) = (t : ℂ) • Pi.single j (1 : ℂ) := by
        ext i; by_cases h : i = j
        · subst h; simp [updCLM]
        · simp [updCLM, h]
      dsimp only [Φ']
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          h1, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
          hupd_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hintegrand]
    let ψ : ℝ → ℂ := fun t => (t : ℂ) * g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j))
    have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt ψ ((t : ℂ) * (fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) (Pi.single j 1) * ξ₀ j) +
          g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j))) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmemU : Function.update ξ₀ j ((t : ℂ) * ξ₀ j) ∈ stripD d :=
        hK_sub ξ₀ (mem_closedBall_self (by positivity)) t ht
      have hg_at := (hg.differentiableAt ((isOpen_stripD d).mem_nhds hmemU)).hasFDerivAt.restrictScalars ℝ
      have hpath : HasDerivAt (fun s : ℝ => Function.update ξ₀ j ((s : ℂ) * ξ₀ j))
          (ξ₀ j • Pi.single j (1 : ℂ)) t := by
        have h1 := (hasDerivAt_coordSlice ξ₀ j ((t : ℂ) * ξ₀ j)).hasFDerivAt.restrictScalars ℝ
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * ξ₀ j) (ξ₀ j) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ξ₀ j)
        have h3 := h1.comp_hasDerivAt t h2
        simpa [Function.comp_def, coordSlice] using h3
      have hcomp : HasDerivAt (fun s : ℝ => g (Function.update ξ₀ j ((s : ℂ) * ξ₀ j)))
          (fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) (Pi.single j 1) * ξ₀ j) t := by
        have h1 := hg_at.comp_hasDerivAt t hpath
        have hval : (fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j))).restrictScalars ℝ
            (ξ₀ j • Pi.single j (1 : ℂ)) =
            fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) (Pi.single j 1) * ξ₀ j := by
          change fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) (ξ₀ j • Pi.single j (1 : ℂ)) = _
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [hval] at h1
        simpa [Function.comp_def] using h1
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hmul := hid.mul hcomp
      convert hmul using 1
      ring
    have hint_ψ : IntervalIntegrable (fun t : ℝ =>
        (t : ℂ) * (fderiv ℂ g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j)) (Pi.single j 1) * ξ₀ j) +
        g (Function.update ξ₀ j ((t : ℂ) * ξ₀ j))) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t => Φ' ξ₀ t (Pi.single j 1)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).integrable_comp hΦ'_int
      simpa only [hintegrand] using h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hint_ψ
    simpa [ψ] using hftc
  · -- Part 3: `∂_k (segInt j g) ξ₀ = segInt j (∂_k g) ξ₀` for `k ≠ j`!
    intro k hkj
    rw [hfd_eq]
    have heval := ContinuousLinearMap.integral_apply hΦ'_int (Pi.single k (1 : ℂ))
    rw [heval, ← intervalIntegral.integral_of_le zero_le_one]
    unfold segInt
    apply intervalIntegral.integral_congr
    intro t _
    have h1 : updCLM t (Pi.single k 1) = Pi.single k (1 : ℂ) := by
      ext i; by_cases h : i = j
      · subst h; simp [updCLM, Pi.single_eq_of_ne (Ne.symm hkj)]
      · simp [updCLM, h]
    dsimp only [Φ']
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        h1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        hupd_apply, Pi.single_eq_of_ne (Ne.symm hkj), smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_comm]

/-- L-path integral identity for any 1D holomorphic function on `stripHalf`:
`∫ t in 0..1, f (t * z) * z = ∫ x in 0..z.re, f x + i * ∫ y in 0..z.im, f (z.re + i y)`. -/
lemma segInt_1d_eq_Lpath {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f stripHalf)
    {z : ℂ} (hz : z ∈ stripHalf) :
    (∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * z) =
      (∫ x in (0 : ℝ)..z.re, f (x : ℂ)) +
      Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩ := by
  -- Use `DifferentiableOn.isConservativeOn` (or direct 1D FTC on `s ↦ ∫_0^s f` vs L-path)!
  -- Even faster: let `G (w : ℂ) := ∫ t in 0..1, f (t * w) * w`.
  -- By `hasFDerivAt_segInt_of_holo` for `d = 1`, `HasDerivAt G (f w) w` for all `w ∈ stripHalf`!
  let g1 : (Fin 1 → ℂ) → ℂ := fun ξ => f (ξ 0)
  have hg1 : DifferentiableOn ℂ g1 (stripD 1) := by
    intro ξ hξ
    have h1 := hf.differentiableAt (isOpen_stripHalf.mem_nhds (hξ 0))
    exact (h1.comp ξ (differentiableAt_apply 0 ξ)).differentiableWithinAt
  have hG_deriv : ∀ w ∈ stripHalf,
      HasDerivAt (fun u : ℂ => ∫ t in (0 : ℝ)..1, f ((t : ℂ) * u) * u) (f w) w := by
    intro w hw
    have hw1 : (fun _ : Fin 1 => w) ∈ stripD 1 := fun _ => hw
    obtain ⟨hd, hval, _⟩ := hasFDerivAt_segInt_of_holo (0 : Fin 1) hg1 hw1
    have hcomp : HasDerivAt (fun u : ℂ => segInt (0 : Fin 1) g1 (fun _ => u))
        (fderiv ℂ (segInt (0 : Fin 1) g1) (fun _ => w) (Pi.single 0 1)) w := by
      have h1 := hd.hasFDerivAt
      have h2 : HasDerivAt (fun u : ℂ => (fun _ : Fin 1 => u)) (Pi.single (0 : Fin 1) 1) w := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have hpi : HasFDerivAt (fun u : ℂ => fun _ : Fin 1 => u)
            (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) w := by
          rw [hasFDerivAt_pi]; intro i; exact hasFDerivAt_id (𝕜 := ℂ) w
        convert hpi using 1
        apply ContinuousLinearMap.ext; intro x; ext i; fin_cases i; simp [ContinuousLinearMap.smulRight_apply]
      exact h1.comp_hasDerivAt w h2
    have heq_fn : (fun u : ℂ => segInt (0 : Fin 1) g1 (fun _ => u)) =
        (fun u : ℂ => ∫ t in (0 : ℝ)..1, f ((t : ℂ) * u) * u) := by
      ext u; simp [segInt, g1]
    rw [heq_fn, hval] at hcomp
    exact hcomp
  let G : ℂ → ℂ := fun u => ∫ t in (0 : ℝ)..1, f ((t : ℂ) * u) * u
  have hG0 : G 0 = 0 := by simp [G]
  -- Apply 1D FTC along the real segment `x ∈ [0, z.re]` and vertical segment `y ∈ [0, z.im]`!
  have hreal_ftc : ∫ x in (0 : ℝ)..z.re, f (x : ℂ) = G (z.re : ℂ) - G 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => G (x : ℂ)) (f' := fun x : ℝ => f (x : ℂ)) (a := (0 : ℝ)) (b := z.re)
      (fun x _ => by
        have hx : (x : ℂ) ∈ stripHalf := by simp [stripHalf]
        have h1 := (hG_deriv (x : ℂ) hx).hasFDerivAt.restrictScalars ℝ
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        simpa [G, Function.comp_def, smul_eq_mul] using h1.comp_hasDerivAt x h2)
      ((hf.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x _ => by simp [stripHalf])).intervalIntegrable)
    simpa using hftc
  have hvert_ftc : Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩ = G z - G (z.re : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => G ⟨z.re, y⟩)
      (f' := fun y : ℝ => Complex.I * f ⟨z.re, y⟩) (a := (0 : ℝ)) (b := z.im)
      (fun y hy => by
        have hy_sh : (⟨z.re, y⟩ : ℂ) ∈ stripHalf := by
          have hy_le : |y| ≤ |z.im| := by
            rcases le_or_gt 0 z.im with hz0 | hz0
            · rw [Set.uIcc_of_le hz0] at hy
              rw [abs_of_nonneg hy.1, abs_of_nonneg hz0]; exact hy.2
            · rw [Set.uIcc_of_ge (le_of_lt hz0)] at hy
              rw [abs_of_nonpos hy.2, abs_of_neg hz0]; linarith [hy.1]
          have hzim : |z.im| < 1 / 2 := hz
          exact lt_of_le_of_lt hy_le hzim
        have h1 := (hG_deriv ⟨z.re, y⟩ hy_sh).hasFDerivAt.restrictScalars ℝ
        have hpath : HasDerivAt (fun s : ℝ => (⟨z.re, s⟩ : ℂ)) Complex.I y := by
          have heq : (fun s : ℝ => (⟨z.re, s⟩ : ℂ)) = fun s : ℝ => (z.re : ℂ) + (s : ℂ) * Complex.I := by
            ext s; apply Complex.ext <;> simp
          rw [heq]
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
          simpa using (h2.mul_const Complex.I).const_add (z.re : ℂ)
        simpa [G, Function.comp_def, smul_eq_mul, mul_comm] using h1.comp_hasDerivAt y hpath)
      (by
        have hcont : ContinuousOn (fun y : ℝ => Complex.I * f ⟨z.re, y⟩) (Set.uIcc 0 z.im) := by
          have hp : Continuous (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) := by
            have heq : (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) = fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I := by
              ext y; apply Complex.ext <;> simp
            rw [heq]; fun_prop
          exact continuousOn_const.mul (hf.continuousOn.comp hp.continuousOn (fun y hy => by
            have hy_le : |y| ≤ |z.im| := by
              rcases le_or_gt 0 z.im with hz0 | hz0
              · rw [Set.uIcc_of_le hz0] at hy
                rw [abs_of_nonneg hy.1, abs_of_nonneg hz0]; exact hy.2
              · rw [Set.uIcc_of_ge (le_of_lt hz0)] at hy
                rw [abs_of_nonpos hy.2, abs_of_neg hz0]; linarith [hy.1]
            exact lt_of_le_of_lt hy_le hz))
        exact hcont.intervalIntegrable)
    have h0 : (⟨z.re, 0⟩ : ℂ) = (z.re : ℂ) := by apply Complex.ext <;> simp
    have h1 : (⟨z.re, z.im⟩ : ℂ) = z := by apply Complex.ext <;> simp
    rw [h0, h1] at hftc
    exact hftc
  have hsum : (∫ x in (0 : ℝ)..z.re, f (x : ℂ)) + Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩ = G z := by
    rw [hreal_ftc, hvert_ftc, hG0]; ring
  exact hsum.symm

/-- Bounded-coordinate integral estimate: if `|Re(ξ j)| ≤ R`, `|(ξ j).im| < 1/2`, and
`‖g (update ξ j (t * ξ j))‖ ≤ M` for `t ∈ [0, 1]`, then `‖segInt j g ξ‖ ≤ (R + 1/2) * M`. -/
lemma norm_segInt_bounded {d : ℕ} (j : Fin d) {g : (Fin d → ℂ) → ℂ} {ξ : Fin d → ℂ}
    {R M : ℝ} (hM : 0 ≤ M) (hre : |(ξ j).re| ≤ R) (him : |(ξ j).im| < 1 / 2)
    (hcont : ContinuousOn (fun t : ℝ => g (Function.update ξ j ((t : ℂ) * ξ j))) (Set.Icc 0 1))
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g (Function.update ξ j ((t : ℂ) * ξ j))‖ ≤ M) :
    ‖segInt j g ξ‖ ≤ (R + 1 / 2) * M := by
  unfold segInt
  have hξj : ‖ξ j‖ ≤ R + 1 / 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (ξ j)
    linarith
  calc
    ‖∫ t in (0 : ℝ)..1, g (Function.update ξ j ((t : ℂ) * ξ j)) * ξ j‖
        ≤ ∫ t in (0 : ℝ)..1, ‖g (Function.update ξ j ((t : ℂ) * ξ j)) * ξ j‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, (R + 1 / 2) * M := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact (continuous_norm.comp_continuousOn (hcont.mul continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
          · exact intervalIntegrable_const
          · intro t ht
            rw [norm_mul]
            calc ‖g (Function.update ξ j ((t : ℂ) * ξ j))‖ * ‖ξ j‖
                ≤ M * (R + 1 / 2) := mul_le_mul (hbd t ht) hξj (norm_nonneg _) hM
              _ = (R + 1 / 2) * M := mul_comm _ _
    _ = (R + 1 / 2) * M := by simp

/-- Unbounded-coordinate exponentially weighted integral estimate (from L-path equivalence):
if `g` is holomorphic on `stripD d` and `e^{-α|Re(η j)|} ‖g η‖ ≤ M` along the L-path in
coordinate `j`, then `e^{-α|Re(ξ j)|} ‖segInt j g ξ‖ ≤ 11 * M` (in fact `≤ (1/α + 1/2) * M`). -/
lemma norm_segInt_exp_weighted {d : ℕ} (j : Fin d) {g : (Fin d → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (stripD d)) {ξ : Fin d → ℂ} (hξ : ξ ∈ stripD d)
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ w ∈ stripHalf, ‖g (Function.update ξ j w)‖ ≤ M * Real.exp (alphaWeight * |w.re|)) :
    Real.exp (-alphaWeight * |(ξ j).re|) * ‖segInt j g ξ‖ ≤ 11 * M := by
  let f : ℂ → ℂ := fun w => g (Function.update ξ j w)
  have hf : DifferentiableOn ℂ f stripHalf := by
    intro w hw
    have hw_d : Function.update ξ j w ∈ stripD d := by
      intro i; by_cases h : i = j
      · subst h; rw [Function.update_self]; exact hw
      · rw [Function.update_of_ne h]; exact hξ i
    exact ((hg.differentiableAt ((isOpen_stripD d).mem_nhds hw_d)).comp w
      (hasDerivAt_coordSlice ξ j w).differentiableAt).differentiableWithinAt
  have hlpath : segInt j g ξ =
      (∫ x in (0 : ℝ)..(ξ j).re, f (x : ℂ)) +
      Complex.I * ∫ y in (0 : ℝ)..(ξ j).im, f ⟨(ξ j).re, y⟩ :=
    segInt_1d_eq_Lpath hf (hξ j)
  -- Bound the real-axis integral by `(1/α) * M * e^{α|(ξ j).re|}`:
  have hreal_bd : ‖∫ x in (0 : ℝ)..(ξ j).re, f (x : ℂ)‖ ≤
      (1 / alphaWeight) * M * Real.exp (alphaWeight * |(ξ j).re|) := by
    have hα : 0 < alphaWeight := by unfold alphaWeight; norm_num
    rcases le_or_gt 0 (ξ j).re with hx | hx
    · rw [abs_of_nonneg hx]
      calc
        ‖∫ x in (0 : ℝ)..(ξ j).re, f (x : ℂ)‖
            ≤ ∫ x in (0 : ℝ)..(ξ j).re, ‖f (x : ℂ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ x in (0 : ℝ)..(ξ j).re, M * Real.exp (alphaWeight * x) := by
              apply intervalIntegral.integral_mono_on hx
              · exact (continuous_norm.comp_continuousOn
                  (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
                    (fun x _ => by simp [stripHalf]))).intervalIntegrable_of_Icc hx
              · exact (by fun_prop : Continuous (fun x => M * Real.exp (alphaWeight * x))).intervalIntegrable _ _
              · intro x hxI
                have := hbd (x : ℂ) (by simp [stripHalf])
                simpa [f, abs_of_nonneg hxI.1] using this
        _ = M * ((Real.exp (alphaWeight * (ξ j).re) - 1) / alphaWeight) := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun x : ℝ => Real.exp (alphaWeight * x) / alphaWeight)
                (f' := fun x : ℝ => Real.exp (alphaWeight * x))
                (a := 0) (b := (ξ j).re)
                (fun x _ => by
                  have h1 : HasDerivAt (fun s : ℝ => alphaWeight * s) alphaWeight x := by
                    simpa using (hasDerivAt_id x).const_mul alphaWeight
                  have h2 := (Real.hasDerivAt_exp (alphaWeight * x)).comp x h1
                  have h3 := h2.div_const alphaWeight
                  simpa [Function.comp_def, mul_div_cancel_right₀ _ (ne_of_gt hα)] using h3)
                ((by fun_prop : Continuous (fun x => Real.exp (alphaWeight * x))).intervalIntegrable 0 (ξ j).re)
              simpa [sub_div] using hftc
        _ ≤ (1 / alphaWeight) * M * Real.exp (alphaWeight * (ξ j).re) := by
              have h1 : (Real.exp (alphaWeight * (ξ j).re) - 1) / alphaWeight ≤
                  Real.exp (alphaWeight * (ξ j).re) / alphaWeight :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hα)
              calc M * ((Real.exp (alphaWeight * (ξ j).re) - 1) / alphaWeight)
                  ≤ M * (Real.exp (alphaWeight * (ξ j).re) / alphaWeight) :=
                    mul_le_mul_of_nonneg_left h1 hM
                _ = (1 / alphaWeight) * M * Real.exp (alphaWeight * (ξ j).re) := by ring
    · rw [abs_of_neg hx, intervalIntegral.integral_symm, norm_neg]
      have hle : (ξ j).re ≤ 0 := le_of_lt hx
      calc
        ‖∫ x in (ξ j).re..(0 : ℝ), f (x : ℂ)‖
            ≤ ∫ x in (ξ j).re..(0 : ℝ), ‖f (x : ℂ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ x in (ξ j).re..(0 : ℝ), M * Real.exp (-alphaWeight * x) := by
              apply intervalIntegral.integral_mono_on hle
              · exact (continuous_norm.comp_continuousOn
                  (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
                    (fun x _ => by simp [stripHalf]))).intervalIntegrable_of_Icc hle
              · exact (by fun_prop : Continuous (fun x => M * Real.exp (-alphaWeight * x))).intervalIntegrable _ _
              · intro x hxI
                have := hbd (x : ℂ) (by simp [stripHalf])
                simpa [f, abs_of_nonpos hxI.2, mul_neg, neg_mul] using this
        _ = M * ((Real.exp (alphaWeight * -(ξ j).re) - 1) / alphaWeight) := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun x : ℝ => -(Real.exp (-alphaWeight * x) / alphaWeight))
                (f' := fun x : ℝ => Real.exp (-alphaWeight * x))
                (a := (ξ j).re) (b := 0)
                (fun x _ => by
                  have h1 : HasDerivAt (fun s : ℝ => -alphaWeight * s) (-alphaWeight) x := by
                    simpa using (hasDerivAt_id x).const_mul (-alphaWeight)
                  have h2 := (Real.hasDerivAt_exp (-alphaWeight * x)).comp x h1
                  have h3 := (h2.div_const alphaWeight).neg
                  have hval : -(Real.exp (-alphaWeight * x) * -alphaWeight / alphaWeight) = Real.exp (-alphaWeight * x) := by
                    field_simp [ne_of_gt hα]
                  rw [hval] at h3
                  have hfn : (-fun s : ℝ => (Real.exp ∘ HMul.hMul (-alphaWeight)) s / alphaWeight) =
                      fun s : ℝ => -(Real.exp (-(alphaWeight * s)) / alphaWeight) := by
                    funext s; simp [neg_mul]
                  rw [hfn] at h3
                  simpa [neg_mul] using h3)
                ((by fun_prop : Continuous (fun x => Real.exp (-alphaWeight * x))).intervalIntegrable (ξ j).re 0)
              rw [hftc]; simp [mul_neg, neg_mul, sub_div]; ring
        _ ≤ (1 / alphaWeight) * M * Real.exp (alphaWeight * -(ξ j).re) := by
              have h1 : (Real.exp (alphaWeight * -(ξ j).re) - 1) / alphaWeight ≤
                  Real.exp (alphaWeight * -(ξ j).re) / alphaWeight :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hα)
              calc M * ((Real.exp (alphaWeight * -(ξ j).re) - 1) / alphaWeight)
                  ≤ M * (Real.exp (alphaWeight * -(ξ j).re) / alphaWeight) :=
                    mul_le_mul_of_nonneg_left h1 hM
                _ = (1 / alphaWeight) * M * Real.exp (alphaWeight * -(ξ j).re) := by ring
  -- Bound the vertical integral by `(1/2) * M * e^{α|(ξ j).re|}`:
  have hvert_bd : ‖Complex.I * ∫ y in (0 : ℝ)..(ξ j).im, f ⟨(ξ j).re, y⟩‖ ≤
      (1 / 2 : ℝ) * M * Real.exp (alphaWeight * |(ξ j).re|) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hmem_v : ∀ y ∈ Set.uIcc (0 : ℝ) (ξ j).im, (⟨(ξ j).re, y⟩ : ℂ) ∈ stripHalf := by
      intro y hy
      have hy_le : |y| ≤ |(ξ j).im| := by
        rcases le_or_gt 0 (ξ j).im with h0 | h0
        · rw [Set.uIcc_of_le h0] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg h0]; exact hy.2
        · rw [Set.uIcc_of_ge (le_of_lt h0)] at hy; rw [abs_of_nonpos hy.2, abs_of_neg h0]; linarith [hy.1]
      exact lt_of_le_of_lt hy_le (hξ j)
    have hbd_y : ∀ y ∈ Set.uIcc (0 : ℝ) (ξ j).im,
        ‖f ⟨(ξ j).re, y⟩‖ ≤ M * Real.exp (alphaWeight * |(ξ j).re|) := fun y hy => hbd _ (hmem_v y hy)
    have hint_le : ‖∫ y in (0 : ℝ)..(ξ j).im, f ⟨(ξ j).re, y⟩‖ ≤
        M * Real.exp (alphaWeight * |(ξ j).re|) * |(ξ j).im - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => hbd_y y (Set.uIoc_subset_uIcc hy))
    have him : |(ξ j).im| < 1 / 2 := hξ j
    have hnn : 0 ≤ M * Real.exp (alphaWeight * |(ξ j).re|) := by positivity
    rw [sub_zero] at hint_le
    calc
      ‖∫ y in (0 : ℝ)..(ξ j).im, f ⟨(ξ j).re, y⟩‖
          ≤ M * Real.exp (alphaWeight * |(ξ j).re|) * |(ξ j).im| := hint_le
      _ ≤ M * Real.exp (alphaWeight * |(ξ j).re|) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (le_of_lt him) hnn
      _ = (1 / 2 : ℝ) * M * Real.exp (alphaWeight * |(ξ j).re|) := by ring
  have hcomb : ‖segInt j g ξ‖ ≤ 11 * M * Real.exp (alphaWeight * |(ξ j).re|) := by
    rw [hlpath]
    have htri := norm_add_le (∫ x in (0 : ℝ)..(ξ j).re, f (x : ℂ))
      (Complex.I * ∫ y in (0 : ℝ)..(ξ j).im, f ⟨(ξ j).re, y⟩)
    have h11 : 1 / alphaWeight + 1 / 2 ≤ (11 : ℝ) := by unfold alphaWeight; norm_num
    have hnn : 0 ≤ M * Real.exp (alphaWeight * |(ξ j).re|) := by positivity
    calc
      ‖(∫ x in (0 : ℝ)..(ξ j).re, f (x : ℂ)) + Complex.I * ∫ y in (0 : ℝ)..(ξ j).im, f ⟨(ξ j).re, y⟩‖
          ≤ (1 / alphaWeight) * M * Real.exp (alphaWeight * |(ξ j).re|) +
            (1 / 2 : ℝ) * M * Real.exp (alphaWeight * |(ξ j).re|) := le_trans htri (add_le_add hreal_bd hvert_bd)
      _ = (1 / alphaWeight + 1 / 2) * (M * Real.exp (alphaWeight * |(ξ j).re|)) := by ring
      _ ≤ 11 * (M * Real.exp (alphaWeight * |(ξ j).re|)) := mul_le_mul_of_nonneg_right h11 hnn
      _ = 11 * M * Real.exp (alphaWeight * |(ξ j).re|) := by ring
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-alphaWeight * |(ξ j).re|)))
  have hcancel : Real.exp (-alphaWeight * |(ξ j).re|) * (11 * M * Real.exp (alphaWeight * |(ξ j).re|)) = 11 * M := by
    have : Real.exp (-alphaWeight * |(ξ j).re|) * Real.exp (alphaWeight * |(ξ j).re|) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-alphaWeight * |(ξ j).re|) * (11 * M * Real.exp (alphaWeight * |(ξ j).re|))
          = 11 * M * (Real.exp (-alphaWeight * |(ξ j).re|) * Real.exp (alphaWeight * |(ξ j).re|)) := by ring
      _ = 11 * M := by rw [this, mul_one]
  exact hmul.trans_eq hcancel

end BKFTorus.Proofs
