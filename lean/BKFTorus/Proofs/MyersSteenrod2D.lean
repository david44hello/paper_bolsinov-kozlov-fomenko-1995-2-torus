module

/-
BKFTorus/Proofs/MyersSteenrod2D.lean — Self-contained proof of the 2D Myers--Steenrod theorem
for `C²` conformal torus metrics `(ℝ²/Γ, Λ|dz|²)`: every metric-space isometry
`TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂` is induced by a `C¹` Riemannian isometry
`C1RiemannianIsometry Γ Λ₁.toFun Λ₂.toFun`.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.TorusMetric
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate ContDiff Classical
open Set Filter Topology Metric MeasureTheory BKFTorus

private def stepIter (step : ℕ → ℂ → ℂ) (init : ℂ) : ℕ → ℂ
  | 0 => init
  | n + 1 => step n (stepIter step init n)

@[simp] private lemma stepIter_zero (step : ℕ → ℂ → ℂ) (init : ℂ) :
    stepIter step init 0 = init := rfl

@[simp] private lemma stepIter_succ (step : ℕ → ℂ → ℂ) (init : ℂ) (n : ℕ) :
    stepIter step init (n + 1) = step n (stepIter step init n) := rfl

private lemma continuous_mk_re (y : ℝ) : Continuous (fun t : ℝ => (⟨t, y⟩ : ℂ)) := by
  have heq : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
    ext t; apply Complex.ext <;> simp
  rw [heq]
  exact Complex.continuous_ofReal.add continuous_const

private lemma continuous_mk_im (x : ℝ) : Continuous (fun s : ℝ => (⟨x, s⟩ : ℂ)) := by
  have heq : (fun s : ℝ => (⟨x, s⟩ : ℂ)) = fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I := by
    ext s; apply Complex.ext <;> simp
  rw [heq]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-! ### Section 1: Shortest lattice vector, `√Λ` Lipschitz bound, and `O(h²)` local scaling -/

private lemma exists_min_lattice_norm (Γ : Lattice2D) :
    ∃ r_min : ℝ, 0 < r_min ∧ ∀ γ : ℂ, Γ.mem γ → γ ≠ 0 → r_min ≤ ‖γ‖ := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  let A : ℝ := (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) / |Γ.det|
  have hApos : 0 < A := by
    apply div_pos _ (abs_pos.mpr hd)
    by_contra hle
    push Not at hle
    have h1 : Γ.e1.re = 0 := abs_nonpos_iff.mp (by
      linarith [abs_nonneg Γ.e1.im, abs_nonneg Γ.e2.re, abs_nonneg Γ.e2.im])
    have h2 : Γ.e1.im = 0 := abs_nonpos_iff.mp (by
      linarith [abs_nonneg Γ.e1.re, abs_nonneg Γ.e2.re, abs_nonneg Γ.e2.im])
    exact hd (by simp [Lattice2D.det, h1, h2])
  have hcoord_le : ∀ w : ℂ, ∀ i : Fin 2, |Γ.coordInv w i| ≤ A * ‖w‖ := by
    intro w i
    have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    fin_cases i
    · change |(w.re * Γ.e2.im - w.im * Γ.e2.re) / Γ.det| ≤ A * ‖w‖
      rw [abs_div]
      have hnum : |w.re * Γ.e2.im - w.im * Γ.e2.re| ≤
          (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
        calc |w.re * Γ.e2.im - w.im * Γ.e2.re|
            ≤ |w.re * Γ.e2.im| + |w.im * Γ.e2.re| := abs_sub _ _
          _ = |w.re| * |Γ.e2.im| + |w.im| * |Γ.e2.re| := by simp [abs_mul]
          _ ≤ ‖w‖ * |Γ.e2.im| + ‖w‖ * |Γ.e2.re| := by gcongr
          _ ≤ (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
              nlinarith [abs_nonneg Γ.e1.re, abs_nonneg Γ.e1.im, norm_nonneg w]
      calc |w.re * Γ.e2.im - w.im * Γ.e2.re| / |Γ.det|
          ≤ ((|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖) / |Γ.det| := by gcongr
        _ = A * ‖w‖ := by ring
    · change |(Γ.e1.re * w.im - Γ.e1.im * w.re) / Γ.det| ≤ A * ‖w‖
      rw [abs_div]
      have hnum : |Γ.e1.re * w.im - Γ.e1.im * w.re| ≤
          (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
        calc |Γ.e1.re * w.im - Γ.e1.im * w.re|
            ≤ |Γ.e1.re * w.im| + |Γ.e1.im * w.re| := abs_sub _ _
          _ = |Γ.e1.re| * |w.im| + |Γ.e1.im| * |w.re| := by simp [abs_mul]
          _ ≤ |Γ.e1.re| * ‖w‖ + |Γ.e1.im| * ‖w‖ := by gcongr
          _ ≤ (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
              nlinarith [abs_nonneg Γ.e2.re, abs_nonneg Γ.e2.im, norm_nonneg w]
      calc |Γ.e1.re * w.im - Γ.e1.im * w.re| / |Γ.det|
          ≤ ((|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖) / |Γ.det| := by gcongr
        _ = A * ‖w‖ := by ring
  refine ⟨1 / A, by positivity, fun γ hmem hne => ?_⟩
  rcases hmem with ⟨m, n, rfl⟩
  have hinv : Γ.coordInv ((m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) = ![(m : ℝ), (n : ℝ)] := by
    have h1 : Γ.coordMap ![(m : ℝ), (n : ℝ)] = (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := by
      simp [Lattice2D.coordMap]
    rw [← h1, Γ.coordInv_coordMap]
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by simp [h.1, h.2])
  have hone : (1 : ℝ) ≤ A * ‖(m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2‖ := by
    rcases hmn with hm | hn
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      calc (1 : ℝ) ≤ |(m : ℝ)| := hm1
        _ = |Γ.coordInv ((m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) 0| := by rw [hinv]; simp
        _ ≤ A * ‖(m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2‖ := hcoord_le _ 0
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      calc (1 : ℝ) ≤ |(n : ℝ)| := hn1
        _ = |Γ.coordInv ((m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) 1| := by rw [hinv]; simp
        _ ≤ A * ‖(m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2‖ := hcoord_le _ 1
  exact (div_le_iff₀' hApos).mpr hone

private lemma torus_eq_iff_sub_mem {Γ : Lattice2D} {z w : ℂ} :
    (z : Γ.Torus) = (w : Γ.Torus) ↔ Γ.mem (z - w) := by
  constructor
  · intro h
    have hq : (-w + z : ℂ) ∈ Γ.addSubgroup := QuotientAddGroup.eq.mp h.symm
    have heq : z - w = -w + z := by abel
    rw [heq]
    exact hq
  · intro h
    apply (QuotientAddGroup.eq.mpr ?_).symm
    show -w + z ∈ Γ.addSubgroup
    have heq : -w + z = z - w := by abel
    rw [heq]
    exact h

private lemma sqrt_conformal_lipschitz {Γ : Lattice2D} (Λ : ConformalFactor Γ)
    (hΛ : ContDiff ℝ 1 Λ.toFun) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z w : ℂ, |Real.sqrt (Λ w) - Real.sqrt (Λ z)| ≤ L * ‖w - z‖ := by
  let f : ℂ → ℝ := fun z => Real.sqrt (Λ z)
  have hf_c1 : ContDiff ℝ 1 f := hΛ.sqrt (fun z => ne_of_gt (Λ.pos z))
  have hf_per : ∀ z : ℂ, ∀ m n : ℤ, f (z + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) = f z := by
    intro z m n
    exact congrArg Real.sqrt (Λ.periodic z m n)
  have hf_fderiv_per : ∀ z : ℂ, ∀ m n : ℤ,
      fderiv ℝ f (z + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) = fderiv ℝ f z := by
    intro z m n
    let g : ℂ := (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2
    have heq : (fun w => f (w + g)) = f := by
      ext w
      have h1 : w + g = w + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := by simp [g]; abel
      rw [h1, hf_per]
    have hcomp : fderiv ℝ (fun w => f (w + g)) z = fderiv ℝ f (z + g) :=
      fderiv_comp_add_right g
    rw [heq] at hcomp
    have h1 : z + g = z + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := by simp [g]; abel
    rw [← h1, ← hcomp]
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hcont : ContinuousOn (fun t => ‖fderiv ℝ f (Γ.coordMap t)‖) K :=
    ((hf_c1.continuous_fderiv (by norm_num)).norm.comp Γ.continuous_coordMap).continuousOn
  obtain ⟨tmax, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
  let L : ℝ := ‖fderiv ℝ f (Γ.coordMap tmax)‖
  have hL0 : 0 ≤ L := norm_nonneg _
  have hbound : ∀ z : ℂ, ‖fderiv ℝ f z‖ ≤ L := by
    intro z
    obtain ⟨t, ht, m, n, hz⟩ := Γ.exists_unit_shift z
    rw [hz, hf_fderiv_per]
    exact hmax (fun i _ => ht i)
  refine ⟨L, hL0, fun z w => ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hf_c1.differentiable (by norm_num)) x)
    (fun x _ => hbound x) convex_univ (Set.mem_univ z) (Set.mem_univ w)
  simpa [f, Real.norm_eq_abs] using hmv

/-- Every `C¹` curve `γ` has Euclidean chord length bounded by its conformal path length divided
by `√m`. -/
private lemma sqrt_mul_norm_sub_le_conformalPathLength {Γ : Lattice2D} (Λ : ConformalFactor Γ)
    {m : ℝ} (hm : ∀ z, m ≤ Λ z) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt m * ‖γ t - γ 0‖ ≤ conformalPathLength Λ γ := by
  have hftc : ∫ s in (0 : ℝ)..t, deriv γ s = γ t - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hγ.differentiable (by norm_num) s).hasDerivAt)
      ((hγ.continuous_deriv le_rfl).intervalIntegrable 0 t)
  have hnorm : ‖γ t - γ 0‖ ≤ ∫ s in (0 : ℝ)..t, ‖deriv γ s‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm ht0
  have hmono_int : ∫ s in (0 : ℝ)..t, ‖deriv γ s‖ ≤ ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ := by
    have hcont : Continuous (fun s => ‖deriv γ s‖) := continuous_norm.comp (hγ.continuous_deriv le_rfl)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)
    have hnonneg : 0 ≤ ∫ s in t..1, ‖deriv γ s‖ :=
      intervalIntegral.integral_nonneg ht1 (fun s _ => norm_nonneg _)
    linarith
  have hlen : Real.sqrt m * ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ ≤ conformalPathLength Λ γ := by
    rw [← intervalIntegral.integral_const_mul]
    unfold conformalPathLength
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (continuous_const.mul (continuous_norm.comp (hγ.continuous_deriv le_rfl))).intervalIntegrable 0 1
    · exact ((Real.continuous_sqrt.comp (Λ.continuous.comp hγ.continuous)).mul
        (continuous_norm.comp (hγ.continuous_deriv le_rfl))).intervalIntegrable 0 1
    · intro s _
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm (γ s))) (norm_nonneg _)
  calc Real.sqrt m * ‖γ t - γ 0‖
      ≤ Real.sqrt m * ∫ s in (0 : ℝ)..t, ‖deriv γ s‖ :=
        mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg m)
    _ ≤ Real.sqrt m * ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ :=
        mul_le_mul_of_nonneg_left hmono_int (Real.sqrt_nonneg m)
    _ ≤ conformalPathLength Λ γ := hlen

/-- If `riemannianDist Γ Λ [z₁] [z₂] < √m * r`, then there is a representative `w₂` of `[z₂]`
within Euclidean distance `< r` of `z₁`. -/
private lemma exists_rep_norm_lt_of_riemannianDist_lt {Γ : Lattice2D} (Λ : ConformalFactor Γ)
    {m : ℝ} (_hm0 : 0 < m) (hm : ∀ z, m ≤ Λ z) {z₁ z₂ : ℂ} {r : ℝ}
    (hd : riemannianDist Γ Λ z₁ z₂ < Real.sqrt m * r) :
    ∃ w₂ : ℂ, (w₂ : Γ.Torus) = (z₂ : Γ.Torus) ∧ ‖w₂ - z₁‖ < r := by
  obtain ⟨L, ⟨γ, hγ, h0, h1, rfl⟩, hL⟩ :=
    exists_lt_of_csInf_lt (riemannianDist_nonempty Λ z₁ z₂) hd
  have hmem0 : Γ.mem (z₁ - γ 0) := torus_eq_iff_sub_mem.mp h0.symm
  rcases hmem0 with ⟨p, q, hpq⟩
  let γ' : ℝ → ℂ := fun t => γ t + (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2
  have hγ' : ContDiff ℝ 1 γ' := (hγ.add contDiff_const).add contDiff_const
  have hγ'0 : γ' 0 = z₁ := by
    change γ 0 + (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 = z₁
    linear_combination -hpq
  have hγ'1 : (γ' 1 : Γ.Torus) = (z₂ : Γ.Torus) := by
    rw [← h1]
    apply torus_eq_iff_sub_mem.mpr
    have heq : γ' 1 - γ 1 = (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 := by
      change γ 1 + (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 - γ 1 = _
      abel
    rw [heq]
    exact ⟨p, q, rfl⟩
  have hlen' : conformalPathLength Λ γ' = conformalPathLength Λ γ :=
    conformalPathLength_shift Λ γ p q
  have hchord : Real.sqrt m * ‖γ' 1 - z₁‖ ≤ conformalPathLength Λ γ' := by
    rw [← hγ'0]
    exact sqrt_mul_norm_sub_le_conformalPathLength Λ hm hγ' zero_le_one le_rfl
  have hlt : Real.sqrt m * ‖γ' 1 - z₁‖ < Real.sqrt m * r := by linarith
  exact ⟨γ' 1, hγ'1, lt_of_mul_lt_mul_left hlt (Real.sqrt_nonneg m)⟩

/-- Uniform `O(h²)` local Euclidean scaling of `riemannianDist` for a `C¹` conformal factor. -/
private lemma riemannianDist_local_scaling {Γ : Lattice2D} (Λ : ConformalFactor Γ)
    (hΛ : ContDiff ℝ 1 Λ.toFun) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ z w : ℂ, ‖w - z‖ ≤ r₀ →
        |riemannianDist Γ Λ z w - Real.sqrt (Λ z) * ‖w - z‖| ≤ C * ‖w - z‖ ^ 2 := by
  obtain ⟨r_min, hr_min, hmin_lat⟩ := exists_min_lattice_norm Γ
  obtain ⟨m, M, hm0, hbounds⟩ := Λ.exists_pos_bounds
  obtain ⟨L, hL0, hLip⟩ := sqrt_conformal_lipschitz Λ hΛ
  let m₁ : ℝ := Real.sqrt m
  let M₁ : ℝ := Real.sqrt M
  have hm₁ : 0 < m₁ := Real.sqrt_pos.mpr hm0
  have hm_le_M : m ≤ M := le_trans (hbounds 0).1 (hbounds 0).2
  have hm₁_le_M₁ : m₁ ≤ M₁ := Real.sqrt_le_sqrt hm_le_M
  have hM₁ : 0 < M₁ := lt_of_lt_of_le hm₁ hm₁_le_M₁
  let K : ℝ := M₁ / m₁ + 1
  have hK1 : 1 ≤ K := by
    have : 0 ≤ M₁ / m₁ := by positivity
    linarith
  have hKpos : 0 < K := by linarith
  let r₀ : ℝ := min (r_min / (2 * (K + 1))) (m₁ / (L * K + 1))
  have hr₀ : 0 < r₀ := by
    apply lt_min
    · positivity
    · positivity
  let C : ℝ := L * K
  have hC0 : 0 ≤ C := by positivity
  refine ⟨r₀, C, hr₀, hC0, fun z w hzw => ?_⟩
  have hR_lt : K * ‖w - z‖ < r_min / 2 := by
    have hr1 : r₀ ≤ r_min / (2 * (K + 1)) := min_le_left _ _
    have h1 : K * ‖w - z‖ ≤ K * r₀ := mul_le_mul_of_nonneg_left hzw (le_of_lt hKpos)
    have h2 : K * (r_min / (2 * (K + 1))) < r_min / 2 := by
      have hK1_pos : 0 < 2 * (K + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hK1_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have h3 : K * r₀ ≤ K * (r_min / (2 * (K + 1))) :=
      mul_le_mul_of_nonneg_left hr1 (le_of_lt hKpos)
    linarith
  have hzw_lt : ‖w - z‖ < r_min / 2 := by
    have : ‖w - z‖ ≤ K * ‖w - z‖ := by nlinarith [norm_nonneg (w - z)]
    linarith
  have hLR_le : L * (K * ‖w - z‖) ≤ Real.sqrt (Λ z) := by
    have hr2 : r₀ ≤ m₁ / (L * K + 1) := min_le_right _ _
    have h1 : (L * K) * ‖w - z‖ ≤ (L * K) * r₀ := mul_le_mul_of_nonneg_left hzw hC0
    have h2 : (L * K) * r₀ ≤ (L * K) * (m₁ / (L * K + 1)) :=
      mul_le_mul_of_nonneg_left hr2 hC0
    have h3 : (L * K) * (m₁ / (L * K + 1)) ≤ m₁ := by
      have hden : 0 < L * K + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    have h4 : m₁ ≤ Real.sqrt (Λ z) := Real.sqrt_le_sqrt (hbounds z).1
    linarith
  rw [abs_le]
  constructor
  · -- Lower bound: `√(Λ z) * ‖w - z‖ - C * ‖w - z‖² ≤ riemannianDist Γ Λ z w`
    have hgoal : Real.sqrt (Λ z) * ‖w - z‖ - C * ‖w - z‖ ^ 2 ≤ riemannianDist Γ Λ z w := by
      apply le_csInf (riemannianDist_nonempty Λ z w)
      rintro len ⟨γ, hγ, h0, h1, rfl⟩
      have hmem0 : Γ.mem (z - γ 0) := torus_eq_iff_sub_mem.mp h0.symm
      rcases hmem0 with ⟨p, q, hpq⟩
      let γ' : ℝ → ℂ := fun t => γ t + (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2
      have hγ' : ContDiff ℝ 1 γ' := (hγ.add contDiff_const).add contDiff_const
      have hγ'0 : γ' 0 = z := by
        change γ 0 + (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 = z
        linear_combination -hpq
      have hγ'1 : (γ' 1 : Γ.Torus) = (w : Γ.Torus) := by
        rw [← h1]
        apply torus_eq_iff_sub_mem.mpr
        have heq : γ' 1 - γ 1 = (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 := by
          change γ 1 + (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 - γ 1 = _
          abel
        rw [heq]; exact ⟨p, q, rfl⟩
      rw [← conformalPathLength_shift Λ γ p q]
      change Real.sqrt (Λ z) * ‖w - z‖ - C * ‖w - z‖ ^ 2 ≤ conformalPathLength Λ γ'
      let R : ℝ := K * ‖w - z‖
      by_cases hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, R ≤ ‖γ' t - z‖
      · rcases hex with ⟨t, ht, hRt⟩
        have hlen_ge : m₁ * ‖γ' t - z‖ ≤ conformalPathLength Λ γ' := by
          rw [← hγ'0]
          exact sqrt_mul_norm_sub_le_conformalPathLength Λ (fun u => (hbounds u).1) hγ' ht.1 ht.2
        have hm₁R : m₁ * R = (M₁ + m₁) * ‖w - z‖ := by
          dsimp [R, K]
          field_simp [ne_of_gt hm₁]
        have hΛz_le : Real.sqrt (Λ z) ≤ M₁ := Real.sqrt_le_sqrt (hbounds z).2
        have hstep1 : m₁ * R ≤ m₁ * ‖γ' t - z‖ :=
          mul_le_mul_of_nonneg_left hRt (le_of_lt hm₁)
        nlinarith [sq_nonneg ‖w - z‖, norm_nonneg (w - z)]
      · push Not at hex
        have h1_lt : ‖γ' 1 - z‖ < R := hex 1 ⟨zero_le_one, le_rfl⟩
        have hmem_end : Γ.mem (γ' 1 - w) := torus_eq_iff_sub_mem.mp hγ'1
        have hdiff_lt : ‖γ' 1 - w‖ < r_min := by
          calc ‖γ' 1 - w‖ = ‖(γ' 1 - z) - (w - z)‖ := by congr 1; abel
            _ ≤ ‖γ' 1 - z‖ + ‖w - z‖ := norm_sub_le _ _
            _ < R + r_min / 2 := by linarith
            _ < r_min := by linarith
        have hend : γ' 1 = w := by
          by_contra hne
          have hge := hmin_lat (γ' 1 - w) hmem_end (sub_ne_zero.mpr hne)
          linarith
        have hftc : ∫ s in (0 : ℝ)..1, deriv γ' s = w - z := by
          rw [← hend, ← hγ'0]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => (hγ'.differentiable (by norm_num) s).hasDerivAt)
            ((hγ'.continuous_deriv le_rfl).intervalIntegrable 0 1)
        have hchord : ‖w - z‖ ≤ ∫ s in (0 : ℝ)..1, ‖deriv γ' s‖ := by
          rw [← hftc]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
        have hcoef_nonneg : 0 ≤ Real.sqrt (Λ z) - L * R := by
          dsimp [R]; linarith
        have hlen_ge : (Real.sqrt (Λ z) - L * R) * ∫ s in (0 : ℝ)..1, ‖deriv γ' s‖ ≤
            conformalPathLength Λ γ' := by
          rw [← intervalIntegral.integral_const_mul]
          unfold conformalPathLength
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact (continuous_const.mul (continuous_norm.comp (hγ'.continuous_deriv le_rfl))).intervalIntegrable 0 1
          · exact ((Real.continuous_sqrt.comp (Λ.continuous.comp hγ'.continuous)).mul
              (continuous_norm.comp (hγ'.continuous_deriv le_rfl))).intervalIntegrable 0 1
          · intro t ht
            have hlt : ‖γ' t - z‖ < R := hex t ht
            have hlip_t := hLip z (γ' t)
            have hsqrt_ge : Real.sqrt (Λ z) - L * R ≤ Real.sqrt (Λ (γ' t)) := by
              have habs : Real.sqrt (Λ z) - Real.sqrt (Λ (γ' t)) ≤ L * ‖γ' t - z‖ := by
                have := (abs_le.mp hlip_t).1
                linarith
              nlinarith
            exact mul_le_mul_of_nonneg_right hsqrt_ge (norm_nonneg _)
        have hmul : (Real.sqrt (Λ z) - L * R) * ‖w - z‖ ≤
            (Real.sqrt (Λ z) - L * R) * ∫ s in (0 : ℝ)..1, ‖deriv γ' s‖ :=
          mul_le_mul_of_nonneg_left hchord hcoef_nonneg
        have halg : (Real.sqrt (Λ z) - L * R) * ‖w - z‖ =
            Real.sqrt (Λ z) * ‖w - z‖ - C * ‖w - z‖ ^ 2 := by
          dsimp [R, C]; ring
        linarith
    linarith
  · -- Upper bound via straight segment `γ(t) = (1 - t) • z + t • w`
    let γ : ℝ → ℂ := fun t => (1 - t) • z + t • w
    have hγ : ContDiff ℝ 1 γ := by fun_prop
    have hder : ∀ t : ℝ, deriv γ t = w - z := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • z) ((-1 : ℝ) • z) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const z
      have h2 : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) t := by
        simpa using (hasDerivAt_id t).smul_const w
      have h3 : HasDerivAt γ ((-1 : ℝ) • z + (1 : ℝ) • w) t := h1.add h2
      rw [h3.deriv]
      simp [sub_eq_add_neg, add_comm]
    have hlen : conformalPathLength Λ γ ≤ (Real.sqrt (Λ z) + L * ‖w - z‖) * ‖w - z‖ := by
      unfold conformalPathLength
      calc ∫ t in (0 : ℝ)..1, Real.sqrt (Λ (γ t)) * ‖deriv γ t‖
          ≤ ∫ t in (0 : ℝ)..1, (Real.sqrt (Λ z) + L * ‖w - z‖) * ‖w - z‖ := by
            apply intervalIntegral.integral_mono_on zero_le_one
            · exact ((Real.continuous_sqrt.comp (Λ.continuous.comp hγ.continuous)).mul
                (continuous_norm.comp (hγ.continuous_deriv le_rfl))).intervalIntegrable 0 1
            · exact intervalIntegrable_const
            · intro t ht
              rw [hder t]
              have hdist : ‖γ t - z‖ ≤ ‖w - z‖ := by
                have heq : γ t - z = t • (w - z) := by
                  dsimp [γ]; push_cast; ring
                rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
                nlinarith [ht.2, norm_nonneg (w - z)]
              have hlip_t := (abs_le.mp (hLip z (γ t))).2
              have hsq : Real.sqrt (Λ (γ t)) ≤ Real.sqrt (Λ z) + L * ‖w - z‖ := by nlinarith
              exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ = (Real.sqrt (Λ z) + L * ‖w - z‖) * ‖w - z‖ := by simp
    have hle : riemannianDist Γ Λ z w ≤ conformalPathLength Λ γ :=
      csInf_le (riemannianDist_bddBelow Λ z w)
        ⟨γ, hγ, by rw [show γ 0 = z by dsimp [γ]; simp],
          by rw [show γ 1 = w by dsimp [γ]; simp], rfl⟩
    have hLC : L ≤ C := by
      dsimp [C]; nlinarith
    nlinarith [sq_nonneg ‖w - z‖]

/-! ### Section 2: Universal cover lift of an isometry `e : TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂` -/

private lemma exists_unique_near_lift {Γ : Lattice2D} {Λ₁ Λ₂ : ConformalFactor Γ}
    (e : TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂)
    {r_min m₂ M₁ δ : ℝ} (hr_min : 0 < r_min)
    (hmin_lat : ∀ γ : ℂ, Γ.mem γ → γ ≠ 0 → r_min ≤ ‖γ‖)
    (hm₂0 : 0 < m₂) (hm₂ : ∀ z, m₂ ≤ Λ₂ z)
    (hM₁ : ∀ z, Λ₁ z ≤ M₁)
    (hδ_bound : Real.sqrt M₁ * δ < Real.sqrt m₂ * (r_min / 4))
    {z w φz : ℂ} (hzw : ‖w - z‖ ≤ δ) (hφz : (φz : Γ.Torus) = (e ⟨z⟩).val) :
    ∃! φw : ℂ, (φw : Γ.Torus) = (e ⟨w⟩).val ∧ ‖φw - φz‖ < r_min / 4 := by
  have hd_eq : riemannianDist Γ Λ₂ (e ⟨z⟩).val (e ⟨w⟩).val = riemannianDist Γ Λ₁ z w := by
    change dist (e ⟨z⟩) (e ⟨w⟩) = dist (⟨z⟩ : TorusMetricSpace Γ Λ₁) ⟨w⟩
    exact e.dist_eq ⟨z⟩ ⟨w⟩
  have hd_lt : riemannianDist Γ Λ₂ φz (e ⟨w⟩).val < Real.sqrt m₂ * (r_min / 4) := by
    rw [hφz, hd_eq]
    have h1 := riemannianDist_le_sqrt_mul_norm Λ₁ hM₁ z w
    have h2 : Real.sqrt M₁ * ‖w - z‖ ≤ Real.sqrt M₁ * δ :=
      mul_le_mul_of_nonneg_left hzw (Real.sqrt_nonneg M₁)
    linarith
  obtain ⟨repw, hrepw⟩ := Quotient.exists_rep (e ⟨w⟩).val
  have hrepw' : (repw : Γ.Torus) = (e ⟨w⟩).val := hrepw
  rw [← hrepw'] at hd_lt
  obtain ⟨φw, hφw_eq, hφw_lt⟩ :=
    exists_rep_norm_lt_of_riemannianDist_lt Λ₂ hm₂0 hm₂ hd_lt
  rw [hrepw'] at hφw_eq
  refine ⟨φw, ⟨hφw_eq, hφw_lt⟩, fun φw' ⟨h1', h2'⟩ => ?_⟩
  have hmem : Γ.mem (φw' - φw) := torus_eq_iff_sub_mem.mp (h1'.trans hφw_eq.symm)
  have hnorm : ‖φw' - φw‖ < r_min := by
    calc ‖φw' - φw‖ = ‖(φw' - φz) - (φw - φz)‖ := by congr 1; abel
      _ ≤ ‖φw' - φz‖ + ‖φw - φz‖ := norm_sub_le _ _
      _ < r_min / 4 + r_min / 4 := add_lt_add h2' hφw_lt
      _ < r_min := by linarith
  by_contra hne
  have hge := hmin_lat (φw' - φw) hmem (sub_ne_zero.mpr hne)
  linarith

/-- Grid-based universal cover lift of an isometry `e`, pinned at `lift z₀ = φ₀`. -/
private theorem exists_universal_cover_lift {Γ : Lattice2D} {Λ₁ Λ₂ : ConformalFactor Γ}
    (e : TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂)
    (z₀ φ₀ : ℂ) (hφ₀ : (φ₀ : Γ.Torus) = (e ⟨z₀⟩).val) :
    ∃ (φ : ℂ → ℂ) (h_lip K_lip : ℝ),
      0 < h_lip ∧ 0 < K_lip ∧
      φ z₀ = φ₀ ∧
      (∀ z : ℂ, (φ z : Γ.Torus) = (e ⟨z⟩).val) ∧
      (∀ z w : ℂ, ‖w - z‖ ≤ h_lip → ‖φ w - φ z‖ ≤ K_lip * ‖w - z‖) ∧
      Continuous φ ∧
      (∀ z γ : ℂ, Γ.mem γ → Γ.mem (φ (z + γ) - φ z)) := by
  obtain ⟨r_min, hr_min, hmin_lat⟩ := exists_min_lattice_norm Γ
  obtain ⟨m₁, M₁, hm₁0, hbounds₁⟩ := Λ₁.exists_pos_bounds
  obtain ⟨m₂, M₂, hm₂0, hbounds₂⟩ := Λ₂.exists_pos_bounds
  have hM₁0 : 0 < M₁ := lt_of_lt_of_le hm₁0 (le_trans (hbounds₁ 0).1 (hbounds₁ 0).2)
  let δ : ℝ := Real.sqrt m₂ * (r_min / 5) / Real.sqrt M₁
  have hδ0 : 0 < δ := by positivity
  have hδ_bound : Real.sqrt M₁ * δ < Real.sqrt m₂ * (r_min / 4) := by
    have hmul : Real.sqrt M₁ * δ = Real.sqrt m₂ * (r_min / 5) := by
      dsimp [δ]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hM₁0)]
    rw [hmul]
    have hsq : 0 < Real.sqrt m₂ := Real.sqrt_pos.mpr hm₂0
    nlinarith
  -- Step lift operator: unique lift of `w` within `r_min / 4` of `φz`
  let stepLift : ℂ → ℂ → ℂ := fun w φz =>
    if h : ∃ φw : ℂ, (φw : Γ.Torus) = (e ⟨w⟩).val ∧ ‖φw - φz‖ < r_min / 4
    then Classical.choose h else 0
  have hstep_spec : ∀ {z w φz : ℂ}, ‖w - z‖ ≤ δ → (φz : Γ.Torus) = (e ⟨z⟩).val →
      (stepLift w φz : Γ.Torus) = (e ⟨w⟩).val ∧ ‖stepLift w φz - φz‖ < r_min / 4 := by
    intro z w φz hzw hφz
    obtain ⟨φw, hφw, _⟩ := exists_unique_near_lift e hr_min hmin_lat hm₂0
      (fun u => (hbounds₂ u).1) (fun u => (hbounds₁ u).2) hδ_bound hzw hφz
    have hex : ∃ φw : ℂ, (φw : Γ.Torus) = (e ⟨w⟩).val ∧ ‖φw - φz‖ < r_min / 4 := ⟨φw, hφw⟩
    simp only [stepLift, dite_eq_left hex]
    exact Classical.choose_spec hex
  have hstep_uniq : ∀ {w φz φw : ℂ}, (φw : Γ.Torus) = (e ⟨w⟩).val → ‖φw - φz‖ < r_min / 4 →
      stepLift w φz = φw := by
    intro w φz φw h1 h2
    have hex : ∃ u : ℂ, (u : Γ.Torus) = (e ⟨w⟩).val ∧ ‖u - φz‖ < r_min / 4 := ⟨φw, h1, h2⟩
    simp only [stepLift, dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have hmem : Γ.mem (Classical.choose hex - φw) := torus_eq_iff_sub_mem.mp (hspec.1.trans h1.symm)
    have hnorm : ‖Classical.choose hex - φw‖ < r_min := by
      calc ‖Classical.choose hex - φw‖ = ‖(Classical.choose hex - φz) - (φw - φz)‖ := by congr 1; abel
        _ ≤ ‖Classical.choose hex - φz‖ + ‖φw - φz‖ := norm_sub_le _ _
        _ < r_min / 4 + r_min / 4 := add_lt_add hspec.2 h2
        _ < r_min := by linarith
    by_contra hne
    have hge := hmin_lat _ hmem (sub_ne_zero.mpr hne)
    linarith
  have hstep_tri : ∀ {z w₁ w₂ φz : ℂ},
      ‖w₁ - z‖ ≤ δ → ‖w₂ - w₁‖ ≤ δ → ‖w₂ - z‖ ≤ δ → (φz : Γ.Torus) = (e ⟨z⟩).val →
      stepLift w₂ (stepLift w₁ φz) = stepLift w₂ φz := by
    intro z w₁ w₂ φz h1 h2 h3 hφz
    have hs1 := hstep_spec h1 hφz
    have hs2 := hstep_spec h2 hs1.1
    have hs3 := hstep_spec h3 hφz
    have hmem : Γ.mem (stepLift w₂ (stepLift w₁ φz) - stepLift w₂ φz) :=
      torus_eq_iff_sub_mem.mp (hs2.1.trans hs3.1.symm)
    have hnorm : ‖stepLift w₂ (stepLift w₁ φz) - stepLift w₂ φz‖ < r_min := by
      calc ‖stepLift w₂ (stepLift w₁ φz) - stepLift w₂ φz‖
          = ‖(stepLift w₂ (stepLift w₁ φz) - stepLift w₁ φz) + (stepLift w₁ φz - φz) -
              (stepLift w₂ φz - φz)‖ := by congr 1; abel
        _ ≤ ‖stepLift w₂ (stepLift w₁ φz) - stepLift w₁ φz‖ + ‖stepLift w₁ φz - φz‖ +
              ‖stepLift w₂ φz - φz‖ := by
            have := norm_sub_le ((stepLift w₂ (stepLift w₁ φz) - stepLift w₁ φz) +
              (stepLift w₁ φz - φz)) (stepLift w₂ φz - φz)
            have := norm_add_le (stepLift w₂ (stepLift w₁ φz) - stepLift w₁ φz) (stepLift w₁ φz - φz)
            linarith
        _ < r_min / 4 + r_min / 4 + r_min / 4 := by linarith [hs2.2, hs1.2, hs3.2]
        _ < r_min := by linarith
    by_contra hne
    have hge := hmin_lat _ hmem (sub_ne_zero.mpr hne)
    linarith
  -- Grid spacing `h = δ / 4`
  let h : ℝ := δ / 4
  have hh0 : 0 < h := by positivity
  let pt : ℤ → ℤ → ℂ := fun j k => z₀ + ⟨(j : ℝ) * h, (k : ℝ) * h⟩
  have hpt00 : pt 0 0 = z₀ := by apply Complex.ext <;> simp [pt]
  have hpt_dist : ∀ j₁ k₁ j₂ k₂ : ℤ, (-1 ≤ j₂ - j₁ ∧ j₂ - j₁ ≤ 1) → (-1 ≤ k₂ - k₁ ∧ k₂ - k₁ ≤ 1) →
      ‖pt j₂ k₂ - pt j₁ k₁‖ ≤ δ := by
    intro j₁ k₁ j₂ k₂ hj hk
    have hdiff : pt j₂ k₂ - pt j₁ k₁ = ⟨((j₂ - j₁ : ℤ) : ℝ) * h, ((k₂ - k₁ : ℤ) : ℝ) * h⟩ := by
      apply Complex.ext <;> simp [pt] <;> ring
    rw [hdiff]
    have hjr : |((j₂ - j₁ : ℤ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · exact_mod_cast hj.1
      · exact_mod_cast hj.2
    have hkr : |((k₂ - k₁ : ℤ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · exact_mod_cast hk.1
      · exact_mod_cast hk.2
    have hnorm : ‖(⟨((j₂ - j₁ : ℤ) : ℝ) * h, ((k₂ - k₁ : ℤ) : ℝ) * h⟩ : ℂ)‖ ≤
        |((j₂ - j₁ : ℤ) : ℝ) * h| + |((k₂ - k₁ : ℤ) : ℝ) * h| :=
      Complex.norm_le_abs_re_add_abs_im ⟨((j₂ - j₁ : ℤ) : ℝ) * h, ((k₂ - k₁ : ℤ) : ℝ) * h⟩
    have h1 : |((j₂ - j₁ : ℤ) : ℝ) * h| ≤ h := by
      rw [abs_mul, abs_of_pos hh0]; nlinarith
    have h2 : |((k₂ - k₁ : ℤ) : ℝ) * h| ≤ h := by
      rw [abs_mul, abs_of_pos hh0]; nlinarith
    dsimp [h] at h1 h2 ⊢
    linarith
  -- Lift along x-axis from `0` to `j`
  let gridXPos : ℕ → ℂ := stepIter (fun n acc => stepLift (pt ((n + 1 : ℕ) : ℤ) 0) acc) φ₀
  let gridXNeg : ℕ → ℂ := stepIter (fun n acc => stepLift (pt (-((n + 1 : ℕ) : ℤ)) 0) acc) φ₀
  let gridX : ℤ → ℂ := fun j =>
    if 0 ≤ j then gridXPos j.toNat else gridXNeg (-j).toNat
  have hgridX_proj : ∀ j : ℤ, (gridX j : Γ.Torus) = (e ⟨pt j 0⟩).val := by
    intro j
    by_cases hj : 0 ≤ j
    · simp only [gridX, ite_eq_left hj]
      have hnat : ∀ n : ℕ, (gridXPos n : Γ.Torus) = (e ⟨pt (n : ℤ) 0⟩).val := by
        intro n
        induction n with
        | zero => dsimp [gridXPos]; rw [hpt00]; exact hφ₀
        | succ n ih =>
          dsimp [gridXPos]
          have hd := hpt_dist (n : ℤ) 0 ((n + 1 : ℕ) : ℤ) 0 (by omega) (by omega)
          exact (hstep_spec hd ih).1
      have hcast : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj
      simpa [hcast] using hnat j.toNat
    · simp only [gridX, ite_eq_right hj]
      have hnat : ∀ n : ℕ, (gridXNeg n : Γ.Torus) = (e ⟨pt (-(n : ℤ)) 0⟩).val := by
        intro n
        induction n with
        | zero => dsimp [gridXNeg]; simpa [hpt00] using hφ₀
        | succ n ih =>
          dsimp [gridXNeg]
          have hd := hpt_dist (-(n : ℤ)) 0 (-((n + 1 : ℕ) : ℤ)) 0 (by omega) (by omega)
          exact (hstep_spec hd ih).1
      have hcast : -(((-j).toNat : ℕ) : ℤ) = j := by omega
      have hres := hnat (-j).toNat
      rwa [hcast] at hres
  have hgridX_step : ∀ j : ℤ, gridX (j + 1) = stepLift (pt (j + 1) 0) (gridX j) := by
    intro j
    by_cases hj : 0 ≤ j
    · have hj1 : 0 ≤ j + 1 := by omega
      simp only [gridX, ite_eq_left hj, ite_eq_left hj1]
      have hto : (j + 1).toNat = j.toNat + 1 := by omega
      rw [hto]
      have hcast : (j.toNat : ℤ) + 1 = j + 1 := by omega
      dsimp [gridXPos]; rw [hcast]
    · by_cases hj1 : j = -1
      · subst hj1
        have h0 : gridX 0 = φ₀ := by simp [gridX, gridXPos]
        have hm1 : gridX (-1) = stepLift (pt (-1) 0) φ₀ := by simp [gridX, gridXNeg]
        rw [show (-1 : ℤ) + 1 = 0 by norm_num, h0, hm1]
        have hd := hpt_dist 0 0 (-1) 0 (by omega) (by omega)
        have hφ₀' : (φ₀ : Γ.Torus) = (e ⟨pt 0 0⟩).val := by rw [hpt00]; exact hφ₀
        have hs := hstep_spec hd hφ₀'
        symm
        apply hstep_uniq hφ₀'
        rw [norm_sub_rev]
        exact hs.2
      · have hj1_neg : ¬ (0 ≤ j + 1) := by omega
        simp only [gridX, ite_eq_right hj, ite_eq_right hj1_neg]
        have hto : (-j).toNat = (-(j + 1)).toNat + 1 := by omega
        rw [hto]
        have hcast : -(((-(j + 1)).toNat : ℤ) + 1) = j := by omega
        have hd := hpt_dist (j + 1) 0 j 0 (by omega) (by omega)
        have hproj : (gridXNeg (-(j + 1)).toNat : Γ.Torus) = (e ⟨pt (j + 1) 0⟩).val := by
          simpa [gridX, ite_eq_right hj1_neg] using hgridX_proj (j + 1)
        have hs := hstep_spec hd hproj
        have hsucc : gridXNeg ((-(j + 1)).toNat + 1) = stepLift (pt j 0) (gridXNeg (-(j + 1)).toNat) := by
          dsimp [gridXNeg]; rw [hcast]
        rw [hsucc]
        symm
        apply hstep_uniq hproj
        rw [norm_sub_rev]
        exact hs.2
  -- Lift along y-axis from `(j, 0)` to `(j, k)`
  let gridYPos : ℤ → ℕ → ℂ := fun j => stepIter (fun n acc => stepLift (pt j ((n + 1 : ℕ) : ℤ)) acc) (gridX j)
  let gridYNeg : ℤ → ℕ → ℂ := fun j => stepIter (fun n acc => stepLift (pt j (-((n + 1 : ℕ) : ℤ))) acc) (gridX j)
  let grid : ℤ → ℤ → ℂ := fun j k =>
    if 0 ≤ k then gridYPos j k.toNat else gridYNeg j (-k).toNat
  have hgrid_proj : ∀ j k : ℤ, (grid j k : Γ.Torus) = (e ⟨pt j k⟩).val := by
    intro j k
    by_cases hk : 0 ≤ k
    · simp only [grid, ite_eq_left hk]
      have hnat : ∀ n : ℕ, (gridYPos j n : Γ.Torus) = (e ⟨pt j (n : ℤ)⟩).val := by
        intro n
        induction n with
        | zero => dsimp [gridYPos]; exact hgridX_proj j
        | succ n ih =>
          dsimp [gridYPos]
          have hd := hpt_dist j (n : ℤ) j ((n + 1 : ℕ) : ℤ) (by omega) (by omega)
          exact (hstep_spec hd ih).1
      have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
      simpa [hcast] using hnat k.toNat
    · simp only [grid, ite_eq_right hk]
      have hnat : ∀ n : ℕ, (gridYNeg j n : Γ.Torus) = (e ⟨pt j (-(n : ℤ))⟩).val := by
        intro n
        induction n with
        | zero => dsimp [gridYNeg]; simpa using hgridX_proj j
        | succ n ih =>
          dsimp [gridYNeg]
          have hd := hpt_dist j (-(n : ℤ)) j (-((n + 1 : ℕ) : ℤ)) (by omega) (by omega)
          exact (hstep_spec hd ih).1
      have hcast : -(((-k).toNat : ℕ) : ℤ) = k := by omega
      have hres := hnat (-k).toNat
      rwa [hcast] at hres
  have hgrid_stepY : ∀ j k : ℤ, grid j (k + 1) = stepLift (pt j (k + 1)) (grid j k) := by
    intro j k
    by_cases hk : 0 ≤ k
    · have hk1 : 0 ≤ k + 1 := by omega
      simp only [grid, ite_eq_left hk, ite_eq_left hk1]
      have hto : (k + 1).toNat = k.toNat + 1 := by omega
      rw [hto]
      have hcast : (k.toNat : ℤ) + 1 = k + 1 := by omega
      dsimp [gridYPos]; rw [hcast]
    · by_cases hk1 : k = -1
      · subst hk1
        have h0 : grid j 0 = gridX j := by simp [grid, gridYPos]
        have hm1 : grid j (-1) = stepLift (pt j (-1)) (gridX j) := by simp [grid, gridYNeg]
        rw [show (-1 : ℤ) + 1 = 0 by norm_num, h0, hm1]
        have hd := hpt_dist j 0 j (-1) (by omega) (by omega)
        have hs := hstep_spec hd (hgridX_proj j)
        symm
        apply hstep_uniq (hgridX_proj j)
        rw [norm_sub_rev]
        exact hs.2
      · have hk1_neg : ¬ (0 ≤ k + 1) := by omega
        simp only [grid, ite_eq_right hk, ite_eq_right hk1_neg]
        have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
        rw [hto]
        have hcast : -(((-(k + 1)).toNat : ℤ) + 1) = k := by omega
        have hd := hpt_dist j (k + 1) j k (by omega) (by omega)
        have hproj : (gridYNeg j (-(k + 1)).toNat : Γ.Torus) = (e ⟨pt j (k + 1)⟩).val := by
          simpa [grid, ite_eq_right hk1_neg] using hgrid_proj j (k + 1)
        have hs := hstep_spec hd hproj
        have hsucc : gridYNeg j ((-(k + 1)).toNat + 1) = stepLift (pt j k) (gridYNeg j (-(k + 1)).toNat) := by
          dsimp [gridYNeg]; rw [hcast]
        rw [hsucc]
        symm
        apply hstep_uniq hproj
        rw [norm_sub_rev]
        exact hs.2
  have hgrid_stepY_rev : ∀ j k : ℤ, grid j (k - 1) = stepLift (pt j (k - 1)) (grid j k) := by
    intro j k
    have h1 := hgrid_stepY j (k - 1)
    rw [sub_add_cancel] at h1
    have hd := hpt_dist j (k - 1) j k (by omega) (by omega)
    have hs := hstep_spec hd (hgrid_proj j (k - 1))
    rw [← h1] at hs
    symm
    apply hstep_uniq (hgrid_proj j (k - 1))
    rw [norm_sub_rev]
    exact hs.2
  -- Square commutativity: `grid (j + 1) k = stepLift (pt (j + 1) k) (grid j k)` for all `j, k`
  have hgrid_stepX : ∀ j k : ℤ, grid (j + 1) k = stepLift (pt (j + 1) k) (grid j k) := by
    intro j k
    have hstep_up : ∀ k0 : ℤ,
        grid (j + 1) k0 = stepLift (pt (j + 1) k0) (grid j k0) →
        grid (j + 1) (k0 + 1) = stepLift (pt (j + 1) (k0 + 1)) (grid j (k0 + 1)) := by
      intro k0 ih
      have h1 : grid (j + 1) (k0 + 1) = stepLift (pt (j + 1) (k0 + 1)) (grid j k0) := by
        rw [hgrid_stepY (j + 1) k0, ih]
        exact hstep_tri (hpt_dist j k0 (j + 1) k0 (by omega) (by omega))
          (hpt_dist (j + 1) k0 (j + 1) (k0 + 1) (by omega) (by omega))
          (hpt_dist j k0 (j + 1) (k0 + 1) (by omega) (by omega))
          (hgrid_proj j k0)
      have h2 : stepLift (pt (j + 1) (k0 + 1)) (grid j (k0 + 1)) =
          stepLift (pt (j + 1) (k0 + 1)) (grid j k0) := by
        rw [hgrid_stepY j k0]
        exact hstep_tri (hpt_dist j k0 j (k0 + 1) (by omega) (by omega))
          (hpt_dist j (k0 + 1) (j + 1) (k0 + 1) (by omega) (by omega))
          (hpt_dist j k0 (j + 1) (k0 + 1) (by omega) (by omega))
          (hgrid_proj j k0)
      rw [h1, h2]
    have hstep_down : ∀ k0 : ℤ,
        grid (j + 1) k0 = stepLift (pt (j + 1) k0) (grid j k0) →
        grid (j + 1) (k0 - 1) = stepLift (pt (j + 1) (k0 - 1)) (grid j (k0 - 1)) := by
      intro k0 ih
      have h1 : grid (j + 1) (k0 - 1) = stepLift (pt (j + 1) (k0 - 1)) (grid j k0) := by
        rw [hgrid_stepY_rev (j + 1) k0, ih]
        exact hstep_tri (hpt_dist j k0 (j + 1) k0 (by omega) (by omega))
          (hpt_dist (j + 1) k0 (j + 1) (k0 - 1) (by omega) (by omega))
          (hpt_dist j k0 (j + 1) (k0 - 1) (by omega) (by omega))
          (hgrid_proj j k0)
      have h2 : stepLift (pt (j + 1) (k0 - 1)) (grid j (k0 - 1)) =
          stepLift (pt (j + 1) (k0 - 1)) (grid j k0) := by
        rw [hgrid_stepY_rev j k0]
        exact hstep_tri (hpt_dist j k0 j (k0 - 1) (by omega) (by omega))
          (hpt_dist j (k0 - 1) (j + 1) (k0 - 1) (by omega) (by omega))
          (hpt_dist j k0 (j + 1) (k0 - 1) (by omega) (by omega))
          (hgrid_proj j k0)
      rw [h1, h2]
    refine Int.induction_on k ?_ ?_ ?_
    · simpa [grid, gridYPos] using hgridX_step j
    · intro n ih; exact hstep_up n ih
    · intro n ih; exact hstep_down (-n) ih
  have hgrid_stepX_rev : ∀ j k : ℤ, grid (j - 1) k = stepLift (pt (j - 1) k) (grid j k) := by
    intro j k
    have h1 := hgrid_stepX (j - 1) k
    rw [sub_add_cancel] at h1
    have hd := hpt_dist (j - 1) k j k (by omega) (by omega)
    have hs := hstep_spec hd (hgrid_proj (j - 1) k)
    rw [← h1] at hs
    symm
    apply hstep_uniq (hgrid_proj (j - 1) k)
    rw [norm_sub_rev]
    exact hs.2
  -- Adjacent grid points are connected by `stepLift`
  have hgrid_adj : ∀ j₁ k₁ j₂ k₂ : ℤ, (-1 ≤ j₂ - j₁ ∧ j₂ - j₁ ≤ 1) → (-1 ≤ k₂ - k₁ ∧ k₂ - k₁ ≤ 1) →
      grid j₂ k₂ = stepLift (pt j₂ k₂) (grid j₁ k₁) := by
    intro j₁ k₁ j₂ k₂ hj hk
    have hX : grid j₂ k₁ = stepLift (pt j₂ k₁) (grid j₁ k₁) := by
      have hj_cases : j₂ = j₁ ∨ j₂ = j₁ + 1 ∨ j₂ = j₁ - 1 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · symm; exact hstep_uniq (hgrid_proj j₂ k₁) (by rw [sub_self, norm_zero]; positivity)
      · exact hgrid_stepX j₁ k₁
      · exact hgrid_stepX_rev j₁ k₁
    have hY : grid j₂ k₂ = stepLift (pt j₂ k₂) (grid j₂ k₁) := by
      have hk_cases : k₂ = k₁ ∨ k₂ = k₁ + 1 ∨ k₂ = k₁ - 1 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · symm; exact hstep_uniq (hgrid_proj j₂ k₂) (by rw [sub_self, norm_zero]; positivity)
      · exact hgrid_stepY j₂ k₁
      · exact hgrid_stepY_rev j₂ k₁
    rw [hY, hX]
    exact hstep_tri (hpt_dist j₁ k₁ j₂ k₁ hj (by omega))
      (hpt_dist j₂ k₁ j₂ k₂ (by omega) hk)
      (hpt_dist j₁ k₁ j₂ k₂ hj hk)
      (hgrid_proj j₁ k₁)
  -- Global lift `φ z := stepLift z (grid ⌊(z - z₀).re / h⌋ ⌊(z - z₀).im / h⌋)`
  let idxX : ℂ → ℤ := fun z => ⌊(z - z₀).re / h⌋
  let idxY : ℂ → ℤ := fun z => ⌊(z - z₀).im / h⌋
  let φ : ℂ → ℂ := fun z => stepLift z (grid (idxX z) (idxY z))
  have hcell_dist : ∀ z : ℂ, ‖z - pt (idxX z) (idxY z)‖ ≤ 2 * h := by
    intro z
    have hre : (z - pt (idxX z) (idxY z)).re = (z - z₀).re - (idxX z : ℝ) * h := by
      simp [pt]; ring
    have him : (z - pt (idxX z) (idxY z)).im = (z - z₀).im - (idxY z : ℝ) * h := by
      simp [pt]; ring
    have hre_abs : |(z - pt (idxX z) (idxY z)).re| ≤ h := by
      rw [hre, abs_le]
      have h1 : (idxX z : ℝ) * h ≤ (z - z₀).re :=
        (le_div_iff₀ hh0).mp (Int.floor_le ((z - z₀).re / h))
      have h2 : (z - z₀).re < ((idxX z : ℝ) + 1) * h :=
        (div_lt_iff₀ hh0).mp (Int.lt_floor_add_one ((z - z₀).re / h))
      constructor <;> linarith
    have him_abs : |(z - pt (idxX z) (idxY z)).im| ≤ h := by
      rw [him, abs_le]
      have h1 : (idxY z : ℝ) * h ≤ (z - z₀).im :=
        (le_div_iff₀ hh0).mp (Int.floor_le ((z - z₀).im / h))
      have h2 : (z - z₀).im < ((idxY z : ℝ) + 1) * h :=
        (div_lt_iff₀ hh0).mp (Int.lt_floor_add_one ((z - z₀).im / h))
      constructor <;> linarith
    have hn := Complex.norm_le_abs_re_add_abs_im (z - pt (idxX z) (idxY z))
    linarith
  have hφ_proj : ∀ z : ℂ, (φ z : Γ.Torus) = (e ⟨z⟩).val := by
    intro z
    have hd : ‖z - pt (idxX z) (idxY z)‖ ≤ δ := by
      have := hcell_dist z; dsimp [h] at this; linarith
    exact (hstep_spec hd (hgrid_proj (idxX z) (idxY z))).1
  have hφ_z0 : φ z₀ = φ₀ := by
    have hx : idxX z₀ = 0 := by simp [idxX]
    have hy : idxY z₀ = 0 := by simp [idxY]
    have hg : grid 0 0 = φ₀ := by simp [grid, gridYPos, gridX, gridXPos]
    dsimp [φ]
    rw [hx, hy, hg]
    exact hstep_uniq hφ₀ (by rw [sub_self, norm_zero]; positivity)
  have hφ_step : ∀ z w : ℂ, ‖w - z‖ ≤ h → φ w = stepLift w (φ z) := by
    intro z w hzw
    have hre_diff : |(w - z₀).re / h - (z - z₀).re / h| ≤ 1 := by
      have heq : (w - z₀).re / h - (z - z₀).re / h = (w - z).re / h := by simp; ring
      rw [heq, abs_div, abs_of_pos hh0, div_le_one hh0]
      exact le_trans (Complex.abs_re_le_norm (w - z)) hzw
    have him_diff : |(w - z₀).im / h - (z - z₀).im / h| ≤ 1 := by
      have heq : (w - z₀).im / h - (z - z₀).im / h = (w - z).im / h := by simp; ring
      rw [heq, abs_div, abs_of_pos hh0, div_le_one hh0]
      exact le_trans (Complex.abs_im_le_norm (w - z)) hzw
    have hj_adj : -1 ≤ idxX w - idxX z ∧ idxX w - idxX z ≤ 1 := by
      have h1 := (abs_le.mp hre_diff).1
      have h2 := (abs_le.mp hre_diff).2
      have hf1 : (idxX z : ℝ) ≤ (z - z₀).re / h := Int.floor_le _
      have hf2 : (z - z₀).re / h < (idxX z : ℝ) + 1 := Int.lt_floor_add_one _
      have hw1 : (idxX w : ℝ) ≤ (w - z₀).re / h := Int.floor_le _
      have hw2 : (w - z₀).re / h < (idxX w : ℝ) + 1 := Int.lt_floor_add_one _
      have hlt1 : (idxX w : ℝ) - (idxX z : ℝ) < 2 := by linarith
      have hlt2 : (idxX z : ℝ) - (idxX w : ℝ) < 2 := by linarith
      have hi1 : idxX w - idxX z < 2 := by exact_mod_cast hlt1
      have hi2 : idxX z - idxX w < 2 := by exact_mod_cast hlt2
      omega
    have hk_adj : -1 ≤ idxY w - idxY z ∧ idxY w - idxY z ≤ 1 := by
      have h1 := (abs_le.mp him_diff).1
      have h2 := (abs_le.mp him_diff).2
      have hf1 : (idxY z : ℝ) ≤ (z - z₀).im / h := Int.floor_le _
      have hf2 : (z - z₀).im / h < (idxY z : ℝ) + 1 := Int.lt_floor_add_one _
      have hw1 : (idxY w : ℝ) ≤ (w - z₀).im / h := Int.floor_le _
      have hw2 : (w - z₀).im / h < (idxY w : ℝ) + 1 := Int.lt_floor_add_one _
      have hlt1 : (idxY w : ℝ) - (idxY z : ℝ) < 2 := by linarith
      have hlt2 : (idxY z : ℝ) - (idxY w : ℝ) < 2 := by linarith
      have hi1 : idxY w - idxY z < 2 := by exact_mod_cast hlt1
      have hi2 : idxY z - idxY w < 2 := by exact_mod_cast hlt2
      omega
    have hdz : ‖z - pt (idxX z) (idxY z)‖ ≤ δ := by
      have := hcell_dist z; dsimp [h] at this; linarith
    have hdw_cell : ‖w - pt (idxX w) (idxY w)‖ ≤ δ := by
      have := hcell_dist w; dsimp [h] at this; linarith
    have hdw_z : ‖w - pt (idxX z) (idxY z)‖ ≤ δ := by
      have h1 := hcell_dist z
      calc ‖w - pt (idxX z) (idxY z)‖ = ‖(w - z) + (z - pt (idxX z) (idxY z))‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖z - pt (idxX z) (idxY z)‖ := norm_add_le _ _
        _ ≤ h + 2 * h := by linarith
        _ ≤ δ := by dsimp [h]; linarith
    have hleft : φ w = stepLift w (grid (idxX z) (idxY z)) := by
      dsimp [φ]
      rw [hgrid_adj (idxX z) (idxY z) (idxX w) (idxY w) hj_adj hk_adj]
      exact hstep_tri (hpt_dist _ _ _ _ hj_adj hk_adj) hdw_cell hdw_z (hgrid_proj _ _)
    have hright : stepLift w (φ z) = stepLift w (grid (idxX z) (idxY z)) := by
      dsimp [φ]
      exact hstep_tri hdz (by dsimp [h] at hzw; linarith) hdw_z (hgrid_proj _ _)
    rw [hleft, hright]
  -- Local Lipschitz bound `‖φ w - φ z‖ ≤ (√M₁ / √m₂) * ‖w - z‖` for `‖w - z‖ ≤ h`
  let K_lip : ℝ := Real.sqrt M₁ / Real.sqrt m₂
  have hK_lip0 : 0 < K_lip := by positivity
  have hφ_lip : ∀ z w : ℂ, ‖w - z‖ ≤ h → ‖φ w - φ z‖ ≤ K_lip * ‖w - z‖ := by
    intro z w hzw
    have hstep := hφ_step z w hzw
    have hnear : ‖φ w - φ z‖ < r_min / 4 := by
      rw [hstep]
      exact (hstep_spec (by dsimp [h] at hzw; linarith) (hφ_proj z)).2
    have hdist_le : riemannianDist Γ Λ₂ (φ z) (φ w) ≤ Real.sqrt M₁ * ‖w - z‖ := by
      rw [hφ_proj z, hφ_proj w]
      have heq : riemannianDist Γ Λ₂ (e ⟨z⟩).val (e ⟨w⟩).val = riemannianDist Γ Λ₁ z w :=
        e.dist_eq ⟨z⟩ ⟨w⟩
      rw [heq]
      exact riemannianDist_le_sqrt_mul_norm Λ₁ (fun u => (hbounds₁ u).2) z w
    -- Show `√m₂ * ‖φ w - φ z‖ ≤ √M₁ * ‖w - z‖` by `le_of_forall_pos_le_add`
    have hmul : Real.sqrt m₂ * ‖φ w - φ z‖ ≤ Real.sqrt M₁ * ‖w - z‖ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let ε' := min ε (Real.sqrt m₂ * (r_min / 4) - Real.sqrt M₁ * ‖w - z‖)
      have hgap : 0 < Real.sqrt m₂ * (r_min / 4) - Real.sqrt M₁ * ‖w - z‖ := by
        have : Real.sqrt M₁ * ‖w - z‖ ≤ Real.sqrt M₁ * δ :=
          mul_le_mul_of_nonneg_left (by dsimp [h] at hzw; linarith) (Real.sqrt_nonneg M₁)
        linarith
      have hε' : 0 < ε' := lt_min hε hgap
      have hlt : riemannianDist Γ Λ₂ (φ z) (φ w) < Real.sqrt M₁ * ‖w - z‖ + ε' := by linarith
      obtain ⟨w₂, hw₂_eq, hw₂_lt⟩ := exists_rep_norm_lt_of_riemannianDist_lt Λ₂ hm₂0
        (fun u => (hbounds₂ u).1) (r := (Real.sqrt M₁ * ‖w - z‖ + ε') / Real.sqrt m₂) (by
          rw [mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hm₂0))]; exact hlt)
      have hw₂_small : ‖w₂ - φ z‖ < r_min / 4 := by
        have h1 : Real.sqrt M₁ * ‖w - z‖ + ε' ≤ Real.sqrt m₂ * (r_min / 4) := by
          have : ε' ≤ Real.sqrt m₂ * (r_min / 4) - Real.sqrt M₁ * ‖w - z‖ := min_le_right _ _
          linarith
        have h2 : (Real.sqrt M₁ * ‖w - z‖ + ε') / Real.sqrt m₂ ≤ r_min / 4 :=
          (div_le_iff₀' (Real.sqrt_pos.mpr hm₂0)).mpr h1
        linarith
      have hw₂_is_φw : w₂ = φ w := by
        have hmem : Γ.mem (w₂ - φ w) := torus_eq_iff_sub_mem.mp hw₂_eq
        have hnorm : ‖w₂ - φ w‖ < r_min := by
          calc ‖w₂ - φ w‖ = ‖(w₂ - φ z) - (φ w - φ z)‖ := by congr 1; abel
            _ ≤ ‖w₂ - φ z‖ + ‖φ w - φ z‖ := norm_sub_le _ _
            _ < r_min / 4 + r_min / 4 := add_lt_add hw₂_small hnear
            _ < r_min := by linarith
        by_contra hne
        have hge := hmin_lat _ hmem (sub_ne_zero.mpr hne)
        linarith
      rw [hw₂_is_φw] at hw₂_lt
      have hle_ε' : Real.sqrt m₂ * ‖φ w - φ z‖ < Real.sqrt M₁ * ‖w - z‖ + ε' := by
        have := (lt_div_iff₀' (Real.sqrt_pos.mpr hm₂0)).mp hw₂_lt
        linarith
      have : ε' ≤ ε := min_le_left _ _
      linarith
    have hdiv := (le_div_iff₀' (Real.sqrt_pos.mpr hm₂0)).mpr hmul
    calc ‖φ w - φ z‖ ≤ Real.sqrt M₁ * ‖w - z‖ / Real.sqrt m₂ := hdiv
      _ = K_lip * ‖w - z‖ := by dsimp [K_lip]; ring
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨min h (ε / (K_lip + 1)), lt_min hh0 (by positivity), fun w hw => ?_⟩
    rw [Complex.dist_eq] at hw ⊢
    have hw_h : ‖w - z‖ ≤ h := le_of_lt (lt_of_lt_of_le hw (min_le_left _ _))
    have hw_ε : ‖w - z‖ < ε / (K_lip + 1) := lt_of_lt_of_le hw (min_le_right _ _)
    calc ‖φ w - φ z‖ ≤ K_lip * ‖w - z‖ := hφ_lip z w hw_h
      _ ≤ (K_lip + 1) * ‖w - z‖ := by nlinarith [norm_nonneg (w - z)]
      _ < (K_lip + 1) * (ε / (K_lip + 1)) := mul_lt_mul_of_pos_left hw_ε (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hφ_equivar : ∀ z γ : ℂ, Γ.mem γ → Γ.mem (φ (z + γ) - φ z) := by
    intro z γ hγ
    apply torus_eq_iff_sub_mem.mp
    rw [hφ_proj (z + γ), hφ_proj z]
    have hq : ((z + γ : ℂ) : Γ.Torus) = (z : Γ.Torus) :=
      torus_eq_iff_sub_mem.mpr (by simpa using hγ)
    rw [hq]
  exact ⟨φ, h, K_lip, hh0, hK_lip0, hφ_z0, hφ_proj, hφ_lip, hφ_cont, hφ_equivar⟩

/-- A continuous map `ℂ → ℂ` taking values in the discrete lattice `Γ` and vanishing at `z₀`
is identically zero. -/
private lemma eq_zero_of_continuous_mem_lattice {Γ : Lattice2D} {g : ℂ → ℂ}
    (hg : Continuous g) (hmem : ∀ z, Γ.mem (g z)) {z₀ : ℂ} (hz₀ : g z₀ = 0) :
    ∀ z : ℂ, g z = 0 := by
  obtain ⟨r_min, hr_min, hmin_lat⟩ := exists_min_lattice_norm Γ
  have hopen : IsOpen {z : ℂ | g z = 0} := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuous_iff.mp hg z r_min hr_min
    refine ⟨δ, hδ0, fun w hw => ?_⟩
    have hlt : ‖g w - g z‖ < r_min := by simpa [Complex.dist_eq] using hδ w hw
    rw [Set.mem_ofPred_eq] at hz ⊢
    rw [hz, sub_zero] at hlt
    by_contra hne
    have hge := hmin_lat (g w) (hmem w) hne
    linarith
  have hclosed : IsClosed {z : ℂ | g z = 0} :=
    isClosed_eq hg continuous_const
  have huniv : {z : ℂ | g z = 0} = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨z₀, hz₀⟩
  intro z
  have : z ∈ ({w : ℂ | g w = 0} : Set ℂ) := by rw [huniv]; trivial
  exact this

/-! ### Section 3: Uniform `O(h²)` local similarity approximation & global orientation constancy -/

private lemma rInner_eq_polarization (u v : ℂ) :
    2 * rInner u v = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have huv : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hu, hv, huv]
  simp only [Lattice2D.rInner]
  ring

private lemma rInner_sq_add_I_mul_sq (w a : ℂ) :
    (rInner w a) ^ 2 + (rInner w (Complex.I * a)) ^ 2 = ‖w‖ ^ 2 * ‖a‖ ^ 2 := by
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hw, ha]
  simp only [Lattice2D.rInner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma abs_rInner_le_mul (u v : ℂ) : |rInner u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : (rInner u v) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [rInner_sq_add_I_mul_sq u v, sq_nonneg (rInner u (Complex.I * v))]
  have h2 : (rInner u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by nlinarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))] at h3

private lemma norm_mul_le_abs_rInner_add (w a : ℂ) :
    ‖w‖ * ‖a‖ ≤ |rInner w a| + |rInner w (Complex.I * a)| := by
  have hsq : (‖w‖ * ‖a‖) ^ 2 ≤ (|rInner w a| + |rInner w (Complex.I * a)|) ^ 2 := by
    have h1 := rInner_sq_add_I_mul_sq w a
    have h2 : |rInner w a| ^ 2 = (rInner w a) ^ 2 := sq_abs _
    have h3 : |rInner w (Complex.I * a)| ^ 2 = (rInner w (Complex.I * a)) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (rInner w a), abs_nonneg (rInner w (Complex.I * a))]
  have h4 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg w) (norm_nonneg a)),
       Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h4

private noncomputable def polarC4 (lmax C_d h₁ : ℝ) : ℝ :=
  let B_F : ℝ := 4 * lmax + C_d * h₁ + 1
  let C_sq : ℝ := (2 * B_F) * C_d
  let C_ip : ℝ := (3 / 2 : ℝ) * C_sq
  (B_F ^ 2 + lmax ^ 2) * C_sq + C_ip ^ 2 * h₁

private noncomputable def polarCLin (lmin lmax C_d h₁ : ℝ) : ℝ :=
  let B_F : ℝ := 4 * lmax + C_d * h₁ + 1
  let C_sq : ℝ := (2 * B_F) * C_d
  let C_ip : ℝ := (3 / 2 : ℝ) * C_sq
  let C_4 : ℝ := polarC4 lmax C_d h₁
  let C_q : ℝ := C_4 / (lmin ^ 2)
  let C_b : ℝ := (C_ip + C_q + C_sq) / (lmin / 2)
  let C_w : ℝ := (C_ip + 2 * C_sq + 2 * C_ip + C_ip + 2 * C_ip + 2 * C_sq + 5 * B_F * C_b) / (lmin / 2)
  C_w + 2 * C_b

/-- Pure 2D polarization + similarity approximation for a map `F : ℂ → ℂ` on the disk `‖u‖ ≤ 2`
that preserves distances up to scale `lam0 ∈ [lmin, lmax]` with error `C_d * h`. -/
private lemma local_polar_approx {lmin lmax C_d h₁ h lam0 : ℝ}
    (hlmin0 : 0 < lmin) (hC_d0 : 0 ≤ C_d) (hh₁0 : 0 < h₁)
    (hh : 0 < h) (hh₁ : h ≤ h₁) (hlam_l : lmin ≤ lam0) (hlam_u : lam0 ≤ lmax)
    (hh_d : h ≤ lmin / (2 * C_d + 1))
    (hh_4 : h ≤ lmin ^ 4 / (2 * polarC4 lmax C_d h₁ + 1))
    (F : ℂ → ℂ) (hF0 : F 0 = 0)
    (hF_dist : ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 → |‖F u - F v‖ - lam0 * ‖u - v‖| ≤ C_d * h) :
    let q : ℂ := starRingEnd ℂ (F 1) * F Complex.I
    q.im ≠ 0 ∧
    (∀ u : ℂ, ‖u‖ ≤ 2 →
      if 0 < q.im
      then ‖F u - F 1 * u‖ ≤ polarCLin lmin lmax C_d h₁ * h
      else ‖F u - F 1 * starRingEnd ℂ u‖ ≤ polarCLin lmin lmax C_d h₁ * h) := by
  have hlmax0 : 0 < lmax := lt_of_lt_of_le hlmin0 (le_trans hlam_l hlam_u)
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le hlmin0 hlam_l
  let B_F : ℝ := 4 * lmax + C_d * h₁ + 1
  have hB_F : 0 < B_F := by positivity
  let C_sq : ℝ := (2 * B_F) * C_d
  have hC_sq0 : 0 ≤ C_sq := by positivity
  let C_ip : ℝ := (3 / 2 : ℝ) * C_sq
  have hC_ip0 : 0 ≤ C_ip := by positivity
  let C_4 : ℝ := polarC4 lmax C_d h₁
  have hC_4_eq : C_4 = (B_F ^ 2 + lmax ^ 2) * C_sq + C_ip ^ 2 * h₁ := rfl
  have hC_40 : 0 ≤ C_4 := by rw [hC_4_eq]; positivity
  let C_q : ℝ := C_4 / (lmin ^ 2)
  let C_b : ℝ := (C_ip + C_q + C_sq) / (lmin / 2)
  let C_w : ℝ := (C_ip + 2 * C_sq + 2 * C_ip + C_ip + 2 * C_ip + 2 * C_sq + 5 * B_F * C_b) / (lmin / 2)
  let C_lin : ℝ := polarCLin lmin lmax C_d h₁
  have hC_lin_eq : C_lin = C_w + 2 * C_b := rfl
  have hCdh1_nn : 0 ≤ C_d * h₁ := mul_nonneg hC_d0 (le_of_lt hh₁0)
  have hF_norm_le : ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 → ‖F u - F v‖ + lam0 * ‖u - v‖ ≤ 2 * B_F := by
    intro u v hu hv
    have h1 := (abs_le.mp (hF_dist u v hu hv)).2
    have huv : ‖u - v‖ ≤ 4 := by
      calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ 4 := by linarith only [hu, hv]
    have h2 : lam0 * ‖u - v‖ ≤ 4 * lmax := by
      have := mul_le_mul hlam_u huv (norm_nonneg _) (le_of_lt hlmax0)
      linarith only [this]
    have h3 : C_d * h ≤ C_d * h₁ := mul_le_mul_of_nonneg_left hh₁ hC_d0
    dsimp [B_F]; linarith only [h1, h2, h3, hCdh1_nn]
  have hF_sq : ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 →
      |‖F u - F v‖ ^ 2 - lam0 ^ 2 * ‖u - v‖ ^ 2| ≤ C_sq * h := by
    intro u v hu hv
    have hdiff : ‖F u - F v‖ ^ 2 - lam0 ^ 2 * ‖u - v‖ ^ 2 =
        (‖F u - F v‖ - lam0 * ‖u - v‖) * (‖F u - F v‖ + lam0 * ‖u - v‖) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (le_of_lt hlam0_pos) (norm_nonneg _)))]
    have h1 := hF_dist u v hu hv
    have h2 := hF_norm_le u v hu hv
    have hprod := mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (mul_nonneg (le_of_lt hlam0_pos) (norm_nonneg _)))
      (mul_nonneg hC_d0 (le_of_lt hh))
    dsimp [C_sq]; linarith only [hprod]
  have hF_ip : ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 →
      |rInner (F u) (F v) - lam0 ^ 2 * rInner u v| ≤ C_ip * h := by
    intro u v hu hv
    have hp1 := rInner_eq_polarization (F u) (F v)
    have hp2 := rInner_eq_polarization u v
    have hu0 : |‖F u‖ ^ 2 - lam0 ^ 2 * ‖u‖ ^ 2| ≤ C_sq * h := by
      simpa [hF0] using hF_sq u 0 hu (by simp)
    have hv0 : |‖F v‖ ^ 2 - lam0 ^ 2 * ‖v‖ ^ 2| ≤ C_sq * h := by
      simpa [hF0] using hF_sq v 0 hv (by simp)
    have huv := hF_sq u v hu hv
    have h2 : 2 * (rInner (F u) (F v) - lam0 ^ 2 * rInner u v) =
        (‖F u‖ ^ 2 - lam0 ^ 2 * ‖u‖ ^ 2) + (‖F v‖ ^ 2 - lam0 ^ 2 * ‖v‖ ^ 2) -
        (‖F u - F v‖ ^ 2 - lam0 ^ 2 * ‖u - v‖ ^ 2) := by
      linear_combination hp1 - lam0 ^ 2 * hp2
    have habs : |2 * (rInner (F u) (F v) - lam0 ^ 2 * rInner u v)| ≤ 3 * C_sq * h := by
      rw [h2]
      have htri1 := abs_sub ((‖F u‖ ^ 2 - lam0 ^ 2 * ‖u‖ ^ 2) + (‖F v‖ ^ 2 - lam0 ^ 2 * ‖v‖ ^ 2))
        (‖F u - F v‖ ^ 2 - lam0 ^ 2 * ‖u - v‖ ^ 2)
      have htri2 := abs_add_le (‖F u‖ ^ 2 - lam0 ^ 2 * ‖u‖ ^ 2) (‖F v‖ ^ 2 - lam0 ^ 2 * ‖v‖ ^ 2)
      linarith only [htri1, htri2, hu0, hv0, huv]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    dsimp [C_ip]; linarith only [habs]
  have hFu_le_BF : ∀ u : ℂ, ‖u‖ ≤ 2 → ‖F u‖ ≤ B_F := by
    intro u hu
    have h1 := (abs_le.mp (by simpa [hF0] using hF_dist u 0 hu (by simp))).2
    have h2 : lam0 * ‖u‖ ≤ 2 * lmax := by
      have := mul_le_mul hlam_u hu (norm_nonneg u) (le_of_lt hlmax0)
      linarith only [this]
    have h3 : C_d * h ≤ C_d * h₁ := mul_le_mul_of_nonneg_left hh₁ hC_d0
    dsimp [B_F]; linarith only [h1, h2, h3, hlmax0]
  let a : ℂ := F 1
  let b : ℂ := F Complex.I
  have ha_norm : |‖a‖ - lam0| ≤ C_d * h := by simpa [a, hF0] using hF_dist 1 0 (by norm_num) (by simp)
  have ha_sq : |‖a‖ ^ 2 - lam0 ^ 2| ≤ C_sq * h := by simpa [a, hF0] using hF_sq 1 0 (by norm_num) (by simp)
  have hb_sq : |‖b‖ ^ 2 - lam0 ^ 2| ≤ C_sq * h := by simpa [b, hF0] using hF_sq Complex.I 0 (by simp) (by simp)
  have ha_ge : lmin / 2 ≤ ‖a‖ := by
    have h2 : C_d * h ≤ lmin / 2 := by
      have hden : 0 < 2 * C_d + 1 := by positivity
      have hmul : (2 * C_d + 1) * h ≤ lmin := (le_div_iff₀' hden).mp hh_d
      linarith only [hmul, hh]
    have h3 := (abs_le.mp ha_norm).1
    linarith only [h2, h3, hlam_l]
  have ha_le_B : ‖a‖ ≤ B_F := hFu_le_BF 1 (by norm_num)
  have hb_le_B : ‖b‖ ≤ B_F := hFu_le_BF Complex.I (by simp)
  have hab_ip : |rInner a b| ≤ C_ip * h := by
    have h := hF_ip 1 Complex.I (by norm_num) (by simp)
    have hri : rInner (1 : ℂ) Complex.I = 0 := by
      simp only [Lattice2D.rInner, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring
    simpa [a, b, hri] using h
  let q : ℂ := starRingEnd ℂ a * b
  have hq_re : q.re = rInner a b := by
    simp only [q, Lattice2D.rInner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hq_norm_sq : q.re ^ 2 + q.im ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have h1 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖q‖ = ‖a‖ * ‖b‖ := by simp [q]
    rw [← h1, h2]; ring
  have hprod_sq : |‖a‖ ^ 2 * ‖b‖ ^ 2 - lam0 ^ 4| ≤ (B_F ^ 2 + lmax ^ 2) * C_sq * h := by
    have heq : ‖a‖ ^ 2 * ‖b‖ ^ 2 - lam0 ^ 4 =
        ‖a‖ ^ 2 * (‖b‖ ^ 2 - lam0 ^ 2) + lam0 ^ 2 * (‖a‖ ^ 2 - lam0 ^ 2) := by ring
    rw [heq]
    have htri := abs_add_le (‖a‖ ^ 2 * (‖b‖ ^ 2 - lam0 ^ 2)) (lam0 ^ 2 * (‖a‖ ^ 2 - lam0 ^ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖a‖), abs_of_nonneg (sq_nonneg lam0)] at htri
    have ha2 : ‖a‖ ^ 2 ≤ B_F ^ 2 := by nlinarith only [ha_le_B, norm_nonneg a]
    have hl2 : lam0 ^ 2 ≤ lmax ^ 2 := by nlinarith only [hlam_u, hlam0_pos]
    have ht1 := mul_le_mul ha2 hb_sq (abs_nonneg _) (sq_nonneg B_F)
    have ht2 := mul_le_mul hl2 ha_sq (abs_nonneg _) (sq_nonneg lmax)
    linarith only [htri, ht1, ht2]
  have hqim_sq : |q.im ^ 2 - lam0 ^ 4| ≤ C_4 * h := by
    have heq : q.im ^ 2 - lam0 ^ 4 = (‖a‖ ^ 2 * ‖b‖ ^ 2 - lam0 ^ 4) - q.re ^ 2 := by
      linarith only [hq_norm_sq]
    rw [heq]
    have htri := abs_sub (‖a‖ ^ 2 * ‖b‖ ^ 2 - lam0 ^ 4) (q.re ^ 2)
    rw [abs_of_nonneg (sq_nonneg q.re)] at htri
    have hre2 : q.re ^ 2 ≤ (C_ip * h) ^ 2 := by
      rw [hq_re]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hC_ip0 (le_of_lt hh))]; exact hab_ip)
    have hre2' : (C_ip * h) ^ 2 ≤ C_ip ^ 2 * h₁ * h := by
      have : C_ip ^ 2 * h * h ≤ C_ip ^ 2 * h₁ * h := by
        have := mul_le_mul_of_nonneg_left hh₁ (sq_nonneg C_ip)
        exact mul_le_mul_of_nonneg_right this (le_of_lt hh)
      linarith only [this]
    rw [hC_4_eq]; linarith only [htri, hprod_sq, hre2, hre2']
  have hC4h : C_4 * h ≤ lmin ^ 4 / 2 := by
    have hden : 0 < 2 * C_4 + 1 := by positivity
    have hmul : (2 * C_4 + 1) * h ≤ lmin ^ 4 := (le_div_iff₀' hden).mp hh_4
    linarith only [hmul, hh]
  have hqim_pos_sq : lmin ^ 4 / 2 ≤ q.im ^ 2 := by
    have h1 := (abs_le.mp hqim_sq).1
    have h2 : lmin ^ 4 ≤ lam0 ^ 4 := by
      have h2a : lmin ^ 2 ≤ lam0 ^ 2 := by nlinarith only [hlmin0, hlam_l]
      nlinarith only [h2a, sq_nonneg lmin, sq_nonneg lam0]
    linarith only [h1, h2, hC4h]
  have hqim_ne : q.im ≠ 0 := by
    intro h0
    rw [h0] at hqim_pos_sq
    have : 0 < lmin ^ 4 / 2 := by positivity
    linarith only [hqim_pos_sq, this]
  refine ⟨hqim_ne, fun u hu_norm => ?_⟩
  let s : ℝ := if 0 < q.im then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_qim : s * q.im = |q.im| := by
    dsimp [s]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · have hneg : q.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hqim_ne
      rw [abs_of_neg hneg]; ring
  have hqim_abs_err : |(|q.im|) - lam0 ^ 2| ≤ C_q * h := by
    have hfact : |q.im ^ 2 - lam0 ^ 4| = |(|q.im|) - lam0 ^ 2| * (|q.im| + lam0 ^ 2) := by
      have heq : q.im ^ 2 - lam0 ^ 4 = (|q.im| - lam0 ^ 2) * (|q.im| + lam0 ^ 2) := by
        have : |q.im| ^ 2 = q.im ^ 2 := sq_abs q.im
        nlinarith only [this]
      rw [heq, abs_mul, abs_of_nonneg (a := |q.im| + lam0 ^ 2) (add_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hden : lmin ^ 2 ≤ |q.im| + lam0 ^ 2 := by
      have : lmin ^ 2 ≤ lam0 ^ 2 := by nlinarith only [hlmin0, hlam_l]
      linarith only [this, abs_nonneg q.im]
    have hmul : lmin ^ 2 * |(|q.im|) - lam0 ^ 2| ≤ C_4 * h := by
      have h1 := mul_le_mul_of_nonneg_left hden (abs_nonneg (|q.im| - lam0 ^ 2))
      linarith only [h1, hfact, hqim_sq]
    have hdiv := (le_div_iff₀' (by positivity : 0 < lmin ^ 2)).mpr hmul
    calc |(|q.im|) - lam0 ^ 2| ≤ C_4 * h / lmin ^ 2 := hdiv
      _ = C_q * h := by dsimp [C_q]; ring
  have hb_approx : ‖b - (s : ℂ) * Complex.I * a‖ ≤ C_b * h := by
    have hmul_id : starRingEnd ℂ a * (b - (s : ℂ) * Complex.I * a) =
        q - (s : ℂ) * Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      have hconj_a : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp [q]
      calc starRingEnd ℂ a * (b - (s : ℂ) * Complex.I * a)
          = starRingEnd ℂ a * b - (s : ℂ) * Complex.I * (starRingEnd ℂ a * a) := by ring
        _ = _ := by rw [hconj_a]
    have hnorm_lhs : ‖a‖ * ‖b - (s : ℂ) * Complex.I * a‖ =
        ‖q - (s : ℂ) * Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [← hmul_id, norm_mul, Complex.norm_conj]
    have hre_diff : (q - (s : ℂ) * Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)).re = q.re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have him_diff : (q - (s : ℂ) * Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)).im = q.im - s * ‖a‖ ^ 2 := by
      simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have him_abs : |q.im - s * ‖a‖ ^ 2| ≤ (C_q + C_sq) * h := by
      have heq : q.im - s * ‖a‖ ^ 2 = s * ((|q.im| - lam0 ^ 2) - (‖a‖ ^ 2 - lam0 ^ 2)) := by
        symm
        calc s * ((|q.im| - lam0 ^ 2) - (‖a‖ ^ 2 - lam0 ^ 2))
            = s * (s * q.im - ‖a‖ ^ 2) := by rw [← hs_qim]; ring
          _ = s ^ 2 * q.im - s * ‖a‖ ^ 2 := by ring
          _ = q.im - s * ‖a‖ ^ 2 := by rw [hs_sq, one_mul]
      rw [heq, abs_mul, hs_abs, one_mul]
      have htri := abs_sub (|q.im| - lam0 ^ 2) (‖a‖ ^ 2 - lam0 ^ 2)
      linarith only [htri, hqim_abs_err, ha_sq]
    have hnorm_rhs : ‖q - (s : ℂ) * Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ)‖ ≤ (C_ip + C_q + C_sq) * h := by
      have hn := Complex.norm_le_abs_re_add_abs_im (q - (s : ℂ) * Complex.I * ((‖a‖ ^ 2 : ℝ) : ℂ))
      rw [hre_diff, him_diff, hq_re] at hn
      linarith only [hn, hab_ip, him_abs]
    have hmul : (lmin / 2) * ‖b - (s : ℂ) * Complex.I * a‖ ≤ (C_ip + C_q + C_sq) * h := by
      have := mul_le_mul_of_nonneg_right ha_ge (norm_nonneg (b - (s : ℂ) * Complex.I * a))
      linarith only [this, hnorm_lhs, hnorm_rhs]
    have hdiv := (le_div_iff₀' (by positivity : 0 < lmin / 2)).mpr hmul
    calc ‖b - (s : ℂ) * Complex.I * a‖ ≤ (C_ip + C_q + C_sq) * h / (lmin / 2) := hdiv
      _ = C_b * h := by dsimp [C_b]; ring
  have hux : |u.re| ≤ 2 := le_trans (Complex.abs_re_le_norm u) hu_norm
  have huy : |u.im| ≤ 2 := le_trans (Complex.abs_im_le_norm u) hu_norm
  have hFu_le_B : ‖F u‖ ≤ B_F := hFu_le_BF u hu_norm
  let w : ℂ := F u - (u.re • a + u.im • b)
  have hw_le : ‖w‖ ≤ 5 * B_F := by
    have h1 : ‖u.re • a + u.im • b‖ ≤ 4 * B_F := by
      have h1a := mul_le_mul hux ha_le_B (norm_nonneg a) (by norm_num)
      have h1b := mul_le_mul huy hb_le_B (norm_nonneg b) (by norm_num)
      calc ‖u.re • a + u.im • b‖ ≤ ‖u.re • a‖ + ‖u.im • b‖ := norm_add_le _ _
        _ = |u.re| * ‖a‖ + |u.im| * ‖b‖ := by simp
        _ ≤ 2 * B_F + 2 * B_F := add_le_add h1a h1b
        _ = 4 * B_F := by ring
    calc ‖w‖ ≤ ‖F u‖ + ‖u.re • a + u.im • b‖ := norm_sub_le _ _
      _ ≤ B_F + 4 * B_F := add_le_add hFu_le_B h1
      _ = 5 * B_F := by ring
  have hwa : |rInner w a| ≤ (C_ip + 2 * C_sq + 2 * C_ip) * h := by
    have heq : rInner w a =
        (rInner (F u) a - lam0 ^ 2 * u.re) - u.re * (‖a‖ ^ 2 - lam0 ^ 2) - u.im * rInner a b := by
      have hna : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hna]; dsimp [w]
      simp only [Lattice2D.rInner, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h1 : |rInner (F u) a - lam0 ^ 2 * u.re| ≤ C_ip * h := by
      have := hF_ip u 1 hu_norm (by norm_num)
      have hri : rInner u 1 = u.re := by
        simp only [Lattice2D.rInner, Complex.one_re, Complex.one_im]; ring
      simpa [a, hri] using this
    rw [heq]
    have ht1 := abs_sub ((rInner (F u) a - lam0 ^ 2 * u.re) - u.re * (‖a‖ ^ 2 - lam0 ^ 2)) (u.im * rInner a b)
    have ht2 := abs_sub (rInner (F u) a - lam0 ^ 2 * u.re) (u.re * (‖a‖ ^ 2 - lam0 ^ 2))
    rw [abs_mul] at ht1
    rw [abs_mul] at ht2
    have hm1 := mul_le_mul hux ha_sq (abs_nonneg _) (by norm_num)
    have hm2 := mul_le_mul huy hab_ip (abs_nonneg _) (by norm_num)
    linarith only [ht1, ht2, h1, hm1, hm2]
  have hwb : |rInner w b| ≤ (C_ip + 2 * C_ip + 2 * C_sq) * h := by
    have heq : rInner w b =
        (rInner (F u) b - lam0 ^ 2 * u.im) - u.re * rInner a b - u.im * (‖b‖ ^ 2 - lam0 ^ 2) := by
      have hnb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnb]; dsimp [w]
      simp only [Lattice2D.rInner, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h1 : |rInner (F u) b - lam0 ^ 2 * u.im| ≤ C_ip * h := by
      have := hF_ip u Complex.I hu_norm (by simp)
      have hri : rInner u Complex.I = u.im := by
        simp only [Lattice2D.rInner, Complex.I_re, Complex.I_im]; ring
      simpa [b, hri] using this
    rw [heq]
    have ht1 := abs_sub ((rInner (F u) b - lam0 ^ 2 * u.im) - u.re * rInner a b) (u.im * (‖b‖ ^ 2 - lam0 ^ 2))
    have ht2 := abs_sub (rInner (F u) b - lam0 ^ 2 * u.im) (u.re * rInner a b)
    rw [abs_mul] at ht1
    rw [abs_mul] at ht2
    have hm1 := mul_le_mul hux hab_ip (abs_nonneg _) (by norm_num)
    have hm2 := mul_le_mul huy hb_sq (abs_nonneg _) (by norm_num)
    linarith only [ht1, ht2, h1, hm1, hm2]
  have hwIa : |rInner w (Complex.I * a)| ≤ (C_ip + 2 * C_ip + 2 * C_sq + 5 * B_F * C_b) * h := by
    have hscale : |rInner w (Complex.I * a)| = |rInner w ((s : ℂ) * Complex.I * a)| := by
      have heq : rInner w ((s : ℂ) * Complex.I * a) = s * rInner w (Complex.I * a) := by
        simp only [Lattice2D.rInner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [heq, abs_mul, hs_abs, one_mul]
    rw [hscale]
    have hdiff : rInner w ((s : ℂ) * Complex.I * a) =
        rInner w b - rInner w (b - (s : ℂ) * Complex.I * a) := by
      simp only [Lattice2D.rInner, Complex.sub_re, Complex.sub_im]; ring
    rw [hdiff]
    have ht := abs_sub (rInner w b) (rInner w (b - (s : ℂ) * Complex.I * a))
    have hcs := abs_rInner_le_mul w (b - (s : ℂ) * Complex.I * a)
    have hprod : ‖w‖ * ‖b - (s : ℂ) * Complex.I * a‖ ≤ 5 * B_F * (C_b * h) :=
      mul_le_mul hw_le hb_approx (norm_nonneg _) (by positivity)
    linarith only [ht, hwb, hcs, hprod]
  have hw_norm : ‖w‖ ≤ C_w * h := by
    have h1 := norm_mul_le_abs_rInner_add w a
    have h2 : (lmin / 2) * ‖w‖ ≤ ‖w‖ * ‖a‖ := by
      have := mul_le_mul_of_nonneg_left ha_ge (norm_nonneg w)
      linarith only [this]
    have h3 : (lmin / 2) * ‖w‖ ≤
        (C_ip + 2 * C_sq + 2 * C_ip + C_ip + 2 * C_ip + 2 * C_sq + 5 * B_F * C_b) * h := by
      linarith only [h1, h2, hwa, hwIa]
    have hdiv := (le_div_iff₀' (by positivity : 0 < lmin / 2)).mpr h3
    calc ‖w‖ ≤ _ / (lmin / 2) := hdiv
      _ = C_w * h := by dsimp [C_w]; ring
  have hFu_lin : ‖F u - (u.re • a + u.im • ((s : ℂ) * Complex.I * a))‖ ≤ C_lin * h := by
    have heq : F u - (u.re • a + u.im • ((s : ℂ) * Complex.I * a)) =
        w + u.im • (b - (s : ℂ) * Complex.I * a) := by
      dsimp [w]; ring
    rw [heq]
    have hm := mul_le_mul huy hb_approx (norm_nonneg _) (by norm_num)
    calc ‖w + u.im • (b - (s : ℂ) * Complex.I * a)‖
        ≤ ‖w‖ + ‖u.im • (b - (s : ℂ) * Complex.I * a)‖ := norm_add_le _ _
      _ = ‖w‖ + |u.im| * ‖b - (s : ℂ) * Complex.I * a‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C_w * h + 2 * (C_b * h) := add_le_add hw_norm hm
      _ = C_lin * h := by rw [hC_lin_eq]; ring
  split_ifs with hpos
  · have hs1 : s = 1 := ite_eq_left hpos
    have halg : u.re • a + u.im • ((s : ℂ) * Complex.I * a) = a * u := by
      rw [hs1]; apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [halg] at hFu_lin
    exact hFu_lin
  · have hsm1 : s = -1 := ite_eq_right hpos
    have halg : u.re • a + u.im • ((s : ℂ) * Complex.I * a) = a * starRingEnd ℂ u := by
      rw [hsm1]; apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    rw [halg] at hFu_lin
    exact hFu_lin

private lemma local_similarity_and_sign {Γ : Lattice2D} {Λ₁ Λ₂ : ConformalFactor Γ}
    (hΛ₁ : ContDiff ℝ 1 Λ₁.toFun) (hΛ₂ : ContDiff ℝ 1 Λ₂.toFun)
    (e : TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂)
    {φ : ℂ → ℂ} {h_lip K_lip : ℝ} (hh_lip : 0 < h_lip) (hK_lip : 0 < K_lip)
    (hφ_proj : ∀ z : ℂ, (φ z : Γ.Torus) = (e ⟨z⟩).val)
    (hφ_lip : ∀ z w : ℂ, ‖w - z‖ ≤ h_lip → ‖φ w - φ z‖ ≤ K_lip * ‖w - z‖)
    (hφ_cont : Continuous φ) :
    ∃ (h₀ C_dist C_lin : ℝ) (s_pos : Bool),
      0 < h₀ ∧ 0 ≤ C_dist ∧ 0 ≤ C_lin ∧
      (∀ z₀ : ℂ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
        |‖φ (z₀ + (h : ℂ)) - φ z₀‖ - (Real.sqrt (Λ₁ z₀) / Real.sqrt (Λ₂ (φ z₀))) * h| ≤
          C_dist * h ^ 2) ∧
      (∀ z₀ : ℂ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
        let ψ : ℂ → ℂ := if s_pos then φ else fun z => starRingEnd ℂ (φ z)
        ∃ a : ℂ, ∀ z : ℂ, ‖z - z₀‖ ≤ 2 * h →
          ‖ψ z - (ψ z₀ + a * (z - z₀))‖ ≤ C_lin * h ^ 2) := by
  obtain ⟨m₁, M₁, hm₁0, hbounds₁⟩ := Λ₁.exists_pos_bounds
  obtain ⟨m₂, M₂, hm₂0, hbounds₂⟩ := Λ₂.exists_pos_bounds
  obtain ⟨L₁, hL₁0, hLip₁⟩ := sqrt_conformal_lipschitz Λ₁ hΛ₁
  obtain ⟨L₂, hL₂0, hLip₂⟩ := sqrt_conformal_lipschitz Λ₂ hΛ₂
  obtain ⟨r₁, C₁, hr₁0, hC₁0, hscale₁⟩ := riemannianDist_local_scaling Λ₁ hΛ₁
  obtain ⟨r₂, C₂, hr₂0, hC₂0, hscale₂⟩ := riemannianDist_local_scaling Λ₂ hΛ₂
  let sm₁ := Real.sqrt m₁
  let sM₁ := Real.sqrt M₁
  let sm₂ := Real.sqrt m₂
  let sM₂ := Real.sqrt M₂
  have hsm₁ : 0 < sm₁ := Real.sqrt_pos.mpr hm₁0
  have hsm₂ : 0 < sm₂ := Real.sqrt_pos.mpr hm₂0
  have hsM₁ : 0 < sM₁ := lt_of_lt_of_le hsm₁ (Real.sqrt_le_sqrt (le_trans (hbounds₁ 0).1 (hbounds₁ 0).2))
  have hsM₂ : 0 < sM₂ := lt_of_lt_of_le hsm₂ (Real.sqrt_le_sqrt (le_trans (hbounds₂ 0).1 (hbounds₂ 0).2))
  let lmin : ℝ := sm₁ / sM₂
  let lmax : ℝ := sM₁ / sm₂
  have hlmin0 : 0 < lmin := by positivity
  have hlmax0 : 0 < lmax := by positivity
  let lam : ℂ → ℝ := fun z => Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z))
  have hlam_bounds : ∀ z : ℂ, lmin ≤ lam z ∧ lam z ≤ lmax := by
    intro z
    have h1l : sm₁ ≤ Real.sqrt (Λ₁ z) := Real.sqrt_le_sqrt (hbounds₁ z).1
    have h1u : Real.sqrt (Λ₁ z) ≤ sM₁ := Real.sqrt_le_sqrt (hbounds₁ z).2
    have h2l : sm₂ ≤ Real.sqrt (Λ₂ (φ z)) := Real.sqrt_le_sqrt (hbounds₂ (φ z)).1
    have h2u : Real.sqrt (Λ₂ (φ z)) ≤ sM₂ := Real.sqrt_le_sqrt (hbounds₂ (φ z)).2
    have h2pos : 0 < Real.sqrt (Λ₂ (φ z)) := lt_of_lt_of_le hsm₂ h2l
    constructor
    · dsimp [lmin, lam]
      exact div_le_div₀ (Real.sqrt_nonneg _) h1l h2pos h2u
    · dsimp [lmax, lam]
      exact div_le_div₀ (le_of_lt hsM₁) h1u hsm₂ h2l
  -- Step 3a: Distance estimate on `‖z₁ - z₀‖ ≤ 2h, ‖z₂ - z₀‖ ≤ 2h`
  let h₁ : ℝ := min (min (r₁ / 4) (h_lip / 4)) (r₂ / (4 * K_lip))
  have hh₁0 : 0 < h₁ := by positivity
  let C_d : ℝ := (16 * C₁ + 8 * L₁ + 16 * C₂ * K_lip ^ 2 + 8 * L₂ * K_lip ^ 2) / sm₂
  have hC_d0 : 0 ≤ C_d := by positivity
  have hdist_approx : ∀ (z₀ : ℂ) (h : ℝ), 0 < h → h ≤ h₁ →
      ∀ z₁ z₂ : ℂ, ‖z₁ - z₀‖ ≤ 2 * h → ‖z₂ - z₀‖ ≤ 2 * h →
        |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖| ≤ C_d * h ^ 2 := by
    intro z₀ h hh hh₁ z₁ z₂ hz₁ hz₂
    have h12 : ‖z₂ - z₁‖ ≤ 4 * h := by
      calc ‖z₂ - z₁‖ = ‖(z₂ - z₀) - (z₁ - z₀)‖ := by congr 1; abel
        _ ≤ ‖z₂ - z₀‖ + ‖z₁ - z₀‖ := norm_sub_le _ _
        _ ≤ 4 * h := by linarith
    have h12_r1 : ‖z₂ - z₁‖ ≤ r₁ := by
      have : h ≤ r₁ / 4 := le_trans hh₁ (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have h12_lip : ‖z₂ - z₁‖ ≤ h_lip := by
      have : h ≤ h_lip / 4 := le_trans hh₁ (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have h10_lip : ‖z₁ - z₀‖ ≤ h_lip := by
      have : h ≤ h_lip / 4 := le_trans hh₁ (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    have hφ12_le : ‖φ z₂ - φ z₁‖ ≤ 4 * K_lip * h := by
      have := hφ_lip z₁ z₂ h12_lip; nlinarith
    have hφ10_le : ‖φ z₁ - φ z₀‖ ≤ 2 * K_lip * h := by
      have := hφ_lip z₀ z₁ h10_lip; nlinarith
    have hφ12_r2 : ‖φ z₂ - φ z₁‖ ≤ r₂ := by
      have : h ≤ r₂ / (4 * K_lip) := le_trans hh₁ (min_le_right _ _)
      have hmul : 4 * K_lip * h ≤ r₂ := (le_div_iff₀' (by positivity : 0 < 4 * K_lip)).mp this
      linarith
    have hs1 := hscale₁ z₁ z₂ h12_r1
    have hs2 := hscale₂ (φ z₁) (φ z₂) hφ12_r2
    have hd_eq : riemannianDist Γ Λ₂ (φ z₁) (φ z₂) = riemannianDist Γ Λ₁ z₁ z₂ := by
      rw [hφ_proj z₁, hφ_proj z₂]
      exact e.dist_eq ⟨z₁⟩ ⟨z₂⟩
    have hlip1 := hLip₁ z₀ z₁
    have hlip2 := hLip₂ (φ z₀) (φ z₁)
    have hE1 : |riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖| ≤
        (16 * C₁ + 8 * L₁) * h ^ 2 := by
      have htri : |riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖| ≤
          |riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₁) * ‖z₂ - z₁‖| +
          |Real.sqrt (Λ₁ z₁) - Real.sqrt (Λ₁ z₀)| * ‖z₂ - z₁‖ := by
        have heq : riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖ =
            (riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₁) * ‖z₂ - z₁‖) +
            (Real.sqrt (Λ₁ z₁) - Real.sqrt (Λ₁ z₀)) * ‖z₂ - z₁‖ := by ring
        rw [heq]
        calc |(riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₁) * ‖z₂ - z₁‖) +
                (Real.sqrt (Λ₁ z₁) - Real.sqrt (Λ₁ z₀)) * ‖z₂ - z₁‖|
            ≤ |riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₁) * ‖z₂ - z₁‖| +
              |(Real.sqrt (Λ₁ z₁) - Real.sqrt (Λ₁ z₀)) * ‖z₂ - z₁‖| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      have hsq1 : ‖z₂ - z₁‖ ^ 2 ≤ 16 * h ^ 2 := by nlinarith only [h12, norm_nonneg (z₂ - z₁), hh]
      have hC1 : C₁ * ‖z₂ - z₁‖ ^ 2 ≤ 16 * C₁ * h ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq1 hC₁0; linarith only [this]
      have hprod1 : |Real.sqrt (Λ₁ z₁) - Real.sqrt (Λ₁ z₀)| * ‖z₂ - z₁‖ ≤ 8 * L₁ * h ^ 2 := by
        have hlip1' : |Real.sqrt (Λ₁ z₁) - Real.sqrt (Λ₁ z₀)| ≤ 2 * L₁ * h := by
          have := mul_le_mul_of_nonneg_left hz₁ hL₁0; linarith only [hlip1, this]
        have := mul_le_mul hlip1' h12 (norm_nonneg _) (by positivity)
        linarith only [this]
      linarith only [htri, hs1, hC1, hprod1]
    have hE2 : |riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖| ≤
        (16 * C₂ * K_lip ^ 2 + 8 * L₂ * K_lip ^ 2) * h ^ 2 := by
      have htri : |riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖| ≤
          |riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₁)) * ‖φ z₂ - φ z₁‖| +
          |Real.sqrt (Λ₂ (φ z₁)) - Real.sqrt (Λ₂ (φ z₀))| * ‖φ z₂ - φ z₁‖ := by
        have heq : riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖ =
            (riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₁)) * ‖φ z₂ - φ z₁‖) +
            (Real.sqrt (Λ₂ (φ z₁)) - Real.sqrt (Λ₂ (φ z₀))) * ‖φ z₂ - φ z₁‖ := by ring
        rw [heq]
        calc |(riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₁)) * ‖φ z₂ - φ z₁‖) +
                (Real.sqrt (Λ₂ (φ z₁)) - Real.sqrt (Λ₂ (φ z₀))) * ‖φ z₂ - φ z₁‖|
            ≤ |riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₁)) * ‖φ z₂ - φ z₁‖| +
              |(Real.sqrt (Λ₂ (φ z₁)) - Real.sqrt (Λ₂ (φ z₀))) * ‖φ z₂ - φ z₁‖| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      have hsq2 : ‖φ z₂ - φ z₁‖ ^ 2 ≤ 16 * K_lip ^ 2 * h ^ 2 := by
        have := mul_le_mul hφ12_le hφ12_le (norm_nonneg _) (by positivity)
        linarith only [this]
      have hC2 : C₂ * ‖φ z₂ - φ z₁‖ ^ 2 ≤ 16 * C₂ * K_lip ^ 2 * h ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq2 hC₂0; linarith only [this]
      have hprod2 : |Real.sqrt (Λ₂ (φ z₁)) - Real.sqrt (Λ₂ (φ z₀))| * ‖φ z₂ - φ z₁‖ ≤
          8 * L₂ * K_lip ^ 2 * h ^ 2 := by
        have hlip2' : |Real.sqrt (Λ₂ (φ z₁)) - Real.sqrt (Λ₂ (φ z₀))| ≤ 2 * L₂ * K_lip * h := by
          have := mul_le_mul_of_nonneg_left hφ10_le hL₂0; linarith only [hlip2, this]
        have := mul_le_mul hlip2' hφ12_le (norm_nonneg _) (by positivity)
        linarith only [this]
      linarith only [htri, hs2, hC2, hprod2]
    have hcomb : |Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖| ≤
        (16 * C₁ + 8 * L₁ + 16 * C₂ * K_lip ^ 2 + 8 * L₂ * K_lip ^ 2) * h ^ 2 := by
      have heq : Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖ =
          -(riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖) +
          (riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖) := by rw [hd_eq]; ring
      rw [heq]
      have hadd := abs_add_le
        (-(riemannianDist Γ Λ₂ (φ z₁) (φ z₂) - Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖))
        (riemannianDist Γ Λ₁ z₁ z₂ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖)
      rw [abs_neg] at hadd
      linarith only [hadd, hE1, hE2]
    have hsq2_ge : sm₂ ≤ Real.sqrt (Λ₂ (φ z₀)) := Real.sqrt_le_sqrt (hbounds₂ (φ z₀)).1
    have hsq2_pos : 0 < Real.sqrt (Λ₂ (φ z₀)) := lt_of_lt_of_le hsm₂ hsq2_ge
    have hfact : Real.sqrt (Λ₂ (φ z₀)) * |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖| =
        |Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖| := by
      calc Real.sqrt (Λ₂ (φ z₀)) * |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖|
          = |Real.sqrt (Λ₂ (φ z₀))| * |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖| := by
              rw [abs_of_pos hsq2_pos]
        _ = |Real.sqrt (Λ₂ (φ z₀)) * (‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖)| := (abs_mul _ _).symm
        _ = |Real.sqrt (Λ₂ (φ z₀)) * ‖φ z₂ - φ z₁‖ - Real.sqrt (Λ₁ z₀) * ‖z₂ - z₁‖| := by
              congr 1; dsimp [lam]; field_simp [ne_of_gt hsq2_pos]
    have hle1 : sm₂ * |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖| ≤
        (16 * C₁ + 8 * L₁ + 16 * C₂ * K_lip ^ 2 + 8 * L₂ * K_lip ^ 2) * h ^ 2 := by
      have : sm₂ * |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖| ≤
          Real.sqrt (Λ₂ (φ z₀)) * |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖| :=
        mul_le_mul_of_nonneg_right hsq2_ge (abs_nonneg _)
      linarith
    have hdiv := (le_div_iff₀' hsm₂).mpr hle1
    calc |‖φ z₂ - φ z₁‖ - lam z₀ * ‖z₂ - z₁‖|
        ≤ (16 * C₁ + 8 * L₁ + 16 * C₂ * K_lip ^ 2 + 8 * L₂ * K_lip ^ 2) * h ^ 2 / sm₂ := hdiv
      _ = C_d * h ^ 2 := by dsimp [C_d]; ring
  -- Step 3b: Choose `h₀` small enough for polarization and non-vanishing orientation
  let C_4 : ℝ := polarC4 lmax C_d h₁
  have hC_40 : 0 ≤ C_4 := by dsimp [C_4, polarC4]; positivity
  let h₀ : ℝ := min h₁ (min (lmin / (2 * C_d + 1)) (lmin ^ 4 / (2 * C_4 + 1)))
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀_le_h₁ : h₀ ≤ h₁ := min_le_left _ _
  -- Orientation function `orient z₀ h = (conj((φ(z₀+h)-φ(z₀))/h) * ((φ(z₀+hI)-φ(z₀))/h)).im`
  let orient : ℂ → ℝ → ℝ := fun z₀ h =>
    (starRingEnd ℂ ((φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ)) *
      ((φ (z₀ + (h : ℂ) * Complex.I) - φ z₀) / (h : ℂ))).im
  let C_lin : ℝ := polarCLin lmin lmax C_d h₁
  have hC_lin0 : 0 ≤ C_lin := by dsimp [C_lin, polarCLin, polarC4]; positivity
  have hlocal : ∀ (z₀ : ℂ) (h : ℝ), 0 < h → h ≤ h₀ →
      orient z₀ h ≠ 0 ∧
      (∀ z : ℂ, ‖z - z₀‖ ≤ 2 * h →
        let a : ℂ := (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ)
        if 0 < orient z₀ h
        then ‖φ z - (φ z₀ + a * (z - z₀))‖ ≤ C_lin * h ^ 2
        else ‖φ z - (φ z₀ + a * starRingEnd ℂ (z - z₀))‖ ≤ C_lin * h ^ 2) := by
    intro z₀ h hh hh₀
    have hh₁ : h ≤ h₁ := le_trans hh₀ hh₀_le_h₁
    have hlam := hlam_bounds z₀
    let lam0 := lam z₀
    let F : ℂ → ℂ := fun u => (φ (z₀ + (h : ℂ) * u) - φ z₀) / (h : ℂ)
    have hF_dist : ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 →
        |‖F u - F v‖ - lam0 * ‖u - v‖| ≤ C_d * h := by
      intro u v hu hv
      have hz1 : ‖(z₀ + (h : ℂ) * v) - z₀‖ ≤ 2 * h := by
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
        have := mul_le_mul_of_nonneg_left hv (le_of_lt hh); linarith only [this]
      have hz2 : ‖(z₀ + (h : ℂ) * u) - z₀‖ ≤ 2 * h := by
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
        have := mul_le_mul_of_nonneg_left hu (le_of_lt hh); linarith only [this]
      have hd := hdist_approx z₀ h hh hh₁ (z₀ + (h : ℂ) * v) (z₀ + (h : ℂ) * u) hz1 hz2
      have hnum1 : F u - F v = (φ (z₀ + (h : ℂ) * u) - φ (z₀ + (h : ℂ) * v)) / (h : ℂ) := by
        dsimp [F]; ring
      have hnum2 : (z₀ + (h : ℂ) * u) - (z₀ + (h : ℂ) * v) = (h : ℂ) * (u - v) := by ring
      have hnorm1 : ‖F u - F v‖ = ‖φ (z₀ + (h : ℂ) * u) - φ (z₀ + (h : ℂ) * v)‖ / h := by
        rw [hnum1, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
      have hnorm2 : ‖(z₀ + (h : ℂ) * u) - (z₀ + (h : ℂ) * v)‖ = h * ‖u - v‖ := by
        rw [hnum2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
      rw [hnorm2] at hd
      have hmul : h * |‖F u - F v‖ - lam0 * ‖u - v‖| ≤ C_d * h ^ 2 := by
        have habs_mul : h * |‖F u - F v‖ - lam0 * ‖u - v‖| =
            |h * (‖F u - F v‖ - lam0 * ‖u - v‖)| := by rw [abs_mul, abs_of_pos hh]
        have heq : h * (‖F u - F v‖ - lam0 * ‖u - v‖) =
            ‖φ (z₀ + (h : ℂ) * u) - φ (z₀ + (h : ℂ) * v)‖ - lam0 * (h * ‖u - v‖) := by
          rw [hnorm1]; field_simp [ne_of_gt hh]
        rw [habs_mul, heq]; exact hd
      have hle := (le_div_iff₀' hh).mpr hmul
      calc |‖F u - F v‖ - lam0 * ‖u - v‖| ≤ C_d * h ^ 2 / h := hle
        _ = C_d * h := by field_simp [ne_of_gt hh]
    have hF0 : F 0 = 0 := by simp [F]
    have hh_d : h ≤ lmin / (2 * C_d + 1) :=
      le_trans hh₀ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hh_4 : h ≤ lmin ^ 4 / (2 * C_4 + 1) :=
      le_trans hh₀ (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨hqim_ne, hpol⟩ := local_polar_approx hlmin0 hC_d0 hh₁0 hh hh₁ hlam.1 hlam.2 hh_d hh_4 F hF0 hF_dist
    have hq_im : (starRingEnd ℂ (F 1) * F Complex.I).im = orient z₀ h := by
      dsimp [F, orient]; simp [mul_one]
    refine ⟨by rwa [← hq_im], fun z hz => ?_⟩
    let u : ℂ := (z - z₀) / (h : ℂ)
    have hu_norm : ‖u‖ ≤ 2 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh), div_le_iff₀ hh]
      linarith only [hz]
    have hFu_eq : F u = (φ z - φ z₀) / (h : ℂ) := by
      dsimp [F, u]
      have : z₀ + (h : ℂ) * ((z - z₀) / (h : ℂ)) = z := by
        have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
        field_simp [hne]; ring
      rw [this]
    have hF1_eq : F 1 = (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) := by simp [F]
    have hpol_u := hpol u hu_norm
    rw [hq_im] at hpol_u
    dsimp only
    split_ifs with hpos
    · rw [ite_eq_left hpos, hFu_eq, hF1_eq] at hpol_u
      have hmul_id : φ z - (φ z₀ + (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) * (z - z₀)) =
          (h : ℂ) * ((φ z - φ z₀) / (h : ℂ) - (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) * u) := by
        dsimp [u]
        have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
        field_simp [hne]; ring
      rw [hmul_id, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
      calc h * ‖(φ z - φ z₀) / (h : ℂ) - (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) * u‖
          ≤ h * (C_lin * h) := mul_le_mul_of_nonneg_left hpol_u (le_of_lt hh)
        _ = C_lin * h ^ 2 := by ring
    · rw [ite_eq_right hpos, hFu_eq, hF1_eq] at hpol_u
      have hmul_id : φ z - (φ z₀ + (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) * starRingEnd ℂ (z - z₀)) =
          (h : ℂ) * ((φ z - φ z₀) / (h : ℂ) - (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) * starRingEnd ℂ u) := by
        dsimp [u]
        have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
        rw [map_div₀, Complex.conj_ofReal]
        field_simp [hne]; ring
      rw [hmul_id, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
      calc h * ‖(φ z - φ z₀) / (h : ℂ) - (φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ) * starRingEnd ℂ u‖
          ≤ h * (C_lin * h) := mul_le_mul_of_nonneg_left hpol_u (le_of_lt hh)
        _ = C_lin * h ^ 2 := by ring
  -- Step 4: Sign of `orient z₀ h` is constant across all `z₀ ∈ ℂ` and `0 < h ≤ h₀`
  have horient_const : ∀ z₀ : ℂ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (0 < orient z₀ h ↔ 0 < orient 0 h₀) := by
    -- Helper: continuous nonvanishing function on `[a, b]` has constant sign
    have hsign_seg : ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContinuousOn f (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, f t ≠ 0) → (0 < f a ↔ 0 < f b) := by
      intro f a b hab hcont hne
      constructor
      · intro ha
        by_contra hb
        have hb' : f b < 0 := lt_of_le_of_ne (not_lt.mp hb) (hne b ⟨hab, le_rfl⟩)
        have h0 : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb', le_of_lt ha⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab hcont h0
        exact hne t ht hft
      · intro hb
        by_contra ha
        have ha' : f a < 0 := lt_of_le_of_ne (not_lt.mp ha) (hne a ⟨le_rfl, hab⟩)
        have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha', le_of_lt hb⟩
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hcont h0
        exact hne t ht hft
    intro z₀ h hh hh₀
    -- First connect `(z₀, h)` to `(z₀, h₀)` in `t ∈ [h, h₀]`
    have h1 : 0 < orient z₀ h ↔ 0 < orient z₀ h₀ := by
      apply hsign_seg hh₀
      · have hcont : ContinuousOn (fun t : ℝ => orient z₀ t) (Set.Icc h h₀) := by
          dsimp [orient]
          have hne_t : ∀ t ∈ Set.Icc h h₀, (t : ℂ) ≠ 0 := fun t ht =>
            Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hh ht.1))
          refine Complex.continuous_im.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
          refine ContinuousOn.mul ?_ ?_
          · refine Complex.continuous_conj.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
            exact ((hφ_cont.comp (continuous_const.add Complex.continuous_ofReal)).sub
              continuous_const).continuousOn.div Complex.continuous_ofReal.continuousOn hne_t
          · exact ((hφ_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul
              continuous_const))).sub continuous_const).continuousOn.div
              Complex.continuous_ofReal.continuousOn hne_t
        exact hcont
      · intro t ht
        exact (hlocal z₀ t (lt_of_lt_of_le hh ht.1) ht.2).1
    -- Next connect `(0, h₀)` to `(z₀, h₀)` along `t ↦ t • z₀` for `t ∈ [0, 1]`
    have h2 : 0 < orient 0 h₀ ↔ 0 < orient z₀ h₀ := by
      have hseg := hsign_seg (f := fun t : ℝ => orient (t • z₀) h₀) zero_le_one
        (by
          dsimp [orient]
          have hne_h0 : (h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh₀0)
          have hline : Continuous (fun t : ℝ => t • z₀) := continuous_id.smul continuous_const
          refine Complex.continuous_im.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
          refine ContinuousOn.mul ?_ ?_
          · refine Complex.continuous_conj.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
            exact ((hφ_cont.comp (hline.add continuous_const)).sub
              (hφ_cont.comp hline)).continuousOn.div continuousOn_const (fun _ _ => hne_h0)
          · exact ((hφ_cont.comp (hline.add continuous_const)).sub
              (hφ_cont.comp hline)).continuousOn.div continuousOn_const (fun _ _ => hne_h0))
        (fun t _ => (hlocal (t • z₀) h₀ hh₀0 le_rfl).1)
      simpa using hseg
    exact h1.trans h2.symm
  -- Assemble the final statement
  refine ⟨h₀, C_d, C_lin, decide (0 < orient 0 h₀), hh₀0, hC_d0, hC_lin0, ?_, ?_⟩
  · intro z₀ h hh hh₀
    have hd := hdist_approx z₀ h hh (le_trans hh₀ hh₀_le_h₁) z₀ (z₀ + (h : ℂ))
      (by simp; positivity)
      (by simp [Real.norm_of_nonneg (le_of_lt hh)]; linarith)
    simpa [lam, Real.norm_of_nonneg (le_of_lt hh)] using hd
  · intro z₀ h hh hh₀
    have hloc := (hlocal z₀ h hh hh₀).2
    have hiff := horient_const z₀ h hh hh₀
    by_cases hpos0 : 0 < orient 0 h₀
    · have hpos : 0 < orient z₀ h := hiff.mpr hpos0
      simp only [decide_eq_true_eq.mpr hpos0, ↓reduceIte]
      refine ⟨(φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ), fun z hz => ?_⟩
      simpa [ite_eq_left hpos] using hloc z hz
    · have hneg : ¬ 0 < orient z₀ h := fun hp => hpos0 (hiff.mp hp)
      simp only [decide_eq_false hpos0, Bool.false_eq_true, ↓reduceIte]
      refine ⟨starRingEnd ℂ ((φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ)), fun z hz => ?_⟩
      have hbound := hloc z hz
      simp only [ite_eq_right hneg] at hbound
      have heq : starRingEnd ℂ (φ z) -
          (starRingEnd ℂ (φ z₀) + starRingEnd ℂ ((φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ)) * (z - z₀)) =
          starRingEnd ℂ (φ z - (φ z₀ + ((φ (z₀ + (h : ℂ)) - φ z₀) / (h : ℂ)) * starRingEnd ℂ (z - z₀))) := by
        simp [map_sub, map_add, map_mul]
      rw [heq, Complex.norm_conj]
      exact hbound

/-! ### Section 4: Morera's theorem on rectangles → holomorphicity -/

/-- Counterclockwise contour integral of `ψ : ℂ → ℂ` around the axis-aligned rectangle `[a,b] × [c,d]`. -/
private noncomputable def rectInt (ψ : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ t in a..b, ψ ⟨t, c⟩) +
  Complex.I * (∫ s in c..d, ψ ⟨b, s⟩) -
  (∫ t in a..b, ψ ⟨t, d⟩) -
  Complex.I * (∫ s in c..d, ψ ⟨a, s⟩)

private lemma rectInt_split_x {ψ : ℂ → ℂ} (hψ : Continuous ψ) (a m b c d : ℝ) :
    rectInt ψ a b c d = rectInt ψ a m c d + rectInt ψ m b c d := by
  have hc1 : Continuous (fun t : ℝ => ψ ⟨t, c⟩) := hψ.comp (continuous_mk_re c)
  have hc2 : Continuous (fun t : ℝ => ψ ⟨t, d⟩) := hψ.comp (continuous_mk_re d)
  have hx1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc1.intervalIntegrable a m) (hc1.intervalIntegrable m b)).symm
  have hx2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc2.intervalIntegrable a m) (hc2.intervalIntegrable m b)).symm
  dsimp [rectInt]
  rw [hx1, hx2]
  ring

private lemma rectInt_split_y {ψ : ℂ → ℂ} (hψ : Continuous ψ) (a b c m d : ℝ) :
    rectInt ψ a b c d = rectInt ψ a b c m + rectInt ψ a b m d := by
  have hc1 : Continuous (fun s : ℝ => ψ ⟨b, s⟩) := hψ.comp (continuous_mk_im b)
  have hc2 : Continuous (fun s : ℝ => ψ ⟨a, s⟩) := hψ.comp (continuous_mk_im a)
  have hy1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc1.intervalIntegrable c m) (hc1.intervalIntegrable m d)).symm
  have hy2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc2.intervalIntegrable c m) (hc2.intervalIntegrable m d)).symm
  dsimp [rectInt]
  rw [hy1, hy2]
  ring

private lemma rectInt_sum_x {ψ : ℂ → ℂ} (hψ : Continuous ψ) (x : ℕ → ℝ) (c d : ℝ) (N : ℕ) :
    rectInt ψ (x 0) (x N) c d =
      ∑ j ∈ Finset.range N, rectInt ψ (x j) (x (j + 1)) c d := by
  induction N with
  | zero => simp [rectInt]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← rectInt_split_x hψ (x 0) (x n) (x (n + 1)) c d]

private lemma rectInt_sum_y {ψ : ℂ → ℂ} (hψ : Continuous ψ) (a b : ℝ) (y : ℕ → ℝ) (N : ℕ) :
    rectInt ψ a b (y 0) (y N) =
      ∑ k ∈ Finset.range N, rectInt ψ a b (y k) (y (k + 1)) := by
  induction N with
  | zero => simp [rectInt]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← rectInt_split_y hψ a b (y 0) (y n) (y (n + 1))]

private lemma rectInt_affine_eq_zero (p q : ℂ) (a b c d : ℝ) :
    rectInt (fun z => p + q * z) a b c d = 0 := by
  let F : ℂ → ℂ := fun z => p * z + (q / 2) * z ^ 2
  have hF_deriv : ∀ z : ℂ, HasDerivAt F (p + q * z) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ => p * w) p z := by simpa using (hasDerivAt_id z).const_mul p
    have h2 : HasDerivAt (fun w : ℂ => (q / 2) * w ^ 2) ((q / 2) * (2 * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul (q / 2)
    convert h1.add h2 using 1
    ring
  have hhoriz : ∀ y : ℝ, ∫ t in a..b, (p + q * (⟨t, y⟩ : ℂ)) = F ⟨b, y⟩ - F ⟨a, y⟩ := by
    intro y
    have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ => (⟨r, y⟩ : ℂ)) 1 t := by
      intro t
      have heq : (fun r : ℝ => (⟨r, y⟩ : ℂ)) = fun r : ℝ => (r : ℂ) + (y : ℂ) * Complex.I := by
        ext r; apply Complex.ext <;> simp
      rw [heq]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I)
    have hcomp : ∀ t : ℝ, HasDerivAt (fun r : ℝ => F ⟨r, y⟩) (p + q * ⟨t, y⟩) t := by
      intro t
      have := (hF_deriv ⟨t, y⟩).comp t (hline t)
      simpa [Function.comp_def] using this
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp t)
      ((continuous_const.add (continuous_const.mul (continuous_mk_re y))).intervalIntegrable a b)
  have hvert : ∀ x : ℝ, Complex.I * ∫ s in c..d, (p + q * (⟨x, s⟩ : ℂ)) = F ⟨x, d⟩ - F ⟨x, c⟩ := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (⟨x, r⟩ : ℂ)) Complex.I s := by
      intro s
      have heq : (fun r : ℝ => (⟨x, r⟩ : ℂ)) = fun r : ℝ => (x : ℂ) + (r : ℂ) * Complex.I := by
        ext r; apply Complex.ext <;> simp
      rw [heq]
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) (1 * Complex.I) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
      simpa using h1.const_add (x : ℂ)
    have hcomp : ∀ s : ℝ, HasDerivAt (fun r : ℝ => F ⟨x, r⟩) (Complex.I * (p + q * ⟨x, s⟩)) s := by
      intro s
      have := (hF_deriv ⟨x, s⟩).comp s (hline s)
      simpa [Function.comp_def, mul_comm] using this
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hcomp s)
      ((continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_mk_im x)))).intervalIntegrable c d)
  dsimp [rectInt]
  rw [hhoriz c, hhoriz d, hvert b, hvert a]
  ring

private lemma rectInt_eq_zero_of_local_linear_approx {ψ : ℂ → ℂ} (hψ : Continuous ψ)
    {h₀ C_lin : ℝ} (hh₀ : 0 < h₀) (hC_lin : 0 ≤ C_lin)
    (happrox : ∀ z₀ : ℂ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ a : ℂ, ∀ z : ℂ, ‖z - z₀‖ ≤ 2 * h → ‖ψ z - (ψ z₀ + a * (z - z₀))‖ ≤ C_lin * h ^ 2) :
    ∀ a b c d : ℝ, rectInt ψ a b c d = 0 := by
  have hsmall : ∀ a' b' c' d' h : ℝ, 0 < h → h ≤ h₀ →
      |b' - a'| ≤ h → |d' - c'| ≤ h →
      ‖rectInt ψ a' b' c' d'‖ ≤ 4 * C_lin * h ^ 3 := by
    intro a' b' c' d' h hh hh₀ hab hcd
    let z₀ : ℂ := ⟨a', c'⟩
    obtain ⟨q, hq⟩ := happrox z₀ h hh hh₀
    let f : ℂ → ℂ := fun z => (ψ z₀ - q * z₀) + q * z
    have hf_eq : ∀ z, f z = ψ z₀ + q * (z - z₀) := fun z => by dsimp [f]; ring
    have hcont_f : Continuous f := by dsimp [f]; fun_prop
    have hdiff : rectInt ψ a' b' c' d' = rectInt (fun z => ψ z - f z) a' b' c' d' := by
      have h0 : rectInt f a' b' c' d' = 0 := rectInt_affine_eq_zero _ _ a' b' c' d'
      have hsub : rectInt (fun z => ψ z - f z) a' b' c' d' =
          rectInt ψ a' b' c' d' - rectInt f a' b' c' d' := by
        have hcx : ∀ y : ℝ, Continuous (fun t : ℝ => ψ ⟨t, y⟩) ∧ Continuous (fun t : ℝ => f ⟨t, y⟩) := fun y =>
          ⟨hψ.comp (continuous_mk_re y), hcont_f.comp (continuous_mk_re y)⟩
        have hcy : ∀ x : ℝ, Continuous (fun s : ℝ => ψ ⟨x, s⟩) ∧ Continuous (fun s : ℝ => f ⟨x, s⟩) := fun x =>
          ⟨hψ.comp (continuous_mk_im x), hcont_f.comp (continuous_mk_im x)⟩
        dsimp [rectInt]
        rw [intervalIntegral.integral_sub ((hcx c').1.intervalIntegrable _ _) ((hcx c').2.intervalIntegrable _ _),
            intervalIntegral.integral_sub ((hcx d').1.intervalIntegrable _ _) ((hcx d').2.intervalIntegrable _ _),
            intervalIntegral.integral_sub ((hcy b').1.intervalIntegrable _ _) ((hcy b').2.intervalIntegrable _ _),
            intervalIntegral.integral_sub ((hcy a').1.intervalIntegrable _ _) ((hcy a').2.intervalIntegrable _ _)]
        ring
      rw [hsub, h0, sub_zero]
    rw [hdiff]
    have hedge_x : ∀ y : ℝ, |y - c'| ≤ h →
        ‖∫ t in a'..b', (ψ ⟨t, y⟩ - f ⟨t, y⟩)‖ ≤ C_lin * h ^ 3 := by
      intro y hy
      have hbd : ∀ t ∈ Set.uIoc a' b', ‖ψ ⟨t, y⟩ - f ⟨t, y⟩‖ ≤ C_lin * h ^ 2 := by
        intro t ht
        rw [hf_eq]
        apply hq ⟨t, y⟩
        have ht_le : |t - a'| ≤ |b' - a'| := by
          have ht' := Set.Ioc_subset_Icc_self ht
          rcases le_total a' b' with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at ht'
            rw [abs_of_nonneg (sub_nonneg.mpr ht'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [ht'.2]
          · rw [min_eq_right hle, max_eq_left hle] at ht'
            rw [abs_of_nonpos (sub_nonpos.mpr ht'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [ht'.1]
        have hn := Complex.norm_le_abs_re_add_abs_im ((⟨t, y⟩ : ℂ) - z₀)
        have hre : ((⟨t, y⟩ : ℂ) - z₀).re = t - a' := by simp [z₀]
        have him : ((⟨t, y⟩ : ℂ) - z₀).im = y - c' := by simp [z₀]
        rw [hre, him] at hn
        linarith
      calc ‖∫ t in a'..b', (ψ ⟨t, y⟩ - f ⟨t, y⟩)‖
          ≤ (C_lin * h ^ 2) * |b' - a'| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ (C_lin * h ^ 2) * h := mul_le_mul_of_nonneg_left hab (by positivity)
        _ = C_lin * h ^ 3 := by ring
    have hedge_y : ∀ x : ℝ, |x - a'| ≤ h →
        ‖Complex.I * ∫ s in c'..d', (ψ ⟨x, s⟩ - f ⟨x, s⟩)‖ ≤ C_lin * h ^ 3 := by
      intro x hx
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbd : ∀ s ∈ Set.uIoc c' d', ‖ψ ⟨x, s⟩ - f ⟨x, s⟩‖ ≤ C_lin * h ^ 2 := by
        intro s hs
        rw [hf_eq]
        apply hq ⟨x, s⟩
        have hs_le : |s - c'| ≤ |d' - c'| := by
          have hs' := Set.Ioc_subset_Icc_self hs
          rcases le_total c' d' with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hs'
            rw [abs_of_nonneg (sub_nonneg.mpr hs'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hs'.2]
          · rw [min_eq_right hle, max_eq_left hle] at hs'
            rw [abs_of_nonpos (sub_nonpos.mpr hs'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hs'.1]
        have hn := Complex.norm_le_abs_re_add_abs_im ((⟨x, s⟩ : ℂ) - z₀)
        have hre : ((⟨x, s⟩ : ℂ) - z₀).re = x - a' := by simp [z₀]
        have him : ((⟨x, s⟩ : ℂ) - z₀).im = s - c' := by simp [z₀]
        rw [hre, him] at hn
        linarith
      calc ‖∫ s in c'..d', (ψ ⟨x, s⟩ - f ⟨x, s⟩)‖
          ≤ (C_lin * h ^ 2) * |d' - c'| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ (C_lin * h ^ 2) * h := mul_le_mul_of_nonneg_left hcd (by positivity)
        _ = C_lin * h ^ 3 := by ring
    dsimp [rectInt]
    have h1 := hedge_x c' (by simp; linarith)
    have h2 := hedge_y b' hab
    have h3 := hedge_x d' hcd
    have h4 := hedge_y a' (by simp; linarith)
    have ht1 := norm_sub_le
      ((∫ t in a'..b', (ψ ⟨t, c'⟩ - f ⟨t, c'⟩)) + Complex.I * (∫ s in c'..d', (ψ ⟨b', s⟩ - f ⟨b', s⟩)) -
        (∫ t in a'..b', (ψ ⟨t, d'⟩ - f ⟨t, d'⟩)))
      (Complex.I * (∫ s in c'..d', (ψ ⟨a', s⟩ - f ⟨a', s⟩)))
    have ht2 := norm_sub_le
      ((∫ t in a'..b', (ψ ⟨t, c'⟩ - f ⟨t, c'⟩)) + Complex.I * (∫ s in c'..d', (ψ ⟨b', s⟩ - f ⟨b', s⟩)))
      (∫ t in a'..b', (ψ ⟨t, d'⟩ - f ⟨t, d'⟩))
    have ht3 := norm_add_le
      (∫ t in a'..b', (ψ ⟨t, c'⟩ - f ⟨t, c'⟩))
      (Complex.I * (∫ s in c'..d', (ψ ⟨b', s⟩ - f ⟨b', s⟩)))
    linarith
  intro a b c d
  let M_side : ℝ := max |b - a| |d - c|
  by_cases hM : M_side = 0
  · have h1 : |b - a| ≤ 0 := by linarith [le_max_left |b - a| |d - c|]
    have h2 : |d - c| ≤ 0 := by linarith [le_max_right |b - a| |d - c|]
    have hab : b = a := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    have hcd : d = c := sub_eq_zero.mp (abs_nonpos_iff.mp h2)
    subst hab; subst hcd; simp [rectInt]
  · have hMpos : 0 < M_side := lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hM)
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt (max (M_side / h₀) (4 * C_lin * M_side ^ 3 / ε))
    have hN1 : M_side / h₀ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hN2 : 4 * C_lin * M_side ^ 3 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN1
    let h : ℝ := M_side / (N : ℝ)
    have hh0 : 0 < h := by positivity
    have hh_le : h ≤ h₀ := by
      dsimp [h]
      rw [div_le_iff₀ hNpos]
      have := (div_lt_iff₀ hh₀).mp hN1
      linarith
    let x : ℕ → ℝ := fun j => a + (j : ℝ) * ((b - a) / (N : ℝ))
    let y : ℕ → ℝ := fun k => c + (k : ℝ) * ((d - c) / (N : ℝ))
    have hx0 : x 0 = a := by simp [x]
    have hxN : x N = b := by dsimp [x]; field_simp [ne_of_gt hNpos]; ring
    have hy0 : y 0 = c := by simp [y]
    have hyN : y N = d := by dsimp [y]; field_simp [ne_of_gt hNpos]; ring
    have hsum : rectInt ψ a b c d =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          rectInt ψ (x j) (x (j + 1)) (y k) (y (k + 1)) := by
      rw [← hx0, ← hxN, rectInt_sum_x hψ x c d N]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hy0, ← hyN, rectInt_sum_y hψ (x j) (x (j + 1)) y N]
    rw [hsum]
    calc ‖∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            rectInt ψ (x j) (x (j + 1)) (y k) (y (k + 1))‖
        ≤ ∑ j ∈ Finset.range N, ‖∑ k ∈ Finset.range N,
            rectInt ψ (x j) (x (j + 1)) (y k) (y (k + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ‖rectInt ψ (x j) (x (j + 1)) (y k) (y (k + 1))‖ := by
          apply Finset.sum_le_sum
          intro j _
          exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, ∑ _k ∈ Finset.range N, (4 * C_lin * h ^ 3) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro k _
          apply hsmall _ _ _ _ h hh0 hh_le
          · have heq : x (j + 1) - x j = (b - a) / (N : ℝ) := by dsimp [x]; push_cast; ring
            rw [heq, abs_div, abs_of_pos hNpos]
            exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hNpos)
          · have heq : y (k + 1) - y k = (d - c) / (N : ℝ) := by dsimp [y]; push_cast; ring
            rw [heq, abs_div, abs_of_pos hNpos]
            exact div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hNpos)
      _ = (N : ℝ) * ((N : ℝ) * (4 * C_lin * h ^ 3)) := by simp [nsmul_eq_mul]
      _ = 4 * C_lin * M_side ^ 3 / (N : ℝ) := by
          dsimp [h]; field_simp [ne_of_gt hNpos]
      _ ≤ ε := by
          rw [div_le_iff₀ hNpos]
          have := (div_lt_iff₀ hε).mp hN2
          linarith

/-- Morera's theorem: a continuous function `ψ : ℂ → ℂ` with vanishing rectangle integrals
is complex-differentiable everywhere (and hence real-`C¹`). -/
private lemma differentiable_of_rectInt_zero {ψ : ℂ → ℂ} (hψ : Continuous ψ)
    (hrect : ∀ a b c d : ℝ, rectInt ψ a b c d = 0) :
    Differentiable ℂ ψ := by
  let Φ : ℂ → ℂ := fun z =>
    (∫ t in (0 : ℝ)..z.re, ψ ⟨t, 0⟩) + Complex.I * (∫ s in (0 : ℝ)..z.im, ψ ⟨z.re, s⟩)
  have hΦ_deriv : ∀ z₀ : ℂ, HasDerivAt Φ (ψ z₀) z₀ := by
    intro z₀
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuous_iff.mp hψ z₀ (ε / 2) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hδ0)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    let z : ℂ := z₀ + w
    have hdiff_id : Φ z - Φ z₀ =
        (∫ t in z₀.re..z.re, ψ ⟨t, z₀.im⟩) +
        Complex.I * (∫ s in z₀.im..z.im, ψ ⟨z.re, s⟩) := by
      have hcx0 : Continuous (fun t : ℝ => ψ ⟨t, 0⟩) := hψ.comp (continuous_mk_re 0)
      have hcy : Continuous (fun s : ℝ => ψ ⟨z.re, s⟩) := hψ.comp (continuous_mk_im z.re)
      have hx_split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcx0.intervalIntegrable 0 z₀.re) (hcx0.intervalIntegrable z₀.re z.re)
      have hy_split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcy.intervalIntegrable 0 z₀.im) (hcy.intervalIntegrable z₀.im z.im)
      have hr0 := hrect z₀.re z.re 0 z₀.im
      dsimp [rectInt] at hr0
      dsimp [Φ]
      linear_combination -hx_split - Complex.I * hy_split + hr0
    have hsub_id : Φ z - Φ z₀ - w * ψ z₀ =
        (∫ t in z₀.re..z.re, (ψ ⟨t, z₀.im⟩ - ψ z₀)) +
        Complex.I * (∫ s in z₀.im..z.im, (ψ ⟨z.re, s⟩ - ψ z₀)) := by
      have hcx : Continuous (fun t : ℝ => ψ ⟨t, z₀.im⟩) := hψ.comp (continuous_mk_re z₀.im)
      have hcy : Continuous (fun s : ℝ => ψ ⟨z.re, s⟩) := hψ.comp (continuous_mk_im z.re)
      rw [intervalIntegral.integral_sub (hcx.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_sub (hcy.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, intervalIntegral.integral_const]
      have hw_split : w = ((z.re - z₀.re : ℝ) : ℂ) + Complex.I * ((z.im - z₀.im : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z]
      rw [hdiff_id]
      simp only [Complex.real_smul]
      rw [hw_split]
      ring
    have hterm1 : ‖∫ t in z₀.re..z.re, (ψ ⟨t, z₀.im⟩ - ψ z₀)‖ ≤ (ε / 2) * ‖w‖ := by
      have hbd : ∀ t ∈ Set.uIoc z₀.re z.re, ‖ψ ⟨t, z₀.im⟩ - ψ z₀‖ ≤ ε / 2 := by
        intro t ht
        have ht' := Set.Ioc_subset_Icc_self ht
        have htab : |t - z₀.re| ≤ |z.re - z₀.re| := by
          rcases le_total z₀.re z.re with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at ht'
            rw [abs_of_nonneg (sub_nonneg.mpr ht'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [ht'.2]
          · rw [min_eq_right hle, max_eq_left hle] at ht'
            rw [abs_of_nonpos (sub_nonpos.mpr ht'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [ht'.1]
        have hdist : dist (⟨t, z₀.im⟩ : ℂ) z₀ < δ := by
          rw [Complex.dist_eq]
          have hn := Complex.norm_le_abs_re_add_abs_im ((⟨t, z₀.im⟩ : ℂ) - z₀)
          have hre : ((⟨t, z₀.im⟩ : ℂ) - z₀).re = t - z₀.re := by simp
          have him : ((⟨t, z₀.im⟩ : ℂ) - z₀).im = 0 := by simp
          rw [hre, him, abs_zero, add_zero] at hn
          have hwre : |z.re - z₀.re| ≤ ‖w‖ := by
            simpa [z] using Complex.abs_re_le_norm w
          linarith
        exact le_of_lt (by simpa [Complex.dist_eq] using hδ ⟨t, z₀.im⟩ hdist)
      calc ‖∫ t in z₀.re..z.re, (ψ ⟨t, z₀.im⟩ - ψ z₀)‖
          ≤ (ε / 2) * |z.re - z₀.re| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ (ε / 2) * ‖w‖ := by
            have hwre : |z.re - z₀.re| ≤ ‖w‖ := by simpa [z] using Complex.abs_re_le_norm w
            nlinarith
    have hterm2 : ‖Complex.I * ∫ s in z₀.im..z.im, (ψ ⟨z.re, s⟩ - ψ z₀)‖ ≤ (ε / 2) * ‖w‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbd : ∀ s ∈ Set.uIoc z₀.im z.im, ‖ψ ⟨z.re, s⟩ - ψ z₀‖ ≤ ε / 2 := by
        intro s hs
        have hs' := Set.Ioc_subset_Icc_self hs
        have hsab : |s - z₀.im| ≤ |z.im - z₀.im| := by
          rcases le_total z₀.im z.im with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hs'
            rw [abs_of_nonneg (sub_nonneg.mpr hs'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hs'.2]
          · rw [min_eq_right hle, max_eq_left hle] at hs'
            rw [abs_of_nonpos (sub_nonpos.mpr hs'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hs'.1]
        have hdist : dist (⟨z.re, s⟩ : ℂ) z₀ < δ := by
          rw [Complex.dist_eq]
          have hn := Complex.norm_le_abs_re_add_abs_im ((⟨z.re, s⟩ : ℂ) - z₀)
          have hre : ((⟨z.re, s⟩ : ℂ) - z₀).re = z.re - z₀.re := by simp
          have him : ((⟨z.re, s⟩ : ℂ) - z₀).im = s - z₀.im := by simp
          rw [hre, him] at hn
          have hwre : |z.re - z₀.re| ≤ ‖w‖ := by simpa [z] using Complex.abs_re_le_norm w
          have hwim : |z.im - z₀.im| ≤ ‖w‖ := by simpa [z] using Complex.abs_im_le_norm w
          linarith
        exact le_of_lt (by simpa [Complex.dist_eq] using hδ ⟨z.re, s⟩ hdist)
      calc ‖∫ s in z₀.im..z.im, (ψ ⟨z.re, s⟩ - ψ z₀)‖
          ≤ (ε / 2) * |z.im - z₀.im| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ (ε / 2) * ‖w‖ := by
            have hwim : |z.im - z₀.im| ≤ ‖w‖ := by simpa [z] using Complex.abs_im_le_norm w
            nlinarith
    have hsmul : w • ψ z₀ = w * ψ z₀ := smul_eq_mul w (ψ z₀)
    rw [hsmul]
    change ‖Φ z - Φ z₀ - w * ψ z₀‖ ≤ ε * ‖w‖
    rw [hsub_id]
    calc ‖(∫ t in z₀.re..z.re, (ψ ⟨t, z₀.im⟩ - ψ z₀)) +
            Complex.I * (∫ s in z₀.im..z.im, (ψ ⟨z.re, s⟩ - ψ z₀))‖
        ≤ ‖∫ t in z₀.re..z.re, (ψ ⟨t, z₀.im⟩ - ψ z₀)‖ +
          ‖Complex.I * (∫ s in z₀.im..z.im, (ψ ⟨z.re, s⟩ - ψ z₀))‖ := norm_add_le _ _
      _ ≤ (ε / 2) * ‖w‖ + (ε / 2) * ‖w‖ := add_le_add hterm1 hterm2
      _ = ε * ‖w‖ := by ring
  have hΦ_diff : Differentiable ℂ Φ := fun z => (hΦ_deriv z).differentiableAt
  have hderiv_eq : deriv Φ = ψ := by
    ext z; exact (hΦ_deriv z).deriv
  intro z
  have hana_Φ : AnalyticAt ℂ Φ z := hΦ_diff.analyticAt z
  have hana_ψ : AnalyticAt ℂ ψ z := by
    rw [← hderiv_eq]
    exact hana_Φ.deriv
  exact hana_ψ.differentiableAt

/-! ### Section 5: Conformal Riemannian isometry assembly (`myers_steenrod_torus`) -/

/-- Every universal cover lift `φ` of a metric isometry `e : TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂`
between `C¹` conformal torus metrics is `C¹` and preserves the conformal metric tensor. -/
private lemma lift_c1_and_preserves_metric {Γ : Lattice2D} {Λ₁ Λ₂ : ConformalFactor Γ}
    (hΛ₁ : ContDiff ℝ 1 Λ₁.toFun) (hΛ₂ : ContDiff ℝ 1 Λ₂.toFun)
    (e : TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂)
    {φ : ℂ → ℂ} {h_lip K_lip : ℝ} (hh_lip : 0 < h_lip) (hK_lip : 0 < K_lip)
    (hφ_proj : ∀ z : ℂ, (φ z : Γ.Torus) = (e ⟨z⟩).val)
    (hφ_lip : ∀ z w : ℂ, ‖w - z‖ ≤ h_lip → ‖φ w - φ z‖ ≤ K_lip * ‖w - z‖)
    (hφ_cont : Continuous φ) :
    ContDiff ℝ 1 φ ∧
    ∀ z v w : ℂ, Λ₂ (φ z) * rInner (fderiv ℝ φ z v) (fderiv ℝ φ z w) = Λ₁ z * rInner v w := by
  obtain ⟨h₀, C_dist, C_lin, s_pos, hh₀, hC_dist, hC_lin, hradial, happrox⟩ :=
    local_similarity_and_sign hΛ₁ hΛ₂ e hh_lip hK_lip hφ_proj hφ_lip hφ_cont
  let ψ : ℂ → ℂ := if s_pos then φ else fun z => starRingEnd ℂ (φ z)
  have hψ_cont : Continuous ψ := by
    dsimp [ψ]; split_ifs
    · exact hφ_cont
    · exact Complex.continuous_conj.comp hφ_cont
  have hψ_rect : ∀ a b c d : ℝ, rectInt ψ a b c d = 0 :=
    rectInt_eq_zero_of_local_linear_approx hψ_cont hh₀ hC_lin (fun z₀ h hh hh₀' => by
      simpa [ψ] using happrox z₀ h hh hh₀')
  have hψ_diff : Differentiable ℂ ψ := differentiable_of_rectInt_zero hψ_cont hψ_rect
  have hψ_ana : AnalyticOnNhd ℂ ψ Set.univ := fun z _ => hψ_diff.analyticAt z
  have hψ_c1_C : ContDiff ℂ 1 ψ := by
    rw [← contDiffOn_univ]
    exact hψ_ana.contDiffOn uniqueDiffOn_univ
  have hψ_c1_R : ContDiff ℝ 1 ψ := hψ_c1_C.restrict_scalars ℝ
  have hφ_c1 : ContDiff ℝ 1 φ := by
    cases hs : s_pos
    · have hφ_eq : φ = fun z => Complex.conjCLE (ψ z) := by
        ext z; simp [ψ, hs]
      rw [hφ_eq]
      exact Complex.conjCLE.contDiff.comp hψ_c1_R
    · have hφ_eq : φ = ψ := by ext z; simp [ψ, hs]
      rw [hφ_eq]
      exact hψ_c1_R
  refine ⟨hφ_c1, fun z v w => ?_⟩
  let d : ℂ := deriv ψ z
  -- First show `‖d‖ = √(Λ₁ z) / √(Λ₂ (φ z))`
  have hd_norm : ‖d‖ = Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z)) := by
    have hhas : HasDerivAt ψ d z := (hψ_diff z).hasDerivAt
    have hslope : Tendsto (fun t : ℝ => (ψ (z + (t : ℂ)) - ψ z) / (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
      have h1 : Tendsto (slope ψ z) (𝓝[≠] z) (𝓝 d) :=
        hasDerivAt_iff_tendsto_slope.mp hhas
      have hmap : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : Continuous (fun t : ℝ => z + (t : ℂ)) :=
            continuous_const.add Complex.continuous_ofReal
          have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using hlim
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp [ne_of_gt ht]
      have hcomp := h1.comp hmap
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field, div_eq_inv_mul]
    have hnorm_lim : Tendsto (fun t : ℝ => ‖ψ (z + (t : ℂ)) - ψ z‖ / t) (𝓝[>] (0 : ℝ)) (𝓝 ‖d‖) := by
      have h1 := hslope.norm
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
    have hnorm_eq : ∀ t : ℝ, ‖ψ (z + (t : ℂ)) - ψ z‖ = ‖φ (z + (t : ℂ)) - φ z‖ := by
      intro t
      dsimp [ψ]; split_ifs
      · rfl
      · rw [← map_sub, Complex.norm_conj]
    have hnorm_lim2 : Tendsto (fun t : ℝ => ‖ψ (z + (t : ℂ)) - ψ z‖ / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z)))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Ioo_mem_nhdsGT (lt_min hh₀ (show (0 : ℝ) < ε / (C_dist + 1) by positivity))] with t ht
      rw [Real.dist_eq, hnorm_eq t]
      have ht0 : 0 < t := ht.1
      have ht_h0 : t ≤ h₀ := le_of_lt (lt_of_lt_of_le ht.2 (min_le_left _ _))
      have ht_ε : t < ε / (C_dist + 1) := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have hrad := hradial z t ht0 ht_h0
      have hdiv : |‖φ (z + (t : ℂ)) - φ z‖ / t - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z))| ≤ C_dist * t := by
        have hmul : t * |‖φ (z + (t : ℂ)) - φ z‖ / t - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z))| ≤
            C_dist * t ^ 2 := by
          have habs_mul : t * |‖φ (z + (t : ℂ)) - φ z‖ / t - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z))| =
              |t * (‖φ (z + (t : ℂ)) - φ z‖ / t - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z)))| := by
            rw [abs_mul, abs_of_pos ht0]
          have heq : t * (‖φ (z + (t : ℂ)) - φ z‖ / t - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z))) =
              ‖φ (z + (t : ℂ)) - φ z‖ - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z)) * t := by
            field_simp [ne_of_gt ht0]
          rw [habs_mul, heq]; exact hrad
        have hle := (le_div_iff₀' ht0).mpr hmul
        calc |‖φ (z + (t : ℂ)) - φ z‖ / t - Real.sqrt (Λ₁ z) / Real.sqrt (Λ₂ (φ z))|
            ≤ C_dist * t ^ 2 / t := hle
          _ = C_dist * t := by field_simp [ne_of_gt ht0]
      have hlt : C_dist * t < ε := by
        have h1 : (C_dist + 1) * t < ε := (lt_div_iff₀' (by positivity : 0 < C_dist + 1)).mp ht_ε
        nlinarith
      linarith
    exact tendsto_nhds_unique hnorm_lim hnorm_lim2
  -- Compute `fderiv ℝ ψ z v = d * v`
  have hψ_fderiv : ∀ u : ℂ, fderiv ℝ ψ z u = d * u := by
    intro u
    have hfC : HasFDerivAt ψ (ContinuousLinearMap.toSpanSingleton ℂ d) z :=
      (hψ_diff z).hasDerivAt.hasFDerivAt
    have hfR : HasFDerivAt ψ ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) z :=
      hfC.restrictScalars ℝ
    rw [hfR.fderiv]
    simp [mul_comm]
  -- Compute `rInner (fderiv ℝ φ z v) (fderiv ℝ φ z w) = ‖d‖² * rInner v w`
  have hinner : rInner (fderiv ℝ φ z v) (fderiv ℝ φ z w) = ‖d‖ ^ 2 * rInner v w := by
    have hmul_inner : rInner (d * v) (d * w) = ‖d‖ ^ 2 * rInner v w := by
      have hd2 : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hd2]
      simp only [Lattice2D.rInner, Complex.mul_re, Complex.mul_im]
      ring
    cases hs : s_pos
    · have hφ_eq : φ = fun u => Complex.conjCLE (ψ u) := by
        ext u; simp [ψ, hs]
      have hf_comp : HasFDerivAt φ (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ z)) z := by
        rw [hφ_eq]
        exact Complex.conjCLE.hasFDerivAt.comp z ((hψ_c1_R.differentiable (by norm_num) z).hasFDerivAt)
      rw [hf_comp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, hψ_fderiv]
      have hconj_inner : rInner (starRingEnd ℂ (d * v)) (starRingEnd ℂ (d * w)) =
          rInner (d * v) (d * w) := by
        simp only [Lattice2D.rInner, Complex.conj_re, Complex.conj_im]; ring
      rw [hconj_inner, hmul_inner]
    · have hφ_eq : φ = ψ := by ext u; simp [ψ, hs]
      rw [hφ_eq, hψ_fderiv v, hψ_fderiv w, hmul_inner]
  rw [hinner, hd_norm, div_pow, Real.sq_sqrt (le_of_lt (Λ₁.pos z)),
      Real.sq_sqrt (le_of_lt (Λ₂.pos (φ z)))]
  field_simp [ne_of_gt (Λ₂.pos (φ z))]

/-- Unconditional 2D Myers--Steenrod theorem for `C²` conformal torus metrics `(ℝ²/Γ, Λ|dz|²)`:
every metric-space isometry `TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂` is induced by a
`C¹` Riemannian isometry `C1RiemannianIsometry Γ Λ₁.toFun Λ₂.toFun`. -/
theorem myers_steenrod_torus (Γ : Lattice2D) : MyersSteenrodTorus Γ := by
  intro Λ₁ Λ₂ hΛ₁ hΛ₂ ⟨e⟩
  have hΛ₁' : ContDiff ℝ 1 Λ₁.toFun := hΛ₁.of_le (by norm_num)
  have hΛ₂' : ContDiff ℝ 1 Λ₂.toFun := hΛ₂.of_le (by norm_num)
  obtain ⟨φ₀, hφ₀⟩ := Quotient.exists_rep (e ⟨0⟩).val
  obtain ⟨φ, h1, K1, hh1, hK1, hφ_at0, hφ_proj, hφ_lip, hφ_cont, hφ_equivar⟩ :=
    exists_universal_cover_lift e 0 φ₀ hφ₀
  have hψ₀ : ((0 : ℂ) : Γ.Torus) = (e.symm ⟨φ₀⟩).val := by
    have h1' : (⟨φ₀⟩ : TorusMetricSpace Γ Λ₂) = e ⟨0⟩ := by
      cases he : e ⟨0⟩ with | mk v =>
      rw [he] at hφ₀
      exact congrArg TorusMetricSpace.mk hφ₀
    rw [h1', e.symm_apply_apply]
    rfl
  obtain ⟨ψ, h2, K2, hh2, hK2, hψ_atφ0, hψ_proj, hψ_lip, hψ_cont, hψ_equivar⟩ :=
    exists_universal_cover_lift e.symm φ₀ 0 hψ₀
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    have hzero := eq_zero_of_continuous_mem_lattice (Γ := Γ) (g := fun u => ψ (φ u) - u)
      ((hψ_cont.comp hφ_cont).sub continuous_id)
      (fun u => by
        apply torus_eq_iff_sub_mem.mp
        rw [hψ_proj (φ u)]
        have h1' : (⟨φ u⟩ : TorusMetricSpace Γ Λ₂) = e ⟨u⟩ := by
          cases he : e ⟨u⟩ with | mk v =>
          have hp := hφ_proj u
          rw [he] at hp
          congr 1
        rw [h1', e.symm_apply_apply])
      (by rw [hφ_at0, hψ_atφ0, sub_self])
      z
    exact sub_eq_zero.mp hzero
  have hright : Function.RightInverse ψ φ := by
    intro w
    have hzero := eq_zero_of_continuous_mem_lattice (Γ := Γ) (g := fun u => φ (ψ u) - u)
      ((hφ_cont.comp hψ_cont).sub continuous_id)
      (fun u => by
        apply torus_eq_iff_sub_mem.mp
        rw [hφ_proj (ψ u)]
        have h1' : (⟨ψ u⟩ : TorusMetricSpace Γ Λ₁) = e.symm ⟨u⟩ := by
          cases he : e.symm ⟨u⟩ with | mk v =>
          have hp := hψ_proj u
          rw [he] at hp
          congr 1
        rw [h1', e.apply_symm_apply])
      (by rw [hψ_atφ0, hφ_at0, sub_self])
      w
    exact sub_eq_zero.mp hzero
  obtain ⟨hc1_to, hpres⟩ :=
    lift_c1_and_preserves_metric hΛ₁' hΛ₂' e hh1 hK1 hφ_proj hφ_lip hφ_cont
  obtain ⟨hc1_inv, _⟩ :=
    lift_c1_and_preserves_metric hΛ₂' hΛ₁' e.symm hh2 hK2 hψ_proj hψ_lip hψ_cont
  exact ⟨{
    toFun := φ
    invFun := ψ
    c1_to := hc1_to
    c1_inv := hc1_inv
    left_inv := hleft
    right_inv := hright
    equivar_to := hφ_equivar
    equivar_inv := hψ_equivar
    preserves_metric := hpres
  }⟩

end BKFTorus.Proofs
