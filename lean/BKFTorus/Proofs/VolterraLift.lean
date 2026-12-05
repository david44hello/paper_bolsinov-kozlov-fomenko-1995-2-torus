module

/-
BKFTorus/Proofs/VolterraLift.lean — Lemma 3.2: 2D Darboux contraction on `Ω_{2π}` and
global `d`-dimensional Goursat-Volterra lift for compatible `(TS_d)` systems on `S_{1/2}^{(d)}`,
with on-domain uniqueness (without slab-bound assumptions) and unified slab bounds
`A_d(R) = 2^{d-1} e^{α R}` (`A_3(2π) < 8`, `A_4(2π) < 16`, `A_6(5π/2) < 96`).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import BKFTorus.Proofs.StripDifferenceInverse
public import BKFTorus.Proofs.HoloVolterraCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace BKFTorus.Proofs

open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 1. Coordinate projections, compact boxes, FTC along `segInt`, and L-path bound -/

/-- Coordinate projection setting coordinates outside `I` to `0`. -/
def projSet {d : ℕ} (I : Finset (Fin d)) (ξ : Fin d → ℂ) : Fin d → ℂ :=
  fun m => if m ∈ I then ξ m else 0

lemma projSet_apply_mem {d : ℕ} {I : Finset (Fin d)} {ξ : Fin d → ℂ} {m : Fin d} (hm : m ∈ I) :
    projSet I ξ m = ξ m := by simp [projSet, hm]

lemma projSet_apply_not_mem {d : ℕ} {I : Finset (Fin d)} {ξ : Fin d → ℂ} {m : Fin d} (hm : m ∉ I) :
    projSet I ξ m = 0 := by simp [projSet, hm]

lemma projSet_univ {d : ℕ} (ξ : Fin d → ℂ) : projSet Finset.univ ξ = ξ := by
  ext m; simp [projSet]

lemma projSet_idem {d : ℕ} (I : Finset (Fin d)) (ξ : Fin d → ℂ) :
    projSet I (projSet I ξ) = projSet I ξ := by
  ext m; by_cases hm : m ∈ I <;> simp [projSet, hm]

lemma projSet_subset {d : ℕ} {J I : Finset (Fin d)} (hJI : J ⊆ I) (ξ : Fin d → ℂ) :
    projSet I (projSet J ξ) = projSet J ξ := by
  ext m
  by_cases hmJ : m ∈ J
  · simp [projSet, hmJ, hJI hmJ]
  · by_cases hmI : m ∈ I <;> simp [projSet, hmJ, hmI]

lemma projSet_subset' {d : ℕ} {J I : Finset (Fin d)} (hJI : J ⊆ I) (ξ : Fin d → ℂ) :
    projSet J (projSet I ξ) = projSet J ξ := by
  ext m
  by_cases hmJ : m ∈ J
  · simp [projSet, hmJ, hJI hmJ]
  · simp [projSet, hmJ]

lemma projSet_erase {d : ℕ} (I : Finset (Fin d)) (j : Fin d) (ξ : Fin d → ℂ) :
    Function.update (projSet I ξ) j 0 = projSet (I.erase j) ξ := by
  ext m
  by_cases hm : m = j
  · subst hm; simp [projSet]
  · simp [projSet, hm, Function.update_of_ne]

lemma projSet_single_of_mem {d : ℕ} {I : Finset (Fin d)} {m : Fin d} (hm : m ∈ I) (z : ℂ) :
    projSet I (Pi.single m z) = Pi.single m z := by
  ext i
  by_cases hi : i = m
  · subst hi; simp [projSet, hm]
  · by_cases hiI : i ∈ I <;> simp [projSet, hi, hiI, Pi.single_eq_of_ne]

lemma projSet_update_of_mem {d : ℕ} {I : Finset (Fin d)} {j : Fin d} (hj : j ∈ I)
    (ξ : Fin d → ℂ) (w : ℂ) :
    projSet I (Function.update ξ j w) = Function.update (projSet I ξ) j w := by
  ext m
  by_cases hm : m = j
  · subst hm; simp [projSet, hj]
  · by_cases hmI : m ∈ I <;> simp [projSet, hm, hmI, Function.update_of_ne]

lemma projSet_mem_stripD {d : ℕ} (I : Finset (Fin d)) {ξ : Fin d → ℂ} (hξ : ξ ∈ stripD d) :
    projSet I ξ ∈ stripD d := by
  intro m
  by_cases hm : m ∈ I
  · rw [projSet_apply_mem hm]; exact hξ m
  · rw [projSet_apply_not_mem hm]; norm_num

lemma hasFDerivAt_projSet {d : ℕ} (I : Finset (Fin d)) (ξ : Fin d → ℂ) :
    HasFDerivAt (projSet I)
      (ContinuousLinearMap.pi fun m =>
        if m ∈ I then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m else 0) ξ := by
  rw [hasFDerivAt_pi]
  intro m
  by_cases hm : m ∈ I
  · simp only [hm, ↓reduceIte, projSet]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m).hasFDerivAt
  · simp only [hm, ↓reduceIte, projSet]
    exact hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) ξ

lemma differentiable_projSet {d : ℕ} (I : Finset (Fin d)) :
    Differentiable ℂ (projSet I) :=
  fun ξ => (hasFDerivAt_projSet I ξ).differentiableAt

lemma continuous_update_mul {d : ℕ} (ξ : Fin d → ℂ) (j : Fin d) :
    Continuous (fun t : ℝ => Function.update ξ j ((t : ℂ) * ξ j)) := by
  rw [continuous_pi_iff]
  intro k
  by_cases hk : k = j
  · subst hk
    have heq : (fun t : ℝ => Function.update ξ k ((t : ℂ) * ξ k) k) =
        fun t : ℝ => (t : ℂ) * ξ k := by ext t; simp
    rw [heq]; fun_prop
  · have heq : (fun t : ℝ => Function.update ξ j ((t : ℂ) * ξ j) k) = fun _ => ξ k := by
      ext t; exact Function.update_of_ne hk _ _
    rw [heq]; exact continuous_const

lemma fderiv_comp_projSet_single {d : ℕ} {I : Finset (Fin d)} {f : (Fin d → ℂ) → ℂ}
    {ξ : Fin d → ℂ} (hf : DifferentiableAt ℂ f (projSet I ξ)) {j : Fin d} (hj : j ∈ I) :
    fderiv ℂ (fun η => f (projSet I η)) ξ (Pi.single j 1) =
      fderiv ℂ f (projSet I ξ) (Pi.single j 1) := by
  have hcomp := hf.hasFDerivAt.comp ξ (hasFDerivAt_projSet I ξ)
  have h1 := congrArg (fun L => L (Pi.single j (1 : ℂ))) hcomp.fderiv
  rw [ContinuousLinearMap.comp_apply] at h1
  have hproj : (ContinuousLinearMap.pi fun m =>
      if m ∈ I then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m else 0)
      (Pi.single j (1 : ℂ)) = Pi.single j (1 : ℂ) := by
    ext m
    by_cases hm : m = j
    · subst hm; simp [hj]
    · by_cases hmI : m ∈ I <;> simp [hm, hmI, Pi.single_eq_of_ne]
  rw [hproj] at h1
  exact h1

lemma fderiv_comp_projSet_single_not_mem {d : ℕ} {I : Finset (Fin d)} {f : (Fin d → ℂ) → ℂ}
    {ξ : Fin d → ℂ} (hf : DifferentiableAt ℂ f (projSet I ξ)) {j : Fin d} (hj : j ∉ I) :
    fderiv ℂ (fun η => f (projSet I η)) ξ (Pi.single j 1) = 0 := by
  have hcomp := hf.hasFDerivAt.comp ξ (hasFDerivAt_projSet I ξ)
  have h1 := congrArg (fun L => L (Pi.single j (1 : ℂ))) hcomp.fderiv
  rw [ContinuousLinearMap.comp_apply] at h1
  have hproj : (ContinuousLinearMap.pi fun m =>
      if m ∈ I then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m else 0)
      (Pi.single j (1 : ℂ)) = 0 := by
    ext m
    by_cases hmI : m ∈ I
    · have hne : m ≠ j := fun h => hj (h ▸ hmI)
      simp [hmI, Pi.single_eq_of_ne hne]
    · simp [hmI]
  rw [hproj, map_zero] at h1
  exact h1

/-- Compact closed box `K_{M, δ} ⊆ stripD d`. -/
def boxClosed {d : ℕ} (M δ : ℝ) : Set (Fin d → ℂ) :=
  {ξ | ∀ j : Fin d, |(ξ j).re| ≤ M ∧ |(ξ j).im| ≤ 1 / 2 - δ}

lemma boxClosed_subset_stripD {d : ℕ} {M δ : ℝ} (hδ : 0 < δ) :
    boxClosed (d := d) M δ ⊆ stripD d := by
  intro ξ hξ j
  have := (hξ j).2
  linarith

lemma isCompact_boxClosed {d : ℕ} (M δ : ℝ) :
    IsCompact (boxClosed (d := d) M δ) := by
  have hsub : boxClosed (d := d) M δ =
      Set.univ.pi (fun _ : Fin d => {z : ℂ | |z.re| ≤ M ∧ |z.im| ≤ 1 / 2 - δ}) := by
    ext ξ; simp [boxClosed]
  rw [hsub]
  refine isCompact_univ_pi fun _ => ?_
  have heq : {z : ℂ | |z.re| ≤ M ∧ |z.im| ≤ 1 / 2 - δ} =
      Complex.equivRealProdCLM.symm '' (Set.Icc (-M) M ×ˢ Set.Icc (-(1 / 2 - δ)) (1 / 2 - δ)) := by
    ext z
    constructor
    · intro ⟨hre, him⟩
      refine ⟨(z.re, z.im), ⟨abs_le.mp hre, abs_le.mp him⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨abs_le.mpr hx, abs_le.mpr hy⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

lemma update_mul_mem_boxClosed {d : ℕ} {M δ : ℝ} {ξ : Fin d → ℂ} (hξ : ξ ∈ boxClosed M δ)
    (j : Fin d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.update ξ j ((t : ℂ) * ξ j) ∈ boxClosed M δ := by
  intro i
  by_cases hi : i = j
  · subst hi
    simp only [Function.update_self, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
    constructor
    · nlinarith [(hξ i).1, ht.2, abs_nonneg (ξ i).re]
    · nlinarith [(hξ i).2, ht.2, abs_nonneg (ξ i).im]
  · rw [Function.update_of_ne hi]; exact hξ i

lemma exists_boxClosed_of_mem_stripD {d : ℕ} {ξ : Fin d → ℂ} (hξ : ξ ∈ stripD d) :
    ∃ M > 0, ∃ δ > 0, δ < 1 / 2 ∧ ∃ r > 0, closedBall ξ r ⊆ boxClosed M δ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, by norm_num, 1 / 4, by norm_num, by norm_num, 1, by norm_num, ?_⟩
    intro η _ j; exact j.elim0
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
    let δ_im := Finset.univ.inf' hne (fun i => (1 / 2 : ℝ) - |(ξ i).im|)
    have hδ_im : 0 < δ_im := by
      refine (Finset.lt_inf'_iff _).mpr fun i _ => ?_
      have := hξ i; linarith
    let δ : ℝ := min (δ_im / 4) (1 / 4)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let M0 := Finset.univ.sup' hne (fun i => |(ξ i).re|)
    let M : ℝ := M0 + 1
    have hM0 : 0 ≤ M0 := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i => |(ξ i).re|) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd⟩))
    have hM : 0 < M := by dsimp [M]; linarith
    let r : ℝ := min (δ_im / 4) (1 / 2)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    refine ⟨M, hM, δ, hδ0, hδ1, r, hr, ?_⟩
    intro η hη j
    rw [mem_closedBall, dist_eq_norm] at hη
    have hj_norm : ‖η j - ξ j‖ ≤ r := le_trans (norm_le_pi_norm (η - ξ) j) hη
    have hre_diff : |(η j).re - (ξ j).re| ≤ r := by
      simpa [Complex.sub_re] using le_trans (Complex.abs_re_le_norm (η j - ξ j)) hj_norm
    have him_diff : |(η j).im - (ξ j).im| ≤ r := by
      simpa [Complex.sub_im] using le_trans (Complex.abs_im_le_norm (η j - ξ j)) hj_norm
    have hre_le : |(ξ j).re| ≤ M0 := Finset.le_sup' (fun i => |(ξ i).re|) (Finset.mem_univ j)
    have him_le : δ_im ≤ (1 / 2 : ℝ) - |(ξ j).im| := Finset.inf'_le _ (Finset.mem_univ j)
    have hr1 : r ≤ 1 / 2 := min_le_right _ _
    have hr2 : r ≤ δ_im / 4 := min_le_left _ _
    have hδ2 : δ ≤ δ_im / 4 := min_le_left _ _
    constructor
    · have : |(η j).re| ≤ |(ξ j).re| + |(η j).re - (ξ j).re| := by
        simpa [sub_add_cancel] using (abs_add_le ((η j).re - (ξ j).re) (ξ j).re).trans_eq (add_comm _ _)
      dsimp [M]; linarith
    · have : |(η j).im| ≤ |(ξ j).im| + |(η j).im - (ξ j).im| := by
        simpa [sub_add_cancel] using (abs_add_le ((η j).im - (ξ j).im) (ξ j).im).trans_eq (add_comm _ _)
      linarith

/-- Fundamental theorem of calculus along `segInt j` for any `DifferentiableOn ℂ` function
on `stripD d`. -/
lemma segInt_fderiv_eq_sub {d : ℕ} (j : Fin d) {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (stripD d)) {ξ : Fin d → ℂ} (hξ : ξ ∈ stripD d) :
    segInt j (fun η => fderiv ℂ f η (Pi.single j 1)) ξ = f ξ - f (Function.update ξ j 0) := by
  unfold segInt
  let γ : ℝ → Fin d → ℂ := fun t => Function.update ξ j ((t : ℂ) * ξ j)
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ stripD d := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact update_mul_mem_stripD hξ j ht
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (γ s)) (fderiv ℂ f (γ t) (Pi.single j 1) * ξ j) t := by
    intro t ht
    have hft : HasFDerivAt f (fderiv ℂ f (γ t)) (γ t) :=
      (hf.differentiableAt ((isOpen_stripD d).mem_nhds (hγ_mem t ht))).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ξ j) (ξ j) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ξ j)
    have h2 : HasDerivAt (coordSlice ξ j) (Pi.single j (1 : ℂ)) ((t : ℂ) * ξ j) :=
      hasDerivAt_coordSlice ξ j ((t : ℂ) * ξ j)
    have h3 : HasDerivAt γ (ξ j • Pi.single j (1 : ℂ)) t := by
      have hc := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
      change HasDerivAt (coordSlice ξ j ∘ fun s : ℝ => (s : ℂ) * ξ j) (ξ j • Pi.single j (1 : ℂ)) t
      simpa [ContinuousLinearMap.smulRight_apply] using hc
    have h4 : HasDerivAt (fun s : ℝ => f (γ s)) (fderiv ℂ f (γ t) (ξ j • Pi.single j 1)) t :=
      (hft.restrictScalars ℝ).comp_hasDerivAt t h3
    rw [map_smul, smul_eq_mul, mul_comm] at h4
    exact h4
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℂ f (γ t) (Pi.single j 1) * ξ j) (Set.Icc 0 1) := by
    have hfd_cont := (differentiableOn_fderiv_single_fin (isOpen_stripD d) hf j).continuousOn
    exact (hfd_cont.comp (continuous_update_mul ξ j).continuousOn
      (fun t ht => update_mul_mem_stripD hξ j ht)).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have h1 : γ 1 = ξ := by ext i; by_cases hi : i = j <;> simp [γ, hi, Function.update_of_ne]
  have h0 : γ 0 = Function.update ξ j 0 := by ext i; by_cases hi : i = j <;> simp [γ, hi, Function.update_of_ne]
  rw [h1, h0] at hftc
  exact hftc

/-- Elementary exponential integral bound: `∫₀¹ e^{L t r} r dt ≤ e^{L r} / L` for `L > 0`. -/
lemma integral_exp_mul_le {L r : ℝ} (hL : 0 < L) :
    (∫ t in (0 : ℝ)..1, Real.exp (L * t * r) * r) ≤ Real.exp (L * r) / L := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.exp (L * s * r) / L) (Real.exp (L * t * r) * r) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => L * s * r) (L * r) t := by
      have ha : HasDerivAt (fun s : ℝ => L * s) L t := by
        simpa using (hasDerivAt_id t).const_mul L
      simpa using ha.mul_const r
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (L * s * r)) (Real.exp (L * t * r) * (L * r)) t :=
      h1.exp
    have h3 := h2.div_const L
    have heq : Real.exp (L * t * r) * (L * r) / L = Real.exp (L * t * r) * r := by
      field_simp [hL.ne']
    rwa [heq] at h3
  have hcont : Continuous (fun t : ℝ => Real.exp (L * t * r) * r) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, zero_mul, Real.exp_zero]
  have hpos : (0 : ℝ) < 1 / L := one_div_pos.mpr hL
  linarith

/-- Exponentially weighted bound for `segInt j g ξ` on `boxClosed M δ`. -/
lemma norm_segInt_exp_sum_le {d : ℕ} {I : Finset (Fin d)} {j : Fin d} (hj : j ∈ I)
    {M δ K_c C L : ℝ} (hK : 0 ≤ K_c) (hC : 0 ≤ C) (hL : 0 < L)
    {g : (Fin d → ℂ) → ℂ} {ξ : Fin d → ℂ} (hξ : ξ ∈ boxClosed M δ)
    (hcont : ContinuousOn (fun t : ℝ => g (Function.update ξ j ((t : ℂ) * ξ j))) (Set.Icc 0 1))
    (hbd : ∀ η ∈ boxClosed M δ, ‖g η‖ ≤ K_c * C * Real.exp (L * ∑ m ∈ I, ‖η m‖)) :
    ‖segInt j g ξ‖ ≤ (K_c / L) * C * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
  unfold segInt
  have hsplit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ m ∈ I, ‖Function.update ξ j ((t : ℂ) * ξ j) m‖ =
        (∑ m ∈ I.erase j, ‖ξ m‖) + t * ‖ξ j‖ := by
    intro t ht
    rw [← Finset.add_sum_erase I _ hj]
    rw [Function.update_self, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hsplit_self : ∑ m ∈ I, ‖ξ m‖ = (∑ m ∈ I.erase j, ‖ξ m‖) + ‖ξ j‖ := by
    rw [← Finset.add_sum_erase I _ hj, add_comm]
  calc
    ‖∫ t in (0 : ℝ)..1, g (Function.update ξ j ((t : ℂ) * ξ j)) * ξ j‖
        ≤ ∫ t in (0 : ℝ)..1, ‖g (Function.update ξ j ((t : ℂ) * ξ j)) * ξ j‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1,
          (K_c * C * Real.exp (L * ∑ m ∈ I.erase j, ‖ξ m‖)) *
            (Real.exp (L * t * ‖ξ j‖) * ‖ξ j‖) := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact (continuous_norm.comp_continuousOn (hcont.mul continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
          · exact (by fun_prop : Continuous (fun t : ℝ =>
              (K_c * C * Real.exp (L * ∑ m ∈ I.erase j, ‖ξ m‖)) *
                (Real.exp (L * t * ‖ξ j‖) * ‖ξ j‖))).intervalIntegrable _ _
          · intro t ht
            rw [norm_mul]
            have hmem := update_mul_mem_boxClosed hξ j ht
            have hb := hbd _ hmem
            rw [hsplit t ht, mul_add, Real.exp_add] at hb
            have hmul := mul_le_mul_of_nonneg_right hb (norm_nonneg (ξ j))
            have hassoc : L * (t * ‖ξ j‖) = L * t * ‖ξ j‖ := by ring
            rw [hassoc] at hmul
            calc ‖g (Function.update ξ j ((t : ℂ) * ξ j))‖ * ‖ξ j‖
                ≤ K_c * C * (Real.exp (L * ∑ m ∈ I.erase j, ‖ξ m‖) * Real.exp (L * t * ‖ξ j‖)) * ‖ξ j‖ := hmul
              _ = (K_c * C * Real.exp (L * ∑ m ∈ I.erase j, ‖ξ m‖)) * (Real.exp (L * t * ‖ξ j‖) * ‖ξ j‖) := by ring
    _ = (K_c * C * Real.exp (L * ∑ m ∈ I.erase j, ‖ξ m‖)) *
          ∫ t in (0 : ℝ)..1, Real.exp (L * t * ‖ξ j‖) * ‖ξ j‖ :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (K_c * C * Real.exp (L * ∑ m ∈ I.erase j, ‖ξ m‖)) * (Real.exp (L * ‖ξ j‖) / L) := by
          apply mul_le_mul_of_nonneg_left (integral_exp_mul_le hL)
          positivity
    _ = (K_c / L) * C * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
          rw [hsplit_self, mul_add, Real.exp_add]
          ring

/-- Reusable weighted-contraction vanishing lemma on `boxClosed M δ`. -/
lemma eq_zero_of_volterra_contraction
    {d : ℕ} {I : Finset (Fin d)} {α : Type*}
    {K_c : ℝ} (hK : 0 ≤ K_c) {M δ : ℝ}
    {Q : α → (Fin d → ℂ) → ℂ}
    (hQ_bdd : ∃ B ≥ 0, ∀ a, ∀ ξ ∈ boxClosed M δ, ‖Q a ξ‖ ≤ B)
    (hQ_step : ∀ a, ∀ ξ ∈ boxClosed M δ, ∀ C ≥ 0, ∀ L > 0,
      (∀ b, ∀ η ∈ boxClosed M δ, ‖Q b η‖ ≤ C * Real.exp (L * ∑ m ∈ I, ‖η m‖)) →
      ‖Q a ξ‖ ≤ (K_c / L) * C * Real.exp (L * ∑ m ∈ I, ‖ξ m‖)) :
    ∀ a, ∀ ξ ∈ boxClosed M δ, Q a ξ = 0 := by
  obtain ⟨B, hB0, hB⟩ := hQ_bdd
  let L : ℝ := 2 * K_c + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hKL : K_c / L ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 2)]
    dsimp [L]; linarith
  have hiter : ∀ n : ℕ, ∀ a, ∀ ξ ∈ boxClosed M δ,
      ‖Q a ξ‖ ≤ B * (1 / 2 : ℝ) ^ n * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
    intro n
    induction n with
    | zero =>
      intro a ξ hξ
      simp only [pow_zero, mul_one]
      have hexp : 1 ≤ Real.exp (L * ∑ m ∈ I, ‖ξ m‖) :=
        Real.one_le_exp (mul_nonneg hL.le (Finset.sum_nonneg fun m _ => norm_nonneg _))
      calc ‖Q a ξ‖ ≤ B := hB a ξ hξ
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := mul_le_mul_of_nonneg_left hexp hB0
    | succ n ih =>
      intro a ξ hξ
      have hCn : 0 ≤ B * (1 / 2 : ℝ) ^ n := by positivity
      have hstep := hQ_step a ξ hξ (B * (1 / 2 : ℝ) ^ n) hCn L hL ih
      calc ‖Q a ξ‖
          ≤ (K_c / L) * (B * (1 / 2 : ℝ) ^ n) * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := hstep
        _ ≤ (1 / 2 : ℝ) * (B * (1 / 2 : ℝ) ^ n) * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right hKL hCn
        _ = B * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
            rw [pow_succ]; ring
  intro a ξ hξ
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  have htend : Tendsto (fun n : ℕ => B * (1 / 2 : ℝ) ^ n * Real.exp (L * ∑ m ∈ I, ‖ξ m‖))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h1.const_mul B).mul_const (Real.exp (L * ∑ m ∈ I, ‖ξ m‖))
  exact ge_of_tendsto htend (Eventually.of_forall fun n => hiter n a ξ hξ)

/-- 1D L-path exponentially weighted integral estimate requiring the pointwise bound only along
the horizontal and vertical legs of the L-path from `0` to `z`. -/
lemma norm_segInt_1d_exp_weighted_Lpath {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f stripHalf) {z : ℂ} (hz : z ∈ stripHalf)
    {M : ℝ} (hM : 0 ≤ M)
    (hreal : ∀ x : ℝ, |x| ≤ |z.re| → ‖f (x : ℂ)‖ ≤ M * Real.exp (alphaWeight * |x|))
    (hvert : ∀ y : ℝ, |y| ≤ |z.im| → ‖f ⟨z.re, y⟩‖ ≤ M * Real.exp (alphaWeight * |z.re|)) :
    Real.exp (-alphaWeight * |z.re|) * ‖∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * z‖ ≤ 11 * M := by
  have hlpath := segInt_1d_eq_Lpath hf hz
  have hα : 0 < alphaWeight := by unfold alphaWeight; norm_num
  have hreal_bd : ‖∫ x in (0 : ℝ)..z.re, f (x : ℂ)‖ ≤
      (1 / alphaWeight) * M * Real.exp (alphaWeight * |z.re|) := by
    rcases le_or_gt 0 z.re with hx | hx
    · rw [abs_of_nonneg hx]
      calc ‖∫ x in (0 : ℝ)..z.re, f (x : ℂ)‖
          ≤ ∫ x in (0 : ℝ)..z.re, ‖f (x : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ x in (0 : ℝ)..z.re, M * Real.exp (alphaWeight * x) := by
            apply intervalIntegral.integral_mono_on hx
            · exact (continuous_norm.comp_continuousOn
                (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
                  (fun x _ => by simp [stripHalf]))).intervalIntegrable_of_Icc hx
            · exact (by fun_prop : Continuous (fun x => M * Real.exp (alphaWeight * x))).intervalIntegrable _ _
            · intro x hxI
              have hax : |x| ≤ |z.re| := by rw [abs_of_nonneg hxI.1, abs_of_nonneg hx]; exact hxI.2
              simpa [abs_of_nonneg hxI.1] using hreal x hax
        _ = M * ((Real.exp (alphaWeight * z.re) - 1) / alphaWeight) := by
            rw [intervalIntegral.integral_const_mul]
            congr 1
            have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) z.re,
                HasDerivAt (fun s => Real.exp (alphaWeight * s) / alphaWeight)
                  (Real.exp (alphaWeight * x)) x := by
              intro x _
              have h1 : HasDerivAt (fun s : ℝ => alphaWeight * s) alphaWeight x := by
                simpa using (hasDerivAt_id x).const_mul alphaWeight
              have h3 := h1.exp.div_const alphaWeight
              have heq : Real.exp (alphaWeight * x) * alphaWeight / alphaWeight =
                  Real.exp (alphaWeight * x) := by field_simp [hα.ne']
              rwa [heq] at h3
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              ((by fun_prop : Continuous (fun x => Real.exp (alphaWeight * x))).intervalIntegrable _ _)]
            simp [sub_div]
        _ ≤ (1 / alphaWeight) * M * Real.exp (alphaWeight * z.re) := by
            have : (Real.exp (alphaWeight * z.re) - 1) / alphaWeight ≤
                Real.exp (alphaWeight * z.re) / alphaWeight := by
              apply div_le_div_of_nonneg_right _ hα.le; linarith
            calc M * ((Real.exp (alphaWeight * z.re) - 1) / alphaWeight)
                ≤ M * (Real.exp (alphaWeight * z.re) / alphaWeight) :=
                  mul_le_mul_of_nonneg_left this hM
              _ = (1 / alphaWeight) * M * Real.exp (alphaWeight * z.re) := by ring
    · rw [abs_of_neg hx, intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ x in z.re..(0 : ℝ), f (x : ℂ)‖
          ≤ ∫ x in z.re..(0 : ℝ), ‖f (x : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.le
        _ ≤ ∫ x in z.re..(0 : ℝ), M * Real.exp (-alphaWeight * x) := by
            apply intervalIntegral.integral_mono_on hx.le
            · exact (continuous_norm.comp_continuousOn
                (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
                  (fun x _ => by simp [stripHalf]))).intervalIntegrable_of_Icc hx.le
            · exact (by fun_prop : Continuous (fun x => M * Real.exp (-alphaWeight * x))).intervalIntegrable _ _
            · intro x hxI
              have hax : |x| ≤ |z.re| := by rw [abs_of_nonpos hxI.2, abs_of_neg hx]; linarith [hxI.1]
              have h := hreal x hax
              rw [abs_of_nonpos hxI.2] at h
              simpa [mul_neg, neg_mul] using h
        _ = M * ((Real.exp (alphaWeight * -z.re) - 1) / alphaWeight) := by
            rw [intervalIntegral.integral_const_mul]
            congr 1
            have hderiv : ∀ x ∈ Set.uIcc z.re (0 : ℝ),
                HasDerivAt (fun s => -(Real.exp (-alphaWeight * s) / alphaWeight))
                  (Real.exp (-alphaWeight * x)) x := by
              intro x _
              have h1 : HasDerivAt (fun s : ℝ => -alphaWeight * s) (-alphaWeight) x := by
                simpa using (hasDerivAt_id x).const_mul (-alphaWeight)
              have h3 := (h1.exp.div_const alphaWeight).neg
              have heq : -(Real.exp (-alphaWeight * x) * -alphaWeight / alphaWeight) =
                  Real.exp (-alphaWeight * x) := by field_simp [hα.ne']
              rwa [heq] at h3
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              ((by fun_prop : Continuous (fun x => Real.exp (-alphaWeight * x))).intervalIntegrable _ _)]
            simp only [mul_zero, Real.exp_zero, neg_mul, mul_neg]
            ring
        _ ≤ (1 / alphaWeight) * M * Real.exp (alphaWeight * -z.re) := by
            have : (Real.exp (alphaWeight * -z.re) - 1) / alphaWeight ≤
                Real.exp (alphaWeight * -z.re) / alphaWeight := by
              apply div_le_div_of_nonneg_right _ hα.le; linarith
            calc M * ((Real.exp (alphaWeight * -z.re) - 1) / alphaWeight)
                ≤ M * (Real.exp (alphaWeight * -z.re) / alphaWeight) :=
                  mul_le_mul_of_nonneg_left this hM
              _ = (1 / alphaWeight) * M * Real.exp (alphaWeight * -z.re) := by ring
  have hvert_bd : ‖Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩‖ ≤
      (1 / 2 : ℝ) * M * Real.exp (alphaWeight * |z.re|) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd_v : ∀ y ∈ Set.uIcc (0 : ℝ) z.im, ‖f ⟨z.re, y⟩‖ ≤ M * Real.exp (alphaWeight * |z.re|) := by
      intro y hy
      apply hvert y
      rcases le_or_gt 0 z.im with h | h
      · rw [Set.uIcc_of_le h] at hy; rw [abs_of_nonneg hy.1, abs_of_nonneg h]; exact hy.2
      · rw [Set.uIcc_of_ge h.le] at hy; rw [abs_of_nonpos hy.2, abs_of_neg h]; linarith [hy.1]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.exp (alphaWeight * |z.re|))
      (fun y hy => hbd_v y (Set.uIoc_subset_uIcc hy))
    have hzim : |z.im - 0| ≤ 1 / 2 := by
      have hz' : |z.im| < 1 / 2 := hz
      rw [sub_zero]; exact le_of_lt hz'
    calc ‖∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩‖
        ≤ (M * Real.exp (alphaWeight * |z.re|)) * |z.im - 0| := hint
      _ ≤ (M * Real.exp (alphaWeight * |z.re|)) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hzim (by positivity)
      _ = (1 / 2 : ℝ) * M * Real.exp (alphaWeight * |z.re|) := by ring
  rw [hlpath]
  have hsum : ‖(∫ x in (0 : ℝ)..z.re, f (x : ℂ)) + Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩‖ ≤
      11 * M * Real.exp (alphaWeight * |z.re|) := by
    have h11 : 1 / alphaWeight + 1 / 2 ≤ 11 := by unfold alphaWeight; norm_num
    calc ‖(∫ x in (0 : ℝ)..z.re, f (x : ℂ)) + Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩‖
        ≤ ‖∫ x in (0 : ℝ)..z.re, f (x : ℂ)‖ + ‖Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩‖ :=
          norm_add_le _ _
      _ ≤ (1 / alphaWeight) * M * Real.exp (alphaWeight * |z.re|) +
            (1 / 2 : ℝ) * M * Real.exp (alphaWeight * |z.re|) := add_le_add hreal_bd hvert_bd
      _ = (1 / alphaWeight + 1 / 2) * (M * Real.exp (alphaWeight * |z.re|)) := by ring
      _ ≤ 11 * (M * Real.exp (alphaWeight * |z.re|)) :=
          mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = 11 * M * Real.exp (alphaWeight * |z.re|) := by ring
  calc Real.exp (-alphaWeight * |z.re|) * ‖(∫ x in (0 : ℝ)..z.re, f (x : ℂ)) +
          Complex.I * ∫ y in (0 : ℝ)..z.im, f ⟨z.re, y⟩‖
      ≤ Real.exp (-alphaWeight * |z.re|) * (11 * M * Real.exp (alphaWeight * |z.re|)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = 11 * M * (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
    _ = 11 * M := by rw [← Real.exp_add]; simp

/-! ### 2. Active-coordinate `(TS_d)` solution predicate `IsTSSolutionOn` -/

/-- A holomorphic solution of `(TS_d)` on the active coordinate subspace `I ⊆ Fin d` inside
`stripD d`, with prescribed 1D Goursat data `φ : Fin d → ℂ → ℂ` along each coordinate axis in `I`. -/
def IsTSSolutionOn {d : ℕ} {C0 ε : ℝ} (sys : CompatibleTS d C0 ε)
    (φ : Fin d → ℂ → ℂ) (I : Finset (Fin d)) (S : (Fin d → ℂ) → (Fin d → ℂ)) : Prop :=
  (∀ i ∈ I, DifferentiableOn ℂ (fun ξ => S ξ i) (stripD d)) ∧
  (∀ i ∈ I, ∀ ξ ∈ stripD d, S (projSet I ξ) i = S ξ i) ∧
  (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ ξ ∈ stripD d,
    fderiv ℂ (fun η => S η i) ξ (Pi.single j 1) =
      sys.Γcoef i j (projSet I ξ) * (S ξ j - sys.cCoef i j (projSet I ξ) * S ξ i)) ∧
  (∀ m ∈ I, ∀ z ∈ stripHalf, S (Pi.single m z) m = φ m z)

lemma isTSSolutionOn_restrict {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {φ : Fin d → ℂ → ℂ} {I J : Finset (Fin d)} (hJI : J ⊆ I)
    {S : (Fin d → ℂ) → (Fin d → ℂ)} (hS : IsTSSolutionOn sys φ I S) :
    IsTSSolutionOn sys φ J (fun ξ => S (projSet J ξ)) := by
  obtain ⟨hholo, _, hpde, hbc⟩ := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hholo i (hJI hi)).comp (differentiable_projSet J).differentiableOn
      (fun ξ hξ => projSet_mem_stripD J hξ)
  · intro i _ ξ _
    dsimp only; rw [projSet_idem]
  · intro i hi j hj hij ξ hξ
    have hdiff_at : DifferentiableAt ℂ (fun η => S η i) (projSet J ξ) :=
      (hholo i (hJI hi)).differentiableAt ((isOpen_stripD d).mem_nhds (projSet_mem_stripD J hξ))
    dsimp only
    rw [fderiv_comp_projSet_single hdiff_at hj]
    rw [hpde i (hJI hi) j (hJI hj) hij (projSet J ξ) (projSet_mem_stripD J hξ)]
    rw [projSet_subset hJI ξ]
  · intro m hm z hz
    dsimp only
    rw [projSet_single_of_mem hm]
    exact hbc m (hJI hm) z hz

lemma isTSSolutionOn_univ_iff {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {φ : Fin d → ℂ → ℂ} {S : (Fin d → ℂ) → (Fin d → ℂ)} :
    IsTSSolutionOn sys φ Finset.univ S ↔
      (IsTSSolution sys S ∧ ∀ m : Fin d, ∀ z ∈ stripHalf, S (Pi.single m z) m = φ m z) := by
  constructor
  · rintro ⟨hholo, _, hpde, hbc⟩
    refine ⟨⟨fun m => hholo m (Finset.mem_univ m), fun i j hij ξ hξ => ?_⟩,
      fun m z hz => hbc m (Finset.mem_univ m) z hz⟩
    simpa [projSet_univ] using hpde i (Finset.mem_univ i) j (Finset.mem_univ j) hij ξ hξ
  · rintro ⟨⟨hholo, hpde⟩, hbc⟩
    refine ⟨fun m _ => hholo m, fun _ _ ξ _ => by simp [projSet_univ],
      fun i _ j _ hij ξ hξ => by simpa [projSet_univ] using hpde i j hij ξ hξ,
      fun m _ z hz => hbc m z hz⟩

/-! ### 3. Global uniqueness and existence of `IsTSSolutionOn` by induction on `I.card` -/

/-- Any `IsTSSolutionOn` satisfies the straight-line Volterra integral equation in every
coordinate `j ∈ I` distinct from `i ∈ I`. -/
lemma isTSSolutionOn_segInt_eq {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {φ : Fin d → ℂ → ℂ} {I : Finset (Fin d)}
    {S : (Fin d → ℂ) → (Fin d → ℂ)} (hS : IsTSSolutionOn sys φ I S)
    {i j : Fin d} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) {ξ : Fin d → ℂ} (hξ : ξ ∈ stripD d) :
    S ξ i = S (projSet (I.erase j) ξ) i +
      segInt j (fun η => sys.Γcoef i j (projSet I η) *
        (S η j - sys.cCoef i j (projSet I η) * S η i)) ξ := by
  have hftc := segInt_fderiv_eq_sub j (hS.1 i hi) hξ
  have hcongr : segInt j (fun η => fderiv ℂ (fun ζ => S ζ i) η (Pi.single j 1)) ξ =
      segInt j (fun η => sys.Γcoef i j (projSet I η) *
        (S η j - sys.cCoef i j (projSet I η) * S η i)) ξ := by
    unfold segInt
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hmem := update_mul_mem_stripD hξ j ht
    dsimp only
    rw [hS.2.2.1 i hi j hj hij _ hmem]
  rw [hcongr] at hftc
  have h0 : S (Function.update ξ j 0) i = S (projSet (I.erase j) ξ) i := by
    have hupd_mem : Function.update ξ j 0 ∈ stripD d := by
      simpa using update_mul_mem_stripD hξ j (Set.left_mem_Icc.mpr zero_le_one)
    rw [← hS.2.1 i hi _ hupd_mem, projSet_update_of_mem hj, projSet_erase]
  rw [h0] at hftc
  linear_combination -hftc

/-- Global on-domain uniqueness of `IsTSSolutionOn` WITHOUT any growth/slab-bound assumption! -/
lemma isTSSolutionOn_unique {d : ℕ} {C0 ε : ℝ} (hC0 : 0 ≤ C0) (hε : 0 ≤ ε)
    (sys : CompatibleTS d C0 ε) (φ : Fin d → ℂ → ℂ) :
    ∀ n : ℕ, ∀ I : Finset (Fin d), I.card = n →
      ∀ S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ),
        IsTSSolutionOn sys φ I S₁ → IsTSSolutionOn sys φ I S₂ →
        ∀ i ∈ I, ∀ ξ ∈ stripD d, S₁ ξ i = S₂ ξ i := by
  intro n
  induction n with
  | zero =>
    intro I hI _ _ _ _ i hi
    rw [Finset.card_eq_zero] at hI; subst hI; simp at hi
  | succ n ih =>
    intro I hI S₁ S₂ hS₁ hS₂
    by_cases hn : n = 0
    · subst hn
      rw [Finset.card_eq_one] at hI
      obtain ⟨m, rfl⟩ := hI
      intro i hi ξ hξ
      rw [Finset.mem_singleton] at hi; subst hi
      have hproj : projSet {i} ξ = Pi.single i (ξ i) := by
        ext k; by_cases hk : k = i <;> simp [projSet, hk, Pi.single_eq_of_ne]
      rw [← hS₁.2.1 i (Finset.mem_singleton_self i) ξ hξ,
          ← hS₂.2.1 i (Finset.mem_singleton_self i) ξ hξ, hproj]
      rw [hS₁.2.2.2 i (Finset.mem_singleton_self i) (ξ i) (hξ i),
          hS₂.2.2.2 i (Finset.mem_singleton_self i) (ξ i) (hξ i)]
    · have hσ_ex : ∀ i ∈ I, ∃ j ∈ I, i ≠ j := by
        intro i hi
        have hne : (I.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩
      classical
      let σ : Fin d → Fin d := fun i => if hi : i ∈ I then Classical.choose (hσ_ex i hi) else i
      have hσ_mem : ∀ i ∈ I, σ i ∈ I := fun i hi => by
        simp only [σ, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hσ_ex i hi)).1
      have hσ_ne : ∀ i ∈ I, i ≠ σ i := fun i hi => by
        simp only [σ, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hσ_ex i hi)).2
      have hface : ∀ j ∈ I, ∀ i ∈ I.erase j, ∀ ξ ∈ stripD d,
          S₁ (projSet (I.erase j) ξ) i = S₂ (projSet (I.erase j) ξ) i := by
        intro j hj i hi ξ hξ
        have hcard_er : (I.erase j).card = n := by
          rw [Finset.card_erase_of_mem hj, hI]; omega
        exact ih (I.erase j) hcard_er
          (fun η => S₁ (projSet (I.erase j) η)) (fun η => S₂ (projSet (I.erase j) η))
          (isTSSolutionOn_restrict (Finset.erase_subset j I) hS₁)
          (isTSSolutionOn_restrict (Finset.erase_subset j I) hS₂)
          i hi ξ hξ
      intro i₀ hi₀ ξ₀ hξ₀
      obtain ⟨M, _, δ, hδ0, _, r, hr, hsub⟩ := exists_boxClosed_of_mem_stripD hξ₀
      have hξ₀_box : ξ₀ ∈ boxClosed M δ := hsub (mem_closedBall_self hr.le)
      let Q : {i : Fin d // i ∈ I} → (Fin d → ℂ) → ℂ := fun a ξ => S₁ ξ a.1 - S₂ ξ a.1
      have hQ_cont : ∀ a : {i : Fin d // i ∈ I}, ContinuousOn (Q a) (boxClosed M δ) := fun a =>
        ((hS₁.1 a.1 a.2).continuousOn.sub (hS₂.1 a.1 a.2).continuousOn).mono
          (boxClosed_subset_stripD hδ0)
      have hQ_bdd : ∃ B ≥ 0, ∀ a : {i : Fin d // i ∈ I}, ∀ ξ ∈ boxClosed M δ, ‖Q a ξ‖ ≤ B := by
        have h_each : ∀ a : {i : Fin d // i ∈ I}, ∃ B ≥ 0, ∀ ξ ∈ boxClosed M δ, ‖Q a ξ‖ ≤ B := by
          intro a
          obtain ⟨B, hB⟩ := (isCompact_boxClosed M δ).exists_bound_of_continuousOn (hQ_cont a)
          exact ⟨max B 0, le_max_right _ _, fun ξ hξ => le_trans (hB ξ hξ) (le_max_left _ _)⟩
        choose Bf hBf0 hBf using h_each
        refine ⟨∑ a : {i : Fin d // i ∈ I}, Bf a, Finset.sum_nonneg fun a _ => hBf0 a,
          fun a ξ hξ => le_trans (hBf a ξ hξ)
            (Finset.single_le_sum (fun b _ => hBf0 b) (Finset.mem_univ a))⟩
      have hQ_zero := eq_zero_of_volterra_contraction (I := I) (K_c := 3 * C0 * ε)
        (by positivity) hQ_bdd (fun a ξ hξ C hC L hL hbd => by
          have hξs : ξ ∈ stripD d := boxClosed_subset_stripD hδ0 hξ
          have h1 := isTSSolutionOn_segInt_eq hS₁ a.2 (hσ_mem a.1 a.2) (hσ_ne a.1 a.2) hξs
          have h2 := isTSSolutionOn_segInt_eq hS₂ a.2 (hσ_mem a.1 a.2) (hσ_ne a.1 a.2) hξs
          have hfa := hface (σ a.1) (hσ_mem a.1 a.2) a.1
            (Finset.mem_erase.mpr ⟨hσ_ne a.1 a.2, a.2⟩) ξ hξs
          have hγ := continuous_update_mul ξ (σ a.1)
          have hγb : MapsTo (fun t : ℝ => Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))
              (Set.Icc 0 1) (boxClosed M δ) := fun t ht => update_mul_mem_boxClosed hξ (σ a.1) ht
          have hγm : MapsTo (fun t : ℝ => Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))
              (Set.Icc 0 1) (stripD d) := fun t ht => boxClosed_subset_stripD hδ0 (hγb ht)
          have hpγm : MapsTo (fun t : ℝ => projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))))
              (Set.Icc 0 1) (stripD d) := fun t ht => projSet_mem_stripD I (hγm ht)
          have hΓc : ContinuousOn (fun t : ℝ =>
              sys.Γcoef a.1 (σ a.1) (projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))))
              (Set.Icc 0 1) :=
            (sys.holo_Γ a.1 (σ a.1) (hσ_ne a.1 a.2)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hcc : ContinuousOn (fun t : ℝ =>
              sys.cCoef a.1 (σ a.1) (projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))))
              (Set.Icc 0 1) :=
            (sys.holo_c a.1 (σ a.1) (hσ_ne a.1 a.2)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hdiff : Q a ξ = segInt (σ a.1) (fun η =>
              sys.Γcoef a.1 (σ a.1) (projSet I η) *
                (Q ⟨σ a.1, hσ_mem a.1 a.2⟩ η -
                  sys.cCoef a.1 (σ a.1) (projSet I η) * Q a η)) ξ := by
            dsimp [Q]
            rw [h1, h2, hfa, add_sub_add_left_eq_sub]
            unfold segInt
            have hS1σ : ContinuousOn (fun t : ℝ => S₁ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) (σ a.1)) (Set.Icc 0 1) :=
              (hS₁.1 (σ a.1) (hσ_mem a.1 a.2)).continuousOn.comp hγ.continuousOn hγm
            have hS1a : ContinuousOn (fun t : ℝ => S₁ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) a.1) (Set.Icc 0 1) :=
              (hS₁.1 a.1 a.2).continuousOn.comp hγ.continuousOn hγm
            have hS2σ : ContinuousOn (fun t : ℝ => S₂ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) (σ a.1)) (Set.Icc 0 1) :=
              (hS₂.1 (σ a.1) (hσ_mem a.1 a.2)).continuousOn.comp hγ.continuousOn hγm
            have hS2a : ContinuousOn (fun t : ℝ => S₂ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) a.1) (Set.Icc 0 1) :=
              (hS₂.1 a.1 a.2).continuousOn.comp hγ.continuousOn hγm
            have hcont1 : ContinuousOn (fun t : ℝ =>
                sys.Γcoef a.1 (σ a.1) (projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) *
                (S₁ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) (σ a.1) -
                  sys.cCoef a.1 (σ a.1) (projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) *
                  S₁ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) a.1) * ξ (σ a.1)) (Set.Icc 0 1) :=
              (hΓc.mul (hS1σ.sub (hcc.mul hS1a))).mul continuousOn_const
            have hcont2 : ContinuousOn (fun t : ℝ =>
                sys.Γcoef a.1 (σ a.1) (projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) *
                (S₂ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) (σ a.1) -
                  sys.cCoef a.1 (σ a.1) (projSet I (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) *
                  S₂ (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))) a.1) * ξ (σ a.1)) (Set.Icc 0 1) :=
              (hΓc.mul (hS2σ.sub (hcc.mul hS2a))).mul continuousOn_const
            rw [← intervalIntegral.integral_sub
              (hcont1.intervalIntegrable_of_Icc zero_le_one)
              (hcont2.intervalIntegrable_of_Icc zero_le_one)]
            refine intervalIntegral.integral_congr fun t _ => ?_; ring
          rw [hdiff]
          refine norm_segInt_exp_sum_le (hσ_mem a.1 a.2) (by positivity) hC hL hξ ?_ ?_
          · exact hΓc.mul (((hQ_cont ⟨σ a.1, hσ_mem a.1 a.2⟩).comp hγ.continuousOn hγb).sub
              (hcc.mul ((hQ_cont a).comp hγ.continuousOn hγb)))
          · intro η hη
            have hηs : projSet I η ∈ stripD d := projSet_mem_stripD I (boxClosed_subset_stripD hδ0 hη)
            have hΓ := sys.bound_Γ a.1 (σ a.1) (hσ_ne a.1 a.2) _ hηs
            have hc := sys.bound_c a.1 (σ a.1) (hσ_ne a.1 a.2) _ hηs
            have h1 := hbd ⟨σ a.1, hσ_mem a.1 a.2⟩ η hη
            have h2 := hbd a η hη
            rw [norm_mul]
            have hinner : ‖Q ⟨σ a.1, hσ_mem a.1 a.2⟩ η - sys.cCoef a.1 (σ a.1) (projSet I η) * Q a η‖ ≤
                3 * (C * Real.exp (L * ∑ m ∈ I, ‖η m‖)) := by
              calc ‖Q ⟨σ a.1, hσ_mem a.1 a.2⟩ η - sys.cCoef a.1 (σ a.1) (projSet I η) * Q a η‖
                  ≤ ‖Q ⟨σ a.1, hσ_mem a.1 a.2⟩ η‖ + ‖sys.cCoef a.1 (σ a.1) (projSet I η) * Q a η‖ :=
                    norm_sub_le _ _
                _ = ‖Q ⟨σ a.1, hσ_mem a.1 a.2⟩ η‖ + ‖sys.cCoef a.1 (σ a.1) (projSet I η)‖ * ‖Q a η‖ := by
                    rw [norm_mul]
                _ ≤ C * Real.exp (L * ∑ m ∈ I, ‖η m‖) + 2 * (C * Real.exp (L * ∑ m ∈ I, ‖η m‖)) := by
                    apply add_le_add h1
                    exact mul_le_mul hc h2 (norm_nonneg _) (by norm_num)
                _ = 3 * (C * Real.exp (L * ∑ m ∈ I, ‖η m‖)) := by ring
            calc ‖sys.Γcoef a.1 (σ a.1) (projSet I η)‖ *
                  ‖Q ⟨σ a.1, hσ_mem a.1 a.2⟩ η - sys.cCoef a.1 (σ a.1) (projSet I η) * Q a η‖
                ≤ (C0 * ε) * (3 * (C * Real.exp (L * ∑ m ∈ I, ‖η m‖))) :=
                  mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
              _ = 3 * C0 * ε * C * Real.exp (L * ∑ m ∈ I, ‖η m‖) := by ring
          )
      exact sub_eq_zero.mp (hQ_zero ⟨i₀, hi₀⟩ ξ₀ hξ₀_box)

/-- Picard iteration helper for `isTSSolutionOn_exists`. -/
noncomputable def tsPicard {d : ℕ} {C0 ε : ℝ} (sys : CompatibleTS d C0 ε)
    (I : Finset (Fin d)) (σ : Fin d → Fin d) (Sface : Fin d → (Fin d → ℂ) → (Fin d → ℂ)) :
    ℕ → (Fin d → ℂ) → (Fin d → ℂ)
  | 0, ξ, i => if i ∈ I then Sface (σ i) (projSet (I.erase (σ i)) ξ) i else 0
  | k + 1, ξ, i =>
      if i ∈ I then
        Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
          segInt (σ i) (fun η =>
            sys.Γcoef i (σ i) (projSet I η) *
              (tsPicard sys I σ Sface k (projSet I η) (σ i) -
                sys.cCoef i (σ i) (projSet I η) * tsPicard sys I σ Sface k (projSet I η) i)) ξ
      else 0

/-- Global existence of `IsTSSolutionOn` for EVERY subset `I : Finset (Fin d)`, proved by
strong induction on `I.card` via global Picard iteration on `stripD d`, exact face
consistency, and vanishing of the off-cycle residual tensor `Q_{i, k}`. -/
lemma isTSSolutionOn_exists {d : ℕ} {C0 ε : ℝ} (hC0 : 0 ≤ C0) (hε : 0 ≤ ε)
    (sys : CompatibleTS d C0 ε) (φ : Fin d → ℂ → ℂ)
    (hφ : ∀ m : Fin d, DifferentiableOn ℂ (φ m) stripHalf) :
    ∀ n : ℕ, ∀ I : Finset (Fin d), I.card = n →
      ∃ S : (Fin d → ℂ) → (Fin d → ℂ), IsTSSolutionOn sys φ I S := by
  intro n
  induction n with
  | zero =>
    intro I hI
    rw [Finset.card_eq_zero] at hI; subst hI
    exact ⟨fun _ _ => 0, by simp [IsTSSolutionOn]⟩
  | succ n ih =>
    intro I hI
    by_cases hn : n = 0
    · subst hn
      rw [Finset.card_eq_one] at hI
      obtain ⟨m, rfl⟩ := hI
      refine ⟨fun ξ i => if i = m then φ m (ξ m) else 0, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        simp only [↓reduceIte]
        exact (hφ i).comp (differentiable_apply i).differentiableOn (fun ξ hξ => hξ i)
      · intro i hi ξ _
        rw [Finset.mem_singleton] at hi; subst hi
        simp [projSet]
      · intro i hi j hj hij
        rw [Finset.mem_singleton] at hi hj; exact (hij (hi.trans hj.symm)).elim
      · intro i hi z _
        rw [Finset.mem_singleton] at hi; subst hi
        simp
    · classical
      have hσ_ex : ∀ i ∈ I, ∃ j ∈ I, i ≠ j := by
        intro i hi
        have hne : (I.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩
      let σ : Fin d → Fin d := fun i => if hi : i ∈ I then Classical.choose (hσ_ex i hi) else i
      have hσ_mem : ∀ i ∈ I, σ i ∈ I := fun i hi => by
        simp only [σ, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hσ_ex i hi)).1
      have hσ_ne : ∀ i ∈ I, i ≠ σ i := fun i hi => by
        simp only [σ, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hσ_ex i hi)).2
      have hface_ex : ∀ k : Fin d, ∃ S : (Fin d → ℂ) → (Fin d → ℂ),
          k ∈ I → IsTSSolutionOn sys φ (I.erase k) S := by
        intro k
        by_cases hk : k ∈ I
        · have hcard : (I.erase k).card = n := by rw [Finset.card_erase_of_mem hk, hI]; omega
          obtain ⟨S, hS⟩ := ih (I.erase k) hcard
          exact ⟨S, fun _ => hS⟩
        · exact ⟨fun _ _ => 0, fun h => (hk h).elim⟩
      choose Sface hSface using hface_ex
      -- Step 1: Global Picard iterates `U k = tsPicard sys I σ Sface k` on `stripD d`.
      let U := tsPicard sys I σ Sface
      have hU_holo_dep : ∀ k : ℕ,
          (∀ i ∈ I, DifferentiableOn ℂ (fun ξ => U k ξ i) (stripD d)) ∧
          (∀ i ∈ I, ∀ ξ, U k (projSet I ξ) i = U k ξ i) := by
        intro k
        induction k with
        | zero =>
          constructor
          · intro i hi
            have hSf := hSface (σ i) (hσ_mem i hi)
            have hi' : i ∈ I.erase (σ i) := Finset.mem_erase.mpr ⟨hσ_ne i hi, hi⟩
            have heq : (fun ξ => U 0 ξ i) = fun ξ => Sface (σ i) (projSet (I.erase (σ i)) ξ) i := by
              ext ξ; simp [U, tsPicard, hi]
            rw [heq]
            exact (hSf.1 i hi').comp (differentiable_projSet (I.erase (σ i))).differentiableOn
              (fun ξ hξ => projSet_mem_stripD _ hξ)
          · intro i hi ξ
            simp only [U, tsPicard, hi, ↓reduceIte]
            rw [projSet_subset' (Finset.erase_subset (σ i) I)]
        | succ k ihk =>
          constructor
          · intro i hi
            have hSf := hSface (σ i) (hσ_mem i hi)
            have hi' : i ∈ I.erase (σ i) := Finset.mem_erase.mpr ⟨hσ_ne i hi, hi⟩
            have hbase : DifferentiableOn ℂ (fun ξ => Sface (σ i) (projSet (I.erase (σ i)) ξ) i) (stripD d) :=
              (hSf.1 i hi').comp (differentiable_projSet _).differentiableOn
                (fun ξ hξ => projSet_mem_stripD _ hξ)
            have hg : DifferentiableOn ℂ (fun η =>
                sys.Γcoef i (σ i) (projSet I η) *
                  (U k (projSet I η) (σ i) -
                    sys.cCoef i (σ i) (projSet I η) * U k (projSet I η) i)) (stripD d) := by
              have hΓ := (sys.holo_Γ i (σ i) (hσ_ne i hi)).comp
                (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
              have hc := (sys.holo_c i (σ i) (hσ_ne i hi)).comp
                (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
              have hUσ := (ihk.1 (σ i) (hσ_mem i hi)).comp
                (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
              have hUi := (ihk.1 i hi).comp
                (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
              exact hΓ.mul (hUσ.sub (hc.mul hUi))
            have hseg : DifferentiableOn ℂ (segInt (σ i) (fun η =>
                sys.Γcoef i (σ i) (projSet I η) *
                  (U k (projSet I η) (σ i) -
                    sys.cCoef i (σ i) (projSet I η) * U k (projSet I η) i))) (stripD d) :=
              fun ξ hξ => (hasFDerivAt_segInt_of_holo (σ i) hg hξ).1.differentiableWithinAt
            have heq : (fun ξ => U (k + 1) ξ i) = fun ξ =>
                Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
                  segInt (σ i) (fun η => sys.Γcoef i (σ i) (projSet I η) *
                    (U k (projSet I η) (σ i) - sys.cCoef i (σ i) (projSet I η) * U k (projSet I η) i)) ξ := by
              ext ξ; simp [U, tsPicard, hi]
            rw [heq]
            exact hbase.add hseg
          · intro i hi ξ
            simp only [U, tsPicard, hi, ↓reduceIte]
            congr 1
            · rw [projSet_subset' (Finset.erase_subset (σ i) I)]
            · unfold segInt
              rw [projSet_apply_mem (hσ_mem i hi)]
              refine intervalIntegral.integral_congr fun t _ => ?_
              dsimp only
              rw [← projSet_update_of_mem (hσ_mem i hi), projSet_idem]
      -- Step 2: Uniform geometric convergence of `U k` on every compact box `boxClosed M δ`.
      let L : ℝ := 6 * C0 * ε + 1
      have hL : 0 < L := by dsimp [L]; positivity
      have hKL : 3 * C0 * ε / L ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 2)]
        dsimp [L]; linarith
      have hU_cauchy : ∀ M δ : ℝ, 0 < δ →
          ∃ D ≥ 0, ∀ k : ℕ, ∀ i ∈ I, ∀ ξ ∈ boxClosed M δ,
            ‖U (k + 1) ξ i - U k ξ i‖ ≤ D * (1 / 2 : ℝ) ^ k := by
        intro M δ hδ0
        have hcomp := isCompact_boxClosed (d := d) M δ
        have h_each : ∀ i : Fin d, ∃ B ≥ 0, ∀ ξ ∈ boxClosed M δ, ‖U 1 ξ i - U 0 ξ i‖ ≤ B := by
          intro i
          by_cases hi : i ∈ I
          · have hcont : ContinuousOn (fun ξ => U 1 ξ i - U 0 ξ i) (boxClosed M δ) :=
              (((hU_holo_dep 1).1 i hi).continuousOn.sub ((hU_holo_dep 0).1 i hi).continuousOn).mono
                (boxClosed_subset_stripD hδ0)
            obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
            exact ⟨max B 0, le_max_right _ _, fun ξ hξ => le_trans (hB ξ hξ) (le_max_left _ _)⟩
          · exact ⟨0, le_refl 0, fun ξ _ => by simp [U, tsPicard, hi]⟩
        choose Bf hBf0 hBf using h_each
        let C : ℝ := ∑ i : Fin d, Bf i
        have hC0' : 0 ≤ C := Finset.sum_nonneg fun i _ => hBf0 i
        have hstep : ∀ k : ℕ, ∀ i ∈ I, ∀ ξ ∈ boxClosed M δ,
            ‖U (k + 1) ξ i - U k ξ i‖ ≤ C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
          intro k
          induction k with
          | zero =>
            intro i hi ξ hξ
            simp only [pow_zero, mul_one]
            have hexp : 1 ≤ Real.exp (L * ∑ m ∈ I, ‖ξ m‖) :=
              Real.one_le_exp (mul_nonneg hL.le (Finset.sum_nonneg fun m _ => norm_nonneg _))
            calc ‖U 1 ξ i - U 0 ξ i‖ ≤ Bf i := hBf i ξ hξ
              _ ≤ C := Finset.single_le_sum (fun b _ => hBf0 b) (Finset.mem_univ i)
              _ = C * 1 := (mul_one C).symm
              _ ≤ C * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := mul_le_mul_of_nonneg_left hexp hC0'
          | succ k ihk =>
            intro i hi ξ hξ
            have hξs : ξ ∈ stripD d := boxClosed_subset_stripD hδ0 hξ
            have hγ := continuous_update_mul ξ (σ i)
            have hγm : MapsTo (fun t : ℝ => Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))
                (Set.Icc 0 1) (stripD d) := fun t ht => update_mul_mem_stripD hξs (σ i) ht
            have hpγm : MapsTo (fun t : ℝ => projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))))
                (Set.Icc 0 1) (stripD d) := fun t ht => projSet_mem_stripD I (hγm ht)
            have hΓc : ContinuousOn (fun t : ℝ =>
                sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))))) (Set.Icc 0 1) :=
              (sys.holo_Γ i (σ i) (hσ_ne i hi)).continuousOn.comp
                ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            have hcc : ContinuousOn (fun t : ℝ =>
                sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))))) (Set.Icc 0 1) :=
              (sys.holo_c i (σ i) (hσ_ne i hi)).continuousOn.comp
                ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            have hsub_eq : U (k + 2) ξ i - U (k + 1) ξ i =
                segInt (σ i) (fun η =>
                  sys.Γcoef i (σ i) (projSet I η) *
                    ((U (k + 1) η (σ i) - U k η (σ i)) -
                      sys.cCoef i (σ i) (projSet I η) * (U (k + 1) η i - U k η i))) ξ := by
              have h1 : U (k + 2) ξ i = Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
                  segInt (σ i) (fun η => sys.Γcoef i (σ i) (projSet I η) *
                    (U (k + 1) (projSet I η) (σ i) - sys.cCoef i (σ i) (projSet I η) * U (k + 1) (projSet I η) i)) ξ := by
                simp [U, tsPicard, hi]
              have h2 : U (k + 1) ξ i = Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
                  segInt (σ i) (fun η => sys.Γcoef i (σ i) (projSet I η) *
                    (U k (projSet I η) (σ i) - sys.cCoef i (σ i) (projSet I η) * U k (projSet I η) i)) ξ := by
                simp [U, tsPicard, hi]
              rw [h1, h2, add_sub_add_left_eq_sub]
              unfold segInt
              have hci : ∀ m : ℕ, ContinuousOn (fun t : ℝ =>
                  sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                    (U m (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) (σ i) -
                      sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                        U m (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) i) * ξ (σ i))
                  (Set.Icc 0 1) := by
                intro m
                have hUmσ : ContinuousOn (fun t : ℝ =>
                    U m (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) (σ i)) (Set.Icc 0 1) :=
                  ((hU_holo_dep m).1 (σ i) (hσ_mem i hi)).continuousOn.comp
                    ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
                have hUmi : ContinuousOn (fun t : ℝ =>
                    U m (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) i) (Set.Icc 0 1) :=
                  ((hU_holo_dep m).1 i hi).continuousOn.comp
                    ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
                exact (hΓc.mul (hUmσ.sub (hcc.mul hUmi))).mul continuousOn_const
              rw [← intervalIntegral.integral_sub
                ((hci (k + 1)).intervalIntegrable_of_Icc zero_le_one)
                ((hci k).intervalIntegrable_of_Icc zero_le_one)]
              refine intervalIntegral.integral_congr fun t _ => ?_
              rw [(hU_holo_dep (k + 1)).2 (σ i) (hσ_mem i hi), (hU_holo_dep (k + 1)).2 i hi,
                  (hU_holo_dep k).2 (σ i) (hσ_mem i hi), (hU_holo_dep k).2 i hi]
              ring
            rw [hsub_eq]
            have hCk : 0 ≤ C * (1 / 2 : ℝ) ^ k := by positivity
            have hcont_g : ContinuousOn (fun t : ℝ =>
                sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                  ((U (k + 1) (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) (σ i) -
                      U k (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) (σ i)) -
                    sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                      (U (k + 1) (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) i -
                        U k (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) i))) (Set.Icc 0 1) := by
              have h1σ := ((hU_holo_dep (k + 1)).1 (σ i) (hσ_mem i hi)).continuousOn.comp hγ.continuousOn hγm
              have h0σ := ((hU_holo_dep k).1 (σ i) (hσ_mem i hi)).continuousOn.comp hγ.continuousOn hγm
              have h1i := ((hU_holo_dep (k + 1)).1 i hi).continuousOn.comp hγ.continuousOn hγm
              have h0i := ((hU_holo_dep k).1 i hi).continuousOn.comp hγ.continuousOn hγm
              exact hΓc.mul ((h1σ.sub h0σ).sub (hcc.mul (h1i.sub h0i)))
            have hbd := norm_segInt_exp_sum_le (hσ_mem i hi) (K_c := 3 * C0 * ε) (by positivity) hCk hL hξ
              hcont_g (by
                intro η hη
                have hηs := projSet_mem_stripD I (boxClosed_subset_stripD hδ0 hη)
                have hΓ := sys.bound_Γ i (σ i) (hσ_ne i hi) _ hηs
                have hc := sys.bound_c i (σ i) (hσ_ne i hi) _ hηs
                have h1 := ihk (σ i) (hσ_mem i hi) η hη
                have h2 := ihk i hi η hη
                rw [norm_mul]
                have hinner : ‖(U (k + 1) η (σ i) - U k η (σ i)) -
                    sys.cCoef i (σ i) (projSet I η) * (U (k + 1) η i - U k η i)‖ ≤
                    3 * (C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖η m‖)) := by
                  calc ‖(U (k + 1) η (σ i) - U k η (σ i)) -
                        sys.cCoef i (σ i) (projSet I η) * (U (k + 1) η i - U k η i)‖
                      ≤ ‖U (k + 1) η (σ i) - U k η (σ i)‖ +
                        ‖sys.cCoef i (σ i) (projSet I η) * (U (k + 1) η i - U k η i)‖ :=
                        norm_sub_le _ _
                    _ = ‖U (k + 1) η (σ i) - U k η (σ i)‖ +
                        ‖sys.cCoef i (σ i) (projSet I η)‖ * ‖U (k + 1) η i - U k η i‖ := by
                        rw [norm_mul]
                    _ ≤ C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖η m‖) +
                        2 * (C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖η m‖)) := by
                        apply add_le_add h1
                        exact mul_le_mul hc h2 (norm_nonneg _) (by norm_num)
                    _ = 3 * (C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖η m‖)) := by ring
                calc ‖sys.Γcoef i (σ i) (projSet I η)‖ *
                      ‖(U (k + 1) η (σ i) - U k η (σ i)) -
                        sys.cCoef i (σ i) (projSet I η) * (U (k + 1) η i - U k η i)‖
                    ≤ (C0 * ε) * (3 * (C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖η m‖))) :=
                      mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
                  _ = 3 * C0 * ε * (C * (1 / 2 : ℝ) ^ k) * Real.exp (L * ∑ m ∈ I, ‖η m‖) := by ring)
            calc ‖segInt (σ i) _ ξ‖
                ≤ (3 * C0 * ε / L) * (C * (1 / 2 : ℝ) ^ k) * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := hbd
              _ ≤ (1 / 2 : ℝ) * (C * (1 / 2 : ℝ) ^ k) * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                  exact mul_le_mul_of_nonneg_right hKL hCk
              _ = C * (1 / 2 : ℝ) ^ (k + 1) * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := by rw [pow_succ]; ring
        have hexp_cont : Continuous (fun ξ : Fin d → ℂ => Real.exp (L * ∑ m ∈ I, ‖ξ m‖)) := by fun_prop
        obtain ⟨E, hE⟩ := hcomp.exists_bound_of_continuousOn hexp_cont.continuousOn
        let E' := max E 0
        refine ⟨C * E', by positivity, fun k i hi ξ hξ => ?_⟩
        have he1 : Real.exp (L * ∑ m ∈ I, ‖ξ m‖) ≤ E' := by
          have := hE ξ hξ
          rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
          exact le_trans this (le_max_left _ _)
        calc ‖U (k + 1) ξ i - U k ξ i‖
            ≤ C * (1 / 2 : ℝ) ^ k * Real.exp (L * ∑ m ∈ I, ‖ξ m‖) := hstep k i hi ξ hξ
          _ ≤ C * (1 / 2 : ℝ) ^ k * E' :=
              mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = (C * E') * (1 / 2 : ℝ) ^ k := by ring
      -- Step 3: Define the global limit `S` and verify uniform convergence, holomorphicity,
      -- and the `σ`-Volterra integral equation on `stripD d`.
      let S : (Fin d → ℂ) → (Fin d → ℂ) := fun ξ i =>
        limUnder atTop (fun k => U k ξ i)
      have hU_tendsto_unif : ∀ M δ : ℝ, 0 < δ → ∀ i ∈ I,
          TendstoUniformlyOn (fun k ξ => U k ξ i) (fun ξ => S ξ i) atTop (boxClosed M δ) := by
        intro M δ hδ0 i hi
        obtain ⟨D, hD0, hD⟩ := hU_cauchy M δ hδ0
        have huc : UniformCauchySeqOn (fun k ξ => U k ξ i) atTop (boxClosed M δ) := by
          rw [Metric.uniformCauchySeqOn_iff]
          intro ε' hε'
          have ht : Tendsto (fun k : ℕ => 2 * D * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
            have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            simpa using h1.const_mul (2 * D)
          obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε' hε')
          refine ⟨N, fun p hp q hq ξ hξ => ?_⟩
          wlog hpq : p ≤ q generalizing p q
          · rw [dist_comm]; exact this q hq p hp (le_of_not_ge hpq)
          rw [dist_eq_norm, norm_sub_rev]
          have htele : ‖U q ξ i - U p ξ i‖ ≤ ∑ k ∈ Finset.Ico p q, D * (1 / 2 : ℝ) ^ k := by
            have hsub : U q ξ i - U p ξ i = ∑ k ∈ Finset.Ico p q, (U (k + 1) ξ i - U k ξ i) :=
              (Finset.sum_Ico_sub (fun k => U k ξ i) hpq).symm
            rw [hsub]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hD k i hi ξ hξ)
          have hgeom : ∑ k ∈ Finset.Ico p q, D * (1 / 2 : ℝ) ^ k ≤ 2 * D * (1 / 2 : ℝ) ^ p := by
            rw [← Finset.mul_sum]
            have hsum_le : ∑ k ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ p := by
              have hsplit : Finset.Ico p q = (Finset.range (q - p)).map (addLeftEmbedding p) := by
                ext x
                simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨x - p, by omega, by omega⟩
                · rintro ⟨t, ht, rfl⟩; omega
              rw [hsplit, Finset.sum_map]
              simp only [addLeftEmbedding_apply, pow_add, ← Finset.mul_sum]
              have hgp : ∑ x ∈ Finset.range (q - p), (1 / 2 : ℝ) ^ x ≤ 2 := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                have heq : ((1 / 2 : ℝ) ^ (q - p) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (q - p) := by ring
                rw [heq]
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q - p) := by positivity
                linarith
              calc (1 / 2 : ℝ) ^ p * ∑ x ∈ Finset.range (q - p), (1 / 2 : ℝ) ^ x
                  ≤ (1 / 2 : ℝ) ^ p * 2 := mul_le_mul_of_nonneg_left hgp (by positivity)
                _ = 2 * (1 / 2 : ℝ) ^ p := mul_comm _ _
            calc D * ∑ k ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ k
                ≤ D * (2 * (1 / 2 : ℝ) ^ p) := mul_le_mul_of_nonneg_left hsum_le hD0
              _ = 2 * D * (1 / 2 : ℝ) ^ p := by ring
          have hp_le : (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
          have hN_lt : 2 * D * (1 / 2 : ℝ) ^ N < ε' := hN N le_rfl
          calc ‖U q ξ i - U p ξ i‖ ≤ 2 * D * (1 / 2 : ℝ) ^ p := le_trans htele hgeom
            _ ≤ 2 * D * (1 / 2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hp_le (by positivity)
            _ < ε' := hN_lt
        have hlim : ∀ ξ ∈ boxClosed M δ, Tendsto (fun k => U k ξ i) atTop (𝓝 (S ξ i)) := by
          intro ξ hξ
          exact (CompleteSpace.complete (huc.cauchySeq hξ)).choose_spec |> fun h =>
            tendsto_nhds_limUnder ⟨_, h⟩
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε' hε'
        rw [Metric.uniformCauchySeqOn_iff] at huc
        obtain ⟨N, hN⟩ := huc (ε' / 2) (half_pos hε')
        refine eventually_atTop.mpr ⟨N, fun k hk ξ hξ => ?_⟩
        have hle : dist (S ξ i) (U k ξ i) ≤ ε' / 2 := by
          have hdt : Tendsto (fun m => dist (U m ξ i) (U k ξ i)) atTop (𝓝 (dist (S ξ i) (U k ξ i))) :=
            (hlim ξ hξ).dist tendsto_const_nhds
          exact le_of_tendsto hdt (eventually_atTop.mpr ⟨N, fun m hm => (hN m hm k hk ξ hξ).le⟩)
        linarith
      have hS_holo : ∀ i ∈ I, DifferentiableOn ℂ (fun ξ => S ξ i) (stripD d) := by
        intro i hi
        refine tendstoUniformlyOn_differentiableOn_fin (isOpen_stripD d)
          (fun k => (hU_holo_dep k).1 i hi) (fun ξ hξ => ?_)
        obtain ⟨M, _, δ, hδ0, _, r, hr, hsub⟩ := exists_boxClosed_of_mem_stripD hξ
        exact ⟨r, hr, hsub.trans (boxClosed_subset_stripD hδ0),
          (hU_tendsto_unif M δ hδ0 i hi).mono hsub⟩
      have hS_dep : ∀ i ∈ I, ∀ ξ ∈ stripD d, S (projSet I ξ) i = S ξ i := by
        intro i hi ξ _
        dsimp [S]
        congr 1; ext k; exact (hU_holo_dep k).2 i hi ξ
      have hS_int : ∀ i ∈ I, ∀ ξ ∈ stripD d,
          S ξ i = Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
            segInt (σ i) (fun η =>
              sys.Γcoef i (σ i) (projSet I η) *
                (S η (σ i) - sys.cCoef i (σ i) (projSet I η) * S η i)) ξ := by
        intro i hi ξ hξ
        obtain ⟨M, _, δ, hδ0, _, r, hr, hsub⟩ := exists_boxClosed_of_mem_stripD hξ
        have hξ_box : ξ ∈ boxClosed M δ := hsub (mem_closedBall_self hr.le)
        have ht1 : Tendsto (fun k => U (k + 1) ξ i) atTop (𝓝 (S ξ i)) :=
          ((hU_tendsto_unif M δ hδ0 i hi).tendsto_at hξ_box).comp (tendsto_add_atTop_nat 1)
        have hseg_tend : Tendsto (fun k =>
            segInt (σ i) (fun η =>
              sys.Γcoef i (σ i) (projSet I η) *
                (U k (projSet I η) (σ i) - sys.cCoef i (σ i) (projSet I η) * U k (projSet I η) i)) ξ)
            atTop (𝓝 (segInt (σ i) (fun η =>
              sys.Γcoef i (σ i) (projSet I η) *
                (S η (σ i) - sys.cCoef i (σ i) (projSet I η) * S η i)) ξ)) := by
          rw [Metric.tendsto_atTop]
          intro ε' hε'
          have hK_pos : 0 < (3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1) := by positivity
          have huσ := Metric.tendstoUniformlyOn_iff.mp (hU_tendsto_unif M δ hδ0 (σ i) (hσ_mem i hi))
            (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) (div_pos hε' hK_pos)
          have hui := Metric.tendstoUniformlyOn_iff.mp (hU_tendsto_unif M δ hδ0 i hi)
            (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) (div_pos hε' hK_pos)
          obtain ⟨N, hN⟩ := eventually_atTop.mp (huσ.and hui)
          refine ⟨N, fun k hk => ?_⟩
          rw [dist_eq_norm]
          unfold segInt
          have hγ := continuous_update_mul ξ (σ i)
          have hγb : MapsTo (fun t : ℝ => Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))
              (Set.Icc 0 1) (boxClosed M δ) := fun t ht => update_mul_mem_boxClosed hξ_box (σ i) ht
          have hγm : MapsTo (fun t : ℝ => Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))
              (Set.Icc 0 1) (stripD d) := fun t ht => boxClosed_subset_stripD hδ0 (hγb ht)
          have hpγm : MapsTo (fun t : ℝ => projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))))
              (Set.Icc 0 1) (stripD d) := fun t ht => projSet_mem_stripD I (hγm ht)
          have hΓc : ContinuousOn (fun t : ℝ =>
              sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))))) (Set.Icc 0 1) :=
            (sys.holo_Γ i (σ i) (hσ_ne i hi)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hcc : ContinuousOn (fun t : ℝ =>
              sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))))) (Set.Icc 0 1) :=
            (sys.holo_c i (σ i) (hσ_ne i hi)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hcontU : ContinuousOn (fun t : ℝ =>
              sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                (U k (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) (σ i) -
                  sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                    U k (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) i) * ξ (σ i)) (Set.Icc 0 1) := by
            have hUσ := ((hU_holo_dep k).1 (σ i) (hσ_mem i hi)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            have hUi := ((hU_holo_dep k).1 i hi).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            exact (hΓc.mul (hUσ.sub (hcc.mul hUi))).mul continuousOn_const
          have hcontS : ContinuousOn (fun t : ℝ =>
              sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                (S (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) (σ i) -
                  sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                    S (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) i) * ξ (σ i)) (Set.Icc 0 1) := by
            have hSσ := (hS_holo (σ i) (hσ_mem i hi)).continuousOn.comp hγ.continuousOn hγm
            have hSi := (hS_holo i hi).continuousOn.comp hγ.continuousOn hγm
            exact (hΓc.mul (hSσ.sub (hcc.mul hSi))).mul continuousOn_const
          rw [← intervalIntegral.integral_sub
            (hcontU.intervalIntegrable_of_Icc zero_le_one)
            (hcontS.intervalIntegrable_of_Icc zero_le_one)]
          have hbd_int : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
              ‖sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                (U k (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) (σ i) -
                  sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                    U k (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) i) * ξ (σ i) -
               sys.Γcoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                (S (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) (σ i) -
                  sys.cCoef i (σ i) (projSet I (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i)))) *
                    S (Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))) i) * ξ (σ i)‖ ≤
              (3 * C0 * ε) * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) * ‖ξ (σ i)‖ := by
            intro t ht
            rw [Set.uIoc_of_le zero_le_one] at ht
            have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
            set η := Function.update ξ (σ i) ((t : ℂ) * ξ (σ i))
            have hηb : η ∈ boxClosed M δ := hγb htI
            have hηs : projSet I η ∈ stripD d := hpγm htI
            rw [(hU_holo_dep k).2 (σ i) (hσ_mem i hi), (hU_holo_dep k).2 i hi]
            have hfac : sys.Γcoef i (σ i) (projSet I η) * (U k η (σ i) - sys.cCoef i (σ i) (projSet I η) * U k η i) * ξ (σ i) -
                sys.Γcoef i (σ i) (projSet I η) * (S η (σ i) - sys.cCoef i (σ i) (projSet I η) * S η i) * ξ (σ i) =
                sys.Γcoef i (σ i) (projSet I η) * ((U k η (σ i) - S η (σ i)) -
                  sys.cCoef i (σ i) (projSet I η) * (U k η i - S η i)) * ξ (σ i) := by ring
            rw [hfac, norm_mul, norm_mul]
            have hΓ := sys.bound_Γ i (σ i) (hσ_ne i hi) _ hηs
            have hc := sys.bound_c i (σ i) (hσ_ne i hi) _ hηs
            have hd1 : ‖U k η (σ i) - S η (σ i)‖ < ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1)) := by
              rw [← dist_eq_norm, dist_comm]; exact (hN k hk).1 η hηb
            have hd2 : ‖U k η i - S η i‖ < ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1)) := by
              rw [← dist_eq_norm, dist_comm]; exact (hN k hk).2 η hηb
            have hinner : ‖(U k η (σ i) - S η (σ i)) - sys.cCoef i (σ i) (projSet I η) * (U k η i - S η i)‖ ≤
                3 * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) := by
              calc ‖(U k η (σ i) - S η (σ i)) - sys.cCoef i (σ i) (projSet I η) * (U k η i - S η i)‖
                  ≤ ‖U k η (σ i) - S η (σ i)‖ + ‖sys.cCoef i (σ i) (projSet I η) * (U k η i - S η i)‖ :=
                    norm_sub_le _ _
                _ = ‖U k η (σ i) - S η (σ i)‖ + ‖sys.cCoef i (σ i) (projSet I η)‖ * ‖U k η i - S η i‖ := by
                    rw [norm_mul]
                _ ≤ ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1)) +
                    2 * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) := by
                    apply add_le_add hd1.le
                    exact mul_le_mul hc hd2.le (norm_nonneg _) (by norm_num)
                _ = 3 * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) := by ring
            calc ‖sys.Γcoef i (σ i) (projSet I η)‖ *
                  ‖(U k η (σ i) - S η (σ i)) - sys.cCoef i (σ i) (projSet I η) * (U k η i - S η i)‖ * ‖ξ (σ i)‖
                ≤ (C0 * ε) * (3 * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1)))) * ‖ξ (σ i)‖ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  exact mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
              _ = (3 * C0 * ε) * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) * ‖ξ (σ i)‖ := by ring
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
          simp only [sub_zero, abs_one, mul_one] at hint
          have hlt : (3 * C0 * ε) * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) * ‖ξ (σ i)‖ < ε' := by
            have h1 : (3 * C0 * ε) * ‖ξ (σ i)‖ < (3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1) := by
              nlinarith [norm_nonneg (ξ (σ i)), mul_nonneg hC0 hε]
            calc (3 * C0 * ε) * (ε' / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1))) * ‖ξ (σ i)‖
                = ((3 * C0 * ε) * ‖ξ (σ i)‖) / ((3 * C0 * ε + 1) * (‖ξ (σ i)‖ + 1)) * ε' := by ring
              _ < 1 * ε' := by
                  apply mul_lt_mul_of_pos_right _ hε'
                  exact (div_lt_one hK_pos).mpr h1
              _ = ε' := one_mul ε'
          exact lt_of_le_of_lt hint hlt
        have ht2 : Tendsto (fun k => U (k + 1) ξ i) atTop
            (𝓝 (Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
              segInt (σ i) (fun η => sys.Γcoef i (σ i) (projSet I η) *
                (S η (σ i) - sys.cCoef i (σ i) (projSet I η) * S η i)) ξ)) := by
          have heq : (fun k => U (k + 1) ξ i) = fun k =>
              Sface (σ i) (projSet (I.erase (σ i)) ξ) i +
                segInt (σ i) (fun η => sys.Γcoef i (σ i) (projSet I η) *
                  (U k (projSet I η) (σ i) - sys.cCoef i (σ i) (projSet I η) * U k (projSet I η) i)) ξ := by
            ext k; simp [U, tsPicard, hi]
          rw [heq]
          exact tendsto_const_nhds.add hseg_tend
        exact tendsto_nhds_unique ht1 ht2
      -- Step 4: The `σ`-PDE holds everywhere on `stripD d`.
      have hS_pde_σ : ∀ i ∈ I, ∀ ξ ∈ stripD d,
          fderiv ℂ (fun η => S η i) ξ (Pi.single (σ i) 1) =
            sys.Γcoef i (σ i) (projSet I ξ) *
              (S ξ (σ i) - sys.cCoef i (σ i) (projSet I ξ) * S ξ i) := by
        intro i hi ξ hξ
        have hg : DifferentiableOn ℂ (fun η =>
            sys.Γcoef i (σ i) (projSet I η) *
              (S η (σ i) - sys.cCoef i (σ i) (projSet I η) * S η i)) (stripD d) := by
          have hΓ := (sys.holo_Γ i (σ i) (hσ_ne i hi)).comp
            (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
          have hc := (sys.holo_c i (σ i) (hσ_ne i hi)).comp
            (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
          exact hΓ.mul ((hS_holo (σ i) (hσ_mem i hi)).sub (hc.mul (hS_holo i hi)))
        have hev : (fun η => S η i) =ᶠ[𝓝 ξ]
            (fun η => Sface (σ i) (projSet (I.erase (σ i)) η) i +
              segInt (σ i) (fun ζ => sys.Γcoef i (σ i) (projSet I ζ) *
                (S ζ (σ i) - sys.cCoef i (σ i) (projSet I ζ) * S ζ i)) η) := by
          filter_upwards [(isOpen_stripD d).mem_nhds hξ] with η hη
          exact hS_int i hi η hη
        rw [hev.fderiv_eq]
        have hSf := hSface (σ i) (hσ_mem i hi)
        have hi' : i ∈ I.erase (σ i) := Finset.mem_erase.mpr ⟨hσ_ne i hi, hi⟩
        have h1_diff : DifferentiableAt ℂ (fun η => Sface (σ i) (projSet (I.erase (σ i)) η) i) ξ :=
          ((hSf.1 i hi').comp (differentiable_projSet _).differentiableOn
            (fun η hη => projSet_mem_stripD _ hη)).differentiableAt ((isOpen_stripD d).mem_nhds hξ)
        have h2_diff : DifferentiableAt ℂ (segInt (σ i) (fun ζ =>
            sys.Γcoef i (σ i) (projSet I ζ) *
              (S ζ (σ i) - sys.cCoef i (σ i) (projSet I ζ) * S ζ i))) ξ :=
          (hasFDerivAt_segInt_of_holo (σ i) hg hξ).1
        rw [fderiv_fun_add h1_diff h2_diff, add_apply]
        have h1_zero : fderiv ℂ (fun η => Sface (σ i) (projSet (I.erase (σ i)) η) i) ξ
            (Pi.single (σ i) 1) = 0 :=
          fderiv_comp_projSet_single_not_mem
            ((hSf.1 i hi').differentiableAt ((isOpen_stripD d).mem_nhds (projSet_mem_stripD _ hξ)))
            (Finset.notMem_erase (σ i) I)
        rw [h1_zero, zero_add, (hasFDerivAt_segInt_of_holo (σ i) hg hξ).2.1]
      -- Step 5: Automatic face consistency and exact face restriction.
      have hface_compat : ∀ k₁ ∈ I, ∀ k₂ ∈ I, ∀ a ∈ (I.erase k₁).erase k₂, ∀ ξ ∈ stripD d,
          Sface k₁ (projSet ((I.erase k₁).erase k₂) ξ) a =
            Sface k₂ (projSet ((I.erase k₁).erase k₂) ξ) a := by
        intro k₁ hk₁ k₂ hk₂ a ha ξ hξ
        have hsub1 : (I.erase k₁).erase k₂ ⊆ I.erase k₁ := Finset.erase_subset _ _
        have hsub2 : (I.erase k₁).erase k₂ ⊆ I.erase k₂ := by
          intro x hx
          simp only [Finset.mem_erase] at hx ⊢
          exact ⟨hx.1, hx.2.2⟩
        exact isTSSolutionOn_unique hC0 hε sys φ _ ((I.erase k₁).erase k₂) rfl
          (fun η => Sface k₁ (projSet ((I.erase k₁).erase k₂) η))
          (fun η => Sface k₂ (projSet ((I.erase k₁).erase k₂) η))
          (isTSSolutionOn_restrict hsub1 (hSface k₁ hk₁))
          (isTSSolutionOn_restrict hsub2 (hSface k₂ hk₂))
          a ha ξ hξ
      have hS_face_eq : ∀ m ∈ I, ∀ a ∈ I.erase m, ∀ ξ ∈ stripD d,
          S (projSet (I.erase m) ξ) a = Sface m (projSet (I.erase m) ξ) a := by
        intro m hm a₀ ha₀ ξ₀ hξ₀
        obtain ⟨M, _, δ, hδ0, _, r, hr, hsub⟩ := exists_boxClosed_of_mem_stripD hξ₀
        have hξ₀_box : ξ₀ ∈ boxClosed M δ := hsub (mem_closedBall_self hr.le)
        let Δ : {a : Fin d // a ∈ I.erase m} → (Fin d → ℂ) → ℂ :=
          fun a ξ => S (projSet (I.erase m) ξ) a.1 - Sface m (projSet (I.erase m) ξ) a.1
        have hSm := hSface m hm
        have hΔ_cont : ∀ a : {a : Fin d // a ∈ I.erase m}, ContinuousOn (Δ a) (boxClosed M δ) := fun a =>
          (((hS_holo a.1 (Finset.mem_of_mem_erase a.2)).comp
            (differentiable_projSet _).differentiableOn (fun η hη => projSet_mem_stripD _ hη)).continuousOn.sub
          (((hSm.1 a.1 a.2).comp (differentiable_projSet _).differentiableOn
            (fun η hη => projSet_mem_stripD _ hη)).continuousOn)).mono (boxClosed_subset_stripD hδ0)
        have hΔ_bdd : ∃ B ≥ 0, ∀ a : {a : Fin d // a ∈ I.erase m}, ∀ ξ ∈ boxClosed M δ, ‖Δ a ξ‖ ≤ B := by
          have h_each : ∀ a : {a : Fin d // a ∈ I.erase m}, ∃ B ≥ 0, ∀ ξ ∈ boxClosed M δ, ‖Δ a ξ‖ ≤ B := by
            intro a
            obtain ⟨B, hB⟩ := (isCompact_boxClosed M δ).exists_bound_of_continuousOn (hΔ_cont a)
            exact ⟨max B 0, le_max_right _ _, fun ξ hξ => le_trans (hB ξ hξ) (le_max_left _ _)⟩
          choose Bf hBf0 hBf using h_each
          refine ⟨∑ a : {a : Fin d // a ∈ I.erase m}, Bf a, Finset.sum_nonneg fun a _ => hBf0 a,
            fun a ξ hξ => le_trans (hBf a ξ hξ)
              (Finset.single_le_sum (fun b _ => hBf0 b) (Finset.mem_univ a))⟩
        have hΔ_zero := eq_zero_of_volterra_contraction (I := I.erase m) (K_c := 3 * C0 * ε)
          (by positivity) hΔ_bdd (fun a ξ hξ C hC L hL hbd => by
            have hξs : ξ ∈ stripD d := boxClosed_subset_stripD hδ0 hξ
            have haI : a.1 ∈ I := Finset.mem_of_mem_erase a.2
            by_cases hσm : σ a.1 = m
            · have h1 := hS_int a.1 haI (projSet (I.erase m) ξ) (projSet_mem_stripD _ hξs)
              rw [hσm, projSet_idem] at h1
              have hseg0 : segInt m (fun η => sys.Γcoef a.1 m (projSet I η) *
                  (S η m - sys.cCoef a.1 m (projSet I η) * S η a.1)) (projSet (I.erase m) ξ) = 0 := by
                have heq : projSet (I.erase m) ξ = Function.update (projSet (I.erase m) ξ) m 0 := by
                  ext k; by_cases hk : k = m <;> simp [projSet, hk, Function.update_of_ne]
                rw [heq]; exact segInt_zero m _ _
              rw [hseg0, add_zero] at h1
              have hΔ0 : Δ a ξ = 0 := by dsimp [Δ]; rw [h1, sub_self]
              rw [hΔ0, norm_zero]; positivity
            · have hσa_er : σ a.1 ∈ I.erase m := Finset.mem_erase.mpr ⟨hσm, hσ_mem a.1 haI⟩
              have h1 := hS_int a.1 haI (projSet (I.erase m) ξ) (projSet_mem_stripD _ hξs)
              have h2 := isTSSolutionOn_segInt_eq hSm a.2 hσa_er (hσ_ne a.1 haI)
                (projSet_mem_stripD (I.erase m) hξs)
              have hproj_comm : projSet (I.erase (σ a.1)) (projSet (I.erase m) ξ) =
                  projSet ((I.erase m).erase (σ a.1)) ξ := by
                ext k
                by_cases hk1 : k = σ a.1 <;> by_cases hk2 : k = m <;> by_cases hkI : k ∈ I <;>
                  simp [projSet, hk1, hk2, hkI]
              have hproj_er2 : projSet ((I.erase m).erase (σ a.1)) (projSet (I.erase m) ξ) =
                  projSet ((I.erase m).erase (σ a.1)) ξ :=
                projSet_subset' (Finset.erase_subset _ _) ξ
              have hcompat := hface_compat m hm (σ a.1) (hσ_mem a.1 haI) a.1
                (Finset.mem_erase.mpr ⟨hσ_ne a.1 haI, a.2⟩) ξ hξs
              rw [hproj_comm] at h1
              rw [hproj_er2] at h2
              have hseg_pull : ∀ (g : (Fin d → ℂ) → ℂ),
                  segInt (σ a.1) g (projSet (I.erase m) ξ) =
                    segInt (σ a.1) (fun η => g (projSet (I.erase m) η)) ξ := by
                intro g
                unfold segInt
                rw [projSet_apply_mem hσa_er]
                refine intervalIntegral.integral_congr fun t _ => ?_
                dsimp only
                rw [projSet_update_of_mem hσa_er]
              rw [hseg_pull] at h1 h2
              have hγ := continuous_update_mul ξ (σ a.1)
              have hγb : MapsTo (fun t : ℝ => Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))
                  (Set.Icc 0 1) (boxClosed M δ) := fun t ht => update_mul_mem_boxClosed hξ (σ a.1) ht
              have hγm : MapsTo (fun t : ℝ => projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))))
                  (Set.Icc 0 1) (stripD d) :=
                fun t ht => projSet_mem_stripD _ (boxClosed_subset_stripD hδ0 (hγb ht))
              have hΓc : ContinuousOn (fun t : ℝ =>
                  sys.Γcoef a.1 (σ a.1) (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))))
                  (Set.Icc 0 1) :=
                (sys.holo_Γ a.1 (σ a.1) (hσ_ne a.1 haI)).continuousOn.comp
                  ((differentiable_projSet _).continuous.comp hγ).continuousOn hγm
              have hcc : ContinuousOn (fun t : ℝ =>
                  sys.cCoef a.1 (σ a.1) (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))))
                  (Set.Icc 0 1) :=
                (sys.holo_c a.1 (σ a.1) (hσ_ne a.1 haI)).continuousOn.comp
                  ((differentiable_projSet _).continuous.comp hγ).continuousOn hγm
              have hΔ_eq : Δ a ξ = segInt (σ a.1) (fun η =>
                  sys.Γcoef a.1 (σ a.1) (projSet (I.erase m) η) *
                    (Δ ⟨σ a.1, hσa_er⟩ η -
                      sys.cCoef a.1 (σ a.1) (projSet (I.erase m) η) * Δ a η)) ξ := by
                dsimp [Δ]
                rw [h1, h2, ← hcompat, add_sub_add_left_eq_sub]
                unfold segInt
                have hc1 : ContinuousOn (fun t : ℝ =>
                    sys.Γcoef a.1 (σ a.1) (projSet I (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))))) *
                      (S (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) (σ a.1) -
                        sys.cCoef a.1 (σ a.1) (projSet I (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))))) *
                          S (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) a.1) * ξ (σ a.1))
                    (Set.Icc 0 1) := by
                  simp only [projSet_subset (Finset.erase_subset m I)]
                  have hSσ := (hS_holo (σ a.1) (hσ_mem a.1 haI)).continuousOn.comp
                    ((differentiable_projSet _).continuous.comp hγ).continuousOn hγm
                  have hSa := (hS_holo a.1 haI).continuousOn.comp
                    ((differentiable_projSet _).continuous.comp hγ).continuousOn hγm
                  exact (hΓc.mul (hSσ.sub (hcc.mul hSa))).mul continuousOn_const
                have hc2 : ContinuousOn (fun t : ℝ =>
                    sys.Γcoef a.1 (σ a.1) (projSet (I.erase m) (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))))) *
                      (Sface m (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) (σ a.1) -
                        sys.cCoef a.1 (σ a.1) (projSet (I.erase m) (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1))))) *
                          Sface m (projSet (I.erase m) (Function.update ξ (σ a.1) ((t : ℂ) * ξ (σ a.1)))) a.1) * ξ (σ a.1))
                    (Set.Icc 0 1) := by
                  simp only [projSet_idem]
                  have hSmσ := (hSm.1 (σ a.1) hσa_er).continuousOn.comp
                    ((differentiable_projSet _).continuous.comp hγ).continuousOn hγm
                  have hSma := (hSm.1 a.1 a.2).continuousOn.comp
                    ((differentiable_projSet _).continuous.comp hγ).continuousOn hγm
                  exact (hΓc.mul (hSmσ.sub (hcc.mul hSma))).mul continuousOn_const
                rw [← intervalIntegral.integral_sub
                  (hc1.intervalIntegrable_of_Icc zero_le_one)
                  (hc2.intervalIntegrable_of_Icc zero_le_one)]
                refine intervalIntegral.integral_congr fun t _ => ?_
                rw [projSet_subset (Finset.erase_subset m I), projSet_idem]
                ring
              rw [hΔ_eq]
              refine norm_segInt_exp_sum_le hσa_er (by positivity) hC hL hξ ?_ ?_
              · exact hΓc.mul (((hΔ_cont ⟨σ a.1, hσa_er⟩).comp hγ.continuousOn hγb).sub
                  (hcc.mul ((hΔ_cont a).comp hγ.continuousOn hγb)))
              · intro η hη
                have hηs := projSet_mem_stripD (I.erase m) (boxClosed_subset_stripD hδ0 hη)
                have hΓ := sys.bound_Γ a.1 (σ a.1) (hσ_ne a.1 haI) _ hηs
                have hc := sys.bound_c a.1 (σ a.1) (hσ_ne a.1 haI) _ hηs
                have h1 := hbd ⟨σ a.1, hσa_er⟩ η hη
                have h2 := hbd a η hη
                rw [norm_mul]
                have hinner : ‖Δ ⟨σ a.1, hσa_er⟩ η - sys.cCoef a.1 (σ a.1) (projSet (I.erase m) η) * Δ a η‖ ≤
                    3 * (C * Real.exp (L * ∑ r ∈ I.erase m, ‖η r‖)) := by
                  calc ‖Δ ⟨σ a.1, hσa_er⟩ η - sys.cCoef a.1 (σ a.1) (projSet (I.erase m) η) * Δ a η‖
                      ≤ ‖Δ ⟨σ a.1, hσa_er⟩ η‖ + ‖sys.cCoef a.1 (σ a.1) (projSet (I.erase m) η) * Δ a η‖ :=
                        norm_sub_le _ _
                    _ = ‖Δ ⟨σ a.1, hσa_er⟩ η‖ + ‖sys.cCoef a.1 (σ a.1) (projSet (I.erase m) η)‖ * ‖Δ a η‖ := by
                        rw [norm_mul]
                    _ ≤ C * Real.exp (L * ∑ r ∈ I.erase m, ‖η r‖) +
                        2 * (C * Real.exp (L * ∑ r ∈ I.erase m, ‖η r‖)) := by
                        apply add_le_add h1
                        exact mul_le_mul hc h2 (norm_nonneg _) (by norm_num)
                    _ = 3 * (C * Real.exp (L * ∑ r ∈ I.erase m, ‖η r‖)) := by ring
                calc ‖sys.Γcoef a.1 (σ a.1) (projSet (I.erase m) η)‖ *
                      ‖Δ ⟨σ a.1, hσa_er⟩ η - sys.cCoef a.1 (σ a.1) (projSet (I.erase m) η) * Δ a η‖
                    ≤ (C0 * ε) * (3 * (C * Real.exp (L * ∑ r ∈ I.erase m, ‖η r‖))) :=
                      mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
                  _ = 3 * C0 * ε * C * Real.exp (L * ∑ r ∈ I.erase m, ‖η r‖) := by ring)
        exact sub_eq_zero.mp (hΔ_zero ⟨a₀, ha₀⟩ ξ₀ hξ₀_box)
      -- Step 6: Off-cycle residual tensor `Q (i, k) ≡ 0` on `stripD d`!
      let Q : {p : Fin d × Fin d // p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2} → (Fin d → ℂ) → ℂ :=
        fun p ξ =>
          fderiv ℂ (fun η => S η p.1.1) ξ (Pi.single p.1.2 1) -
            sys.Γcoef p.1.1 p.1.2 (projSet I ξ) *
              (S ξ p.1.2 - sys.cCoef p.1.1 p.1.2 (projSet I ξ) * S ξ p.1.1)
      have hQ_holo : ∀ p, DifferentiableOn ℂ (Q p) (stripD d) := fun p => by
        have h1 := differentiableOn_fderiv_single_fin (isOpen_stripD d) (hS_holo p.1.1 p.2.1) p.1.2
        have hΓ := (sys.holo_Γ p.1.1 p.1.2 p.2.2.2).comp
          (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
        have hc := (sys.holo_c p.1.1 p.1.2 p.2.2.2).comp
          (differentiable_projSet I).differentiableOn (fun η hη => projSet_mem_stripD I hη)
        exact h1.sub (hΓ.mul ((hS_holo p.1.2 p.2.2.1).sub (hc.mul (hS_holo p.1.1 p.2.1))))
      have hQ_zero_all : ∀ p, ∀ ξ ∈ stripD d, Q p ξ = 0 := by
        intro p₀ ξ₀ hξ₀
        obtain ⟨M, _, δ, hδ0, _, r, hr, hsub⟩ := exists_boxClosed_of_mem_stripD hξ₀
        have hξ₀_box : ξ₀ ∈ boxClosed M δ := hsub (mem_closedBall_self hr.le)
        have hQ_cont : ∀ p, ContinuousOn (Q p) (boxClosed M δ) := fun p =>
          (hQ_holo p).continuousOn.mono (boxClosed_subset_stripD hδ0)
        have hQ_bdd : ∃ B ≥ 0, ∀ p, ∀ ξ ∈ boxClosed M δ, ‖Q p ξ‖ ≤ B := by
          have h_each : ∀ p, ∃ B ≥ 0, ∀ ξ ∈ boxClosed M δ, ‖Q p ξ‖ ≤ B := by
            intro p
            obtain ⟨B, hB⟩ := (isCompact_boxClosed M δ).exists_bound_of_continuousOn (hQ_cont p)
            exact ⟨max B 0, le_max_right _ _, fun ξ hξ => le_trans (hB ξ hξ) (le_max_left _ _)⟩
          choose Bf hBf0 hBf using h_each
          refine ⟨∑ p, Bf p, Finset.sum_nonneg fun p _ => hBf0 p,
            fun p ξ hξ => le_trans (hBf p ξ hξ)
              (Finset.single_le_sum (fun b _ => hBf0 b) (Finset.mem_univ p))⟩
        have hQ_eq0 := eq_zero_of_volterra_contraction (I := I) (K_c := 4 * C0 * ε)
          (by positivity) hQ_bdd (fun p ξ hξ C hC L hL hbd => by
            have hξs : ξ ∈ stripD d := boxClosed_subset_stripD hδ0 hξ
            let i := p.1.1; let k := p.1.2; let j := σ i
            have hi : i ∈ I := p.2.1
            have hk : k ∈ I := p.2.2.1
            have hik : i ≠ k := p.2.2.2
            have hj : j ∈ I := hσ_mem i hi
            have hij : i ≠ j := hσ_ne i hi
            by_cases hkj : k = j
            · have hQ0 : Q p ξ = 0 := by
                dsimp [Q, i, k, j] at hkj ⊢
                rw [hkj, hS_pde_σ p.1.1 hi ξ hξs, sub_self]
              rw [hQ0, norm_zero]; positivity
            · have hjk : j ≠ k := Ne.symm hkj
              -- 1. Initial value `Q p (Function.update ξ j 0) = 0` from `hS_face_eq`!
              have hQ_init : Q p (Function.update ξ j 0) = 0 := by
                have hupd_mem : Function.update ξ j 0 ∈ stripD d := by
                  simpa using update_mul_mem_stripD hξs j (Set.left_mem_Icc.mpr zero_le_one)
                set η₀ := Function.update ξ j 0
                have hproj_eq : projSet I η₀ = projSet (I.erase j) ξ := by
                  rw [projSet_update_of_mem hj, projSet_erase]
                have hS_i_eq : S η₀ i = Sface j (projSet (I.erase j) ξ) i := by
                  rw [← hS_dep i hi η₀ hupd_mem, hproj_eq]
                  exact hS_face_eq j hj i (Finset.mem_erase.mpr ⟨hij, hi⟩) ξ hξs
                have hS_k_eq : S η₀ k = Sface j (projSet (I.erase j) ξ) k := by
                  rw [← hS_dep k hk η₀ hupd_mem, hproj_eq]
                  exact hS_face_eq j hj k (Finset.mem_erase.mpr ⟨hkj, hk⟩) ξ hξs
                have hderiv_k : fderiv ℂ (fun η => S η i) η₀ (Pi.single k 1) =
                    fderiv ℂ (fun η => Sface j (projSet (I.erase j) η) i) ξ (Pi.single k 1) := by
                  have hd1 : DifferentiableAt ℂ (fun η => S η i) η₀ :=
                    (hS_holo i hi).differentiableAt ((isOpen_stripD d).mem_nhds hupd_mem)
                  have hSj := hSface j hj
                  have hi_er : i ∈ I.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
                  have hd2 : DifferentiableAt ℂ (fun η => Sface j (projSet (I.erase j) η) i) ξ :=
                    ((hSj.1 i hi_er).comp (differentiable_projSet _).differentiableOn
                      (fun η hη => projSet_mem_stripD _ hη)).differentiableAt ((isOpen_stripD d).mem_nhds hξs)
                  rw [fderiv_apply_single_eq_deriv_slice hd1 k, fderiv_apply_single_eq_deriv_slice hd2 k]
                  have hηk : η₀ k = ξ k := Function.update_of_ne hkj 0 ξ
                  rw [hηk]
                  have hev : (fun w : ℂ => S (coordSlice η₀ k w) i) =ᶠ[𝓝 (ξ k)]
                      (fun w : ℂ => Sface j (projSet (I.erase j) (coordSlice ξ k w)) i) := by
                    filter_upwards [isOpen_stripHalf.mem_nhds (hξs k)] with w hw
                    have hcw_mem : coordSlice η₀ k w ∈ stripD d := by
                      intro m; by_cases hm : m = k
                      · subst hm; rw [coordSlice, Function.update_self]; exact hw
                      · rw [coordSlice, Function.update_of_ne hm]; exact hupd_mem m
                    have hcw_proj : projSet I (coordSlice η₀ k w) =
                        projSet (I.erase j) (coordSlice ξ k w) := by
                      ext m
                      by_cases hm1 : m = k
                      · subst hm1; simp [coordSlice, projSet, hk, hkj]
                      · by_cases hm2 : m = j
                        · subst hm2; simp [coordSlice, projSet, η₀, Function.update_of_ne hm1]
                        · by_cases hmI : m ∈ I <;>
                            simp [coordSlice, projSet, η₀, hm1, hm2, hmI, Function.update_of_ne]
                    rw [← hS_dep i hi _ hcw_mem, hcw_proj]
                    have hcw_ξ_mem : coordSlice ξ k w ∈ stripD d := by
                      intro m; by_cases hm : m = k
                      · subst hm; rw [coordSlice, Function.update_self]; exact hw
                      · rw [coordSlice, Function.update_of_ne hm]; exact hξs m
                    exact hS_face_eq j hj i hi_er (coordSlice ξ k w) hcw_ξ_mem
                  exact hev.deriv_eq
                have hSj := hSface j hj
                have hi_er : i ∈ I.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
                have hk_er : k ∈ I.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
                have hpde_er := hSj.2.2.1 i hi_er k hk_er hik (projSet (I.erase j) ξ) (projSet_mem_stripD _ hξs)
                rw [projSet_idem] at hpde_er
                have hfd_er : fderiv ℂ (fun η => Sface j (projSet (I.erase j) η) i) ξ (Pi.single k 1) =
                    fderiv ℂ (fun η => Sface j η i) (projSet (I.erase j) ξ) (Pi.single k 1) :=
                  fderiv_comp_projSet_single
                    ((hSj.1 i hi_er).differentiableAt ((isOpen_stripD d).mem_nhds (projSet_mem_stripD _ hξs))) hk_er
                dsimp [Q, i, k]
                rw [hderiv_k, hfd_er, hpde_er, hproj_eq, hS_i_eq, hS_k_eq, sub_self]
              -- 2. Exact homogeneous ODE for `∂_j Q_{i,k}` using `fderiv_comm_fin` + `compat_offdiag` + `compat_diag`!
              have hQ_ode : ∀ η ∈ stripD d,
                  fderiv ℂ (Q p) η (Pi.single j 1) =
                    sys.Γcoef i j (projSet I η) * Q ⟨(j, k), hj, hk, hjk⟩ η -
                    sys.Γcoef i k (projSet I η) * Q ⟨(k, j), hk, hj, hkj⟩ η -
                    sys.Γcoef i j (projSet I η) * sys.cCoef i j (projSet I η) * Q p η := by
                intro η hη
                have hηI : projSet I η ∈ stripD d := projSet_mem_stripD I hη
                have hnhds : stripD d ∈ 𝓝 η := (isOpen_stripD d).mem_nhds hη
                have hnhdsI : stripD d ∈ 𝓝 (projSet I η) := (isOpen_stripD d).mem_nhds hηI
                have hd_Si : DifferentiableAt ℂ (fun ζ => S ζ i) η := (hS_holo i hi).differentiableAt hnhds
                have hd_Sj : DifferentiableAt ℂ (fun ζ => S ζ j) η := (hS_holo j hj).differentiableAt hnhds
                have hd_Sk : DifferentiableAt ℂ (fun ζ => S ζ k) η := (hS_holo k hk).differentiableAt hnhds
                have hd_Γij : DifferentiableAt ℂ (fun ζ => sys.Γcoef i j (projSet I ζ)) η :=
                  ((sys.holo_Γ i j hij).differentiableAt hnhdsI).comp η (differentiable_projSet I η)
                have hd_Γik : DifferentiableAt ℂ (fun ζ => sys.Γcoef i k (projSet I ζ)) η :=
                  ((sys.holo_Γ i k hik).differentiableAt hnhdsI).comp η (differentiable_projSet I η)
                have hd_cij : DifferentiableAt ℂ (fun ζ => sys.cCoef i j (projSet I ζ)) η :=
                  ((sys.holo_c i j hij).differentiableAt hnhdsI).comp η (differentiable_projSet I η)
                have hd_cik : DifferentiableAt ℂ (fun ζ => sys.cCoef i k (projSet I ζ)) η :=
                  ((sys.holo_c i k hik).differentiableAt hnhdsI).comp η (differentiable_projSet I η)
                have hd_Γcik : DifferentiableAt ℂ (fun ζ => sys.Γcoef i k (projSet I ζ) * sys.cCoef i k (projSet I ζ)) η :=
                  hd_Γik.mul hd_cik
                have hd_Γcij : DifferentiableAt ℂ (fun ζ => sys.Γcoef i j (projSet I ζ) * sys.cCoef i j (projSet I ζ)) η :=
                  hd_Γij.mul hd_cij
                have hd_dkSi : DifferentiableAt ℂ (fun ζ => fderiv ℂ (fun z => S z i) ζ (Pi.single k 1)) η :=
                  (differentiableOn_fderiv_single_fin (isOpen_stripD d) (hS_holo i hi) k).differentiableAt hnhds
                -- Compute `fderiv ℂ (Q p) η` directly using `HasFDerivAt` combinators
                have hQ_fderiv : HasFDerivAt (Q p)
                    (fderiv ℂ (fun ζ => fderiv ℂ (fun z => S z i) ζ (Pi.single k 1)) η -
                      ((sys.Γcoef i k (projSet I η) • fderiv ℂ (fun ζ => S ζ k) η +
                          S η k • fderiv ℂ (fun ζ => sys.Γcoef i k (projSet I ζ)) η) -
                        ((sys.Γcoef i k (projSet I η) * sys.cCoef i k (projSet I η)) • fderiv ℂ (fun ζ => S ζ i) η +
                          S η i • fderiv ℂ (fun ζ => sys.Γcoef i k (projSet I ζ) * sys.cCoef i k (projSet I ζ)) η))) η := by
                  have hmul1 := hd_Γik.hasFDerivAt.mul hd_Sk.hasFDerivAt
                  have hmul2 := hd_Γcik.hasFDerivAt.mul hd_Si.hasFDerivAt
                  have hsub1 := hd_dkSi.hasFDerivAt.sub (hmul1.sub hmul2)
                  convert hsub1 using 1
                  ext ζ; dsimp [Q, i, k]; ring
                -- Compute `fderiv ℂ (fun ζ => ∂_j S_i ζ) η` using `HasFDerivAt` combinators
                have hdj_fderiv : HasFDerivAt (fun ζ => fderiv ℂ (fun z => S z i) ζ (Pi.single j 1))
                    ((sys.Γcoef i j (projSet I η) • fderiv ℂ (fun ζ => S ζ j) η +
                        S η j • fderiv ℂ (fun ζ => sys.Γcoef i j (projSet I ζ)) η) -
                      ((sys.Γcoef i j (projSet I η) * sys.cCoef i j (projSet I η)) • fderiv ℂ (fun ζ => S ζ i) η +
                        S η i • fderiv ℂ (fun ζ => sys.Γcoef i j (projSet I ζ) * sys.cCoef i j (projSet I ζ)) η)) η := by
                  have hmul1 := hd_Γij.hasFDerivAt.mul hd_Sj.hasFDerivAt
                  have hmul2 := hd_Γcij.hasFDerivAt.mul hd_Si.hasFDerivAt
                  have hsub1 := hmul1.sub hmul2
                  refine hsub1.congr_of_eventuallyEq ?_
                  filter_upwards [hnhds] with ζ hζ
                  dsimp only [Pi.sub_apply, Pi.mul_apply]
                  rw [hS_pde_σ i hi ζ hζ]; ring
                have hstep1 := congrArg (fun L => L (Pi.single j (1 : ℂ))) hQ_fderiv.fderiv
                have hstep2 := congrArg (fun L => L (Pi.single k (1 : ℂ))) hdj_fderiv.fderiv
                rw [hstep1]
                simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
                rw [fderiv_comm_fin (isOpen_stripD d) (hS_holo i hi) hη k j, hstep2]
                simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
                have hdk_Γij : fderiv ℂ (fun ζ => sys.Γcoef i j (projSet I ζ)) η (Pi.single k 1) =
                    fderiv ℂ (sys.Γcoef i j) (projSet I η) (Pi.single k 1) :=
                  fderiv_comp_projSet_single ((sys.holo_Γ i j hij).differentiableAt hnhdsI) hk
                have hdj_Γik : fderiv ℂ (fun ζ => sys.Γcoef i k (projSet I ζ)) η (Pi.single j 1) =
                    fderiv ℂ (sys.Γcoef i k) (projSet I η) (Pi.single j 1) :=
                  fderiv_comp_projSet_single ((sys.holo_Γ i k hik).differentiableAt hnhdsI) hj
                have hdk_Γcij : fderiv ℂ (fun ζ => sys.Γcoef i j (projSet I ζ) * sys.cCoef i j (projSet I ζ)) η (Pi.single k 1) =
                    fderiv ℂ (fun ζ => sys.Γcoef i j ζ * sys.cCoef i j ζ) (projSet I η) (Pi.single k 1) :=
                  fderiv_comp_projSet_single
                    (((sys.holo_Γ i j hij).differentiableAt hnhdsI).mul ((sys.holo_c i j hij).differentiableAt hnhdsI)) hk
                have hdj_Γcik : fderiv ℂ (fun ζ => sys.Γcoef i k (projSet I ζ) * sys.cCoef i k (projSet I ζ)) η (Pi.single j 1) =
                    fderiv ℂ (fun ζ => sys.Γcoef i k ζ * sys.cCoef i k ζ) (projSet I η) (Pi.single j 1) :=
                  fderiv_comp_projSet_single
                    (((sys.holo_Γ i k hik).differentiableAt hnhdsI).mul ((sys.holo_c i k hik).differentiableAt hnhdsI)) hj
                rw [hdk_Γij, hdj_Γik, hdk_Γcij, hdj_Γcik]
                rw [sys.compat_offdiag i j k hij hik hjk _ hηI,
                    sys.compat_offdiag i k j hik hij hkj _ hηI,
                    sys.compat_diag i j k hij hik hjk _ hηI]
                have h1 : fderiv ℂ (fun z => S z i) η (Pi.single j 1) =
                    sys.Γcoef i j (projSet I η) * (S η j - sys.cCoef i j (projSet I η) * S η i) :=
                  hS_pde_σ i hi η hη
                have h2 : fderiv ℂ (fun z => S z j) η (Pi.single k 1) =
                    Q ⟨(j, k), hj, hk, hjk⟩ η +
                      sys.Γcoef j k (projSet I η) * (S η k - sys.cCoef j k (projSet I η) * S η j) := by
                  dsimp [Q]; ring
                have h3 : fderiv ℂ (fun z => S z k) η (Pi.single j 1) =
                    Q ⟨(k, j), hk, hj, hkj⟩ η +
                      sys.Γcoef k j (projSet I η) * (S η j - sys.cCoef k j (projSet I η) * S η k) := by
                  dsimp [Q]; ring
                have h4 : fderiv ℂ (fun z => S z i) η (Pi.single k 1) =
                    Q p η +
                      sys.Γcoef i k (projSet I η) * (S η k - sys.cCoef i k (projSet I η) * S η i) := by
                  dsimp [Q, i, k]; ring
                rw [h1, h2, h3, h4]
                ring
              -- 3. Integrate `∂_j Q_p` along `j` via FTC and bound by `4 C0 ε / L`!
              have hftc := segInt_fderiv_eq_sub j (hQ_holo p) hξs
              rw [hQ_init, sub_zero] at hftc
              have hQ_int : Q p ξ = segInt j (fun η =>
                  sys.Γcoef i j (projSet I η) * Q ⟨(j, k), hj, hk, hjk⟩ η -
                  sys.Γcoef i k (projSet I η) * Q ⟨(k, j), hk, hj, hkj⟩ η -
                  sys.Γcoef i j (projSet I η) * sys.cCoef i j (projSet I η) * Q p η) ξ := by
                rw [← hftc]
                unfold segInt
                refine intervalIntegral.integral_congr fun t ht => ?_
                rw [Set.uIcc_of_le zero_le_one] at ht
                dsimp only
                rw [hQ_ode _ (update_mul_mem_stripD hξs j ht)]
              rw [hQ_int]
              refine norm_segInt_exp_sum_le hj (by positivity) hC hL hξ ?_ ?_
              · have hγ := continuous_update_mul ξ j
                have hγb : MapsTo (fun t : ℝ => Function.update ξ j ((t : ℂ) * ξ j))
                    (Set.Icc 0 1) (boxClosed M δ) := fun t ht => update_mul_mem_boxClosed hξ j ht
                have hpγm : MapsTo (fun t : ℝ => projSet I (Function.update ξ j ((t : ℂ) * ξ j)))
                    (Set.Icc 0 1) (stripD d) :=
                  fun t ht => projSet_mem_stripD I (boxClosed_subset_stripD hδ0 (hγb ht))
                have hΓij := (sys.holo_Γ i j hij).continuousOn.comp
                  ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
                have hΓik := (sys.holo_Γ i k hik).continuousOn.comp
                  ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
                have hcij := (sys.holo_c i j hij).continuousOn.comp
                  ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
                exact ((hΓij.mul ((hQ_cont ⟨(j, k), hj, hk, hjk⟩).comp hγ.continuousOn hγb)).sub
                  (hΓik.mul ((hQ_cont ⟨(k, j), hk, hj, hkj⟩).comp hγ.continuousOn hγb))).sub
                  ((hΓij.mul hcij).mul ((hQ_cont p).comp hγ.continuousOn hγb))
              · intro η hη
                have hηs := projSet_mem_stripD I (boxClosed_subset_stripD hδ0 hη)
                have hΓ1 := sys.bound_Γ i j hij _ hηs
                have hΓ2 := sys.bound_Γ i k hik _ hηs
                have hc1 := sys.bound_c i j hij _ hηs
                have hq1 := hbd ⟨(j, k), hj, hk, hjk⟩ η hη
                have hq2 := hbd ⟨(k, j), hk, hj, hkj⟩ η hη
                have hq3 := hbd p η hη
                set E := C * Real.exp (L * ∑ m ∈ I, ‖η m‖)
                calc ‖sys.Γcoef i j (projSet I η) * Q ⟨(j, k), hj, hk, hjk⟩ η -
                      sys.Γcoef i k (projSet I η) * Q ⟨(k, j), hk, hj, hkj⟩ η -
                      sys.Γcoef i j (projSet I η) * sys.cCoef i j (projSet I η) * Q p η‖
                    ≤ ‖sys.Γcoef i j (projSet I η) * Q ⟨(j, k), hj, hk, hjk⟩ η -
                        sys.Γcoef i k (projSet I η) * Q ⟨(k, j), hk, hj, hkj⟩ η‖ +
                      ‖sys.Γcoef i j (projSet I η) * sys.cCoef i j (projSet I η) * Q p η‖ :=
                      norm_sub_le _ _
                  _ ≤ (‖sys.Γcoef i j (projSet I η)‖ * ‖Q ⟨(j, k), hj, hk, hjk⟩ η‖ +
                        ‖sys.Γcoef i k (projSet I η)‖ * ‖Q ⟨(k, j), hk, hj, hkj⟩ η‖) +
                      (‖sys.Γcoef i j (projSet I η)‖ * ‖sys.cCoef i j (projSet I η)‖) * ‖Q p η‖ := by
                      apply add_le_add
                      · calc ‖sys.Γcoef i j (projSet I η) * Q ⟨(j, k), hj, hk, hjk⟩ η -
                              sys.Γcoef i k (projSet I η) * Q ⟨(k, j), hk, hj, hkj⟩ η‖
                            ≤ ‖sys.Γcoef i j (projSet I η) * Q ⟨(j, k), hj, hk, hjk⟩ η‖ +
                              ‖sys.Γcoef i k (projSet I η) * Q ⟨(k, j), hk, hj, hkj⟩ η‖ := norm_sub_le _ _
                          _ = ‖sys.Γcoef i j (projSet I η)‖ * ‖Q ⟨(j, k), hj, hk, hjk⟩ η‖ +
                              ‖sys.Γcoef i k (projSet I η)‖ * ‖Q ⟨(k, j), hk, hj, hkj⟩ η‖ := by
                              rw [norm_mul, norm_mul]
                      · rw [norm_mul, norm_mul]
                  _ ≤ ((C0 * ε) * E + (C0 * ε) * E) + ((C0 * ε) * 2) * E := by
                      apply add_le_add
                      · exact add_le_add
                          (mul_le_mul hΓ1 hq1 (norm_nonneg _) (by positivity))
                          (mul_le_mul hΓ2 hq2 (norm_nonneg _) (by positivity))
                      · exact mul_le_mul
                          (mul_le_mul hΓ1 hc1 (norm_nonneg _) (by positivity))
                          hq3 (norm_nonneg _) (by positivity)
                  _ = 4 * C0 * ε * C * Real.exp (L * ∑ m ∈ I, ‖η m‖) := by dsimp [E]; ring)
        exact hQ_eq0 p₀ ξ₀ hξ₀_box
      -- Assemble `IsTSSolutionOn sys φ I S`!
      refine ⟨S, hS_holo, hS_dep, ?_, ?_⟩
      · intro i hi k hk hik ξ hξ
        exact sub_eq_zero.mp (hQ_zero_all ⟨(i, k), hi, hk, hik⟩ ξ hξ)
      · intro m hm z hz
        have hmem_er : m ∈ I.erase (σ m) := Finset.mem_erase.mpr ⟨hσ_ne m hm, hm⟩
        have hsingle : Pi.single m z = projSet (I.erase (σ m)) (Pi.single m z) :=
          (projSet_single_of_mem hmem_er z).symm
        have hsmem : Pi.single m z ∈ stripD d := by
          intro k; by_cases hk : k = m
          · subst hk; rw [Pi.single_eq_same]; exact hz
          · rw [Pi.single_eq_of_ne hk]; norm_num
        rw [hsingle, hS_face_eq (σ m) (hσ_mem m hm) m hmem_er (Pi.single m z) hsmem, ← hsingle]
        exact (hSface (σ m) (hσ_mem m hm)).2.2.2 m hmem_er z hz

/-! ### 4. Unified slab bounds `A_d(R) = 2^{d-1} e^{α R}` and concrete numerical bounds -/

/-- Bounded-box inductive estimate (Claim 1): on `{ξ ∈ stripD d | ∀ j ∈ I, |(ξ j).re| ≤ R}`,
`‖S (projSet I ξ) m‖ ≤ 2^(I.card - 1) * exp(α * R) * Φ` for `0 ≤ R ≤ 5π/2` and `33 C0 ε ≤ 1/2`. -/
lemma ts_bounded_box_bound {d : ℕ} {C0 ε R Φ : ℝ}
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hR0 : 0 ≤ R) (hR_hi : R ≤ 5 * Real.pi / 2)
    (hsmall : 33 * C0 * ε ≤ 1 / 2) (hΦ0 : 0 ≤ Φ)
    (sys : CompatibleTS d C0 ε) (φ : Fin d → HInftyAlpha)
    (hφ_le : ∀ j : Fin d, (φ j).weightedNorm ≤ Φ)
    (S : (Fin d → ℂ) → (Fin d → ℂ))
    (hS : IsTSSolutionOn sys (fun j => (φ j : ℂ → ℂ)) Finset.univ S) :
    ∀ n : ℕ, 1 ≤ n → ∀ I : Finset (Fin d), I.card = n →
      ∀ ξ ∈ stripD d, (∀ j ∈ I, |(ξ j).re| ≤ R) → ∀ m ∈ I,
        ‖S (projSet I ξ) m‖ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ := by
  have hR_step : (R + 1 / 2) * (3 * C0 * ε) ≤ 1 / 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h11 : R + 1 / 2 ≤ 11 := by linarith
    have h3 : 0 ≤ 3 * C0 * ε := by positivity
    nlinarith
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro I hI ξ₀ hξ₀ hre₀ m₀ hm₀
    by_cases hn0 : n = 0
    · subst hn0
      rw [Finset.card_eq_one] at hI
      obtain ⟨r, rfl⟩ := hI
      rw [Finset.mem_singleton] at hm₀; subst hm₀
      have hproj : projSet {m₀} ξ₀ = Pi.single m₀ (ξ₀ m₀) := by
        ext k; by_cases hk : k = m₀ <;> simp [projSet, hk, Pi.single_eq_of_ne]
      rw [hproj, hS.2.2.2 m₀ (Finset.mem_univ m₀) (ξ₀ m₀) (hξ₀ m₀)]
      simp only [Nat.add_sub_cancel, pow_zero, one_mul]
      have h1 := (φ m₀).norm_le_weightedNorm (hξ₀ m₀)
      have hre : |(ξ₀ m₀).re| ≤ R := hre₀ m₀ (Finset.mem_singleton_self m₀)
      have hexp : Real.exp (alphaWeight * |(ξ₀ m₀).re|) ≤ Real.exp (alphaWeight * R) := by
        apply Real.exp_le_exp.mpr
        have hα : 0 ≤ alphaWeight := by unfold alphaWeight; norm_num
        exact mul_le_mul_of_nonneg_left hre hα
      calc ‖φ m₀ (ξ₀ m₀)‖ ≤ (φ m₀).weightedNorm * Real.exp (alphaWeight * |(ξ₀ m₀).re|) := h1
        _ ≤ Φ * Real.exp (alphaWeight * R) :=
            mul_le_mul (hφ_le m₀) hexp (Real.exp_pos _).le hΦ0
        _ = Real.exp (alphaWeight * R) * Φ := mul_comm _ _
    · -- `I.card = n + 1 ≥ 2`: bound on compact `K = {ξ | ∀ j, |(ξ j).re| ≤ R ∧ |(ξ j).im| ≤ 1/2 - δ}`
      have hn1 : 1 ≤ n := by omega
      have hne_I : I.Nonempty := Finset.card_pos.mp (by omega)
      let δ_im := I.inf' hne_I (fun j => (1 / 2 : ℝ) - |(ξ₀ j).im|)
      have hδ_im : 0 < δ_im := (Finset.lt_inf'_iff _).mpr fun j _ => by have := hξ₀ j; linarith
      let δ : ℝ := min (δ_im / 2) (1 / 4)
      have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let K : Set (Fin d → ℂ) := boxClosed R δ
      have hK_sub : K ⊆ stripD d := boxClosed_subset_stripD hδ0
      have hK_comp : IsCompact K := isCompact_boxClosed R δ
      have hξ₀_proj_mem : projSet I ξ₀ ∈ K := by
        intro j
        by_cases hj : j ∈ I
        · rw [projSet_apply_mem hj]
          refine ⟨hre₀ j hj, ?_⟩
          have h1 : δ_im ≤ 1 / 2 - |(ξ₀ j).im| := Finset.inf'_le _ hj
          have h2 : δ ≤ δ_im / 2 := min_le_left _ _
          linarith
        · rw [projSet_apply_not_mem hj]
          simp only [Complex.zero_re, Complex.zero_im, abs_zero]
          exact ⟨hR0, by linarith⟩
      -- Finite supremum `M` of `‖S (projSet I ξ) m‖` over `ξ ∈ K, m ∈ I`
      let Svals : Set ℝ := {x : ℝ | ∃ m ∈ I, ∃ ξ ∈ K, x = ‖S (projSet I ξ) m‖}
      have hSvals_ne : Svals.Nonempty := ⟨‖S (projSet I (projSet I ξ₀)) m₀‖, m₀, hm₀, projSet I ξ₀, hξ₀_proj_mem, rfl⟩
      have hSvals_bdd : BddAbove Svals := by
        have h_each : ∀ m : Fin d, ∃ B ≥ 0, ∀ ξ ∈ K, ‖S (projSet I ξ) m‖ ≤ B := by
          intro m
          have hcont : ContinuousOn (fun ξ => S (projSet I ξ) m) K :=
            ((hS.1 m (Finset.mem_univ m)).comp (differentiable_projSet I).differentiableOn
              (fun η hη => projSet_mem_stripD I hη)).continuousOn.mono hK_sub
          obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont
          exact ⟨max B 0, le_max_right _ _, fun ξ hξ => le_trans (hB ξ hξ) (le_max_left _ _)⟩
        choose Bf hBf0 hBf using h_each
        refine ⟨∑ m : Fin d, Bf m, ?_⟩
        rintro _ ⟨m, _, ξ, hξ, rfl⟩
        exact le_trans (hBf m ξ hξ) (Finset.single_le_sum (fun b _ => hBf0 b) (Finset.mem_univ m))
      let M : ℝ := sSup Svals
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_csSup hSvals_bdd ⟨m₀, hm₀, projSet I ξ₀, hξ₀_proj_mem, rfl⟩)
      have hM_le : ∀ m ∈ I, ∀ ξ ∈ K, ‖S (projSet I ξ) m‖ ≤ M := fun m hm ξ hξ =>
        le_csSup hSvals_bdd ⟨m, hm, ξ, hξ, rfl⟩
      have hM_step : M ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + (1 / 2 : ℝ) * M := by
        refine csSup_le hSvals_ne ?_
        rintro _ ⟨m, hm, ξ, hξ, rfl⟩
        have hne_er : (I.erase m).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
        obtain ⟨j, hj_er⟩ := hne_er
        have hj : j ∈ I := Finset.mem_of_mem_erase hj_er
        have hmj : m ≠ j := (Finset.ne_of_mem_erase hj_er).symm
        have hSI := isTSSolutionOn_restrict (Finset.subset_univ I) hS
        have hseg := isTSSolutionOn_segInt_eq hSI hm hj hmj (hK_sub hξ)
        rw [projSet_subset (Finset.erase_subset j I)] at hseg
        have hface_bd : ‖S (projSet (I.erase j) ξ) m‖ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ := by
          have hcard_er : (I.erase j).card = n := by rw [Finset.card_erase_of_mem hj, hI]; omega
          exact ih hn1 (I.erase j) hcard_er ξ (hK_sub hξ)
            (fun r _ => (hξ r).1) m (Finset.mem_erase.mpr ⟨hmj, hm⟩)
        have hγ := continuous_update_mul ξ j
        have hγK : MapsTo (fun t : ℝ => Function.update ξ j ((t : ℂ) * ξ j)) (Set.Icc 0 1) K :=
          fun t ht => update_mul_mem_boxClosed hξ j ht
        have hpγm : MapsTo (fun t : ℝ => projSet I (Function.update ξ j ((t : ℂ) * ξ j))) (Set.Icc 0 1) (stripD d) :=
          fun t ht => projSet_mem_stripD I (hK_sub (hγK ht))
        have hcont_g : ContinuousOn (fun t : ℝ =>
            sys.Γcoef m j (projSet I (Function.update ξ j ((t : ℂ) * ξ j))) *
              (S (projSet I (Function.update ξ j ((t : ℂ) * ξ j))) j -
                sys.cCoef m j (projSet I (Function.update ξ j ((t : ℂ) * ξ j))) *
                  S (projSet I (Function.update ξ j ((t : ℂ) * ξ j))) m)) (Set.Icc 0 1) := by
          have hΓc := (sys.holo_Γ m j hmj).continuousOn.comp
            ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hcc := (sys.holo_c m j hmj).continuousOn.comp
            ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hSj := (hS.1 j (Finset.mem_univ j)).continuousOn.comp
            ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          have hSm := (hS.1 m (Finset.mem_univ m)).continuousOn.comp
            ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
          exact hΓc.mul (hSj.sub (hcc.mul hSm))
        have hint_bd : ‖segInt j (fun η =>
            sys.Γcoef m j (projSet I η) *
              (S (projSet I η) j - sys.cCoef m j (projSet I η) * S (projSet I η) m)) ξ‖ ≤
            (R + 1 / 2) * (3 * C0 * ε * M) := by
          refine norm_segInt_bounded j (by positivity) (hξ j).1 (hK_sub hξ j) hcont_g ?_
          intro t ht
          set η := Function.update ξ j ((t : ℂ) * ξ j)
          have hηK : η ∈ K := hγK ht
          have hηs : projSet I η ∈ stripD d := hpγm ht
          have hΓ := sys.bound_Γ m j hmj _ hηs
          have hc := sys.bound_c m j hmj _ hηs
          have h1 := hM_le j hj η hηK
          have h2 := hM_le m hm η hηK
          rw [norm_mul]
          have hinner : ‖S (projSet I η) j - sys.cCoef m j (projSet I η) * S (projSet I η) m‖ ≤ 3 * M := by
            calc ‖S (projSet I η) j - sys.cCoef m j (projSet I η) * S (projSet I η) m‖
                ≤ ‖S (projSet I η) j‖ + ‖sys.cCoef m j (projSet I η) * S (projSet I η) m‖ := norm_sub_le _ _
              _ = ‖S (projSet I η) j‖ + ‖sys.cCoef m j (projSet I η)‖ * ‖S (projSet I η) m‖ := by rw [norm_mul]
              _ ≤ M + 2 * M := add_le_add h1 (mul_le_mul hc h2 (norm_nonneg _) (by norm_num))
              _ = 3 * M := by ring
          calc ‖sys.Γcoef m j (projSet I η)‖ * ‖S (projSet I η) j - sys.cCoef m j (projSet I η) * S (projSet I η) m‖
              ≤ (C0 * ε) * (3 * M) := mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
            _ = 3 * C0 * ε * M := by ring
        rw [hseg]
        calc ‖S (projSet (I.erase j) ξ) m + segInt j _ ξ‖
            ≤ ‖S (projSet (I.erase j) ξ) m‖ + ‖segInt j _ ξ‖ := norm_add_le _ _
          _ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + (R + 1 / 2) * (3 * C0 * ε * M) :=
              add_le_add hface_bd hint_bd
          _ = (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + ((R + 1 / 2) * (3 * C0 * ε)) * M := by ring
          _ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + (1 / 2 : ℝ) * M :=
              add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hR_step hM0)
      have hM_final : M ≤ (2 : ℝ) ^ n * Real.exp (alphaWeight * R) * Φ := by
        have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
          cases n with
          | zero => omega
          | succ r => simp [pow_succ, mul_comm]
        calc M ≤ 2 * ((2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ) := by linarith
          _ = (2 * (2 : ℝ) ^ (n - 1)) * Real.exp (alphaWeight * R) * Φ := by ring
          _ = (2 : ℝ) ^ n * Real.exp (alphaWeight * R) * Φ := by rw [h2pow]
      have huse := hM_le m₀ hm₀ (projSet I ξ₀) hξ₀_proj_mem
      rw [projSet_idem] at huse
      simpa [Nat.add_sub_cancel] using le_trans huse hM_final

/-- Unified slab bound (Claim 2): on `{ξ ∈ stripD d | ∀ j ∈ I, j ≠ k → |(ξ j).re| ≤ R}`,
`exp(-α |(ξ k).re|) * ‖S (projSet I ξ) m‖ ≤ 2^(I.card - 1) * exp(α * R) * Φ`. -/
lemma ts_slab_bound {d : ℕ} {C0 ε R Φ : ℝ}
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hR0 : 0 ≤ R) (hR_hi : R ≤ 5 * Real.pi / 2)
    (hsmall : 33 * C0 * ε ≤ 1 / 2) (hΦ0 : 0 ≤ Φ)
    (sys : CompatibleTS d C0 ε) (φ : Fin d → HInftyAlpha)
    (hφ_le : ∀ j : Fin d, (φ j).weightedNorm ≤ Φ)
    (S : (Fin d → ℂ) → (Fin d → ℂ))
    (hS : IsTSSolutionOn sys (fun j => (φ j : ℂ → ℂ)) Finset.univ S) :
    ∀ n : ℕ, 1 ≤ n → ∀ I : Finset (Fin d), I.card = n →
      ∀ k ∈ I, ∀ ξ ∈ stripD d, (∀ j ∈ I, j ≠ k → |(ξ j).re| ≤ R) → ∀ m ∈ I,
        Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet I ξ) m‖ ≤
          (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ := by
  have hR_step : (R + 1 / 2) * (3 * C0 * ε) ≤ 1 / 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h11 : R + 1 / 2 ≤ 11 := by linarith
    have h3 : 0 ≤ 3 * C0 * ε := by positivity
    nlinarith
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro I hI k hk ξ₀ hξ₀ hre₀ m₀ hm₀
    by_cases hn0 : n = 0
    · subst hn0
      rw [Finset.card_eq_one] at hI
      obtain ⟨r, rfl⟩ := hI
      rw [Finset.mem_singleton] at hk hm₀; subst hk; subst hm₀
      have hproj : projSet {m₀} ξ₀ = Pi.single m₀ (ξ₀ m₀) := by
        ext j; by_cases hj : j = m₀ <;> simp [projSet, hj, Pi.single_eq_of_ne]
      rw [hproj, hS.2.2.2 m₀ (Finset.mem_univ m₀) (ξ₀ m₀) (hξ₀ m₀)]
      simp only [Nat.add_sub_cancel, pow_zero, one_mul]
      have h1 := (φ m₀).exp_mul_norm_le_weightedNorm (hξ₀ m₀)
      have hexp : 1 ≤ Real.exp (alphaWeight * R) :=
        Real.one_le_exp (mul_nonneg (by unfold alphaWeight; norm_num) hR0)
      calc Real.exp (-alphaWeight * |(ξ₀ m₀).re|) * ‖φ m₀ (ξ₀ m₀)‖
          ≤ (φ m₀).weightedNorm := h1
        _ ≤ Φ := hφ_le m₀
        _ = 1 * Φ := (one_mul Φ).symm
        _ ≤ Real.exp (alphaWeight * R) * Φ := mul_le_mul_of_nonneg_right hexp hΦ0
    · -- `I.card = n + 1 ≥ 2`: compact slab box `K_{T, R, δ}` closed under L-path in `k` and `segInt` in `j₀`!
      have hn1 : 1 ≤ n := by omega
      have hne_I : I.Nonempty := Finset.card_pos.mp (by omega)
      let δ_im := I.inf' hne_I (fun j => (1 / 2 : ℝ) - |(ξ₀ j).im|)
      have hδ_im : 0 < δ_im := (Finset.lt_inf'_iff _).mpr fun j _ => by have := hξ₀ j; linarith
      let δ : ℝ := min (δ_im / 2) (1 / 4)
      have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let T : ℝ := |(ξ₀ k).re|
      have hT0 : 0 ≤ T := abs_nonneg _
      let K : Set (Fin d → ℂ) :=
        {ξ | |(ξ k).re| ≤ T ∧ (∀ j : Fin d, j ≠ k → |(ξ j).re| ≤ R) ∧
             (∀ j : Fin d, |(ξ j).im| ≤ 1 / 2 - δ)}
      have hK_sub_box : K ⊆ boxClosed (max T R) δ := fun ξ hξ j => by
        by_cases hj : j = k
        · subst hj; exact ⟨le_trans hξ.1 (le_max_left _ _), hξ.2.2 j⟩
        · exact ⟨le_trans (hξ.2.1 j hj) (le_max_right _ _), hξ.2.2 j⟩
      have hK_sub : K ⊆ stripD d := hK_sub_box.trans (boxClosed_subset_stripD hδ0)
      have hK_closed : IsClosed K := by
        have heq : K = {ξ | |(ξ k).re| ≤ T} ∩
            (⋂ j : Fin d, ⋂ (_ : j ≠ k), {ξ | |(ξ j).re| ≤ R}) ∩
            (⋂ j : Fin d, {ξ | |(ξ j).im| ≤ 1 / 2 - δ}) := by
          ext ξ; simp [K, and_assoc]
        rw [heq]
        refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
        · exact isClosed_le (continuous_abs.comp (Complex.continuous_re.comp (continuous_apply k))) continuous_const
        · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le (continuous_abs.comp (Complex.continuous_re.comp (continuous_apply j))) continuous_const
        · exact isClosed_iInter fun j =>
            isClosed_le (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply j))) continuous_const
      have hK_comp : IsCompact K := (isCompact_boxClosed (max T R) δ).of_isClosed_subset hK_closed hK_sub_box
      have hξ₀_proj_mem : projSet I ξ₀ ∈ K := by
        refine ⟨?_, ?_, ?_⟩
        · rw [projSet_apply_mem hk]
        · intro j hj
          by_cases hjI : j ∈ I
          · rw [projSet_apply_mem hjI]; exact hre₀ j hjI hj
          · rw [projSet_apply_not_mem hjI]; simp [hR0]
        · intro j
          by_cases hjI : j ∈ I
          · rw [projSet_apply_mem hjI]
            have h1 : δ_im ≤ 1 / 2 - |(ξ₀ j).im| := Finset.inf'_le _ hjI
            have h2 : δ ≤ δ_im / 2 := min_le_left _ _
            linarith
          · rw [projSet_apply_not_mem hjI]; simp; linarith
      let Svals : Set ℝ :=
        {x : ℝ | ∃ m ∈ I, ∃ ξ ∈ K, x = Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet I ξ) m‖}
      have hSvals_ne : Svals.Nonempty :=
        ⟨_, m₀, hm₀, projSet I ξ₀, hξ₀_proj_mem, rfl⟩
      have hSvals_bdd : BddAbove Svals := by
        have h_each : ∀ m : Fin d, ∃ B ≥ 0, ∀ ξ ∈ K,
            Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet I ξ) m‖ ≤ B := by
          intro m
          have hcont : ContinuousOn (fun ξ => S (projSet I ξ) m) K :=
            ((hS.1 m (Finset.mem_univ m)).comp (differentiable_projSet I).differentiableOn
              (fun η hη => projSet_mem_stripD I hη)).continuousOn.mono hK_sub
          obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont
          refine ⟨max B 0, le_max_right _ _, fun ξ hξ => ?_⟩
          have hexp1 : Real.exp (-alphaWeight * |(ξ k).re|) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            have hα : 0 ≤ alphaWeight := by unfold alphaWeight; norm_num
            nlinarith [abs_nonneg (ξ k).re]
          calc Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet I ξ) m‖
              ≤ 1 * ‖S (projSet I ξ) m‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
            _ = ‖S (projSet I ξ) m‖ := one_mul _
            _ ≤ max B 0 := le_trans (hB ξ hξ) (le_max_left _ _)
        choose Bf hBf0 hBf using h_each
        refine ⟨∑ m : Fin d, Bf m, ?_⟩
        rintro _ ⟨m, _, ξ, hξ, rfl⟩
        exact le_trans (hBf m ξ hξ) (Finset.single_le_sum (fun b _ => hBf0 b) (Finset.mem_univ m))
      let M : ℝ := sSup Svals
      have hM0 : 0 ≤ M := le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (le_csSup hSvals_bdd ⟨m₀, hm₀, projSet I ξ₀, hξ₀_proj_mem, rfl⟩)
      have hM_le : ∀ m ∈ I, ∀ ξ ∈ K, Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet I ξ) m‖ ≤ M :=
        fun m hm ξ hξ => le_csSup hSvals_bdd ⟨m, hm, ξ, hξ, rfl⟩
      have hM_norm : ∀ m ∈ I, ∀ ξ ∈ K, ‖S (projSet I ξ) m‖ ≤ M * Real.exp (alphaWeight * |(ξ k).re|) := by
        intro m hm ξ hξ
        have h := hM_le m hm ξ hξ
        have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (alphaWeight * |(ξ k).re|)).le
        have hcan : Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet I ξ) m‖ *
            Real.exp (alphaWeight * |(ξ k).re|) = ‖S (projSet I ξ) m‖ := by
          rw [mul_right_comm, ← Real.exp_add]; simp
        rwa [hcan] at hmul
      -- Pick a bounded coordinate `j₀ ∈ I.erase k`
      have hne_er : (I.erase k).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hk]; omega
      obtain ⟨j₀, hj₀_er⟩ := hne_er
      have hj₀ : j₀ ∈ I := Finset.mem_of_mem_erase hj₀_er
      have hkj₀ : k ≠ j₀ := (Finset.ne_of_mem_erase hj₀_er).symm
      have hM_step : M ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + (1 / 2 : ℝ) * M := by
        refine csSup_le hSvals_ne ?_
        rintro _ ⟨m, hm, ξ, hξ, rfl⟩
        have hSI := isTSSolutionOn_restrict (Finset.subset_univ I) hS
        by_cases hmk : m = k
        · -- Case `m = k`: integrate along bounded coordinate `j₀ ≠ k`!
          subst hmk
          have hseg := isTSSolutionOn_segInt_eq hSI hk hj₀ hkj₀ (hK_sub hξ)
          rw [projSet_subset (Finset.erase_subset j₀ I)] at hseg
          have hface_bd : Real.exp (-alphaWeight * |(ξ m).re|) * ‖S (projSet (I.erase j₀) ξ) m‖ ≤
              (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ := by
            have hcard_er : (I.erase j₀).card = n := by rw [Finset.card_erase_of_mem hj₀, hI]; omega
            exact ih hn1 (I.erase j₀) hcard_er m (Finset.mem_erase.mpr ⟨hkj₀, hk⟩) ξ (hK_sub hξ)
              (fun j _ hjm => hξ.2.1 j hjm) m (Finset.mem_erase.mpr ⟨hkj₀, hk⟩)
          have hγ := continuous_update_mul ξ j₀
          have hγK : MapsTo (fun t : ℝ => Function.update ξ j₀ ((t : ℂ) * ξ j₀)) (Set.Icc 0 1) K := by
            intro t ht
            refine ⟨?_, ?_, ?_⟩
            · dsimp only; rw [Function.update_of_ne hkj₀]; exact hξ.1
            · intro j hjm
              dsimp only
              by_cases hj : j = j₀
              · subst hj
                simp only [Function.update_self, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                  zero_mul, sub_zero]
                rw [abs_mul, abs_of_nonneg ht.1]
                nlinarith [hξ.2.1 j hjm, ht.2, abs_nonneg (ξ j).re]
              · rw [Function.update_of_ne hj]; exact hξ.2.1 j hjm
            · intro j
              dsimp only
              by_cases hj : j = j₀
              · subst hj
                simp only [Function.update_self, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                  zero_mul, add_zero]
                rw [abs_mul, abs_of_nonneg ht.1]
                nlinarith [hξ.2.2 j, ht.2, abs_nonneg (ξ j).im]
              · rw [Function.update_of_ne hj]; exact hξ.2.2 j
          have hpγm : MapsTo (fun t : ℝ => projSet I (Function.update ξ j₀ ((t : ℂ) * ξ j₀)))
              (Set.Icc 0 1) (stripD d) := fun t ht => projSet_mem_stripD I (hK_sub (hγK ht))
          have hcont_g : ContinuousOn (fun t : ℝ =>
              sys.Γcoef m j₀ (projSet I (Function.update ξ j₀ ((t : ℂ) * ξ j₀))) *
                (S (projSet I (Function.update ξ j₀ ((t : ℂ) * ξ j₀))) j₀ -
                  sys.cCoef m j₀ (projSet I (Function.update ξ j₀ ((t : ℂ) * ξ j₀))) *
                    S (projSet I (Function.update ξ j₀ ((t : ℂ) * ξ j₀))) m)) (Set.Icc 0 1) := by
            have hΓc := (sys.holo_Γ m j₀ hkj₀).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            have hcc := (sys.holo_c m j₀ hkj₀).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            have hSj := (hS.1 j₀ (Finset.mem_univ j₀)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            have hSm := (hS.1 m (Finset.mem_univ m)).continuousOn.comp
              ((differentiable_projSet I).continuous.comp hγ).continuousOn hpγm
            exact hΓc.mul (hSj.sub (hcc.mul hSm))
          have hint_bd : ‖segInt j₀ (fun η =>
              sys.Γcoef m j₀ (projSet I η) *
                (S (projSet I η) j₀ - sys.cCoef m j₀ (projSet I η) * S (projSet I η) m)) ξ‖ ≤
              (R + 1 / 2) * (3 * C0 * ε * M * Real.exp (alphaWeight * |(ξ m).re|)) := by
            refine norm_segInt_bounded j₀ (by positivity) (hξ.2.1 j₀ hkj₀.symm) (hK_sub hξ j₀) hcont_g ?_
            intro t ht
            set η := Function.update ξ j₀ ((t : ℂ) * ξ j₀)
            have hηK : η ∈ K := hγK ht
            have hηs : projSet I η ∈ stripD d := hpγm ht
            have hηm : η m = ξ m := Function.update_of_ne hkj₀ _ _
            have hΓ := sys.bound_Γ m j₀ hkj₀ _ hηs
            have hc := sys.bound_c m j₀ hkj₀ _ hηs
            have h1 : ‖S (projSet I η) j₀‖ ≤ M * Real.exp (alphaWeight * |(ξ m).re|) := by
              rw [← hηm]; exact hM_norm j₀ hj₀ η hηK
            have h2 : ‖S (projSet I η) m‖ ≤ M * Real.exp (alphaWeight * |(ξ m).re|) := by
              rw [← hηm]; exact hM_norm m hk η hηK
            rw [norm_mul]
            have hinner : ‖S (projSet I η) j₀ - sys.cCoef m j₀ (projSet I η) * S (projSet I η) m‖ ≤
                3 * (M * Real.exp (alphaWeight * |(ξ m).re|)) := by
              calc _ ≤ ‖S (projSet I η) j₀‖ + ‖sys.cCoef m j₀ (projSet I η) * S (projSet I η) m‖ := norm_sub_le _ _
                _ = ‖S (projSet I η) j₀‖ + ‖sys.cCoef m j₀ (projSet I η)‖ * ‖S (projSet I η) m‖ := by rw [norm_mul]
                _ ≤ M * Real.exp (alphaWeight * |(ξ m).re|) + 2 * (M * Real.exp (alphaWeight * |(ξ m).re|)) :=
                    add_le_add h1 (mul_le_mul hc h2 (norm_nonneg _) (by norm_num))
                _ = 3 * (M * Real.exp (alphaWeight * |(ξ m).re|)) := by ring
            calc _ ≤ (C0 * ε) * (3 * (M * Real.exp (alphaWeight * |(ξ m).re|))) :=
                  mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
              _ = 3 * C0 * ε * M * Real.exp (alphaWeight * |(ξ m).re|) := by ring
          have hint_w : Real.exp (-alphaWeight * |(ξ m).re|) *
              ‖segInt j₀ (fun η => sys.Γcoef m j₀ (projSet I η) *
                (S (projSet I η) j₀ - sys.cCoef m j₀ (projSet I η) * S (projSet I η) m)) ξ‖ ≤ (1 / 2 : ℝ) * M := by
            calc Real.exp (-alphaWeight * |(ξ m).re|) * ‖segInt j₀ _ ξ‖
                ≤ Real.exp (-alphaWeight * |(ξ m).re|) *
                    ((R + 1 / 2) * (3 * C0 * ε * M * Real.exp (alphaWeight * |(ξ m).re|))) :=
                  mul_le_mul_of_nonneg_left hint_bd (Real.exp_pos _).le
              _ = ((R + 1 / 2) * (3 * C0 * ε)) * M *
                    (Real.exp (-alphaWeight * |(ξ m).re|) * Real.exp (alphaWeight * |(ξ m).re|)) := by ring
              _ = ((R + 1 / 2) * (3 * C0 * ε)) * M := by rw [← Real.exp_add]; simp
              _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hR_step hM0
          rw [hseg]
          calc Real.exp (-alphaWeight * |(ξ m).re|) * ‖S (projSet (I.erase j₀) ξ) m + segInt j₀ _ ξ‖
              ≤ Real.exp (-alphaWeight * |(ξ m).re|) * (‖S (projSet (I.erase j₀) ξ) m‖ + ‖segInt j₀ _ ξ‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
            _ = Real.exp (-alphaWeight * |(ξ m).re|) * ‖S (projSet (I.erase j₀) ξ) m‖ +
                  Real.exp (-alphaWeight * |(ξ m).re|) * ‖segInt j₀ _ ξ‖ := by ring
            _ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + (1 / 2 : ℝ) * M :=
                add_le_add hface_bd hint_w
        · -- Case `m ≠ k`: integrate along unbounded coordinate `k` using L-path inside `K`!
          have hseg := isTSSolutionOn_segInt_eq hSI hm hk hmk (hK_sub hξ)
          rw [projSet_subset (Finset.erase_subset k I)] at hseg
          have hface_bd : Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet (I.erase k) ξ) m‖ ≤
              (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ := by
            have hcard_er : (I.erase k).card = n := by rw [Finset.card_erase_of_mem hk, hI]; omega
            have hbox := ts_bounded_box_bound hC0 hε hR0 hR_hi hsmall hΦ0 sys φ hφ_le S hS
              n hn1 (I.erase k) hcard_er ξ (hK_sub hξ)
              (fun j hj => hξ.2.1 j (Finset.ne_of_mem_erase hj)) m (Finset.mem_erase.mpr ⟨hmk, hm⟩)
            have hexp1 : Real.exp (-alphaWeight * |(ξ k).re|) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              have hα : 0 ≤ alphaWeight := by unfold alphaWeight; norm_num
              nlinarith [abs_nonneg (ξ k).re]
            calc Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet (I.erase k) ξ) m‖
                ≤ 1 * ‖S (projSet (I.erase k) ξ) m‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
              _ = ‖S (projSet (I.erase k) ξ) m‖ := one_mul _
              _ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ := hbox
          -- Apply `norm_segInt_1d_exp_weighted_Lpath` along slice `w ↦ Function.update ξ k w`!
          let f : ℂ → ℂ := fun w =>
            sys.Γcoef m k (projSet I (Function.update ξ k w)) *
              (S (projSet I (Function.update ξ k w)) k -
                sys.cCoef m k (projSet I (Function.update ξ k w)) *
                  S (projSet I (Function.update ξ k w)) m)
          have hf_holo : DifferentiableOn ℂ f stripHalf := by
            have hslice : DifferentiableOn ℂ (fun w => projSet I (Function.update ξ k w)) stripHalf :=
              fun w _ => ((differentiable_projSet I _).comp w (hasDerivAt_coordSlice ξ k w).differentiableAt).differentiableWithinAt
            have hmap : MapsTo (fun w => projSet I (Function.update ξ k w)) stripHalf (stripD d) := by
              intro w hw
              apply projSet_mem_stripD
              intro j; by_cases hj : j = k
              · subst hj; rw [Function.update_self]; exact hw
              · rw [Function.update_of_ne hj]; exact hK_sub hξ j
            exact ((sys.holo_Γ m k hmk).comp hslice hmap).mul
              (((hS.1 k (Finset.mem_univ k)).comp hslice hmap).sub
                (((sys.holo_c m k hmk).comp hslice hmap).mul ((hS.1 m (Finset.mem_univ m)).comp hslice hmap)))
          have hupd_K : ∀ w : ℂ, |w.re| ≤ |(ξ k).re| → |w.im| ≤ |(ξ k).im| →
              Function.update ξ k w ∈ K := by
            intro w hwre hwim
            refine ⟨by rw [Function.update_self]; exact le_trans hwre hξ.1, ?_, ?_⟩
            · intro j hjk; rw [Function.update_of_ne hjk]; exact hξ.2.1 j hjk
            · intro j; by_cases hj : j = k
              · subst hj; rw [Function.update_self]; exact le_trans hwim (hξ.2.2 j)
              · rw [Function.update_of_ne hj]; exact hξ.2.2 j
          have hf_bd : ∀ w : ℂ, |w.re| ≤ |(ξ k).re| → |w.im| ≤ |(ξ k).im| →
              ‖f w‖ ≤ (3 * C0 * ε * M) * Real.exp (alphaWeight * |w.re|) := by
            intro w hwre hwim
            set η := Function.update ξ k w
            have hηK : η ∈ K := hupd_K w hwre hwim
            have hηs : projSet I η ∈ stripD d := projSet_mem_stripD I (hK_sub hηK)
            have hΓ := sys.bound_Γ m k hmk _ hηs
            have hc := sys.bound_c m k hmk _ hηs
            have h1 : ‖S (projSet I η) k‖ ≤ M * Real.exp (alphaWeight * |w.re|) := by
              simpa [η] using hM_norm k hk η hηK
            have h2 : ‖S (projSet I η) m‖ ≤ M * Real.exp (alphaWeight * |w.re|) := by
              simpa [η] using hM_norm m hm η hηK
            dsimp [f]; rw [norm_mul]
            have hinner : ‖S (projSet I η) k - sys.cCoef m k (projSet I η) * S (projSet I η) m‖ ≤
                3 * (M * Real.exp (alphaWeight * |w.re|)) := by
              calc _ ≤ ‖S (projSet I η) k‖ + ‖sys.cCoef m k (projSet I η) * S (projSet I η) m‖ := norm_sub_le _ _
                _ = ‖S (projSet I η) k‖ + ‖sys.cCoef m k (projSet I η)‖ * ‖S (projSet I η) m‖ := by rw [norm_mul]
                _ ≤ M * Real.exp (alphaWeight * |w.re|) + 2 * (M * Real.exp (alphaWeight * |w.re|)) :=
                    add_le_add h1 (mul_le_mul hc h2 (norm_nonneg _) (by norm_num))
                _ = 3 * (M * Real.exp (alphaWeight * |w.re|)) := by ring
            calc _ ≤ (C0 * ε) * (3 * (M * Real.exp (alphaWeight * |w.re|))) :=
                  mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
              _ = (3 * C0 * ε * M) * Real.exp (alphaWeight * |w.re|) := by ring
          have hint_w : Real.exp (-alphaWeight * |(ξ k).re|) *
              ‖segInt k (fun η => sys.Γcoef m k (projSet I η) *
                (S (projSet I η) k - sys.cCoef m k (projSet I η) * S (projSet I η) m)) ξ‖ ≤ (1 / 2 : ℝ) * M := by
            have hl := norm_segInt_1d_exp_weighted_Lpath hf_holo (hK_sub hξ k) (M := 3 * C0 * ε * M)
              (by positivity)
              (fun x hx => by
                have h := hf_bd (x : ℂ) (by simpa using hx) (by simp)
                simpa using h)
              (fun y hy => by
                have h := hf_bd ⟨(ξ k).re, y⟩ (by simp) (by simpa using hy)
                simpa using h)
            unfold segInt
            calc Real.exp (-alphaWeight * |(ξ k).re|) * ‖∫ t in (0 : ℝ)..1, f ((t : ℂ) * ξ k) * ξ k‖
                ≤ 11 * (3 * C0 * ε * M) := hl
              _ = (33 * C0 * ε) * M := by ring
              _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hsmall hM0
          rw [hseg]
          calc Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet (I.erase k) ξ) m + segInt k _ ξ‖
              ≤ Real.exp (-alphaWeight * |(ξ k).re|) * (‖S (projSet (I.erase k) ξ) m‖ + ‖segInt k _ ξ‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
            _ = Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (projSet (I.erase k) ξ) m‖ +
                  Real.exp (-alphaWeight * |(ξ k).re|) * ‖segInt k _ ξ‖ := by ring
            _ ≤ (2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ + (1 / 2 : ℝ) * M :=
                add_le_add hface_bd hint_w
      have hM_final : M ≤ (2 : ℝ) ^ n * Real.exp (alphaWeight * R) * Φ := by
        have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
          cases n with
          | zero => omega
          | succ r => simp [pow_succ, mul_comm]
        calc M ≤ 2 * ((2 : ℝ) ^ (n - 1) * Real.exp (alphaWeight * R) * Φ) := by linarith
          _ = (2 * (2 : ℝ) ^ (n - 1)) * Real.exp (alphaWeight * R) * Φ := by ring
          _ = (2 : ℝ) ^ n * Real.exp (alphaWeight * R) * Φ := by rw [h2pow]
      have huse := hM_le m₀ hm₀ (projSet I ξ₀) hξ₀_proj_mem
      rw [projSet_idem, projSet_apply_mem hk] at huse
      simpa [Nat.add_sub_cancel] using le_trans huse hM_final

/-- Concrete numerical bound `e^{2π α} < 2` (`α = 1/10`). -/
lemma exp_two_pi_alpha_lt_two : Real.exp (alphaWeight * (2 * Real.pi)) < 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlt : alphaWeight * (2 * Real.pi) < Real.log 2 := by
    unfold alphaWeight; linarith
  calc Real.exp (alphaWeight * (2 * Real.pi)) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
    _ = 2 := Real.exp_log (by norm_num)

/-- Concrete numerical bound `e^{(5π/2) α} < 3` (`α = 1/10`). -/
lemma exp_five_half_pi_alpha_lt_three : Real.exp (alphaWeight * (5 * Real.pi / 2)) < 3 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlt : alphaWeight * (5 * Real.pi / 2) < 1 := by
    unfold alphaWeight; linarith
  calc Real.exp (alphaWeight * (5 * Real.pi / 2)) < Real.exp 1 := Real.exp_lt_exp.mpr hlt
    _ < 3 := by linarith

/-! ### 5. Main Lemma 3.2 theorems (exact signatures matching `Statements.lean`) -/

/-- Proved version of `BKFTorus.lemma_3_2_part2_global_volterra_lift`. -/
theorem lemma_3_2_part2_global_volterra_lift_proved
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
            (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => (φ j).weightedNorm)))) ∧
    (∀ S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ),
      IsTSSolution sys S₁ → IsTSSolution sys S₂ →
      (∀ m : Fin d, ∀ z ∈ stripHalf, S₁ (Pi.single m z) m = S₂ (Pi.single m z) m) →
      ∀ ξ ∈ stripD d, S₁ ξ = S₂ ξ) ∧
    ((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi)) < 8) ∧
    ((2 : ℝ) ^ 3 * Real.exp (alphaWeight * (2 * Real.pi)) < 16) ∧
    ((2 : ℝ) ^ 5 * Real.exp (alphaWeight * (5 * Real.pi / 2)) < 96) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hR0 : 0 ≤ R := by linarith [hR.1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Existence + slab bound
    obtain ⟨S, hS⟩ := isTSSolutionOn_exists hC0 hε sys (fun j => (φ j : ℂ → ℂ))
      (fun j => (φ j).holo) d Finset.univ (by simp)
    have hS_univ := isTSSolutionOn_univ_iff.mp hS
    refine ⟨S, hS_univ.1, hS_univ.2, ?_⟩
    let Φ : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => (φ j).weightedNorm)
    have hΦ0 : 0 ≤ Φ := le_trans ((φ ⟨0, by omega⟩).weightedNorm_nonneg)
      (Finset.le_sup' (fun j => (φ j).weightedNorm) (Finset.mem_univ ⟨0, by omega⟩))
    have hφ_le : ∀ j : Fin d, (φ j).weightedNorm ≤ Φ := fun j =>
      Finset.le_sup' (fun j => (φ j).weightedNorm) (Finset.mem_univ j)
    intro k ξ hξ m
    have hbd := ts_slab_bound hC0 hε hR0 hR.2 hsmall hΦ0 sys φ hφ_le S hS
      d (by omega) Finset.univ (by simp) k (Finset.mem_univ k) ξ hξ.1
      (fun j _ hjk => hξ.2 j hjk) m (Finset.mem_univ m)
    simpa [projSet_univ] using hbd
  · -- Global on-domain uniqueness without any slab-bound assumption
    intro S₁ S₂ hS₁ hS₂ hbc ξ hξ
    ext m
    let φ₁ : Fin d → ℂ → ℂ := fun j z => S₁ (Pi.single j z) j
    have h1 : IsTSSolutionOn sys φ₁ Finset.univ S₁ :=
      isTSSolutionOn_univ_iff.mpr ⟨hS₁, fun _ _ _ => rfl⟩
    have h2 : IsTSSolutionOn sys φ₁ Finset.univ S₂ :=
      isTSSolutionOn_univ_iff.mpr ⟨hS₂, fun j z hz => (hbc j z hz).symm⟩
    exact isTSSolutionOn_unique hC0 hε sys φ₁ d Finset.univ (by simp) S₁ S₂ h1 h2
      m (Finset.mem_univ m) ξ hξ
  · -- A_3(2π) < 8
    have := exp_two_pi_alpha_lt_two; linarith
  · -- A_4(2π) < 16
    have := exp_two_pi_alpha_lt_two; linarith
  · -- A_6(5π/2) < 96
    have := exp_five_half_pi_alpha_lt_three; linarith

/-- Proved version of `BKFTorus.lemma_3_2_part1_darboux_2d`. -/
theorem lemma_3_2_part1_darboux_2d_proved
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
  intro IsDarbouxSol
  have h2pi_step : (2 * Real.pi + 1 / 2) * (3 * C0 * ε) ≤ 1 / 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h11 : 2 * Real.pi + 1 / 2 ≤ 11 := by linarith
    have h3 : 0 ≤ 3 * C0 * ε := by positivity
    nlinarith
  have hM0_nn : 0 ≤ max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm) :=
    le_trans φ₁.weightedNorm_nonneg (le_max_left _ _)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1a: Existence + sharp bound via `IsTSSolutionOn` on `I = {0, 2} ⊆ Fin 3`!
    let I : Finset (Fin 3) := {0, 2}
    let φvec : Fin 3 → ℂ → ℂ := ![φ₁, φ₁, φ₃]
    have hφvec : ∀ m : Fin 3, DifferentiableOn ℂ (φvec m) stripHalf := by
      intro m; fin_cases m
      · exact φ₁.holo
      · exact φ₁.holo
      · exact φ₃.holo
    obtain ⟨S, hS⟩ := isTSSolutionOn_exists hC0 hε sys φvec hφvec I.card I rfl
    let emb : ℂ × ℂ → (Fin 3 → ℂ) := fun p => ![p.1, 0, p.2]
    have hemb_diff : Differentiable ℂ emb := by
      rw [differentiable_pi]
      intro i; fin_cases i
      · simp [emb]
      · simp [emb]
      · simp [emb]
    have hemb_mem : ∀ p ∈ omega2Pi, emb p ∈ stripD 3 := by
      intro p hp i; fin_cases i
      · exact hp.1
      · simp [emb]
      · exact hp.2.1
    have hemb_proj : ∀ p : ℂ × ℂ, projSet I (emb p) = emb p := by
      intro p; ext i; fin_cases i <;> simp [I, emb, projSet]
    let UV : (ℂ × ℂ → ℂ) × (ℂ × ℂ → ℂ) := (fun p => S (emb p) 0, fun p => S (emb p) 2)
    have hU_holo : DifferentiableOn ℂ UV.1 omega2Pi :=
      (hS.1 0 (by simp [I])).comp hemb_diff.differentiableOn hemb_mem
    have hV_holo : DifferentiableOn ℂ UV.2 omega2Pi :=
      (hS.1 2 (by simp [I])).comp hemb_diff.differentiableOn hemb_mem
    have hUV_eq1 : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → |p.2.im| < 1 / 2 →
        UV.1 p = φ₁ p.1 + ∫ t in (0 : ℝ)..1,
          sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
          (UV.2 (p.1, (t : ℂ) * p.2) -
            sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)) * p.2 := by
      intro p hp1 hp2
      have hpm : emb p ∈ stripD 3 := by
        intro i; fin_cases i; exact hp1; simp [emb]; exact hp2
      have hseg := isTSSolutionOn_segInt_eq hS (i := 0) (j := 2) (by simp [I]) (by simp [I]) (by decide) hpm
      have hbase : projSet (I.erase 2) (emb p) = Pi.single 0 p.1 := by
        ext i; fin_cases i <;> simp [I, emb, projSet]
      rw [hbase, hS.2.2.2 0 (by simp [I]) p.1 hp1] at hseg
      change S (emb p) 0 = φ₁ p.1 + _
      rw [hseg]
      congr 1
      unfold segInt
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hupd : Function.update (emb p) 2 ((t : ℂ) * emb p 2) = emb (p.1, (t : ℂ) * p.2) := by
        ext i; fin_cases i <;> simp [emb]
      dsimp only
      rw [hupd, hemb_proj]; rfl
    have hUV_eq2 : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → |p.2.im| < 1 / 2 →
        UV.2 p = φ₃ p.2 + ∫ t in (0 : ℝ)..1,
          sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2] *
          (UV.1 ((t : ℂ) * p.1, p.2) -
            sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2] * UV.2 ((t : ℂ) * p.1, p.2)) * p.1 := by
      intro p hp1 hp2
      have hpm : emb p ∈ stripD 3 := by
        intro i; fin_cases i; exact hp1; simp [emb]; exact hp2
      have hseg := isTSSolutionOn_segInt_eq hS (i := 2) (j := 0) (by simp [I]) (by simp [I]) (by decide) hpm
      have hbase : projSet (I.erase 0) (emb p) = Pi.single 2 p.2 := by
        ext i; fin_cases i <;> simp [I, emb, projSet]
      rw [hbase, hS.2.2.2 2 (by simp [I]) p.2 hp2] at hseg
      change S (emb p) 2 = φ₃ p.2 + _
      rw [hseg]
      congr 1
      unfold segInt
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hupd : Function.update (emb p) 0 ((t : ℂ) * emb p 0) = emb ((t : ℂ) * p.1, p.2) := by
        ext i; fin_cases i <;> simp [emb]
      dsimp only
      rw [hupd, hemb_proj]; rfl
    -- Sharp bound on `omega2Pi` using compact slab box `K_{T, 2π, δ}`!
    have hUV_bound : ∀ p ∈ omega2Pi,
        Real.exp (-alphaWeight * |p.1.re|) * max ‖UV.1 p‖ ‖UV.2 p‖ ≤
          2 * max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm) := by
      intro p₀ hp₀
      let T : ℝ := |p₀.1.re|
      let δ_im : ℝ := min (1 / 2 - |p₀.1.im|) (1 / 2 - |p₀.2.im|)
      have hδ_im : 0 < δ_im := lt_min (by linarith [hp₀.1]) (by linarith [hp₀.2.1])
      let δ : ℝ := min (δ_im / 2) (1 / 4)
      have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let K : Set (ℂ × ℂ) :=
        {p | |p.1.re| ≤ T ∧ |p.2.re| ≤ 2 * Real.pi ∧ |p.1.im| ≤ 1 / 2 - δ ∧ |p.2.im| ≤ 1 / 2 - δ}
      have hK_sub : K ⊆ omega2Pi := fun p hp => ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2], hp.2.1⟩
      have hK_comp : IsCompact K := by
        have heq : K = ({z : ℂ | |z.re| ≤ T ∧ |z.im| ≤ 1 / 2 - δ}) ×ˢ
            ({z : ℂ | |z.re| ≤ 2 * Real.pi ∧ |z.im| ≤ 1 / 2 - δ}) := by
          ext p; simp [K, and_assoc, and_left_comm]
        rw [heq]
        have hc : ∀ M : ℝ, IsCompact {z : ℂ | |z.re| ≤ M ∧ |z.im| ≤ 1 / 2 - δ} := fun M => by
          have h1 : {z : ℂ | |z.re| ≤ M ∧ |z.im| ≤ 1 / 2 - δ} =
              Complex.equivRealProdCLM.symm '' (Set.Icc (-M) M ×ˢ Set.Icc (-(1 / 2 - δ)) (1 / 2 - δ)) := by
            ext z; constructor
            · intro ⟨hre, him⟩; refine ⟨(z.re, z.im), ⟨abs_le.mp hre, abs_le.mp him⟩, by apply Complex.ext <;> simp⟩
            · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨abs_le.mpr hx, abs_le.mpr hy⟩
          rw [h1]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
        exact (hc T).prod (hc (2 * Real.pi))
      have hp₀_K : p₀ ∈ K := by
        refine ⟨le_refl T, hp₀.2.2, ?_, ?_⟩
        · have h1 : δ_im ≤ 1 / 2 - |p₀.1.im| := min_le_left _ _
          have h2 : δ ≤ δ_im / 2 := min_le_left _ _; linarith
        · have h1 : δ_im ≤ 1 / 2 - |p₀.2.im| := min_le_right _ _
          have h2 : δ ≤ δ_im / 2 := min_le_left _ _; linarith
      let Svals : Set ℝ := {x | ∃ p ∈ K, x = Real.exp (-alphaWeight * |p.1.re|) * max ‖UV.1 p‖ ‖UV.2 p‖}
      have hSvals_ne : Svals.Nonempty := ⟨_, p₀, hp₀_K, rfl⟩
      have hSvals_bdd : BddAbove Svals := by
        obtain ⟨B1, hB1⟩ := hK_comp.exists_bound_of_continuousOn (hU_holo.continuousOn.mono hK_sub)
        obtain ⟨B2, hB2⟩ := hK_comp.exists_bound_of_continuousOn (hV_holo.continuousOn.mono hK_sub)
        refine ⟨max (max B1 B2) 0, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hexp1 : Real.exp (-alphaWeight * |p.1.re|) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hα : 0 ≤ alphaWeight := by unfold alphaWeight; norm_num
          nlinarith [abs_nonneg p.1.re]
        have hmx : max ‖UV.1 p‖ ‖UV.2 p‖ ≤ max (max B1 B2) 0 :=
          max_le (le_trans (hB1 p hp) (le_trans (le_max_left _ _) (le_max_left _ _)))
                 (le_trans (hB2 p hp) (le_trans (le_max_right _ _) (le_max_left _ _)))
        calc Real.exp (-alphaWeight * |p.1.re|) * max ‖UV.1 p‖ ‖UV.2 p‖
            ≤ 1 * max ‖UV.1 p‖ ‖UV.2 p‖ := mul_le_mul_of_nonneg_right hexp1 (le_trans (norm_nonneg _) (le_max_left _ _))
          _ = max ‖UV.1 p‖ ‖UV.2 p‖ := one_mul _
          _ ≤ max (max B1 B2) 0 := hmx
      let M : ℝ := sSup Svals
      have hM0 : 0 ≤ M := le_trans
        (mul_nonneg (Real.exp_pos _).le (le_trans (norm_nonneg _) (le_max_left _ _)))
        (le_csSup hSvals_bdd ⟨p₀, hp₀_K, rfl⟩)
      have hM_U : ∀ p ∈ K, ‖UV.1 p‖ ≤ M * Real.exp (alphaWeight * |p.1.re|) := by
        intro p hp
        have h := le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
          (le_csSup hSvals_bdd ⟨p, hp, rfl⟩)
        have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (alphaWeight * |p.1.re|)).le
        have hcan : Real.exp (-alphaWeight * |p.1.re|) * ‖UV.1 p‖ * Real.exp (alphaWeight * |p.1.re|) = ‖UV.1 p‖ := by
          rw [mul_right_comm, ← Real.exp_add]; simp
        rwa [hcan] at hm
      have hM_V : ∀ p ∈ K, ‖UV.2 p‖ ≤ M * Real.exp (alphaWeight * |p.1.re|) := by
        intro p hp
        have h := le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
          (le_csSup hSvals_bdd ⟨p, hp, rfl⟩)
        have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (alphaWeight * |p.1.re|)).le
        have hcan : Real.exp (-alphaWeight * |p.1.re|) * ‖UV.2 p‖ * Real.exp (alphaWeight * |p.1.re|) = ‖UV.2 p‖ := by
          rw [mul_right_comm, ← Real.exp_add]; simp
        rwa [hcan] at hm
      let M0 : ℝ := max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm)
      have hM_step : M ≤ M0 + (1 / 2 : ℝ) * M := by
        refine csSup_le hSvals_ne ?_
        rintro _ ⟨p, hp, rfl⟩
        rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
        apply max_le
        · -- Bound `UV.1 p` via straight-line integral in `p.2` (`|p.2.re| ≤ 2π`)
          rw [hUV_eq1 p (hK_sub hp).1 (hK_sub hp).2.1]
          have h1 : Real.exp (-alphaWeight * |p.1.re|) * ‖φ₁ p.1‖ ≤ M0 :=
            le_trans (φ₁.exp_mul_norm_le_weightedNorm (hK_sub hp).1) (le_max_left _ _)
          have h2 : ‖∫ t in (0 : ℝ)..1,
              sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
              (UV.2 (p.1, (t : ℂ) * p.2) -
                sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)) * p.2‖ ≤
              (2 * Real.pi + 1 / 2) * (3 * C0 * ε * M * Real.exp (alphaWeight * |p.1.re|)) := by
            have hp2_norm : ‖p.2‖ ≤ 2 * Real.pi + 1 / 2 := by
              have := Complex.norm_le_abs_re_add_abs_im p.2; linarith [hp.2.1, (hK_sub hp).2.1]
            have hbd_int : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
                ‖sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
                  (UV.2 (p.1, (t : ℂ) * p.2) -
                    sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)) * p.2‖ ≤
                (3 * C0 * ε * M * Real.exp (alphaWeight * |p.1.re|)) * (2 * Real.pi + 1 / 2) := by
              intro t ht
              rw [Set.uIoc_of_le zero_le_one] at ht
              have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
              have hptK : (p.1, (t : ℂ) * p.2) ∈ K := by
                refine ⟨hp.1, ?_, hp.2.2.1, ?_⟩
                · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                  rw [abs_mul, abs_of_nonneg htI.1]; nlinarith [hp.2.1, htI.2, abs_nonneg p.2.re]
                · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
                  rw [abs_mul, abs_of_nonneg htI.1]; nlinarith [hp.2.2.2, htI.2, abs_nonneg p.2.im]
              have hptm : ![p.1, 0, (t : ℂ) * p.2] ∈ stripD 3 := hemb_mem _ (hK_sub hptK)
              have hΓ := sys.bound_Γ 0 2 (by decide) _ hptm
              have hc := sys.bound_c 0 2 (by decide) _ hptm
              have hu := hM_U _ hptK
              have hv := hM_V _ hptK
              rw [norm_mul, norm_mul]
              have hinner : ‖UV.2 (p.1, (t : ℂ) * p.2) -
                  sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)‖ ≤
                  3 * (M * Real.exp (alphaWeight * |p.1.re|)) := by
                calc _ ≤ ‖UV.2 (p.1, (t : ℂ) * p.2)‖ + ‖sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)‖ := norm_sub_le _ _
                  _ = ‖UV.2 (p.1, (t : ℂ) * p.2)‖ + ‖sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2]‖ * ‖UV.1 (p.1, (t : ℂ) * p.2)‖ := by rw [norm_mul]
                  _ ≤ M * Real.exp (alphaWeight * |p.1.re|) + 2 * (M * Real.exp (alphaWeight * |p.1.re|)) :=
                      add_le_add hv (mul_le_mul hc hu (norm_nonneg _) (by norm_num))
                  _ = 3 * (M * Real.exp (alphaWeight * |p.1.re|)) := by ring
              calc _ ≤ (C0 * ε) * (3 * (M * Real.exp (alphaWeight * |p.1.re|))) * (2 * Real.pi + 1 / 2) := by
                    apply mul_le_mul _ hp2_norm (norm_nonneg _) (by positivity)
                    exact mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
                _ = (3 * C0 * ε * M * Real.exp (alphaWeight * |p.1.re|)) * (2 * Real.pi + 1 / 2) := by ring
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
            simp only [sub_zero, abs_one, mul_one] at hint
            linarith
          have h2w : Real.exp (-alphaWeight * |p.1.re|) * ‖∫ t in (0 : ℝ)..1,
              sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
              (UV.2 (p.1, (t : ℂ) * p.2) -
                sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV.1 (p.1, (t : ℂ) * p.2)) * p.2‖ ≤ (1 / 2 : ℝ) * M := by
            calc Real.exp (-alphaWeight * |p.1.re|) * _
                ≤ Real.exp (-alphaWeight * |p.1.re|) *
                    ((2 * Real.pi + 1 / 2) * (3 * C0 * ε * M * Real.exp (alphaWeight * |p.1.re|))) :=
                  mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
              _ = ((2 * Real.pi + 1 / 2) * (3 * C0 * ε)) * M *
                    (Real.exp (-alphaWeight * |p.1.re|) * Real.exp (alphaWeight * |p.1.re|)) := by ring
              _ = ((2 * Real.pi + 1 / 2) * (3 * C0 * ε)) * M := by rw [← Real.exp_add]; simp
              _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right h2pi_step hM0
          calc Real.exp (-alphaWeight * |p.1.re|) * ‖φ₁ p.1 + _‖
              ≤ Real.exp (-alphaWeight * |p.1.re|) * (‖φ₁ p.1‖ + ‖_‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
            _ = Real.exp (-alphaWeight * |p.1.re|) * ‖φ₁ p.1‖ + Real.exp (-alphaWeight * |p.1.re|) * ‖_‖ := by ring
            _ ≤ M0 + (1 / 2 : ℝ) * M := add_le_add h1 h2w
        · -- Bound `UV.2 p` via L-path integral in `p.1` inside `K`!
          rw [hUV_eq2 p (hK_sub hp).1 (hK_sub hp).2.1]
          have h1 : Real.exp (-alphaWeight * |p.1.re|) * ‖φ₃ p.2‖ ≤ M0 := by
            have hexp1 : Real.exp (-alphaWeight * |p.1.re|) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              have hα : 0 ≤ alphaWeight := by unfold alphaWeight; norm_num
              nlinarith [abs_nonneg p.1.re]
            have h3 := φ₃.norm_le_weightedNorm (hK_sub hp).2.1
            have hexp2 : Real.exp (alphaWeight * |p.2.re|) ≤ Real.exp (2 * Real.pi * alphaWeight) := by
              apply Real.exp_le_exp.mpr
              have hα : 0 ≤ alphaWeight := by unfold alphaWeight; norm_num
              nlinarith [hp.2.1]
            have hbd3 : ‖φ₃ p.2‖ ≤ Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm := by
              calc ‖φ₃ p.2‖ ≤ φ₃.weightedNorm * Real.exp (alphaWeight * |p.2.re|) := h3
                _ ≤ φ₃.weightedNorm * Real.exp (2 * Real.pi * alphaWeight) :=
                    mul_le_mul_of_nonneg_left hexp2 φ₃.weightedNorm_nonneg
                _ = Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm := mul_comm _ _
            calc Real.exp (-alphaWeight * |p.1.re|) * ‖φ₃ p.2‖
                ≤ 1 * ‖φ₃ p.2‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
              _ = ‖φ₃ p.2‖ := one_mul _
              _ ≤ Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm := hbd3
              _ ≤ M0 := le_max_right _ _
          let f : ℂ → ℂ := fun w =>
            sys.Γcoef 2 0 ![w, 0, p.2] * (UV.1 (w, p.2) - sys.cCoef 2 0 ![w, 0, p.2] * UV.2 (w, p.2))
          have hf_holo : DifferentiableOn ℂ f stripHalf := by
            have hpair : DifferentiableOn ℂ (fun w : ℂ => (w, p.2)) stripHalf :=
              (differentiable_id.prodMk (differentiable_const p.2)).differentiableOn
            have hpmap : MapsTo (fun w : ℂ => (w, p.2)) stripHalf omega2Pi :=
              fun w hw => ⟨hw, (hK_sub hp).2.1, hp.2.1⟩
            have h3map : MapsTo (fun w : ℂ => emb (w, p.2)) stripHalf (stripD 3) :=
              fun w hw => hemb_mem _ (hpmap hw)
            have h3diff : DifferentiableOn ℂ (fun w : ℂ => emb (w, p.2)) stripHalf :=
              hemb_diff.differentiableOn.comp hpair (fun _ _ => Set.mem_univ _)
            exact ((sys.holo_Γ 2 0 (by decide)).comp h3diff h3map).mul
              ((hU_holo.comp hpair hpmap).sub
                (((sys.holo_c 2 0 (by decide)).comp h3diff h3map).mul (hV_holo.comp hpair hpmap)))
          have h2w : Real.exp (-alphaWeight * |p.1.re|) * ‖∫ t in (0 : ℝ)..1,
              f ((t : ℂ) * p.1) * p.1‖ ≤ (1 / 2 : ℝ) * M := by
            have hf_bd : ∀ w : ℂ, |w.re| ≤ |p.1.re| → |w.im| ≤ |p.1.im| →
                ‖f w‖ ≤ (3 * C0 * ε * M) * Real.exp (alphaWeight * |w.re|) := by
              intro w hwre hwim
              have hwK : (w, p.2) ∈ K := ⟨le_trans hwre hp.1, hp.2.1, le_trans hwim hp.2.2.1, hp.2.2.2⟩
              have hwm : ![w, 0, p.2] ∈ stripD 3 := hemb_mem _ (hK_sub hwK)
              have hΓ := sys.bound_Γ 2 0 (by decide) _ hwm
              have hc := sys.bound_c 2 0 (by decide) _ hwm
              have hu := hM_U _ hwK
              have hv := hM_V _ hwK
              dsimp [f]; rw [norm_mul]
              have hinner : ‖UV.1 (w, p.2) - sys.cCoef 2 0 ![w, 0, p.2] * UV.2 (w, p.2)‖ ≤
                  3 * (M * Real.exp (alphaWeight * |w.re|)) := by
                calc _ ≤ ‖UV.1 (w, p.2)‖ + ‖sys.cCoef 2 0 ![w, 0, p.2] * UV.2 (w, p.2)‖ := norm_sub_le _ _
                  _ = ‖UV.1 (w, p.2)‖ + ‖sys.cCoef 2 0 ![w, 0, p.2]‖ * ‖UV.2 (w, p.2)‖ := by rw [norm_mul]
                  _ ≤ M * Real.exp (alphaWeight * |w.re|) + 2 * (M * Real.exp (alphaWeight * |w.re|)) :=
                      add_le_add hu (mul_le_mul hc hv (norm_nonneg _) (by norm_num))
                  _ = 3 * (M * Real.exp (alphaWeight * |w.re|)) := by ring
              calc _ ≤ (C0 * ε) * (3 * (M * Real.exp (alphaWeight * |w.re|))) :=
                    mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
                _ = (3 * C0 * ε * M) * Real.exp (alphaWeight * |w.re|) := by ring
            have hl := norm_segInt_1d_exp_weighted_Lpath hf_holo (hK_sub hp).1 (M := 3 * C0 * ε * M)
              (by positivity)
              (fun x hx => by simpa using hf_bd (x : ℂ) (by simpa using hx) (by simp))
              (fun y hy => by simpa using hf_bd ⟨p.1.re, y⟩ (by simp) (by simpa using hy))
            calc Real.exp (-alphaWeight * |p.1.re|) * ‖∫ t in (0 : ℝ)..1, f ((t : ℂ) * p.1) * p.1‖
                ≤ 11 * (3 * C0 * ε * M) := hl
              _ = (33 * C0 * ε) * M := by ring
              _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hsmall hM0
          calc Real.exp (-alphaWeight * |p.1.re|) * ‖φ₃ p.2 + _‖
              ≤ Real.exp (-alphaWeight * |p.1.re|) * (‖φ₃ p.2‖ + ‖_‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
            _ = Real.exp (-alphaWeight * |p.1.re|) * ‖φ₃ p.2‖ + Real.exp (-alphaWeight * |p.1.re|) * ‖_‖ := by ring
            _ ≤ M0 + (1 / 2 : ℝ) * M := add_le_add h1 h2w
      have hM_final : M ≤ 2 * M0 := by linarith
      exact le_trans (le_csSup hSvals_bdd ⟨p₀, hp₀_K, rfl⟩) hM_final
    refine ⟨UV, ⟨hU_holo, hV_holo,
      ⟨2 * max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm), hUV_bound⟩,
      fun p hp => hUV_eq1 p hp.1 hp.2.1, fun p hp => hUV_eq2 p hp.1 hp.2.1⟩, hUV_bound⟩
  · -- Part 1b: Uniqueness of `IsDarbouxSol` on `omega2Pi` via 1D L-path `1/2`-contraction!
    intro UV₁ UV₂ h1 h2
    obtain ⟨h1U, h1V, ⟨M₁, hM₁⟩, h1eq1, h1eq2⟩ := h1
    obtain ⟨h2U, h2V, ⟨M₂, hM₂⟩, h2eq1, h2eq2⟩ := h2
    let emb : ℂ × ℂ → (Fin 3 → ℂ) := fun p => ![p.1, 0, p.2]
    have hemb_diff : Differentiable ℂ emb := by
      rw [differentiable_pi]; intro i; fin_cases i
      · simp [emb]
      · simp [emb]
      · simp [emb]
    have hemb_mem : ∀ p ∈ omega2Pi, emb p ∈ stripD 3 := by
      intro p hp i; fin_cases i; exact hp.1; simp [emb]; exact hp.2.1
    let Dvals : Set ℝ := {x | ∃ p ∈ omega2Pi,
      x = Real.exp (-alphaWeight * |p.1.re|) * max ‖UV₁.1 p - UV₂.1 p‖ ‖UV₁.2 p - UV₂.2 p‖}
    have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ omega2Pi := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      simp; linarith [Real.pi_pos]
    have hDvals_ne : Dvals.Nonempty := ⟨_, (0, 0), h0mem, rfl⟩
    have hDvals_bdd : BddAbove Dvals := by
      refine ⟨M₁ + M₂, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hu : ‖UV₁.1 p - UV₂.1 p‖ ≤ ‖UV₁.1 p‖ + ‖UV₂.1 p‖ := norm_sub_le _ _
      have hv : ‖UV₁.2 p - UV₂.2 p‖ ≤ ‖UV₁.2 p‖ + ‖UV₂.2 p‖ := norm_sub_le _ _
      have hmx : max ‖UV₁.1 p - UV₂.1 p‖ ‖UV₁.2 p - UV₂.2 p‖ ≤
          max ‖UV₁.1 p‖ ‖UV₁.2 p‖ + max ‖UV₂.1 p‖ ‖UV₂.2 p‖ :=
        max_le (le_trans hu (add_le_add (le_max_left _ _) (le_max_left _ _)))
               (le_trans hv (add_le_add (le_max_right _ _) (le_max_right _ _)))
      calc Real.exp (-alphaWeight * |p.1.re|) * max ‖UV₁.1 p - UV₂.1 p‖ ‖UV₁.2 p - UV₂.2 p‖
          ≤ Real.exp (-alphaWeight * |p.1.re|) * (max ‖UV₁.1 p‖ ‖UV₁.2 p‖ + max ‖UV₂.1 p‖ ‖UV₂.2 p‖) :=
            mul_le_mul_of_nonneg_left hmx (Real.exp_pos _).le
        _ = Real.exp (-alphaWeight * |p.1.re|) * max ‖UV₁.1 p‖ ‖UV₁.2 p‖ +
              Real.exp (-alphaWeight * |p.1.re|) * max ‖UV₂.1 p‖ ‖UV₂.2 p‖ := by ring
        _ ≤ M₁ + M₂ := add_le_add (hM₁ p hp) (hM₂ p hp)
    let D : ℝ := sSup Dvals
    have hD0 : 0 ≤ D := le_trans
      (mul_nonneg (Real.exp_pos _).le (le_trans (norm_nonneg _) (le_max_left _ _)))
      (le_csSup hDvals_bdd ⟨(0, 0), h0mem, rfl⟩)
    have hD_U : ∀ p ∈ omega2Pi, ‖UV₁.1 p - UV₂.1 p‖ ≤ D * Real.exp (alphaWeight * |p.1.re|) := by
      intro p hp
      have h := le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
        (le_csSup hDvals_bdd ⟨p, hp, rfl⟩)
      have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (alphaWeight * |p.1.re|)).le
      have hcan : Real.exp (-alphaWeight * |p.1.re|) * ‖UV₁.1 p - UV₂.1 p‖ *
          Real.exp (alphaWeight * |p.1.re|) = ‖UV₁.1 p - UV₂.1 p‖ := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      rwa [hcan] at hm
    have hD_V : ∀ p ∈ omega2Pi, ‖UV₁.2 p - UV₂.2 p‖ ≤ D * Real.exp (alphaWeight * |p.1.re|) := by
      intro p hp
      have h := le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
        (le_csSup hDvals_bdd ⟨p, hp, rfl⟩)
      have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (alphaWeight * |p.1.re|)).le
      have hcan : Real.exp (-alphaWeight * |p.1.re|) * ‖UV₁.2 p - UV₂.2 p‖ *
          Real.exp (alphaWeight * |p.1.re|) = ‖UV₁.2 p - UV₂.2 p‖ := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      rwa [hcan] at hm
    have hD_half : D ≤ (1 / 2 : ℝ) * D := by
      refine csSup_le hDvals_ne ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      apply max_le
      · -- `UV₁.1 p - UV₂.1 p` integral in `p.2`
        have hγ : Continuous (fun t : ℝ => (p.1, (t : ℂ) * p.2)) :=
          continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
        have hγm : MapsTo (fun t : ℝ => (p.1, (t : ℂ) * p.2)) (Set.Icc 0 1) omega2Pi := by
          intro t ht
          refine ⟨hp.1, ?_, ?_⟩
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [hp.2.1, ht.2, abs_nonneg p.2.im]
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [hp.2.2, ht.2, abs_nonneg p.2.re]
        have h3m : MapsTo (fun t : ℝ => emb (p.1, (t : ℂ) * p.2)) (Set.Icc 0 1) (stripD 3) :=
          fun t ht => hemb_mem _ (hγm ht)
        have hΓc : ContinuousOn (fun t : ℝ => sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2]) (Set.Icc 0 1) :=
          (sys.holo_Γ 0 2 (by decide)).continuousOn.comp (hemb_diff.continuous.comp hγ).continuousOn h3m
        have hcc : ContinuousOn (fun t : ℝ => sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2]) (Set.Icc 0 1) :=
          (sys.holo_c 0 2 (by decide)).continuousOn.comp (hemb_diff.continuous.comp hγ).continuousOn h3m
        have hc1 : ContinuousOn (fun t : ℝ => sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
            (UV₁.2 (p.1, (t : ℂ) * p.2) - sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV₁.1 (p.1, (t : ℂ) * p.2)) * p.2) (Set.Icc 0 1) :=
          (hΓc.mul ((h1V.continuousOn.comp hγ.continuousOn hγm).sub
            (hcc.mul (h1U.continuousOn.comp hγ.continuousOn hγm)))).mul continuousOn_const
        have hc2 : ContinuousOn (fun t : ℝ => sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
            (UV₂.2 (p.1, (t : ℂ) * p.2) - sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * UV₂.1 (p.1, (t : ℂ) * p.2)) * p.2) (Set.Icc 0 1) :=
          (hΓc.mul ((h2V.continuousOn.comp hγ.continuousOn hγm).sub
            (hcc.mul (h2U.continuousOn.comp hγ.continuousOn hγm)))).mul continuousOn_const
        have hsub : UV₁.1 p - UV₂.1 p = ∫ t in (0 : ℝ)..1,
            sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
              ((UV₁.2 (p.1, (t : ℂ) * p.2) - UV₂.2 (p.1, (t : ℂ) * p.2)) -
                sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
                  (UV₁.1 (p.1, (t : ℂ) * p.2) - UV₂.1 (p.1, (t : ℂ) * p.2))) * p.2 := by
          rw [h1eq1 p hp, h2eq1 p hp, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
            (hc1.intervalIntegrable_of_Icc zero_le_one) (hc2.intervalIntegrable_of_Icc zero_le_one)]
          refine intervalIntegral.integral_congr fun t _ => ?_; ring
        rw [hsub]
        have hp2_norm : ‖p.2‖ ≤ 2 * Real.pi + 1 / 2 := by
          have := Complex.norm_le_abs_re_add_abs_im p.2; linarith [hp.2.1, hp.2.2]
        have hbd_int : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
            ‖sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
              ((UV₁.2 (p.1, (t : ℂ) * p.2) - UV₂.2 (p.1, (t : ℂ) * p.2)) -
                sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
                  (UV₁.1 (p.1, (t : ℂ) * p.2) - UV₂.1 (p.1, (t : ℂ) * p.2))) * p.2‖ ≤
            (3 * C0 * ε * D * Real.exp (alphaWeight * |p.1.re|)) * (2 * Real.pi + 1 / 2) := by
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          have hpt : (p.1, (t : ℂ) * p.2) ∈ omega2Pi := hγm ⟨ht.1.le, ht.2⟩
          have hΓ := sys.bound_Γ 0 2 (by decide) _ (hemb_mem _ hpt)
          have hc := sys.bound_c 0 2 (by decide) _ (hemb_mem _ hpt)
          have hu := hD_U _ hpt
          have hv := hD_V _ hpt
          rw [norm_mul, norm_mul]
          have hinner : ‖(UV₁.2 (p.1, (t : ℂ) * p.2) - UV₂.2 (p.1, (t : ℂ) * p.2)) -
              sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
                (UV₁.1 (p.1, (t : ℂ) * p.2) - UV₂.1 (p.1, (t : ℂ) * p.2))‖ ≤
              3 * (D * Real.exp (alphaWeight * |p.1.re|)) := by
            calc _ ≤ ‖UV₁.2 (p.1, (t : ℂ) * p.2) - UV₂.2 (p.1, (t : ℂ) * p.2)‖ +
                  ‖sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * (UV₁.1 (p.1, (t : ℂ) * p.2) - UV₂.1 (p.1, (t : ℂ) * p.2))‖ :=
                  norm_sub_le _ _
              _ = ‖UV₁.2 (p.1, (t : ℂ) * p.2) - UV₂.2 (p.1, (t : ℂ) * p.2)‖ +
                  ‖sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2]‖ * ‖UV₁.1 (p.1, (t : ℂ) * p.2) - UV₂.1 (p.1, (t : ℂ) * p.2)‖ := by
                  rw [norm_mul]
              _ ≤ D * Real.exp (alphaWeight * |p.1.re|) + 2 * (D * Real.exp (alphaWeight * |p.1.re|)) :=
                  add_le_add hv (mul_le_mul hc hu (norm_nonneg _) (by norm_num))
              _ = 3 * (D * Real.exp (alphaWeight * |p.1.re|)) := by ring
          calc _ ≤ (C0 * ε) * (3 * (D * Real.exp (alphaWeight * |p.1.re|))) * (2 * Real.pi + 1 / 2) := by
                apply mul_le_mul _ hp2_norm (norm_nonneg _) (by positivity)
                exact mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
            _ = (3 * C0 * ε * D * Real.exp (alphaWeight * |p.1.re|)) * (2 * Real.pi + 1 / 2) := by ring
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
        simp only [sub_zero, abs_one, mul_one] at hint
        calc Real.exp (-alphaWeight * |p.1.re|) * ‖∫ t in (0 : ℝ)..1, _‖
            ≤ Real.exp (-alphaWeight * |p.1.re|) *
                ((3 * C0 * ε * D * Real.exp (alphaWeight * |p.1.re|)) * (2 * Real.pi + 1 / 2)) :=
              mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
          _ = ((2 * Real.pi + 1 / 2) * (3 * C0 * ε)) * D *
                (Real.exp (-alphaWeight * |p.1.re|) * Real.exp (alphaWeight * |p.1.re|)) := by ring
          _ = ((2 * Real.pi + 1 / 2) * (3 * C0 * ε)) * D := by rw [← Real.exp_add]; simp
          _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right h2pi_step hD0
      · -- `UV₁.2 p - UV₂.2 p` L-path integral in `p.1`!
        let f : ℂ → ℂ := fun w =>
          sys.Γcoef 2 0 ![w, 0, p.2] *
            ((UV₁.1 (w, p.2) - UV₂.1 (w, p.2)) -
              sys.cCoef 2 0 ![w, 0, p.2] * (UV₁.2 (w, p.2) - UV₂.2 (w, p.2)))
        have hpair : DifferentiableOn ℂ (fun w : ℂ => (w, p.2)) stripHalf :=
          (differentiable_id.prodMk (differentiable_const p.2)).differentiableOn
        have hpmap : MapsTo (fun w : ℂ => (w, p.2)) stripHalf omega2Pi :=
          fun w hw => ⟨hw, hp.2.1, hp.2.2⟩
        have h3map : MapsTo (fun w : ℂ => emb (w, p.2)) stripHalf (stripD 3) :=
          fun w hw => hemb_mem _ (hpmap hw)
        have h3diff : DifferentiableOn ℂ (fun w : ℂ => emb (w, p.2)) stripHalf :=
          hemb_diff.differentiableOn.comp hpair (fun _ _ => Set.mem_univ _)
        have hf_holo : DifferentiableOn ℂ f stripHalf :=
          ((sys.holo_Γ 2 0 (by decide)).comp h3diff h3map).mul
            (((h1U.comp hpair hpmap).sub (h2U.comp hpair hpmap)).sub
              (((sys.holo_c 2 0 (by decide)).comp h3diff h3map).mul
                ((h1V.comp hpair hpmap).sub (h2V.comp hpair hpmap))))
        have hγ : Continuous (fun t : ℝ => ((t : ℂ) * p.1, p.2)) :=
          (Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const
        have hγm : MapsTo (fun t : ℝ => ((t : ℂ) * p.1, p.2)) (Set.Icc 0 1) omega2Pi := by
          intro t ht
          refine ⟨?_, hp.2.1, hp.2.2⟩
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [hp.1, ht.2, abs_nonneg p.1.im]
        have h3m : MapsTo (fun t : ℝ => emb ((t : ℂ) * p.1, p.2)) (Set.Icc 0 1) (stripD 3) :=
          fun t ht => hemb_mem _ (hγm ht)
        have hΓc : ContinuousOn (fun t : ℝ => sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2]) (Set.Icc 0 1) :=
          (sys.holo_Γ 2 0 (by decide)).continuousOn.comp (hemb_diff.continuous.comp hγ).continuousOn h3m
        have hcc : ContinuousOn (fun t : ℝ => sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2]) (Set.Icc 0 1) :=
          (sys.holo_c 2 0 (by decide)).continuousOn.comp (hemb_diff.continuous.comp hγ).continuousOn h3m
        have hc1 : ContinuousOn (fun t : ℝ => sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2] *
            (UV₁.1 ((t : ℂ) * p.1, p.2) - sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2] * UV₁.2 ((t : ℂ) * p.1, p.2)) * p.1) (Set.Icc 0 1) :=
          (hΓc.mul ((h1U.continuousOn.comp hγ.continuousOn hγm).sub
            (hcc.mul (h1V.continuousOn.comp hγ.continuousOn hγm)))).mul continuousOn_const
        have hc2 : ContinuousOn (fun t : ℝ => sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2] *
            (UV₂.1 ((t : ℂ) * p.1, p.2) - sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2] * UV₂.2 ((t : ℂ) * p.1, p.2)) * p.1) (Set.Icc 0 1) :=
          (hΓc.mul ((h2U.continuousOn.comp hγ.continuousOn hγm).sub
            (hcc.mul (h2V.continuousOn.comp hγ.continuousOn hγm)))).mul continuousOn_const
        have hsub : UV₁.2 p - UV₂.2 p = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * p.1) * p.1 := by
          rw [h1eq2 p hp, h2eq2 p hp, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
            (hc1.intervalIntegrable_of_Icc zero_le_one) (hc2.intervalIntegrable_of_Icc zero_le_one)]
          refine intervalIntegral.integral_congr fun t _ => ?_; dsimp [f]; ring
        rw [hsub]
        have hf_bd : ∀ w ∈ stripHalf, ‖f w‖ ≤ (3 * C0 * ε * D) * Real.exp (alphaWeight * |w.re|) := by
          intro w hw
          have hwp : (w, p.2) ∈ omega2Pi := ⟨hw, hp.2.1, hp.2.2⟩
          have hΓ := sys.bound_Γ 2 0 (by decide) _ (hemb_mem _ hwp)
          have hc := sys.bound_c 2 0 (by decide) _ (hemb_mem _ hwp)
          have hu := hD_U _ hwp
          have hv := hD_V _ hwp
          dsimp [f]; rw [norm_mul]
          have hinner : ‖(UV₁.1 (w, p.2) - UV₂.1 (w, p.2)) -
              sys.cCoef 2 0 ![w, 0, p.2] * (UV₁.2 (w, p.2) - UV₂.2 (w, p.2))‖ ≤
              3 * (D * Real.exp (alphaWeight * |w.re|)) := by
            calc _ ≤ ‖UV₁.1 (w, p.2) - UV₂.1 (w, p.2)‖ +
                  ‖sys.cCoef 2 0 ![w, 0, p.2] * (UV₁.2 (w, p.2) - UV₂.2 (w, p.2))‖ := norm_sub_le _ _
              _ = ‖UV₁.1 (w, p.2) - UV₂.1 (w, p.2)‖ +
                  ‖sys.cCoef 2 0 ![w, 0, p.2]‖ * ‖UV₁.2 (w, p.2) - UV₂.2 (w, p.2)‖ := by rw [norm_mul]
              _ ≤ D * Real.exp (alphaWeight * |w.re|) + 2 * (D * Real.exp (alphaWeight * |w.re|)) :=
                  add_le_add hu (mul_le_mul hc hv (norm_nonneg _) (by norm_num))
              _ = 3 * (D * Real.exp (alphaWeight * |w.re|)) := by ring
          calc _ ≤ (C0 * ε) * (3 * (D * Real.exp (alphaWeight * |w.re|))) :=
                mul_le_mul hΓ hinner (norm_nonneg _) (by positivity)
            _ = (3 * C0 * ε * D) * Real.exp (alphaWeight * |w.re|) := by ring
        have hl := norm_segInt_1d_exp_weighted_Lpath hf_holo hp.1 (M := 3 * C0 * ε * D) (by positivity)
          (fun x _ => by simpa using hf_bd (x : ℂ) (by simp [stripHalf]))
          (fun y hy => by
            have hym : (⟨p.1.re, y⟩ : ℂ) ∈ stripHalf := lt_of_le_of_lt hy hp.1
            simpa using hf_bd ⟨p.1.re, y⟩ hym)
        calc Real.exp (-alphaWeight * |p.1.re|) * ‖∫ t in (0 : ℝ)..1, f ((t : ℂ) * p.1) * p.1‖
            ≤ 11 * (3 * C0 * ε * D) := hl
          _ = (33 * C0 * ε) * D := by ring
          _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right hsmall hD0
    have hD_eq0 : D = 0 := by linarith
    intro p hp
    have hu : ‖UV₁.1 p - UV₂.1 p‖ ≤ 0 := by simpa [hD_eq0] using hD_U p hp
    have hv : ‖UV₁.2 p - UV₂.2 p‖ ≤ 0 := by simpa [hD_eq0] using hD_V p hp
    exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp hu), sub_eq_zero.mp (norm_le_zero_iff.mp hv)⟩
  · -- Part 1c: `2 * max φ₁.weightedNorm (e^{2π α} * φ₃.weightedNorm) ≤ 4 * max φ₁.weightedNorm φ₃.weightedNorm`
    have hexp : Real.exp (2 * Real.pi * alphaWeight) ≤ 2 := by
      have h := exp_two_pi_alpha_lt_two
      rw [mul_comm] at h
      exact le_of_lt h
    have h1 : φ₁.weightedNorm ≤ 2 * max φ₁.weightedNorm φ₃.weightedNorm := by
      have := le_max_left φ₁.weightedNorm φ₃.weightedNorm
      linarith [φ₁.weightedNorm_nonneg]
    have h2 : Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm ≤ 2 * max φ₁.weightedNorm φ₃.weightedNorm := by
      calc Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm
          ≤ 2 * φ₃.weightedNorm := mul_le_mul_of_nonneg_right hexp φ₃.weightedNorm_nonneg
        _ ≤ 2 * max φ₁.weightedNorm φ₃.weightedNorm :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have hmx : max φ₁.weightedNorm (Real.exp (2 * Real.pi * alphaWeight) * φ₃.weightedNorm) ≤
        2 * max φ₁.weightedNorm φ₃.weightedNorm := max_le h1 h2
    linarith

end BKFTorus.Proofs
