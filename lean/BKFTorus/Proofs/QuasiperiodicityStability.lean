module

/-
BKFTorus/Proofs/QuasiperiodicityStability.lean — Shared C¹ polydisk Lipschitz bounds,
admissible-profile difference derivative bounds, and (TS_d) solution perturbation
stability bootstrap (used across n = 3, 4, 6 quasiperiodicity and BMB moduli continuity).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.QuasiperiodicityCore
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate
open BKFTorus

/-! ### 1. Closed polydisk C¹ bounds and Lipschitz continuity from holomorphicity -/

/-- Closed complex polydisk `{R : Fin d → ℂ | ∀ j, ‖R j - R0 j‖ ≤ δ}`. -/
def closedComplexPolydisk {d : ℕ} (R0 : Fin d → ℝ) (δ : ℝ) : Set (Fin d → ℂ) :=
  {R | ∀ j, ‖R j - (R0 j : ℂ)‖ ≤ δ}

lemma closedComplexPolydisk_subset_open {d : ℕ} {R0 : Fin d → ℝ} {δ1 δ0 : ℝ} (hδ : δ1 < δ0) :
    closedComplexPolydisk R0 δ1 ⊆ complexPolydisk R0 δ0 := fun _ hR j => (hR j).trans_lt hδ

lemma isCompact_closedComplexPolydisk {d : ℕ} (R0 : Fin d → ℝ) (δ : ℝ) :
    IsCompact (closedComplexPolydisk R0 δ) := by
  have heq : closedComplexPolydisk R0 δ = Set.pi Set.univ (fun j => Metric.closedBall (R0 j : ℂ) δ) := by
    ext R; simp [closedComplexPolydisk, Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  exact isCompact_univ_pi (fun j => isCompact_closedBall _ _)

lemma convex_closedComplexPolydisk {d : ℕ} (R0 : Fin d → ℝ) (δ : ℝ) :
    Convex ℝ (closedComplexPolydisk R0 δ) := by
  intro x hx y hy a b ha hb hab j
  have hcomb : (a • x + b • y) j - (R0 j : ℂ) =
      a • (x j - (R0 j : ℂ)) + b • (y j - (R0 j : ℂ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination (R0 j : ℂ) * h1
  rw [hcomb]
  calc ‖a • (x j - (R0 j : ℂ)) + b • (y j - (R0 j : ℂ))‖
      ≤ ‖a • (x j - (R0 j : ℂ))‖ + ‖b • (y j - (R0 j : ℂ))‖ := norm_add_le _ _
    _ = a * ‖x j - (R0 j : ℂ)‖ + b * ‖y j - (R0 j : ℂ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * δ + b * δ := by gcongr; exact hx j; exact hy j
    _ = δ := by rw [← add_mul, hab, one_mul]

lemma isOpen_complexPolydisk {d : ℕ} (R0 : Fin d → ℝ) (δ : ℝ) :
    IsOpen (complexPolydisk R0 δ) := by
  have heq : complexPolydisk R0 δ = Set.pi Set.univ (fun j => Metric.ball (R0 j : ℂ) δ) := by
    ext R; simp [complexPolydisk, Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ (fun j _ => Metric.isOpen_ball)

/-- Any holomorphic function on an open polydisk `complexPolydisk R0 δ0` is uniformly bounded,
Lipschitz, has bounded partial derivatives, and has Lipschitz partial derivatives on every
strictly smaller closed polydisk `closedComplexPolydisk R0 δ1` (`0 < δ1 < δ0`). -/
lemma polydisk_holo_bounds_and_lipschitz {d : ℕ} {R0 : Fin d → ℝ} {δ0 δ1 : ℝ}
    (_hδ1 : 0 < δ1) (hδ : δ1 < δ0)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (complexPolydisk R0 δ0)) :
    ∃ M K M1 K1 : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ 0 ≤ M1 ∧ 0 ≤ K1 ∧
      (∀ R ∈ closedComplexPolydisk R0 δ1, ‖f R‖ ≤ M) ∧
      (∀ R₁ ∈ closedComplexPolydisk R0 δ1, ∀ R₂ ∈ closedComplexPolydisk R0 δ1,
        ‖f R₁ - f R₂‖ ≤ K * ‖R₁ - R₂‖) ∧
      (∀ j : Fin d, ∀ R ∈ closedComplexPolydisk R0 δ1,
        ‖fderiv ℂ f R (Pi.single j 1)‖ ≤ M1) ∧
      (∀ j : Fin d, ∀ R₁ ∈ closedComplexPolydisk R0 δ1, ∀ R₂ ∈ closedComplexPolydisk R0 δ1,
        ‖fderiv ℂ f R₁ (Pi.single j 1) - fderiv ℂ f R₂ (Pi.single j 1)‖ ≤ K1 * ‖R₁ - R₂‖) := by
  have hU : IsOpen (complexPolydisk R0 δ0) := isOpen_complexPolydisk R0 δ0
  have hsub : closedComplexPolydisk R0 δ1 ⊆ complexPolydisk R0 δ0 :=
    closedComplexPolydisk_subset_open hδ
  have hcomp : IsCompact (closedComplexPolydisk R0 δ1) := isCompact_closedComplexPolydisk R0 δ1
  have hconv : Convex ℝ (closedComplexPolydisk R0 δ1) := convex_closedComplexPolydisk R0 δ1
  have han : AnalyticOnNhd ℂ f (complexPolydisk R0 δ0) :=
    analyticOnNhd_of_differentiableOn_fin hU hf
  have hcd2 : ContDiffOn ℂ 2 f (complexPolydisk R0 δ0) := han.contDiffOn hU.uniqueDiffOn
  have hcd1 : ContDiffOn ℂ 1 (fderiv ℂ f) (complexPolydisk R0 δ0) :=
    hcd2.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcont_f : ContinuousOn f (closedComplexPolydisk R0 δ1) :=
    hcd2.continuousOn.mono hsub
  have hcont_df : ContinuousOn (fun R => ‖fderiv ℂ f R‖) (closedComplexPolydisk R0 δ1) :=
    (hcd1.continuousOn.mono hsub).norm
  have hcont_d2f : ContinuousOn (fun R => ‖fderiv ℂ (fderiv ℂ f) R‖) (closedComplexPolydisk R0 δ1) :=
    ((hcd1.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hsub).norm
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn hcont_f
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn hcont_df
  obtain ⟨K20, hK20⟩ := hcomp.exists_bound_of_continuousOn hcont_d2f
  have hK0' : ∀ R ∈ closedComplexPolydisk R0 δ1, ‖fderiv ℂ f R‖ ≤ max K0 0 := fun R hR => by
    have h := hK0 R hR
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hK20' : ∀ R ∈ closedComplexPolydisk R0 δ1, ‖fderiv ℂ (fderiv ℂ f) R‖ ≤ max K20 0 := fun R hR => by
    have h := hK20 R hR
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  refine ⟨max M0 0, max K0 0, max K0 0, max K20 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro R hR; exact (hM0 R hR).trans (le_max_left _ _)
  · intro R₁ hR₁ R₂ hR₂
    have hdiff_R : ∀ R ∈ closedComplexPolydisk R0 δ1, DifferentiableAt ℝ f R := fun R hR =>
      (hf.differentiableAt (hU.mem_nhds (hsub hR))).restrictScalars ℝ
    have hbd_R : ∀ R ∈ closedComplexPolydisk R0 δ1, ‖fderiv ℝ f R‖ ≤ max K0 0 := by
      intro R hR
      have hfdC := hf.differentiableAt (hU.mem_nhds (hsub hR))
      have heq : fderiv ℝ f R = (fderiv ℂ f R).restrictScalars ℝ :=
        (hfdC.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [heq]
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) (fun v => ?_)
      simpa using (fderiv ℂ f R).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (hK0' R hR) (norm_nonneg v))
    exact hconv.norm_image_sub_le_of_norm_fderiv_le (fun R hR => hdiff_R R hR) hbd_R hR₂ hR₁
  · intro j R hR
    have h1 : ‖(Pi.single j (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; by_cases h : i = j <;> simp [h]
    calc ‖fderiv ℂ f R (Pi.single j 1)‖
        ≤ ‖fderiv ℂ f R‖ * ‖(Pi.single j (1 : ℂ) : Fin d → ℂ)‖ := (fderiv ℂ f R).le_opNorm _
      _ ≤ max K0 0 * 1 := by gcongr; exact hK0' R hR
      _ = max K0 0 := mul_one _
  · intro j R₁ hR₁ R₂ hR₂
    let g : (Fin d → ℂ) → ℂ := fun R => fderiv ℂ f R (Pi.single j 1)
    have h1 : ‖(Pi.single j (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; by_cases h : i = j <;> simp [h]
    have hdiff_R : ∀ R ∈ closedComplexPolydisk R0 δ1, DifferentiableAt ℝ g R := by
      intro R hR
      have hfd : DifferentiableAt ℂ (fderiv ℂ f) R :=
        (hcd1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsub hR))
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).differentiableAt.comp R hfd).restrictScalars ℝ
    have hbd_R : ∀ R ∈ closedComplexPolydisk R0 δ1, ‖fderiv ℝ g R‖ ≤ max K20 0 := by
      intro R hR
      have hfd : DifferentiableAt ℂ (fderiv ℂ f) R :=
        (hcd1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsub hR))
      have hcompC : HasFDerivAt g
          ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin d → ℂ)).comp (fderiv ℂ (fderiv ℂ f) R)) R := by
        change HasFDerivAt ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin d → ℂ)) ∘ fderiv ℂ f) _ R
        exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin d → ℂ)).hasFDerivAt.comp R hfd.hasFDerivAt
      have heq : fderiv ℝ g R =
          ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).comp (fderiv ℂ (fderiv ℂ f) R)).restrictScalars ℝ :=
        (hcompC.restrictScalars ℝ).fderiv
      rw [heq]
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) (fun v => ?_)
      have hstep : ‖(fderiv ℂ (fderiv ℂ f) R v) (Pi.single j 1)‖ ≤
          ‖fderiv ℂ (fderiv ℂ f) R v‖ * ‖(Pi.single j (1 : ℂ) : Fin d → ℂ)‖ :=
        (fderiv ℂ (fderiv ℂ f) R v).le_opNorm _
      have hstep2 : ‖fderiv ℂ (fderiv ℂ f) R v‖ ≤ ‖fderiv ℂ (fderiv ℂ f) R‖ * ‖v‖ :=
        (fderiv ℂ (fderiv ℂ f) R).le_opNorm v
      calc ‖(fderiv ℂ (fderiv ℂ f) R v) (Pi.single j 1)‖
          ≤ (‖fderiv ℂ (fderiv ℂ f) R‖ * ‖v‖) * 1 := by
            calc ‖(fderiv ℂ (fderiv ℂ f) R v) (Pi.single j 1)‖
                ≤ ‖fderiv ℂ (fderiv ℂ f) R v‖ * ‖(Pi.single j (1 : ℂ) : Fin d → ℂ)‖ := hstep
              _ ≤ (‖fderiv ℂ (fderiv ℂ f) R‖ * ‖v‖) * 1 := by gcongr
        _ ≤ max K20 0 * ‖v‖ := by rw [mul_one]; gcongr; exact hK20' R hR
    exact hconv.norm_image_sub_le_of_norm_fderiv_le (fun R hR => hdiff_R R hR) hbd_R hR₂ hR₁

/-! ### 2. Scaled difference derivative bound for two admissible profiles -/

/-- If two holomorphic functions `f₁, f₂` on `stripOne` satisfy `‖f₁ z - f₂ z‖ ≤ Δ` on `stripOne`,
then their scaled restrictions `z ↦ f_k(s z)` satisfy the Cauchy derivative difference bound
`‖deriv (f₁(s ·)) z - deriv (f₂(s ·)) z‖ ≤ s * Δ / r` on `stripHalf`. -/
lemma holo_stripOne_diff_scaled_deriv_bound {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ stripOne) (hf₂ : DifferentiableOn ℂ f₂ stripOne)
    {Δ s r : ℝ} (_hΔ : 0 ≤ Δ) (hdiff : ∀ z ∈ stripOne, ‖f₁ z - f₂ z‖ ≤ Δ)
    (hs : 0 < s) (hr : 0 < r) (hsr : s * (1 / 2 : ℝ) + r < 1) :
    (∀ z ∈ stripHalf, ‖f₁ ((s : ℂ) * z) - f₂ ((s : ℂ) * z)‖ ≤ Δ) ∧
    (∀ z ∈ stripHalf,
      ‖deriv (fun w => f₁ ((s : ℂ) * w)) z - deriv (fun w => f₂ ((s : ℂ) * w)) z‖ ≤
        s * Δ / r) := by
  have hmaps : ∀ z ∈ stripHalf, (s : ℂ) * z ∈ stripOne := by
    intro z hz
    show |((s : ℂ) * z).im| < 1
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_of_pos hs]
    have hz' : |z.im| < 1 / 2 := hz
    nlinarith
  refine ⟨fun z hz => hdiff _ (hmaps z hz), fun z hz => ?_⟩
  have hball : Metric.closedBall ((s : ℂ) * z) r ⊆ stripOne := by
    intro w hw
    show |w.im| < 1
    have hdist : ‖w - (s : ℂ) * z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have him : |w.im - ((s : ℂ) * z).im| ≤ r := (Complex.abs_im_le_norm _).trans hdist
    have hsz : |((s : ℂ) * z).im| < s * (1 / 2) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_pos hs]
      have hz' : |z.im| < 1 / 2 := hz
      nlinarith
    have htri : |w.im| ≤ |w.im - ((s : ℂ) * z).im| + |((s : ℂ) * z).im| := by
      calc |w.im| = |(w.im - ((s : ℂ) * z).im) + ((s : ℂ) * z).im| := by ring_nf
        _ ≤ |w.im - ((s : ℂ) * z).im| + |((s : ℂ) * z).im| := abs_add_le _ _
    linarith
  have hd_sub : DifferentiableOn ℂ (fun w => f₁ w - f₂ w) stripOne := hf₁.sub hf₂
  have hCauchy : ‖deriv (fun w => f₁ w - f₂ w) ((s : ℂ) * z)‖ ≤ Δ / r := by
    have hcderiv_eq : deriv (fun w => f₁ w - f₂ w) ((s : ℂ) * z) =
        Complex.cderiv r (fun w => f₁ w - f₂ w) ((s : ℂ) * z) :=
      (Complex.cderiv_eq_deriv isOpen_stripOne hd_sub hr hball).symm
    have havg := cderiv_eq_circleAvg (f := fun w => f₁ w - f₂ w) (z := (s : ℂ) * z) hr
    rw [hcderiv_eq, havg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * r)]
    have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(θ : ℂ) * Complex.I) *
          (f₁ ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
           f₂ ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤
        Δ * (2 * Real.pi) := by
      calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) *
                (f₁ ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
                 f₂ ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖
          ≤ Δ * |2 * Real.pi - 0| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro θ _
            have hmem : (s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
                Metric.closedBall ((s : ℂ) * z) r := by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            exact hdiff _ (hball hmem)
        _ = Δ * (2 * Real.pi) := by rw [sub_zero, abs_of_pos (by positivity)]
    calc (2 * Real.pi * r)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-(θ : ℂ) * Complex.I) *
              (f₁ ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
               f₂ ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖
        ≤ (2 * Real.pi * r)⁻¹ * (Δ * (2 * Real.pi)) := by gcongr
      _ = Δ / r := by field_simp [Real.pi_ne_zero, hr.ne']
  have h1 : DifferentiableAt ℂ f₁ ((s : ℂ) * z) :=
    hf₁.differentiableAt (isOpen_stripOne.mem_nhds (hmaps z hz))
  have h2 : DifferentiableAt ℂ f₂ ((s : ℂ) * z) :=
    hf₂.differentiableAt (isOpen_stripOne.mem_nhds (hmaps z hz))
  have hc1 : HasDerivAt (fun w => f₁ ((s : ℂ) * w)) (deriv f₁ ((s : ℂ) * z) * (s : ℂ)) z := by
    have hm : HasDerivAt (fun w => (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s : ℂ)
    exact h1.hasDerivAt.comp z hm
  have hc2 : HasDerivAt (fun w => f₂ ((s : ℂ) * w)) (deriv f₂ ((s : ℂ) * z) * (s : ℂ)) z := by
    have hm : HasDerivAt (fun w => (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s : ℂ)
    exact h2.hasDerivAt.comp z hm
  have hsub_d : deriv (fun w => f₁ w - f₂ w) ((s : ℂ) * z) =
      deriv f₁ ((s : ℂ) * z) - deriv f₂ ((s : ℂ) * z) :=
    (h1.hasDerivAt.sub h2.hasDerivAt).deriv
  rw [hc1.deriv, hc2.deriv, ← sub_mul, ← hsub_d, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  calc ‖deriv (fun w => f₁ w - f₂ w) ((s : ℂ) * z)‖ * s
      ≤ (Δ / r) * s := by gcongr
    _ = s * Δ / r := by ring

/-! ### 3. Universal `(TS_d)` solution perturbation FTC bootstrap -/

private lemma hasDerivAt_pi_fin {d : ℕ} {f : ℝ → Fin d → ℂ} {f' : Fin d → ℂ} {t : ℝ}
    (h : ∀ i : Fin d, HasDerivAt (fun u => f u i) (f' i) t) :
    HasDerivAt f f' t := by
  have hfd : HasFDerivAt (fun u i => f u i)
      (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i))) t :=
    hasFDerivAt_pi.mpr (fun i => (h i).hasFDerivAt)
  convert hfd.hasDerivAt using 1
  ext i; simp

private lemma integral_exp_alpha_mul {x : ℝ} (_hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..1, Real.exp (alphaWeight * (t * x)) * x ≤
      10 * Real.exp (alphaWeight * x) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Real.exp (alphaWeight * (u * x)) / alphaWeight)
          (Real.exp (alphaWeight * (t * x)) * x) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => alphaWeight * (u * x)) (alphaWeight * x) t := by
        have h2 : HasDerivAt (fun u : ℝ => u * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        simpa using h2.const_mul alphaWeight
      have h3 := (Real.hasDerivAt_exp (alphaWeight * (t * x))).comp t h1
      have h4 := h3.div_const alphaWeight
      have hfun : (fun u : ℝ => Real.exp (alphaWeight * (u * x)) / alphaWeight) =
          (fun u : ℝ => (Real.exp ∘ fun v => alphaWeight * (v * x)) u / alphaWeight) := rfl
      rw [hfun]
      convert h4 using 1
      field_simp [hα.ne']
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (alphaWeight * (t * x)) * x)
        MeasureTheory.volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.mul continuous_const))).mul
        continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [one_mul, zero_mul, mul_zero, Real.exp_zero]
    unfold alphaWeight
    have hexp : 0 < Real.exp ((1 / 10 : ℝ) * x) := Real.exp_pos _
    linarith

private lemma norm_sub_along_coord_const_k {d : ℕ} {R B : ℝ} (_hB : 0 ≤ B)
    {W : (Fin d → ℂ) → (Fin d → ℂ)}
    (hW_holo : ∀ m, DifferentiableOn ℂ (fun ξ => W ξ m) (stripD d))
    (k m j : Fin d) (_hmj : m ≠ j) (hjk : j ≠ k)
    (hder : ∀ ζ ∈ slabD d k R,
      ‖fderiv ℂ (fun η => W η m) ζ (Pi.single j 1)‖ ≤ B * Real.exp (alphaWeight * |(ζ k).re|))
    {ζ₀ : Fin d → ℂ} (hζ₀ : ζ₀ ∈ slabD d k R) {z : ℂ} (hz_strip : |z.im| < 1 / 2)
    (hz_re : |z.re| ≤ R) (hζ₀_j : ζ₀ j = 0) :
    ‖W (Function.update ζ₀ j z) m - W ζ₀ m‖ ≤
      B * Real.exp (alphaWeight * |(ζ₀ k).re|) * (R + 1 / 2) := by
  let γ : ℝ → Fin d → ℂ := fun t => Function.update ζ₀ j ((t : ℂ) * z)
  have hγ_slab : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ slabD d k R := by
    intro t ht
    refine ⟨fun i => ?_, fun i hik => ?_⟩
    · by_cases hi : i = j
      · subst hi
        simp only [γ, Function.update_self, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ht.1]
        have : t * |z.im| ≤ 1 * |z.im| := by gcongr; exact ht.2
        linarith
      · simp only [γ, Function.update_of_ne hi]; exact hζ₀.1 i
    · by_cases hi : i = j
      · subst hi
        simp only [γ, Function.update_self, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht.1]
        calc t * |z.re| ≤ 1 * R := by gcongr; exact ht.2
          _ = R := one_mul R
      · simp only [γ, Function.update_of_ne hi]; exact hζ₀.2 i hik
  have hγ_k : ∀ t : ℝ, γ t k = ζ₀ k := fun t => by simp [γ, Function.update_of_ne hjk.symm]
  have hU_open : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  let h : ℝ → ℂ := fun t => W (γ t) m
  let h' : ℝ → ℂ := fun t => fderiv ℂ (fun η => W η m) (γ t) (Pi.single j 1) * z
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hW_diff : DifferentiableAt ℂ (fun η => W η m) (γ t) :=
      (hW_holo m).differentiableAt (hU_open.mem_nhds (hγ_slab t ht).1)
    have hγ_deriv : HasDerivAt γ (Pi.single j z) t := by
      apply hasDerivAt_pi_fin
      intro i
      by_cases hi : i = j
      · subst hi
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) (1 * z) t :=
          Complex.ofRealCLM.hasDerivAt.mul_const z
        simpa [γ, Function.update_self] using h1
      · simpa [γ, Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const t (ζ₀ i)
    have hcomp := (hW_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_deriv
    have hfun : h = (fun η => W η m) ∘ γ := rfl
    rw [hfun]
    convert hcomp using 1
    have hlin : Pi.single j z = z • (Pi.single j (1 : ℂ) : Fin d → ℂ) := by
      ext i; by_cases hi : i = j <;> simp [hi]
    rw [hlin]
    change fderiv ℂ (fun η => W η m) (γ t) (Pi.single j 1) * z =
      fderiv ℂ (fun η => W η m) (γ t) (z • Pi.single j 1)
    rw [map_smul, smul_eq_mul]; ring
  have hcont_h' : ContinuousOn h' (Set.Icc 0 1) := by
    have hAn : AnalyticOnNhd ℂ (fun η => W η m) (stripD d) :=
      analyticOnNhd_of_differentiableOn_fin hU_open (hW_holo m)
    have hfd_cont : ContinuousOn (fderiv ℂ (fun η => W η m)) (stripD d) :=
      (hAn.contDiffOn hU_open.uniqueDiffOn : ContDiffOn ℂ 1 (fun η => W η m) (stripD d)).continuousOn_fderiv_of_isOpen
        hU_open (by norm_num)
    have hγ_cont : Continuous γ := continuous_pi (fun i => by
      by_cases hi : i = j
      · subst hi; simp only [γ, Function.update_self]
        exact Complex.continuous_ofReal.mul continuous_const
      · simp only [γ, Function.update_of_ne hi]; exact continuous_const)
    have h1 : ContinuousOn (fun t => fderiv ℂ (fun η => W η m) (γ t)) (Set.Icc 0 1) :=
      hfd_cont.comp hγ_cont.continuousOn (fun t ht => (hγ_slab t ht).1)
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).continuous.comp_continuousOn h1).mul
      continuousOn_const
  have hint : IntervalIntegrable h' MeasureTheory.volume 0 1 :=
    hcont_h'.intervalIntegrable_of_Icc (by norm_num)
  have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h1 : h 1 = W (Function.update ζ₀ j z) m := by simp [h, γ]
  have h0 : h 0 = W ζ₀ m := by
    simp only [h, γ, Complex.ofReal_zero, zero_mul]
    congr 1; ext i; by_cases hi : i = j <;> simp [hi, hζ₀_j]
  rw [← h1, ← h0, ← hftc]
  have hz_norm : ‖z‖ ≤ R + 1 / 2 := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖h' t‖ ≤ B * Real.exp (alphaWeight * |(ζ₀ k).re|) * (R + 1 / 2) := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hd := hder (γ t) (hγ_slab t ht')
    rw [hγ_k t] at hd
    rw [show ‖h' t‖ = ‖fderiv ℂ (fun η => W η m) (γ t) (Pi.single j 1)‖ * ‖z‖ from norm_mul _ _]
    gcongr
  calc ‖∫ t in (0 : ℝ)..1, h' t‖
      ≤ (B * Real.exp (alphaWeight * |(ζ₀ k).re|) * (R + 1 / 2)) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = B * Real.exp (alphaWeight * |(ζ₀ k).re|) * (R + 1 / 2) := by norm_num

private lemma norm_sub_along_coord_k {d : ℕ} {R B : ℝ} (hB : 0 ≤ B)
    {W : (Fin d → ℂ) → (Fin d → ℂ)}
    (hW_holo : ∀ m, DifferentiableOn ℂ (fun ξ => W ξ m) (stripD d))
    (k m : Fin d) (_hmk : m ≠ k)
    (hder : ∀ ζ ∈ slabD d k R,
      ‖fderiv ℂ (fun η => W η m) ζ (Pi.single k 1)‖ ≤ B * Real.exp (alphaWeight * |(ζ k).re|))
    {ζ₀ : Fin d → ℂ} (hζ₀ : ζ₀ ∈ slabD d k R) {z : ℂ} (hz_strip : |z.im| < 1 / 2)
    (hζ₀_k : ζ₀ k = 0) :
    ‖W (Function.update ζ₀ k z) m - W ζ₀ m‖ ≤
      11 * B * Real.exp (alphaWeight * |z.re|) := by
  have hU_open : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hAn : AnalyticOnNhd ℂ (fun η => W η m) (stripD d) :=
    analyticOnNhd_of_differentiableOn_fin hU_open (hW_holo m)
  have hfd_cont : ContinuousOn (fderiv ℂ (fun η => W η m)) (stripD d) :=
    (hAn.contDiffOn hU_open.uniqueDiffOn : ContDiffOn ℂ 1 (fun η => W η m) (stripD d)).continuousOn_fderiv_of_isOpen
      hU_open (by norm_num)
  let ζmid : Fin d → ℂ := Function.update ζ₀ k (z.re : ℂ)
  -- Step 1: 0 to (z.re : ℂ) along coordinate k
  have hstep1 : ‖W ζmid m - W ζ₀ m‖ ≤ 10 * B * Real.exp (alphaWeight * |z.re|) := by
    let γ : ℝ → Fin d → ℂ := fun t => Function.update ζ₀ k ((t * z.re : ℝ) : ℂ)
    have hγ_slab : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ slabD d k R := by
      intro t _
      refine ⟨fun i => ?_, fun i hik => ?_⟩
      · by_cases hi : i = k
        · subst hi; simp [γ, Function.update_self]
        · simp only [γ, Function.update_of_ne hi]; exact hζ₀.1 i
      · simp only [γ, Function.update_of_ne hik]; exact hζ₀.2 i hik
    let h : ℝ → ℂ := fun t => W (γ t) m
    let h' : ℝ → ℂ := fun t => fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1) * (z.re : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hW_diff : DifferentiableAt ℂ (fun η => W η m) (γ t) :=
        (hW_holo m).differentiableAt (hU_open.mem_nhds (hγ_slab t ht).1)
      have hγ_deriv : HasDerivAt γ (Pi.single k (z.re : ℂ)) t := by
        apply hasDerivAt_pi_fin
        intro i
        by_cases hi : i = k
        · subst hi
          have h1 : HasDerivAt (fun u : ℝ => ((u * z.re : ℝ) : ℂ)) (z.re : ℂ) t := by
            have h0 : HasDerivAt (fun u : ℝ => (u : ℂ) * (z.re : ℂ)) (1 * (z.re : ℂ)) t :=
              Complex.ofRealCLM.hasDerivAt.mul_const (z.re : ℂ)
            simpa [Complex.ofReal_mul] using h0
          simpa [γ, Function.update_self] using h1
        · simpa [γ, Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const t (ζ₀ i)
      have hcomp := (hW_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_deriv
      have hfun : h = (fun η => W η m) ∘ γ := rfl
      rw [hfun]
      convert hcomp using 1
      have hlin : Pi.single k (z.re : ℂ) = (z.re : ℂ) • (Pi.single k (1 : ℂ) : Fin d → ℂ) := by
        ext i; by_cases hi : i = k <;> simp [hi]
      rw [hlin]
      change fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1) * (z.re : ℂ) =
        fderiv ℂ (fun η => W η m) (γ t) ((z.re : ℂ) • Pi.single k 1)
      rw [map_smul, smul_eq_mul]; ring
    have hcont_h' : ContinuousOn h' (Set.Icc 0 1) := by
      have hγ_cont : Continuous γ := continuous_pi (fun i => by
        by_cases hi : i = k
        · subst hi; simp only [γ, Function.update_self]
          exact Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)
        · simp only [γ, Function.update_of_ne hi]; exact continuous_const)
      have h1 : ContinuousOn (fun t => fderiv ℂ (fun η => W η m) (γ t)) (Set.Icc 0 1) :=
        hfd_cont.comp hγ_cont.continuousOn (fun t ht => (hγ_slab t ht).1)
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).continuous.comp_continuousOn h1).mul
        continuousOn_const
    have hint : IntervalIntegrable h' MeasureTheory.volume 0 1 :=
      hcont_h'.intervalIntegrable_of_Icc (by norm_num)
    have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h1 : h 1 = W ζmid m := by simp [h, γ, ζmid]
    have h0 : h 0 = W ζ₀ m := by
      simp only [h, γ, zero_mul, Complex.ofReal_zero]
      congr 1; ext i; by_cases hi : i = k <;> simp [hi, hζ₀_k]
    rw [← h1, ← h0, ← hftc]
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖h' t‖ ≤ B * (Real.exp (alphaWeight * (t * |z.re|)) * |z.re|) := by
      intro t ht
      have hd := hder (γ t) (hγ_slab t ht)
      have hre : |(γ t k).re| = t * |z.re| := by
        simp [γ, Function.update_self, abs_mul, abs_of_nonneg ht.1]
      rw [hre] at hd
      rw [show ‖h' t‖ = ‖fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1)‖ * |z.re| by
        simp [h']]
      calc ‖fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1)‖ * |z.re|
          ≤ (B * Real.exp (alphaWeight * (t * |z.re|))) * |z.re| := by gcongr
        _ = B * (Real.exp (alphaWeight * (t * |z.re|)) * |z.re|) := by ring
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ => B * (Real.exp (alphaWeight * (t * |z.re|)) * |z.re|))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).mul
        continuous_const)).intervalIntegrable 0 1
    calc ‖∫ t in (0 : ℝ)..1, h' t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖h' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, B * (Real.exp (alphaWeight * (t * |z.re|)) * |z.re|) :=
          intervalIntegral.integral_mono_on (by norm_num) hint.norm hint_rhs hbound
      _ = B * ∫ t in (0 : ℝ)..1, Real.exp (alphaWeight * (t * |z.re|)) * |z.re| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ B * (10 * Real.exp (alphaWeight * |z.re|)) := by
          gcongr; exact integral_exp_alpha_mul (abs_nonneg _)
      _ = 10 * B * Real.exp (alphaWeight * |z.re|) := by ring
  -- Step 2: (z.re : ℂ) to z along coordinate k (vertical segment of length < 1/2)
  have hstep2 : ‖W (Function.update ζ₀ k z) m - W ζmid m‖ ≤
      (1 / 2 : ℝ) * B * Real.exp (alphaWeight * |z.re|) := by
    let γ : ℝ → Fin d → ℂ := fun t => Function.update ζ₀ k ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I)
    have hγ_slab : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ slabD d k R := by
      intro t ht
      refine ⟨fun i => ?_, fun i hik => ?_⟩
      · by_cases hi : i = k
        · subst hi
          simp only [γ, Function.update_self, Complex.add_im, Complex.ofReal_im, zero_add,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
            Complex.ofReal_re, abs_mul, abs_of_nonneg ht.1]
          have : t * |z.im| ≤ 1 * |z.im| := by gcongr; exact ht.2
          linarith
        · simp only [γ, Function.update_of_ne hi]; exact hζ₀.1 i
      · simp only [γ, Function.update_of_ne hik]; exact hζ₀.2 i hik
    let h : ℝ → ℂ := fun t => W (γ t) m
    let h' : ℝ → ℂ := fun t =>
      fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1) * ((z.im : ℂ) * Complex.I)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hW_diff : DifferentiableAt ℂ (fun η => W η m) (γ t) :=
        (hW_holo m).differentiableAt (hU_open.mem_nhds (hγ_slab t ht).1)
      have hγ_deriv : HasDerivAt γ (Pi.single k ((z.im : ℂ) * Complex.I)) t := by
        apply hasDerivAt_pi_fin
        intro i
        by_cases hi : i = k
        · subst hi
          have h1 : HasDerivAt (fun u : ℝ => ((u * z.im : ℝ) : ℂ) * Complex.I)
              ((z.im : ℂ) * Complex.I) t := by
            have h0 : HasDerivAt (fun u : ℝ => ((u * z.im : ℝ) : ℂ)) (z.im : ℂ) t := by
              have h0' : HasDerivAt (fun u : ℝ => (u : ℂ) * (z.im : ℂ)) (1 * (z.im : ℂ)) t :=
                Complex.ofRealCLM.hasDerivAt.mul_const (z.im : ℂ)
              simpa [Complex.ofReal_mul] using h0'
            exact h0.mul_const Complex.I
          simpa [γ, Function.update_self] using h1.const_add (z.re : ℂ)
        · simpa [γ, Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const t (ζ₀ i)
      have hcomp := (hW_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_deriv
      have hfun : h = (fun η => W η m) ∘ γ := rfl
      rw [hfun]
      convert hcomp using 1
      have hlin : Pi.single k ((z.im : ℂ) * Complex.I) =
          ((z.im : ℂ) * Complex.I) • (Pi.single k (1 : ℂ) : Fin d → ℂ) := by
        ext i; by_cases hi : i = k <;> simp [hi]
      rw [hlin]
      change fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1) * ((z.im : ℂ) * Complex.I) =
        fderiv ℂ (fun η => W η m) (γ t) (((z.im : ℂ) * Complex.I) • Pi.single k 1)
      rw [map_smul, smul_eq_mul]; ring
    have hcont_h' : ContinuousOn h' (Set.Icc 0 1) := by
      have hγ_cont : Continuous γ := continuous_pi (fun i => by
        by_cases hi : i = k
        · subst hi; simp only [γ, Function.update_self]
          exact continuous_const.add
            ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
        · simp only [γ, Function.update_of_ne hi]; exact continuous_const)
      have h1 : ContinuousOn (fun t => fderiv ℂ (fun η => W η m) (γ t)) (Set.Icc 0 1) :=
        hfd_cont.comp hγ_cont.continuousOn (fun t ht => (hγ_slab t ht).1)
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).continuous.comp_continuousOn h1).mul
        continuousOn_const
    have hint : IntervalIntegrable h' MeasureTheory.volume 0 1 :=
      hcont_h'.intervalIntegrable_of_Icc (by norm_num)
    have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h1 : h 1 = W (Function.update ζ₀ k z) m := by
      simp only [h, γ, one_mul]; congr 1; ext i
      by_cases hi : i = k
      · subst hi; simp [Function.update_self, Complex.re_add_im]
      · simp [Function.update_of_ne hi]
    have h0 : h 0 = W ζmid m := by simp [h, γ, ζmid]
    rw [← h1, ← h0, ← hftc]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖h' t‖ ≤ (1 / 2 : ℝ) * B * Real.exp (alphaWeight * |z.re|) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hd := hder (γ t) (hγ_slab t ht')
      have hre : (γ t k).re = z.re := by simp [γ, Function.update_self]
      rw [hre] at hd
      rw [show ‖h' t‖ = ‖fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1)‖ * |z.im| by
        simp [h', Complex.norm_I]]
      have hstep : ‖fderiv ℂ (fun η => W η m) (γ t) (Pi.single k 1)‖ * |z.im| ≤
          (B * Real.exp (alphaWeight * |z.re|)) * (1 / 2) :=
        mul_le_mul hd hz_strip.le (abs_nonneg _) (mul_nonneg hB (Real.exp_pos _).le)
      linarith
    calc ‖∫ t in (0 : ℝ)..1, h' t‖
        ≤ ((1 / 2 : ℝ) * B * Real.exp (alphaWeight * |z.re|)) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = (1 / 2 : ℝ) * B * Real.exp (alphaWeight * |z.re|) := by norm_num
  calc ‖W (Function.update ζ₀ k z) m - W ζ₀ m‖
      = ‖(W (Function.update ζ₀ k z) m - W ζmid m) + (W ζmid m - W ζ₀ m)‖ := by ring_nf
    _ ≤ ‖W (Function.update ζ₀ k z) m - W ζmid m‖ + ‖W ζmid m - W ζ₀ m‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * B * Real.exp (alphaWeight * |z.re|) +
          10 * B * Real.exp (alphaWeight * |z.re|) := add_le_add hstep2 hstep1
    _ ≤ 11 * B * Real.exp (alphaWeight * |z.re|) := by
        have : 0 ≤ B * Real.exp (alphaWeight * |z.re|) := mul_nonneg hB (Real.exp_pos _).le
        linarith

/-- Universal perturbation stability bound for two `(TS_d)` solutions `S₁, S₂` with identical
axis data on `S_{1/2}` and coefficient differences bounded by `(η_Γ, η_c)`. -/
theorem ts_solution_perturbation_bound {d : ℕ} (hd : 2 ≤ d)
    {C0 ε R η_Γ η_c M_S : ℝ}
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hηΓ : 0 ≤ η_Γ) (hηc : 0 ≤ η_c) (hMS : 0 ≤ M_S)
    {sys₁ sys₂ : CompatibleTS d C0 ε}
    {S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ)}
    (hS₁ : IsTSSolution sys₁ S₁) (hS₂ : IsTSSolution sys₂ S₂)
    (hax : ∀ m : Fin d, ∀ z ∈ stripHalf, S₁ (Pi.single m z) m = S₂ (Pi.single m z) m)
    (k : Fin d)
    (hM1 : ∃ M1 : ℝ, ∀ ξ ∈ slabD d k R, ∀ m : Fin d,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖S₁ ξ m‖ ≤ M1)
    (hM2 : ∀ ξ ∈ slabD d k R, ∀ m : Fin d,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖S₂ ξ m‖ ≤ M_S)
    (hΔΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ η_Γ)
    (hΔc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ η_c)
    (hsmall : 3 * C0 * ε * (((d : ℝ) - 1) * (R + 1 / 2) + 11) ≤ 1 / 2) :
    ∀ ξ ∈ slabD d k R, ∀ m : Fin d,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖S₁ ξ m - S₂ ξ m‖ ≤
        2 * (((d : ℝ) - 1) * (R + 1 / 2) + 11) * (3 * η_Γ + C0 * ε * η_c) * M_S := by
  let W : (Fin d → ℂ) → (Fin d → ℂ) := fun ξ m => S₁ ξ m - S₂ ξ m
  have hW_holo : ∀ m, DifferentiableOn ℂ (fun ξ => W ξ m) (stripD d) := fun m =>
    (hS₁.1 m).sub (hS₂.1 m)
  let vals : Set ℝ := {r | ∃ ξ ∈ slabD d k R, ∃ m : Fin d,
    r = Real.exp (-alphaWeight * |(ξ k).re|) * ‖W ξ m‖}
  have h0_slab : (0 : Fin d → ℂ) ∈ slabD d k R :=
    ⟨fun _ => by simp, fun _ _ => by simpa using hR⟩
  have hvals_ne : vals.Nonempty :=
    ⟨Real.exp (-alphaWeight * |((0 : Fin d → ℂ) k).re|) * ‖W 0 k‖, 0, h0_slab, k, rfl⟩
  obtain ⟨M1, hM1⟩ := hM1
  have hvals_bdd : BddAbove vals := by
    refine ⟨M1 + M_S, ?_⟩
    rintro r ⟨ξ, hξ, m, rfl⟩
    have h1 := hM1 ξ hξ m
    have h2 := hM2 ξ hξ m
    have hexp : 0 ≤ Real.exp (-alphaWeight * |(ξ k).re|) := (Real.exp_pos _).le
    calc Real.exp (-alphaWeight * |(ξ k).re|) * ‖S₁ ξ m - S₂ ξ m‖
        ≤ Real.exp (-alphaWeight * |(ξ k).re|) * (‖S₁ ξ m‖ + ‖S₂ ξ m‖) := by
          gcongr; exact norm_sub_le _ _
      _ = Real.exp (-alphaWeight * |(ξ k).re|) * ‖S₁ ξ m‖ +
            Real.exp (-alphaWeight * |(ξ k).re|) * ‖S₂ ξ m‖ := mul_add _ _ _
      _ ≤ M1 + M_S := add_le_add h1 h2
  let N_W : ℝ := sSup vals
  have hNW_bound : ∀ ξ ∈ slabD d k R, ∀ m : Fin d,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖W ξ m‖ ≤ N_W := fun ξ hξ m =>
    le_csSup hvals_bdd ⟨ξ, hξ, m, rfl⟩
  have hNW_nonneg : 0 ≤ N_W :=
    le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hNW_bound 0 h0_slab k)
  let B : ℝ := 3 * C0 * ε * N_W + (3 * η_Γ + C0 * ε * η_c) * M_S
  have hB_nonneg : 0 ≤ B := by positivity
  have hU_open : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hW_der : ∀ m j, m ≠ j → ∀ ζ ∈ slabD d k R,
      ‖fderiv ℂ (fun η => W η m) ζ (Pi.single j 1)‖ ≤ B * Real.exp (alphaWeight * |(ζ k).re|) := by
    intro m j hmj ζ hζ
    have hd1 : DifferentiableAt ℂ (fun η => S₁ η m) ζ :=
      (hS₁.1 m).differentiableAt (hU_open.mem_nhds hζ.1)
    have hd2 : DifferentiableAt ℂ (fun η => S₂ η m) ζ :=
      (hS₂.1 m).differentiableAt (hU_open.mem_nhds hζ.1)
    have hfd : fderiv ℂ (fun η => W η m) ζ (Pi.single j 1) =
        fderiv ℂ (fun η => S₁ η m) ζ (Pi.single j 1) -
        fderiv ℂ (fun η => S₂ η m) ζ (Pi.single j 1) := by
      have hsub := (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
      exact congrArg (fun L => L (Pi.single j 1)) hsub
    rw [hfd, hS₁.2 m j hmj ζ hζ.1, hS₂.2 m j hmj ζ hζ.1]
    have halg :
        sys₁.Γcoef m j ζ * (S₁ ζ j - sys₁.cCoef m j ζ * S₁ ζ m) -
        sys₂.Γcoef m j ζ * (S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m) =
        sys₁.Γcoef m j ζ * (W ζ j - sys₁.cCoef m j ζ * W ζ m) +
        (sys₁.Γcoef m j ζ - sys₂.Γcoef m j ζ) * (S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m) -
        sys₁.Γcoef m j ζ * (sys₁.cCoef m j ζ - sys₂.cCoef m j ζ) * S₂ ζ m := by
      simp only [W]; ring
    rw [halg]
    have hpos : 0 < Real.exp (alphaWeight * |(ζ k).re|) := Real.exp_pos _
    have hcancel : ∀ x : ℝ, Real.exp (-alphaWeight * |(ζ k).re|) * x ≤ N_W →
        x ≤ N_W * Real.exp (alphaWeight * |(ζ k).re|) := by
      intro x hx
      have hmul := mul_le_mul_of_nonneg_right hx hpos.le
      rw [mul_right_comm, ← Real.exp_add] at hmul
      simpa [neg_mul] using hmul
    have hcancel2 : ∀ x : ℝ, Real.exp (-alphaWeight * |(ζ k).re|) * x ≤ M_S →
        x ≤ M_S * Real.exp (alphaWeight * |(ζ k).re|) := by
      intro x hx
      have hmul := mul_le_mul_of_nonneg_right hx hpos.le
      rw [mul_right_comm, ← Real.exp_add] at hmul
      simpa [neg_mul] using hmul
    have hWj : ‖W ζ j‖ ≤ N_W * Real.exp (alphaWeight * |(ζ k).re|) := hcancel _ (hNW_bound ζ hζ j)
    have hWm : ‖W ζ m‖ ≤ N_W * Real.exp (alphaWeight * |(ζ k).re|) := hcancel _ (hNW_bound ζ hζ m)
    have hS2j : ‖S₂ ζ j‖ ≤ M_S * Real.exp (alphaWeight * |(ζ k).re|) := hcancel2 _ (hM2 ζ hζ j)
    have hS2m : ‖S₂ ζ m‖ ≤ M_S * Real.exp (alphaWeight * |(ζ k).re|) := hcancel2 _ (hM2 ζ hζ m)
    have hΓ1 := sys₁.bound_Γ m j hmj ζ hζ.1
    have hc1 := sys₁.bound_c m j hmj ζ hζ.1
    have hc2 := sys₂.bound_c m j hmj ζ hζ.1
    have hdΓ := hΔΓ m j hmj ζ hζ.1
    have hdc := hΔc m j hmj ζ hζ.1
    have ht1 : ‖sys₁.Γcoef m j ζ * (W ζ j - sys₁.cCoef m j ζ * W ζ m)‖ ≤
        3 * C0 * ε * N_W * Real.exp (alphaWeight * |(ζ k).re|) := by
      rw [norm_mul]
      have hsub : ‖W ζ j - sys₁.cCoef m j ζ * W ζ m‖ ≤
          3 * N_W * Real.exp (alphaWeight * |(ζ k).re|) := by
        calc ‖W ζ j - sys₁.cCoef m j ζ * W ζ m‖
            ≤ ‖W ζ j‖ + ‖sys₁.cCoef m j ζ‖ * ‖W ζ m‖ := by
              simpa [norm_mul] using norm_sub_le (W ζ j) (sys₁.cCoef m j ζ * W ζ m)
          _ ≤ N_W * Real.exp (alphaWeight * |(ζ k).re|) +
                2 * (N_W * Real.exp (alphaWeight * |(ζ k).re|)) := by gcongr
          _ = 3 * N_W * Real.exp (alphaWeight * |(ζ k).re|) := by ring
      calc ‖sys₁.Γcoef m j ζ‖ * ‖W ζ j - sys₁.cCoef m j ζ * W ζ m‖
          ≤ (C0 * ε) * (3 * N_W * Real.exp (alphaWeight * |(ζ k).re|)) := by gcongr
        _ = 3 * C0 * ε * N_W * Real.exp (alphaWeight * |(ζ k).re|) := by ring
    have ht2 : ‖(sys₁.Γcoef m j ζ - sys₂.Γcoef m j ζ) * (S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m)‖ ≤
        3 * η_Γ * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by
      rw [norm_mul]
      have hsub : ‖S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m‖ ≤
          3 * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by
        calc ‖S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m‖
            ≤ ‖S₂ ζ j‖ + ‖sys₂.cCoef m j ζ‖ * ‖S₂ ζ m‖ := by
              simpa [norm_mul] using norm_sub_le (S₂ ζ j) (sys₂.cCoef m j ζ * S₂ ζ m)
          _ ≤ M_S * Real.exp (alphaWeight * |(ζ k).re|) +
                2 * (M_S * Real.exp (alphaWeight * |(ζ k).re|)) := by gcongr
          _ = 3 * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by ring
      calc ‖sys₁.Γcoef m j ζ - sys₂.Γcoef m j ζ‖ * ‖S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m‖
          ≤ η_Γ * (3 * M_S * Real.exp (alphaWeight * |(ζ k).re|)) := by gcongr
        _ = 3 * η_Γ * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by ring
    have ht3 : ‖sys₁.Γcoef m j ζ * (sys₁.cCoef m j ζ - sys₂.cCoef m j ζ) * S₂ ζ m‖ ≤
        C0 * ε * η_c * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by
      rw [norm_mul, norm_mul]
      calc ‖sys₁.Γcoef m j ζ‖ * ‖sys₁.cCoef m j ζ - sys₂.cCoef m j ζ‖ * ‖S₂ ζ m‖
          ≤ (C0 * ε) * η_c * (M_S * Real.exp (alphaWeight * |(ζ k).re|)) := by gcongr
        _ = C0 * ε * η_c * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by ring
    calc ‖sys₁.Γcoef m j ζ * (W ζ j - sys₁.cCoef m j ζ * W ζ m) +
            (sys₁.Γcoef m j ζ - sys₂.Γcoef m j ζ) * (S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m) -
            sys₁.Γcoef m j ζ * (sys₁.cCoef m j ζ - sys₂.cCoef m j ζ) * S₂ ζ m‖
        ≤ ‖sys₁.Γcoef m j ζ * (W ζ j - sys₁.cCoef m j ζ * W ζ m) +
            (sys₁.Γcoef m j ζ - sys₂.Γcoef m j ζ) * (S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m)‖ +
          ‖sys₁.Γcoef m j ζ * (sys₁.cCoef m j ζ - sys₂.cCoef m j ζ) * S₂ ζ m‖ := norm_sub_le _ _
      _ ≤ (‖sys₁.Γcoef m j ζ * (W ζ j - sys₁.cCoef m j ζ * W ζ m)‖ +
            ‖(sys₁.Γcoef m j ζ - sys₂.Γcoef m j ζ) * (S₂ ζ j - sys₂.cCoef m j ζ * S₂ ζ m)‖) +
          ‖sys₁.Γcoef m j ζ * (sys₁.cCoef m j ζ - sys₂.cCoef m j ζ) * S₂ ζ m‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (3 * C0 * ε * N_W * Real.exp (alphaWeight * |(ζ k).re|) +
            3 * η_Γ * M_S * Real.exp (alphaWeight * |(ζ k).re|)) +
          C0 * ε * η_c * M_S * Real.exp (alphaWeight * |(ζ k).re|) := by linarith
      _ = B * Real.exp (alphaWeight * |(ζ k).re|) := by simp only [B]; ring
  have hfold : ∀ (ξ : Fin d → ℂ) (hξ : ξ ∈ slabD d k R) (m : Fin d)
      (s : Finset (Fin d)) (hm : m ∉ s) (hk : k ∉ s),
      let base : Fin d → ℂ := Pi.single m (ξ m)
      let pt (t : Finset (Fin d)) : Fin d → ℂ := fun i => if i ∈ t then ξ i else base i
      ‖W (pt s) m - W base m‖ ≤ (s.card : ℝ) * (B * Real.exp (alphaWeight * |(base k).re|) * (R + 1 / 2)) := by
    intro ξ hξ m s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a t hat ih =>
      intro hm hk
      have hma : m ≠ a := fun h => hm (h ▸ Finset.mem_insert_self a t)
      have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a t)
      have hmt : m ∉ t := fun h => hm (Finset.mem_insert_of_mem h)
      have hkt : k ∉ t := fun h => hk (Finset.mem_insert_of_mem h)
      have hih := ih hmt hkt
      let base : Fin d → ℂ := Pi.single m (ξ m)
      let p_t : Fin d → ℂ := fun i => if i ∈ t then ξ i else base i
      let p_at : Fin d → ℂ := fun i => if i ∈ insert a t then ξ i else base i
      have hp_eq : p_at = Function.update p_t a (ξ a) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [p_at, Function.update_self]
        · simp [p_at, p_t, hia]
      have hp_t_a : p_t a = 0 := by
        simp [p_t, hat, base, Pi.single_eq_of_ne hma.symm]
      have hp_t_k : p_t k = base k := by simp [p_t, hkt]
      have hp_t_slab : p_t ∈ slabD d k R := by
        refine ⟨fun i => ?_, fun i hik => ?_⟩
        · by_cases hi : i ∈ t
          · have : p_t i = ξ i := by dsimp only [p_t]; exact ite_eq_left_iff.mpr (fun h => absurd hi h)
            rw [this]; exact hξ.1 i
          · by_cases him : i = m
            · subst him
              have : p_t i = ξ i := by dsimp only [p_t, base]; rw [ite_eq_right_iff.mpr (fun h => absurd h hi), Pi.single_eq_same]
              rw [this]; exact hξ.1 i
            · simp [p_t, hi, base, Pi.single_eq_of_ne him]
        · by_cases hi : i ∈ t
          · have : p_t i = ξ i := by dsimp only [p_t]; exact ite_eq_left_iff.mpr (fun h => absurd hi h)
            rw [this]; exact hξ.2 i hik
          · by_cases him : i = m
            · subst him
              have : p_t i = ξ i := by dsimp only [p_t, base]; rw [ite_eq_right_iff.mpr (fun h => absurd h hi), Pi.single_eq_same]
              rw [this]; exact hξ.2 i hik
            · simp [p_t, hi, base, Pi.single_eq_of_ne him]; exact hR
      have hstep := norm_sub_along_coord_const_k hB_nonneg hW_holo k m a hma hka.symm
        (hW_der m a hma) hp_t_slab (hξ.1 a) (hξ.2 a hka.symm) hp_t_a
      rw [hp_t_k, ← hp_eq] at hstep
      dsimp only
      rw [Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc ‖W p_at m - W base m‖
          = ‖(W p_at m - W p_t m) + (W p_t m - W base m)‖ := by ring_nf
        _ ≤ ‖W p_at m - W p_t m‖ + ‖W p_t m - W base m‖ := norm_add_le _ _
        _ ≤ B * Real.exp (alphaWeight * |(base k).re|) * (R + 1 / 2) +
              (t.card : ℝ) * (B * Real.exp (alphaWeight * |(base k).re|) * (R + 1 / 2)) :=
            add_le_add hstep hih
        _ = (t.card : ℝ) * (B * Real.exp (alphaWeight * |(base k).re|) * (R + 1 / 2)) +
              B * Real.exp (alphaWeight * |(base k).re|) * (R + 1 / 2) := by ring
  have hmain : ∀ ξ ∈ slabD d k R, ∀ m : Fin d,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖W ξ m‖ ≤
        (((d : ℝ) - 1) * (R + 1 / 2) + 11) * B := by
    intro ξ hξ m
    have hbase0 : W (Pi.single m (ξ m)) m = 0 := sub_eq_zero.mpr (hax m (ξ m) (hξ.1 m))
    by_cases hmk : m = k
    · subst hmk
      let s : Finset (Fin d) := Finset.univ.erase m
      have hcard : (s.card : ℝ) = (d : ℝ) - 1 := by
        have hc : s.card = d - 1 := by simp [s]
        rw [hc, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hpt : (fun i : Fin d => if i ∈ s then ξ i else (Pi.single m (ξ m) : Fin d → ℂ) i) = ξ := by
        ext i; by_cases hi : i = m <;> simp [s, hi]
      have hf := hfold ξ hξ m s (Finset.notMem_erase m _) (Finset.notMem_erase m _)
      simp only [hpt, hbase0, sub_zero, Pi.single_eq_same, hcard] at hf
      have hpos := Real.exp_pos (-alphaWeight * |(ξ m).re|)
      have hmul := mul_le_mul_of_nonneg_left hf hpos.le
      have hcancel : Real.exp (-alphaWeight * |(ξ m).re|) *
          (((d : ℝ) - 1) * (B * Real.exp (alphaWeight * |(ξ m).re|) * (R + 1 / 2))) =
          ((d : ℝ) - 1) * (R + 1 / 2) * B := by
        have hex : Real.exp (-alphaWeight * |(ξ m).re|) * Real.exp (alphaWeight * |(ξ m).re|) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-alphaWeight * |(ξ m).re|) *
              (((d : ℝ) - 1) * (B * Real.exp (alphaWeight * |(ξ m).re|) * (R + 1 / 2)))
            = ((d : ℝ) - 1) * (R + 1 / 2) * B *
                (Real.exp (-alphaWeight * |(ξ m).re|) * Real.exp (alphaWeight * |(ξ m).re|)) := by ring
          _ = ((d : ℝ) - 1) * (R + 1 / 2) * B := by rw [hex, mul_one]
      rw [hcancel] at hmul
      linarith
    · let s : Finset (Fin d) := (Finset.univ.erase m).erase k
      have hcard_le : (s.card : ℝ) ≤ (d : ℝ) - 1 := by
        have hc : s.card ≤ d - 1 := by
          calc s.card ≤ (Finset.univ.erase m).card := Finset.card_le_card (Finset.erase_subset _ _)
            _ = d - 1 := by simp
        have h1 : 1 ≤ d := by omega
        calc (s.card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc
          _ = (d : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
      have hmt : m ∉ s := fun h => (Finset.notMem_erase m _) (Finset.mem_of_mem_erase h)
      have hkt : k ∉ s := Finset.notMem_erase k _
      have hf := hfold ξ hξ m s hmt hkt
      let p_s : Fin d → ℂ := fun i => if i ∈ s then ξ i else (Pi.single m (ξ m) : Fin d → ℂ) i
      have hbase_k : (Pi.single m (ξ m) : Fin d → ℂ) k = 0 := by simp [Ne.symm hmk]
      have hp_s_k : p_s k = 0 := by simp [p_s, hkt, hbase_k]
      have hp_s_upd : Function.update p_s k (ξ k) = ξ := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [Function.update_self]
        · by_cases him : i = m
          · subst him; simp [Function.update_of_ne hik, p_s, hmt]
          · simp [p_s, s, hik, him]
      have hp_s_slab : p_s ∈ slabD d k R := by
        refine ⟨fun i => ?_, fun i hik => ?_⟩
        · by_cases hi : i ∈ s
          · have : p_s i = ξ i := by dsimp only [p_s]; exact ite_eq_left_iff.mpr (fun h => absurd hi h)
            rw [this]; exact hξ.1 i
          · by_cases him : i = m
            · subst him
              have : p_s i = ξ i := by dsimp only [p_s]; rw [ite_eq_right_iff.mpr (fun h => absurd h hi), Pi.single_eq_same]
              rw [this]; exact hξ.1 i
            · simp [p_s, hi, Pi.single_eq_of_ne him]
        · by_cases hi : i ∈ s
          · have : p_s i = ξ i := by dsimp only [p_s]; exact ite_eq_left_iff.mpr (fun h => absurd hi h)
            rw [this]; exact hξ.2 i hik
          · by_cases him : i = m
            · subst him
              have : p_s i = ξ i := by dsimp only [p_s]; rw [ite_eq_right_iff.mpr (fun h => absurd h hi), Pi.single_eq_same]
              rw [this]; exact hξ.2 i hik
            · simp [p_s, hi, Pi.single_eq_of_ne him]; exact hR
      have hkstep := norm_sub_along_coord_k hB_nonneg hW_holo k m hmk
        (hW_der m k hmk) hp_s_slab (hξ.1 k) hp_s_k
      rw [hp_s_upd] at hkstep
      simp only [hbase0, sub_zero, hbase_k, Complex.zero_re, abs_zero, mul_zero,
        Real.exp_zero, mul_one] at hf
      have h1_le_exp : (1 : ℝ) ≤ Real.exp (alphaWeight * |(ξ k).re|) := by
        rw [Real.one_le_exp_iff]; unfold alphaWeight; positivity
      have hW_norm : ‖W ξ m‖ ≤ (((d : ℝ) - 1) * (R + 1 / 2) + 11) * B *
          Real.exp (alphaWeight * |(ξ k).re|) := by
        calc ‖W ξ m‖ = ‖(W ξ m - W p_s m) + W p_s m‖ := by ring_nf
          _ ≤ ‖W ξ m - W p_s m‖ + ‖W p_s m‖ := norm_add_le _ _
          _ ≤ 11 * B * Real.exp (alphaWeight * |(ξ k).re|) +
                (s.card : ℝ) * (B * (R + 1 / 2)) := add_le_add hkstep hf
          _ ≤ 11 * B * Real.exp (alphaWeight * |(ξ k).re|) +
                ((d : ℝ) - 1) * (B * (R + 1 / 2)) * Real.exp (alphaWeight * |(ξ k).re|) := by
              have hnonneg : 0 ≤ B * (R + 1 / 2) := by positivity
              have hstep_a : (s.card : ℝ) * (B * (R + 1 / 2)) ≤ ((d : ℝ) - 1) * (B * (R + 1 / 2)) :=
                mul_le_mul_of_nonneg_right hcard_le hnonneg
              have hstep_b : ((d : ℝ) - 1) * (B * (R + 1 / 2)) ≤
                  ((d : ℝ) - 1) * (B * (R + 1 / 2)) * Real.exp (alphaWeight * |(ξ k).re|) := by
                have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
                  linarith
                exact le_mul_of_one_le_right (mul_nonneg hd1 hnonneg) h1_le_exp
              linarith
          _ = (((d : ℝ) - 1) * (R + 1 / 2) + 11) * B * Real.exp (alphaWeight * |(ξ k).re|) := by ring
      have hpos := Real.exp_pos (-alphaWeight * |(ξ k).re|)
      have hmul := mul_le_mul_of_nonneg_left hW_norm hpos.le
      have hex : Real.exp (-alphaWeight * |(ξ k).re|) * Real.exp (alphaWeight * |(ξ k).re|) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-alphaWeight * |(ξ k).re|) * ‖W ξ m‖
          ≤ Real.exp (-alphaWeight * |(ξ k).re|) *
              ((((d : ℝ) - 1) * (R + 1 / 2) + 11) * B * Real.exp (alphaWeight * |(ξ k).re|)) := hmul
        _ = (((d : ℝ) - 1) * (R + 1 / 2) + 11) * B *
              (Real.exp (-alphaWeight * |(ξ k).re|) * Real.exp (alphaWeight * |(ξ k).re|)) := by ring
        _ = (((d : ℝ) - 1) * (R + 1 / 2) + 11) * B := by rw [hex, mul_one]
  have hNW_le : N_W ≤ (((d : ℝ) - 1) * (R + 1 / 2) + 11) * B := by
    apply csSup_le hvals_ne
    rintro r ⟨ξ, hξ, m, rfl⟩
    exact hmain ξ hξ m
  have hhalf : (((d : ℝ) - 1) * (R + 1 / 2) + 11) * (3 * C0 * ε * N_W) ≤ (1 / 2 : ℝ) * N_W := by
    calc (((d : ℝ) - 1) * (R + 1 / 2) + 11) * (3 * C0 * ε * N_W)
        = (3 * C0 * ε * (((d : ℝ) - 1) * (R + 1 / 2) + 11)) * N_W := by ring
      _ ≤ (1 / 2 : ℝ) * N_W := mul_le_mul_of_nonneg_right hsmall hNW_nonneg
  have hNW_final : N_W ≤
      2 * (((d : ℝ) - 1) * (R + 1 / 2) + 11) * (3 * η_Γ + C0 * ε * η_c) * M_S := by
    have h1 : N_W ≤ (((d : ℝ) - 1) * (R + 1 / 2) + 11) * (3 * C0 * ε * N_W) +
        (((d : ℝ) - 1) * (R + 1 / 2) + 11) * ((3 * η_Γ + C0 * ε * η_c) * M_S) := by
      simpa [B, mul_add] using hNW_le
    linarith
  intro ξ hξ m
  exact (hNW_bound ξ hξ m).trans hNW_final

end BKFTorus.Proofs
