module

/-
BKFTorus/Proofs/QuasiperiodicityCore.lean — Shared strip bounds, Schwarz reflection, multivariable
complex-analyticity (`DifferentiableOn ℂ → AnalyticOnNhd ℂ`), `(TS_d)` symmetries, piecewise-axis
bounds, 2D Darboux slice bound, and 2-component Banach fixed-point engine.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import BKFTorus.Proofs.StripDifferenceInverse
public import BKFTorus.Proofs.HoloVolterraCore
public import BKFTorus.Proofs.VolterraLift
public import BKFTorus.Proofs.TsarevCompatibility
public import BKFTorus.Proofs.NormalForms
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

namespace BKFTorus.Proofs

open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 1. Shared strip bounds, Schwarz reflection, `(TS_d)` symmetries, piecewise-axis bounds, and coupled contractions -/

lemma isOpen_stripOne : IsOpen stripOne :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma convex_stripOne : Convex ℝ stripOne := by
  intro x hx y hy a b ha hb hab
  change |x.im| < 1 at hx
  change |y.im| < 1 at hy
  change |(a • x + b • y).im| < 1
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.real_smul]
  rw [him]
  calc |a * x.im + b * y.im|
      ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * 1 + b * 1 := by
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · rcases hb.eq_or_lt with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; linarith
          · nlinarith
    _ = 1 := by linarith

lemma conj_mem_stripOne {z : ℂ} (hz : z ∈ stripOne) : starRingEnd ℂ z ∈ stripOne := by
  change |z.im| < 1 at hz
  change |(starRingEnd ℂ z).im| < 1
  simpa using hz

/-- Schwarz reflection for any `AdmissibleProfile` on `stripOne`: `conj (g (conj z)) = g z`. -/
lemma admissible_real_sym (g : AdmissibleProfile) :
    ∀ z ∈ stripOne, starRingEnd ℂ (g (starRingEnd ℂ z)) = g z := by
  let h : ℂ → ℂ := fun z => starRingEnd ℂ (g (starRingEnd ℂ z))
  have hh_diff : DifferentiableOn ℂ h stripOne := by
    intro z hz
    have hgc : DifferentiableAt ℂ g (starRingEnd ℂ z) :=
      g.holo.differentiableAt (isOpen_stripOne.mem_nhds (conj_mem_stripOne hz))
    have hd : HasDerivAt h (starRingEnd ℂ (deriv g (starRingEnd ℂ z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hgc.hasDerivAt)
      have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds |> fun ht => by simpa using ht) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
        exact fun hc => ht (by simpa using congrArg (starRingEnd ℂ) hc)
      have h2 := (Complex.continuous_conj.tendsto _).comp (h1.comp hconj_t)
      refine h2.congr fun t => ?_
      simp only [Function.comp_def, smul_eq_mul, h, map_mul, map_inv₀, map_sub, map_add,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact hd.differentiableAt.differentiableWithinAt
  have h_an : AnalyticOnNhd ℂ h stripOne := hh_diff.analyticOnNhd isOpen_stripOne
  have g_an : AnalyticOnNhd ℂ g stripOne := g.holo.analyticOnNhd isOpen_stripOne
  have h0 : (0 : ℂ) ∈ stripOne := by change |(0 : ℂ).im| < 1; simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), h z = g z := by
    change ∃ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ {w : ℂ | h w = g w}
    rw [← mem_closure_ne_iff_frequently_within]
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min (ε / 2) (1 / 2) : ℝ) : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change starRingEnd ℂ (g (starRingEnd ℂ ((min (ε / 2) (1 / 2) : ℝ) : ℂ))) =
          g ((min (ε / 2) (1 / 2) : ℝ) : ℂ)
        rw [Complex.conj_ofReal]
        exact Complex.ext rfl (by simp [g.real_on_real])
      · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
        have hpos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
        exact ne_of_gt hpos
    · rw [dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hε) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact h_an.eqOn_of_preconnected_of_frequently_eq g_an convex_stripOne.isPreconnected h0 hfreq

/-- Cauchy derivative bound on `stripHalf` for `z ↦ g (s * z)` whenever `s / 2 + r < 1`. -/
lemma admissible_scaled_bounds (g : AdmissibleProfile) {M s r : ℝ}
    (_hM : 0 ≤ M) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    (hs : 0 < s) (hr : 0 < r) (hsr : s * (1 / 2 : ℝ) + r < 1) :
    (∀ z ∈ stripHalf, (s : ℂ) * z ∈ stripOne) ∧
    DifferentiableOn ℂ (fun z => g ((s : ℂ) * z)) stripHalf ∧
    (∀ z ∈ stripHalf, ‖g ((s : ℂ) * z)‖ ≤ M) ∧
    (∀ z ∈ stripHalf, ‖deriv (fun w => g ((s : ℂ) * w)) z‖ ≤ s * M / r) := by
  have hmaps : ∀ z ∈ stripHalf, (s : ℂ) * z ∈ stripOne := by
    intro z hz
    change |((s : ℂ) * z).im| < 1
    have him : ((s : ℂ) * z).im = s * z.im := by simp
    rw [him, abs_mul, abs_of_pos hs]
    have hz' : |z.im| < 1 / 2 := hz
    nlinarith
  have hdiff : DifferentiableOn ℂ (fun z => g ((s : ℂ) * z)) stripHalf := by
    intro z hz
    have h1 : DifferentiableAt ℂ g ((s : ℂ) * z) :=
      g.holo.differentiableAt (isOpen_stripOne.mem_nhds (hmaps z hz))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (s : ℂ) * w) z :=
      differentiableAt_const _ |>.mul differentiableAt_id
    exact (h1.comp z h2).differentiableWithinAt
  refine ⟨hmaps, hdiff, fun z hz => hgM _ (hmaps z hz), fun z hz => ?_⟩
  have hball_sub : closedBall ((s : ℂ) * z) r ⊆ stripOne := by
    intro w hw
    change |w.im| < 1
    have hdist : |w.im - ((s : ℂ) * z).im| ≤ r := by
      have h1 : |w.im - ((s : ℂ) * z).im| = |(w - (s : ℂ) * z).im| := by simp
      rw [h1]
      exact le_trans (Complex.abs_im_le_norm _) (by simpa [mem_closedBall, dist_eq_norm] using hw)
    have him : |((s : ℂ) * z).im| < s * (1 / 2 : ℝ) := by
      have : ((s : ℂ) * z).im = s * z.im := by simp
      rw [this, abs_mul, abs_of_pos hs]
      have hz' : |z.im| < 1 / 2 := hz
      nlinarith
    have habs : |w.im| ≤ |w.im - ((s : ℂ) * z).im| + |((s : ℂ) * z).im| := by
      simpa using abs_add_le (w.im - ((s : ℂ) * z).im) ((s : ℂ) * z).im
    linarith
  have hcd : DifferentiableOn ℂ g (closedBall ((s : ℂ) * z) r) := g.holo.mono hball_sub
  -- 1D Cauchy bound via `Complex.cderiv_eq_deriv` and `cderiv_eq_circleAvg`
  have h1d : ‖deriv g ((s : ℂ) * z)‖ ≤ M / r := by
    have hcderiv_eq : deriv g ((s : ℂ) * z) = Complex.cderiv r g ((s : ℂ) * z) :=
      (Complex.cderiv_eq_deriv isOpen_stripOne g.holo hr hball_sub).symm
    have havg := cderiv_eq_circleAvg (f := g) (z := (s : ℂ) * z) hr
    rw [hcderiv_eq, havg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * r)]
    have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(θ : ℂ) * Complex.I) * g ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        M * (2 * Real.pi) := by
      calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(θ : ℂ) * Complex.I) * g ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
          ≤ M * |2 * Real.pi - 0| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro θ _
            have hmem : (s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedBall ((s : ℂ) * z) r := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I, mul_one]
            rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            exact hgM _ (hball_sub hmem)
        _ = M * (2 * Real.pi) := by rw [sub_zero, abs_of_pos (by positivity)]
    calc (2 * Real.pi * r)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-(θ : ℂ) * Complex.I) * g ((s : ℂ) * z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ (2 * Real.pi * r)⁻¹ * (M * (2 * Real.pi)) := by gcongr
      _ = M / r := by field_simp [Real.pi_ne_zero, hr.ne']
  have hcomp : deriv (fun w => g ((s : ℂ) * w)) z = deriv g ((s : ℂ) * z) * (s : ℂ) := by
    have h1 : HasDerivAt g (deriv g ((s : ℂ) * z)) ((s : ℂ) * z) :=
      (g.holo.differentiableAt (isOpen_stripOne.mem_nhds (hmaps z hz))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s : ℂ)
    exact (h1.comp z h2).deriv
  rw [hcomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc ‖deriv g ((s : ℂ) * z)‖ * s ≤ (M / r) * s := by gcongr
    _ = s * M / r := by ring

/-- Affine support function `U_i^{(v)}(ξ) = v.re * cos(φ_i ξ) + v.im * sin(φ_i ξ)` solves `(TS_d)`. -/
lemma affine_isTSSolution {d : ℕ} {C0 ε : ℝ} (sys : CompatibleTS d C0 ε)
    (φ : Fin d → (Fin d → ℂ) → ℂ)
    (hφ_holo : ∀ i, DifferentiableOn ℂ (φ i) (stripD d))
    (hφ_sep : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, Complex.sin (φ j ξ - φ i ξ) ≠ 0)
    (hΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.Γcoef i j ξ = fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ))
    (hc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, sys.cCoef i j ξ = Complex.cos (φ j ξ - φ i ξ))
    (v : ℂ) :
    IsTSSolution sys (fun ξ i => (v.re : ℂ) * Complex.cos (φ i ξ) + (v.im : ℂ) * Complex.sin (φ i ξ)) := by
  refine ⟨fun m => ?_, fun i j hij ξ hξ => ?_⟩
  · exact ((differentiableOn_const _).mul (hφ_holo m).ccos).add
      ((differentiableOn_const _).mul (hφ_holo m).csin)
  · have hφd : DifferentiableAt ℂ (φ i) ξ :=
      (hφ_holo i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)
    have hcos_d := (Complex.hasDerivAt_cos (φ i ξ)).comp_hasFDerivAt ξ hφd.hasFDerivAt
    have hsin_d := (Complex.hasDerivAt_sin (φ i ξ)).comp_hasFDerivAt ξ hφd.hasFDerivAt
    have hU_d := (hcos_d.const_mul (v.re : ℂ)).add (hsin_d.const_mul (v.im : ℂ))
    have hderiv := congrArg (fun L => L (Pi.single j 1)) hU_d.fderiv
    change fderiv ℂ ((fun y => (v.re : ℂ) * (Complex.cos ∘ φ i) y) + fun y => (v.im : ℂ) * (Complex.sin ∘ φ i) y) ξ (Pi.single j 1) = _
    rw [hderiv, hΓ i j hij ξ hξ, hc i j hij ξ hξ]
    have hsin_ne : Complex.sin (φ j ξ - φ i ξ) ≠ 0 := hφ_sep i j hij ξ hξ
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hsin_ne]
    rw [Complex.sin_sub, Complex.cos_sub]
    have htrig : Complex.cos (φ i ξ) ^ 2 + Complex.sin (φ i ξ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    linear_combination
      ((v.re : ℂ) * Complex.cos (φ j ξ) + (v.im : ℂ) * Complex.sin (φ j ξ)) *
        fderiv ℂ (φ i) ξ (Pi.single j 1) * htrig

lemma isTSSolution_zero {d : ℕ} {C0 ε : ℝ} (sys : CompatibleTS d C0 ε) :
    IsTSSolution sys (fun _ _ => 0) :=
  ⟨fun _ => differentiableOn_const 0, fun _ _ _ _ _ => by simp⟩

lemma isTSSolution_add {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ)}
    (h₁ : IsTSSolution sys S₁) (h₂ : IsTSSolution sys S₂) :
    IsTSSolution sys (fun ξ i => S₁ ξ i + S₂ ξ i) := by
  refine ⟨fun m => (h₁.1 m).add (h₂.1 m), fun i j hij ξ hξ => ?_⟩
  have hd1 := (h₁.1 i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)
  have hd2 := (h₂.1 i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)
  have hsum := (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
  have := congrArg (fun L => L (Pi.single j 1)) hsum
  change fderiv ℂ ((fun ξ => S₁ ξ i) + fun ξ => S₂ ξ i) ξ (Pi.single j 1) = _
  rw [this, add_apply, h₁.2 i j hij ξ hξ, h₂.2 i j hij ξ hξ]
  ring

lemma isTSSolution_sub {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ)}
    (h₁ : IsTSSolution sys S₁) (h₂ : IsTSSolution sys S₂) :
    IsTSSolution sys (fun ξ i => S₁ ξ i - S₂ ξ i) := by
  refine ⟨fun m => (h₁.1 m).sub (h₂.1 m), fun i j hij ξ hξ => ?_⟩
  have hd1 := (h₁.1 i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)
  have hd2 := (h₂.1 i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)
  have hsub := (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
  have := congrArg (fun L => L (Pi.single j 1)) hsub
  change fderiv ℂ ((fun ξ => S₁ ξ i) - fun ξ => S₂ ξ i) ξ (Pi.single j 1) = _
  rw [this, sub_apply, h₁.2 i j hij ξ hξ, h₂.2 i j hij ξ hξ]
  ring

lemma isTSSolution_shift {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {S : (Fin d → ℂ) → (Fin d → ℂ)} (hS : IsTSSolution sys S)
    (τ : Fin d → ℝ)
    (hΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, sys.Γcoef i j (fun k => ξ k + (τ k : ℂ)) = sys.Γcoef i j ξ)
    (hc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, sys.cCoef i j (fun k => ξ k + (τ k : ℂ)) = sys.cCoef i j ξ) :
    IsTSSolution sys (fun ξ i => S (fun k => ξ k + (τ k : ℂ)) i) := by
  let shift : (Fin d → ℂ) → (Fin d → ℂ) := fun ξ k => ξ k + (τ k : ℂ)
  have hshift_mem : ∀ ξ ∈ stripD d, shift ξ ∈ stripD d := fun ξ hξ k => by
    change |(ξ k + (τ k : ℂ)).im| < 1 / 2
    simpa using hξ k
  have hshift_fd : ∀ ξ, HasFDerivAt shift (ContinuousLinearMap.id ℂ (Fin d → ℂ)) ξ := fun ξ => by
    have h1 : shift = fun η => η + (fun k => (τ k : ℂ)) := by ext η k; rfl
    rw [h1]
    exact (hasFDerivAt_id ξ).add_const (fun k => (τ k : ℂ))
  refine ⟨fun m => fun ξ hξ => ?_, fun i j hij ξ hξ => ?_⟩
  · have h1 := (hS.1 m).differentiableAt ((isOpen_stripD d).mem_nhds (hshift_mem ξ hξ))
    exact (h1.comp ξ (hshift_fd ξ).differentiableAt).differentiableWithinAt
  · have h1 := (hS.1 i).differentiableAt ((isOpen_stripD d).mem_nhds (hshift_mem ξ hξ))
    have hcomp := (h1.hasFDerivAt.comp ξ (hshift_fd ξ)).fderiv
    have hstep := congrArg (fun L => L (Pi.single j 1)) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hstep
    change fderiv ℂ ((fun η => S η i) ∘ shift) ξ (Pi.single j 1) = _
    rw [hstep, hS.2 i j hij (shift ξ) (hshift_mem ξ hξ), hΓ i j hij ξ hξ, hc i j hij ξ hξ]

lemma isTSSolution_conj {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {S : (Fin d → ℂ) → (Fin d → ℂ)} (hS : IsTSSolution sys S)
    (hΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      starRingEnd ℂ (sys.Γcoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.Γcoef i j ξ)
    (hc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      starRingEnd ℂ (sys.cCoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.cCoef i j ξ) :
    IsTSSolution sys (fun ξ i => starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i)) := by
  let conjV : (Fin d → ℂ) → (Fin d → ℂ) := fun ξ k => starRingEnd ℂ (ξ k)
  have hconj_mem : ∀ ξ ∈ stripD d, conjV ξ ∈ stripD d := fun ξ hξ k => by
    change |(starRingEnd ℂ (ξ k)).im| < 1 / 2
    simpa using hξ k
  -- Conjugate of a holomorphic function `f` has `fderiv ℂ (conj ∘ f ∘ conjV) ξ w = conj (fderiv ℂ f (conjV ξ) (conjV w))`!
  have hconj_fd : ∀ (f : (Fin d → ℂ) → ℂ) (ξ : Fin d → ℂ),
      DifferentiableAt ℂ f (conjV ξ) →
      ∃ L : (Fin d → ℂ) →L[ℂ] ℂ,
        HasFDerivAt (fun η => starRingEnd ℂ (f (conjV η))) L ξ ∧
        ∀ w, L w = starRingEnd ℂ (fderiv ℂ f (conjV ξ) (conjV w)) := by
    intro f ξ hf
    let Llin : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun w => starRingEnd ℂ (fderiv ℂ f (conjV ξ) (conjV w))
        map_add' := fun u v => by
          have : conjV (u + v) = conjV u + conjV v := by ext k; simp [conjV]
          rw [this, map_add, map_add]
        map_smul' := fun c u => by
          have : conjV (c • u) = starRingEnd ℂ c • conjV u := by ext k; simp [conjV]
          rw [this, map_smul, smul_eq_mul, map_mul]
          simp [smul_eq_mul] }
    let L : (Fin d → ℂ) →L[ℂ] ℂ := Llin.toContinuousLinearMap
    refine ⟨L, ?_, fun w => rfl⟩
    have hfd := hf.hasFDerivAt.isLittleO
    rw [hasFDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff] at hfd ⊢
    intro c hcpos
    have hcont : Continuous conjV := continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
    have hmem : ∀ᶠ η in 𝓝 ξ, ‖f (conjV η) - f (conjV ξ) - fderiv ℂ f (conjV ξ) (conjV η - conjV ξ)‖ ≤
        c * ‖conjV η - conjV ξ‖ :=
      (hcont.tendsto ξ).eventually (hfd hcpos)
    filter_upwards [hmem] with η hη
    have hsub : conjV η - conjV ξ = conjV (η - ξ) := by ext k; simp [conjV]
    have hnorm_conj : ‖conjV (η - ξ)‖ = ‖η - ξ‖ := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro k
        have hk : ‖conjV (η - ξ) k‖ = ‖(η - ξ) k‖ := Complex.norm_conj _
        exact hk.le.trans (norm_le_pi_norm (η - ξ) k)
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro k
        have hk : ‖(η - ξ) k‖ = ‖conjV (η - ξ) k‖ := (Complex.norm_conj _).symm
        exact hk.le.trans (norm_le_pi_norm (conjV (η - ξ)) k)
    have hlhs : ‖starRingEnd ℂ (f (conjV η)) - starRingEnd ℂ (f (conjV ξ)) - L (η - ξ)‖ =
        ‖f (conjV η) - f (conjV ξ) - fderiv ℂ f (conjV ξ) (conjV η - conjV ξ)‖ := by
      have h1 : starRingEnd ℂ (f (conjV η)) - starRingEnd ℂ (f (conjV ξ)) - L (η - ξ) =
          starRingEnd ℂ (f (conjV η) - f (conjV ξ) - fderiv ℂ f (conjV ξ) (conjV η - conjV ξ)) := by
        change starRingEnd ℂ (f (conjV η)) - starRingEnd ℂ (f (conjV ξ)) -
            starRingEnd ℂ (fderiv ℂ f (conjV ξ) (conjV (η - ξ))) = _
        rw [hsub, map_sub, map_sub]
      rw [h1, Complex.norm_conj]
    rw [hlhs]
    simpa [hsub, hnorm_conj] using hη
  refine ⟨fun m ξ hξ => ?_, fun i j hij ξ hξ => ?_⟩
  · obtain ⟨L, hL, _⟩ := hconj_fd (fun η => S η m) ξ
      ((hS.1 m).differentiableAt ((isOpen_stripD d).mem_nhds (hconj_mem ξ hξ)))
    exact hL.differentiableAt.differentiableWithinAt
  · obtain ⟨L, hL, hL_ev⟩ := hconj_fd (fun η => S η i) ξ
      ((hS.1 i).differentiableAt ((isOpen_stripD d).mem_nhds (hconj_mem ξ hξ)))
    rw [hL.fderiv, hL_ev]
    have hsingle : conjV (Pi.single j (1 : ℂ)) = Pi.single j 1 := by
      ext k; by_cases hk : k = j <;> simp [conjV, hk]
    rw [hsingle, hS.2 i j hij (conjV ξ) (hconj_mem ξ hξ)]
    simp only [map_mul, map_sub]
    rw [hΓ i j hij ξ hξ, hc i j hij ξ hξ]

/-- Signed coordinate-permutation symmetry of `(TS_d)`: if `(P ξ) (π k) = s k * ξ k` and `Γ, c`
transform equivariantly, then `(T S ξ) i = s i * S (P ξ) (π i)` also solves `(TS_d)`. -/
lemma isTSSolution_signed_perm {d : ℕ} {C0 ε : ℝ} {sys : CompatibleTS d C0 ε}
    {S : (Fin d → ℂ) → (Fin d → ℂ)} (hS : IsTSSolution sys S)
    (π : Equiv.Perm (Fin d)) (s : Fin d → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.Γcoef (π i) (π j) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) = (s i : ℂ) * sys.Γcoef i j ξ)
    (hc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.cCoef (π i) (π j) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) =
        (s i : ℂ) * (s j : ℂ) * sys.cCoef i j ξ) :
    IsTSSolution sys (fun ξ i => (s i : ℂ) * S (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) (π i)) := by
  let P_lin : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun ξ k => (s (π.symm k) : ℂ) * ξ (π.symm k)
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun c x => by ext k; simp; ring }
  let P : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := P_lin.toContinuousLinearMap
  have hP_mem : ∀ ξ ∈ stripD d, P ξ ∈ stripD d := fun ξ hξ k => by
    change |((s (π.symm k) : ℂ) * ξ (π.symm k)).im| < 1 / 2
    have him : ((s (π.symm k) : ℂ) * ξ (π.symm k)).im = s (π.symm k) * (ξ (π.symm k)).im := by simp
    rw [him, abs_mul]
    have habs : |s (π.symm k)| = 1 := by rcases hs (π.symm k) with h | h <;> simp [h]
    rw [habs, one_mul]
    exact hξ (π.symm k)
  have hP_single : ∀ j : Fin d, P (Pi.single j 1) = (s j : ℂ) • Pi.single (π j) 1 := by
    intro j; ext k
    change (s (π.symm k) : ℂ) * (Pi.single j (1 : ℂ) : Fin d → ℂ) (π.symm k) =
      (s j : ℂ) * (Pi.single (π j) (1 : ℂ) : Fin d → ℂ) k
    by_cases hk : k = π j
    · subst hk; simp
    · have hne : π.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  have hs_sq : ∀ i, (s i : ℂ) * (s i : ℂ) = 1 := fun i => by
    rcases hs i with h | h <;> simp [h]
  refine ⟨fun m ξ hξ => ?_, fun i j hij ξ hξ => ?_⟩
  · have h1 := (hS.1 (π m)).differentiableAt ((isOpen_stripD d).mem_nhds (hP_mem ξ hξ))
    exact ((h1.comp ξ P.differentiableAt).const_mul (s m : ℂ)).differentiableWithinAt
  · have h1 := (hS.1 (π i)).differentiableAt ((isOpen_stripD d).mem_nhds (hP_mem ξ hξ))
    have hcomp := ((h1.hasFDerivAt.comp ξ P.hasFDerivAt).const_mul (s i : ℂ)).fderiv
    have hstep := congrArg (fun L => L (Pi.single j 1)) hcomp
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hP_single j, map_smul] at hstep
    change fderiv ℂ (fun η => (s i : ℂ) * ((fun ζ => S ζ (π i)) ∘ P) η) ξ (Pi.single j 1) = _
    rw [hstep, hS.2 (π i) (π j) (π.injective.ne hij) (P ξ) (hP_mem ξ hξ)]
    have hPeq : P ξ = fun k => (s (π.symm k) : ℂ) * ξ (π.symm k) := rfl
    rw [hPeq, hΓ i j hij ξ hξ, hc i j hij ξ hξ]
    have hsi := hs_sq i
    have hsj := hs_sq j
    linear_combination
      sys.Γcoef i j ξ * S (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) (π j) * ((s j : ℂ) * hsi) +
      sys.Γcoef i j ξ * sys.cCoef i j ξ * S (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) (π i) *
        (-((s i : ℂ) * (s j : ℂ) * (s j : ℂ)) * hsi - (s i : ℂ) * hsj)

/-- Piecewise-axis integration bound for `(TS_d)` solutions on a slab `slabD d k R`:
moving one real coordinate `j ≠ k` (with `i ≠ j`) changes `S ξ i` by at most `3 C₀ ε M |η_j - ξ_j|`
times `e^{α |Re ξ_k|}`. -/
lemma norm_sub_ts_along_axis {d : ℕ} {C0 ε R M : ℝ}
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (_hM : 0 ≤ M)
    {sys : CompatibleTS d C0 ε} {S : (Fin d → ℂ) → (Fin d → ℂ)}
    (hS : IsTSSolution sys S) (k i j : Fin d) (hij : i ≠ j) (hjk : j ≠ k)
    (hbound : ∀ ζ ∈ slabD d k R, ∀ m : Fin d, Real.exp (-alphaWeight * |(ζ k).re|) * ‖S ζ m‖ ≤ M)
    {ξ η : Fin d → ℂ} (hξ : ξ ∈ slabD d k R) (hη : η ∈ slabD d k R)
    (hagree : ∀ m, m ≠ j → η m = ξ m)
    (hξ_im : (ξ j).im = 0) (hη_im : (η j).im = 0) :
    Real.exp (-alphaWeight * |(ξ k).re|) * ‖S η i - S ξ i‖ ≤
      3 * C0 * ε * M * |(η j).re - (ξ j).re| := by
  let a : ℝ := (ξ j).re
  let b : ℝ := (η j).re
  let path : ℝ → (Fin d → ℂ) := fun t => Function.update ξ j ((a + t * (b - a) : ℝ) : ℂ)
  have hpath0 : path 0 = ξ := by
    ext m; by_cases hm : m = j
    · subst hm; simp [path, a, Complex.ext_iff, hξ_im]
    · simp [path, hm]
  have hpath1 : path 1 = η := by
    ext m; by_cases hm : m = j
    · subst hm; simp [path, a, b, Complex.ext_iff, hη_im]
    · simp [path, hm, hagree m hm]
  have hpath_slab : ∀ t ∈ Set.Icc (0 : ℝ) 1, path t ∈ slabD d k R := by
    intro t ht
    refine ⟨fun m => ?_, fun m hmk => ?_⟩
    · by_cases hm : m = j
      · subst hm; simp only [path, Function.update_self]
        change |(((a + t * (b - a) : ℝ) : ℂ)).im| < 1 / 2; simp
      · simpa [path, hm] using hξ.1 m
    · by_cases hm : m = j
      · subst hm
        have ha : |a| ≤ R := hξ.2 m hjk
        have hb : |b| ≤ R := hη.2 m hjk
        have hconv : a + t * (b - a) = (1 - t) * a + t * b := by ring
        simp only [path, Function.update_self]
        change |(((a + t * (b - a) : ℝ) : ℂ)).re| ≤ R
        rw [Complex.ofReal_re, hconv]
        have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc |(1 - t) * a + t * b|
            ≤ |(1 - t) * a| + |t * b| := abs_add_le _ _
          _ = (1 - t) * |a| + t * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg ht.1]
          _ ≤ (1 - t) * R + t * R := by nlinarith [ht.1, ht.2, ha, hb, abs_nonneg a, abs_nonneg b]
          _ = R := by ring
      · simpa [path, hm] using hξ.2 m hmk
  have hpath_k : ∀ t : ℝ, (path t) k = ξ k := fun t => by
    simp [path, hjk.symm]
  have hpath_hd : ∀ t : ℝ,
      HasDerivAt path (((b - a : ℝ) : ℂ) • Pi.single j (1 : ℂ)) t := by
    intro t
    have hcomp : ∀ m : Fin d, HasDerivAt (fun s : ℝ => path s m)
        ((((b - a : ℝ) : ℂ) • (Pi.single j (1 : ℂ) : Fin d → ℂ)) m) t := by
      intro m
      by_cases hm : m = j
      · subst hm
        have heq : (fun s : ℝ => path s m) = fun s : ℝ => ((a : ℂ) + (s : ℂ) * ((b - a : ℝ) : ℂ)) := by
          ext s; simp [path]
        rw [heq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.mul_const ((b - a : ℝ) : ℂ)).const_add (a : ℂ))
      · have heq : (fun s : ℝ => path s m) = fun _ => ξ m := by ext s; simp [path, hm]
        rw [heq, Pi.smul_apply, Pi.single_eq_of_ne hm, smul_zero]
        exact hasDerivAt_const t (ξ m)
    have hfd : HasFDerivAt path
        (ContinuousLinearMap.pi fun m => (ContinuousLinearMap.id ℝ ℝ).smulRight
          ((((b - a : ℝ) : ℂ) • (Pi.single j (1 : ℂ) : Fin d → ℂ)) m)) t :=
      hasFDerivAt_pi.mpr fun m => (hcomp m).hasFDerivAt
    convert hfd.hasDerivAt
    ext m; simp [Pi.smul_apply, smul_eq_mul]
  have hderiv_S : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => S (path s) i)
        (((b - a : ℝ) : ℂ) * (sys.Γcoef i j (path t) *
          (S (path t) j - sys.cCoef i j (path t) * S (path t) i))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hSd : HasFDerivAt (fun ζ => S ζ i) (fderiv ℂ (fun ζ => S ζ i) (path t)) (path t) :=
      ((hS.1 i).differentiableAt ((isOpen_stripD d).mem_nhds (hpath_slab t ht).1)).hasFDerivAt
    have hcomp := (hSd.restrictScalars ℝ).comp_hasDerivAt t (hpath_hd t)
    simpa [Function.comp_def, map_smul, smul_eq_mul, hS.2 i j hij (path t) (hpath_slab t ht).1] using hcomp
  have hcont_int : ContinuousOn
      (fun t : ℝ => ((b - a : ℝ) : ℂ) * (sys.Γcoef i j (path t) *
        (S (path t) j - sys.cCoef i j (path t) * S (path t) i))) (Set.Icc 0 1) := by
    have hpath_cont : Continuous path := by
      rw [continuous_pi_iff]; intro m
      by_cases hm : m = j
      · subst hm; simp only [path, Function.update_self]; fun_prop
      · simp only [path, Function.update_of_ne hm]; exact continuous_const
    have hmap : Set.MapsTo path (Set.Icc 0 1) (stripD d) := fun t ht => (hpath_slab t ht).1
    exact continuousOn_const.mul (((sys.holo_Γ i j hij).continuousOn.comp hpath_cont.continuousOn hmap).mul
      (((hS.1 j).continuousOn.comp hpath_cont.continuousOn hmap).sub
        (((sys.holo_c i j hij).continuousOn.comp hpath_cont.continuousOn hmap).mul
          ((hS.1 i).continuousOn.comp hpath_cont.continuousOn hmap))))
  have hftc : ∫ t in (0 : ℝ)..1,
      ((b - a : ℝ) : ℂ) * (sys.Γcoef i j (path t) *
        (S (path t) j - sys.cCoef i j (path t) * S (path t) i)) = S η i - S ξ i := by
    rw [← hpath0, ← hpath1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_S
      (hcont_int.intervalIntegrable_of_Icc zero_le_one)
  rw [← hftc]
  have hwpos : 0 ≤ Real.exp (-alphaWeight * |(ξ k).re|) := (Real.exp_pos _).le
  have hbound_int : ‖∫ t in (0 : ℝ)..1,
      ((b - a : ℝ) : ℂ) * (sys.Γcoef i j (path t) *
        (S (path t) j - sys.cCoef i j (path t) * S (path t) i))‖ ≤
      Real.exp (alphaWeight * |(ξ k).re|) * (3 * C0 * ε * M * |b - a|) := by
    calc ‖∫ t in (0 : ℝ)..1,
            ((b - a : ℝ) : ℂ) * (sys.Γcoef i j (path t) *
              (S (path t) j - sys.cCoef i j (path t) * S (path t) i))‖
        ≤ (Real.exp (alphaWeight * |(ξ k).re|) * (3 * C0 * ε * M * |b - a|)) * |1 - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t ht
          rw [Set.uIoc_of_le zero_le_one] at ht
          have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have hmem := hpath_slab t htIcc
          have hSj : ‖S (path t) j‖ ≤ M * Real.exp (alphaWeight * |(ξ k).re|) := by
            have h := hbound (path t) hmem j
            rw [hpath_k t] at h
            have hcan : Real.exp (alphaWeight * |(ξ k).re|) * Real.exp (-alphaWeight * |(ξ k).re|) = 1 := by
              rw [← Real.exp_add]; simp
            calc ‖S (path t) j‖
                = Real.exp (alphaWeight * |(ξ k).re|) *
                    (Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (path t) j‖) := by
                  rw [← mul_assoc, hcan, one_mul]
              _ ≤ Real.exp (alphaWeight * |(ξ k).re|) * M := by gcongr
              _ = M * Real.exp (alphaWeight * |(ξ k).re|) := by ring
          have hSi : ‖S (path t) i‖ ≤ M * Real.exp (alphaWeight * |(ξ k).re|) := by
            have h := hbound (path t) hmem i
            rw [hpath_k t] at h
            have hcan : Real.exp (alphaWeight * |(ξ k).re|) * Real.exp (-alphaWeight * |(ξ k).re|) = 1 := by
              rw [← Real.exp_add]; simp
            calc ‖S (path t) i‖
                = Real.exp (alphaWeight * |(ξ k).re|) *
                    (Real.exp (-alphaWeight * |(ξ k).re|) * ‖S (path t) i‖) := by
                  rw [← mul_assoc, hcan, one_mul]
              _ ≤ Real.exp (alphaWeight * |(ξ k).re|) * M := by gcongr
              _ = M * Real.exp (alphaWeight * |(ξ k).re|) := by ring
          have hdiff_le : ‖S (path t) j - sys.cCoef i j (path t) * S (path t) i‖ ≤
              3 * M * Real.exp (alphaWeight * |(ξ k).re|) := by
            calc ‖S (path t) j - sys.cCoef i j (path t) * S (path t) i‖
                ≤ ‖S (path t) j‖ + ‖sys.cCoef i j (path t) * S (path t) i‖ := norm_sub_le _ _
              _ = ‖S (path t) j‖ + ‖sys.cCoef i j (path t)‖ * ‖S (path t) i‖ := by rw [norm_mul]
              _ ≤ M * Real.exp (alphaWeight * |(ξ k).re|) + 2 * (M * Real.exp (alphaWeight * |(ξ k).re|)) := by
                  have hc2 := sys.bound_c i j hij (path t) hmem.1
                  gcongr
              _ = 3 * M * Real.exp (alphaWeight * |(ξ k).re|) := by ring
          have hΓ_le := sys.bound_Γ i j hij (path t) hmem.1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |b - a| * (‖sys.Γcoef i j (path t)‖ * ‖S (path t) j - sys.cCoef i j (path t) * S (path t) i‖)
              ≤ |b - a| * ((C0 * ε) * (3 * M * Real.exp (alphaWeight * |(ξ k).re|))) := by gcongr
            _ = Real.exp (alphaWeight * |(ξ k).re|) * (3 * C0 * ε * M * |b - a|) := by ring
      _ = Real.exp (alphaWeight * |(ξ k).re|) * (3 * C0 * ε * M * |b - a|) := by norm_num
  have hcancel : Real.exp (-alphaWeight * |(ξ k).re|) * Real.exp (alphaWeight * |(ξ k).re|) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-alphaWeight * |(ξ k).re|) *
          ‖∫ t in (0 : ℝ)..1, ((b - a : ℝ) : ℂ) * (sys.Γcoef i j (path t) *
            (S (path t) j - sys.cCoef i j (path t) * S (path t) i))‖
      ≤ Real.exp (-alphaWeight * |(ξ k).re|) *
          (Real.exp (alphaWeight * |(ξ k).re|) * (3 * C0 * ε * M * |b - a|)) := by gcongr
    _ = (Real.exp (-alphaWeight * |(ξ k).re|) * Real.exp (alphaWeight * |(ξ k).re|)) *
          (3 * C0 * ε * M * |b - a|) := by ring
    _ = 3 * C0 * ε * M * |b - a| := by rw [hcancel, one_mul]

/-- Symmetrization `G_sym(a) = (1/2) (G(a) + G(-a - T))` on `H^∞_{1/10}` when `e^{α T} < 2`. -/
lemma mk_symmetrized_HInftyAlpha (G : HInftyAlpha) {T : ℝ} (hT : 0 ≤ T)
    (heT : Real.exp (alphaWeight * T) ≤ 2) :
    ∃ Gsym : HInftyAlpha,
      (∀ z ∈ stripHalf, Gsym z = (1 / 2 : ℂ) * (G z + G (-z - (T : ℂ)))) ∧
      (∀ z ∈ stripHalf, Gsym (-z - (T : ℂ)) = Gsym z) ∧
      Gsym.weightedNorm ≤ (3 / 2 : ℝ) * G.weightedNorm := by
  have hshift_mem : ∀ z ∈ stripHalf, -z - (T : ℂ) ∈ stripHalf := fun z hz =>
    sub_real_mem_stripHalf (neg_mem_stripHalf hz) T
  have hdiff : DifferentiableOn ℂ (fun z => (1 / 2 : ℂ) * (G z + G (-z - (T : ℂ)))) stripHalf := by
    refine (differentiableOn_const _).mul (G.holo.add ?_)
    intro z hz
    have h1 := G.holo.differentiableAt (isOpen_stripHalf.mem_nhds (hshift_mem z hz))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => -w - (T : ℂ)) z :=
      differentiableAt_id.neg.sub (differentiableAt_const _)
    exact (h1.comp z h2).differentiableWithinAt
  have hreal : ∀ z ∈ stripHalf,
      starRingEnd ℂ ((1 / 2 : ℂ) * (G (starRingEnd ℂ z) + G (-(starRingEnd ℂ z) - (T : ℂ)))) =
      (1 / 2 : ℂ) * (G z + G (-z - (T : ℂ))) := by
    intro z hz
    have h1 := G.real_sym z hz
    have h2 := G.real_sym (-z - (T : ℂ)) (hshift_mem z hz)
    have h3 : starRingEnd ℂ (-z - (T : ℂ)) = -(starRingEnd ℂ z) - (T : ℂ) := by
      simp [map_sub, map_neg]
    rw [h3] at h2
    simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, h1, h2]
  have hbound : ∀ z ∈ stripHalf,
      Real.exp (-alphaWeight * |z.re|) * ‖(1 / 2 : ℂ) * (G z + G (-z - (T : ℂ)))‖ ≤
        (3 / 2 : ℝ) * G.weightedNorm := by
    intro z hz
    have hG1 := G.exp_mul_norm_le_weightedNorm hz
    have hG2 := G.exp_mul_norm_le_weightedNorm (hshift_mem z hz)
    have hre_le : |(-z - (T : ℂ)).re| ≤ |z.re| + T := by
      have hre : (-z - (T : ℂ)).re = -z.re - T := by simp
      rw [hre]
      calc |-z.re - T| ≤ |-z.re| + |T| := abs_sub _ _
        _ = |z.re| + T := by rw [abs_neg, abs_of_nonneg hT]
    have hexp_le : Real.exp (-alphaWeight * |z.re|) ≤
        Real.exp (alphaWeight * T) * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : 0 ≤ alphaWeight := by unfold alphaWeight; positivity
      nlinarith
    have hG2' : Real.exp (-alphaWeight * |z.re|) * ‖G (-z - (T : ℂ))‖ ≤ 2 * G.weightedNorm := by
      calc Real.exp (-alphaWeight * |z.re|) * ‖G (-z - (T : ℂ))‖
          ≤ (Real.exp (alphaWeight * T) * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|)) *
              ‖G (-z - (T : ℂ))‖ := by gcongr
        _ = Real.exp (alphaWeight * T) *
              (Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) * ‖G (-z - (T : ℂ))‖) := by ring
        _ ≤ 2 * G.weightedNorm := by
            have hnn := G.weightedNorm_nonneg
            have hpos := (Real.exp_pos (alphaWeight * T)).le
            have hnn2 : 0 ≤ Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) * ‖G (-z - (T : ℂ))‖ := by positivity
            nlinarith
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, hnorm_half]
    calc Real.exp (-alphaWeight * |z.re|) * ((1 / 2 : ℝ) * ‖G z + G (-z - (T : ℂ))‖)
        ≤ Real.exp (-alphaWeight * |z.re|) * ((1 / 2 : ℝ) * (‖G z‖ + ‖G (-z - (T : ℂ))‖)) := by
          gcongr; exact norm_add_le _ _
      _ = (1 / 2 : ℝ) * (Real.exp (-alphaWeight * |z.re|) * ‖G z‖ +
            Real.exp (-alphaWeight * |z.re|) * ‖G (-z - (T : ℂ))‖) := by ring
      _ ≤ (1 / 2 : ℝ) * (G.weightedNorm + 2 * G.weightedNorm) := by linarith
      _ = (3 / 2 : ℝ) * G.weightedNorm := by ring
  let Gsym : HInftyAlpha := mkHInftyAlpha _ hdiff hreal ⟨(3 / 2 : ℝ) * G.weightedNorm, hbound⟩
  refine ⟨Gsym, fun z hz => mkHInftyAlpha_apply hz, fun z hz => ?_, ?_⟩
  · rw [mkHInftyAlpha_apply (hshift_mem z hz), mkHInftyAlpha_apply hz]
    have heq : -(-z - (T : ℂ)) - (T : ℂ) = z := by ring
    rw [heq, add_comm]
  · apply Gsym.weightedNorm_le
    intro z hz
    rw [mkHInftyAlpha_apply hz]
    exact hbound z hz

/-- Coupled 2-component Banach fixed-point theorem on `(H^{∞,odd}_{1/10})²`. -/
lemma exists_unique_fixedPoint_HInftyOdd_prod
    (L : HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
    (hodd_map : ∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L p).1 ∧ IsOddOnStrip (L p).2)
    (hlip : ∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
      max (weightedDiffNorm (L p).1 (L q).1) (weightedDiffNorm (L p).2 (L q).2) ≤
        (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2))
    (φ0 : HInftyAlpha) (hφ0 : IsOddOnStrip φ0) :
    ∃ φA φB : HInftyAlpha,
      IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L (φA, φB) = (φA, φB) ∧
      (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L p = p → p = (φA, φB)) ∧
      max (weightedDiffNorm φA φ0) (weightedDiffNorm φB φ0) ≤
        2 * max (weightedDiffNorm (L (φ0, φ0)).1 φ0) (weightedDiffNorm (L (φ0, φ0)).2 φ0) := by
  let u : ℕ → HInftyAlpha × HInftyAlpha := fun n => L^[n] (φ0, φ0)
  have hu_odd : ∀ n, IsOddOnStrip (u n).1 ∧ IsOddOnStrip (u n).2 := by
    intro n; induction n with
    | zero => exact ⟨hφ0, hφ0⟩
    | succ n ih =>
      have := hodd_map (u n) ih.1 ih.2
      simpa [u, Function.iterate_succ_apply'] using this
  let D : ℝ := max (weightedDiffNorm (L (φ0, φ0)).1 φ0) (weightedDiffNorm (L (φ0, φ0)).2 φ0)
  have hD0 : 0 ≤ D := le_trans (weightedDiffNorm_nonneg _ _) (le_max_left _ _)
  have hu_step : ∀ n : ℕ,
      max (weightedDiffNorm (u (n + 1)).1 (u n).1) (weightedDiffNorm (u (n + 1)).2 (u n).2) ≤
        D * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp [u, D]
    | succ n ih =>
      have h1 : u (n + 2) = L (u (n + 1)) := Function.iterate_succ_apply' L (n + 1) (φ0, φ0)
      have h2 : u (n + 1) = L (u n) := Function.iterate_succ_apply' L n (φ0, φ0)
      calc max (weightedDiffNorm (u (n + 2)).1 (u (n + 1)).1)
              (weightedDiffNorm (u (n + 2)).2 (u (n + 1)).2)
          = max (weightedDiffNorm (L (u (n + 1))).1 (L (u n)).1)
              (weightedDiffNorm (L (u (n + 1))).2 (L (u n)).2) := by rw [h1, h2]
        _ ≤ (1 / 2 : ℝ) * max (weightedDiffNorm (u (n + 1)).1 (u n).1)
              (weightedDiffNorm (u (n + 1)).2 (u n).2) :=
            hlip _ _ (hu_odd (n + 1)).1 (hu_odd (n + 1)).2 (hu_odd n).1 (hu_odd n).2
        _ ≤ (1 / 2 : ℝ) * (D * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = D * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨φA, hbdA, hoddA_lim⟩ := exists_limit_of_geometric_cauchy (fun n => (u n).1) hD0
    (fun n => le_trans (le_max_left _ _) (hu_step n))
  obtain ⟨φB, hbdB, hoddB_lim⟩ := exists_limit_of_geometric_cauchy (fun n => (u n).2) hD0
    (fun n => le_trans (le_max_right _ _) (hu_step n))
  have hoddA : IsOddOnStrip φA := hoddA_lim (fun n => (hu_odd n).1)
  have hoddB : IsOddOnStrip φB := hoddB_lim (fun n => (hu_odd n).2)
  have hfix_bound : max (weightedDiffNorm (L (φA, φB)).1 φA) (weightedDiffNorm (L (φA, φB)).2 φB) = 0 := by
    apply le_antisymm _ (le_trans (weightedDiffNorm_nonneg _ _) (le_max_left _ _))
    apply le_of_forall_pos_le_add
    intro δ hδ
    have htend : Tendsto (fun n : ℕ => (3 * D) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (3 * D)
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 δ hδ)
    have hstep_n : L (u n) = u (n + 1) := (Function.iterate_succ_apply' L n (φ0, φ0)).symm
    have hsym : ∀ F G : HInftyAlpha, weightedDiffNorm F G = weightedDiffNorm G F := fun F G => by
      unfold weightedDiffNorm; congr 1; ext r; simp [norm_sub_rev]
    have hLlip := hlip (φA, φB) (u n) hoddA hoddB (hu_odd n).1 (hu_odd n).2
    rw [hstep_n] at hLlip
    have htriA := weightedDiffNorm_triangle (L (φA, φB)).1 (u (n + 1)).1 φA
    have htriB := weightedDiffNorm_triangle (L (φA, φB)).2 (u (n + 1)).2 φB
    have hA1 := hbdA n; have hA2 := hbdA (n + 1)
    have hB1 := hbdB n; have hB2 := hbdB (n + 1)
    have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [hpow] at hA2 hB2
    rw [hsym] at hA2 hB2
    have hmax_n : max (weightedDiffNorm φA (u n).1) (weightedDiffNorm φB (u n).2) ≤ 2 * D * (1 / 2 : ℝ) ^ n :=
      max_le (by linarith) (by linarith)
    have h6 := hn n le_rfl
    have hLA : weightedDiffNorm (L (φA, φB)).1 (u (n + 1)).1 ≤ D * (1 / 2 : ℝ) ^ n := by
      have hle := le_trans (le_max_left _ _) hLlip
      calc weightedDiffNorm (L (φA, φB)).1 (u (n + 1)).1
          ≤ (1 / 2 : ℝ) * max (weightedDiffNorm φA (u n).1) (weightedDiffNorm φB (u n).2) := hle
        _ ≤ (1 / 2 : ℝ) * (2 * D * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = D * (1 / 2 : ℝ) ^ n := by ring
    have hLB : weightedDiffNorm (L (φA, φB)).2 (u (n + 1)).2 ≤ D * (1 / 2 : ℝ) ^ n := by
      have hle := le_trans (le_max_right _ _) hLlip
      calc weightedDiffNorm (L (φA, φB)).2 (u (n + 1)).2
          ≤ (1 / 2 : ℝ) * max (weightedDiffNorm φA (u n).1) (weightedDiffNorm φB (u n).2) := hle
        _ ≤ (1 / 2 : ℝ) * (2 * D * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = D * (1 / 2 : ℝ) ^ n := by ring
    have hpow_nn : 0 ≤ D * (1 / 2 : ℝ) ^ n := by positivity
    have h1 : weightedDiffNorm (L (φA, φB)).1 φA ≤ 0 + δ := by linarith
    have h2 : weightedDiffNorm (L (φA, φB)).2 φB ≤ 0 + δ := by linarith
    exact max_le h1 h2
  have hfix : L (φA, φB) = (φA, φB) := by
    apply Prod.ext
    · rw [← weightedDiffNorm_eq_zero_iff]
      exact le_antisymm (le_trans (le_max_left _ _) hfix_bound.le) (weightedDiffNorm_nonneg _ _)
    · rw [← weightedDiffNorm_eq_zero_iff]
      exact le_antisymm (le_trans (le_max_right _ _) hfix_bound.le) (weightedDiffNorm_nonneg _ _)
  refine ⟨φA, φB, hoddA, hoddB, hfix, ?_, ?_⟩
  · intro p hp1 hp2 hpfix
    have hm : max (weightedDiffNorm p.1 φA) (weightedDiffNorm p.2 φB) = 0 := by
      have h1 : max (weightedDiffNorm p.1 φA) (weightedDiffNorm p.2 φB) =
          max (weightedDiffNorm (L p).1 (L (φA, φB)).1) (weightedDiffNorm (L p).2 (L (φA, φB)).2) := by
        rw [hpfix, hfix]
      have h2 := hlip p (φA, φB) hp1 hp2 hoddA hoddB
      have hnn : 0 ≤ max (weightedDiffNorm p.1 φA) (weightedDiffNorm p.2 φB) :=
        le_trans (weightedDiffNorm_nonneg _ _) (le_max_left _ _)
      linarith
    apply Prod.ext
    · rw [← weightedDiffNorm_eq_zero_iff]
      exact le_antisymm (le_trans (le_max_left _ _) hm.le) (weightedDiffNorm_nonneg _ _)
    · rw [← weightedDiffNorm_eq_zero_iff]
      exact le_antisymm (le_trans (le_max_right _ _) hm.le) (weightedDiffNorm_nonneg _ _)
  · exact max_le (by simpa [u, D] using hbdA 0) (by simpa [u, D] using hbdB 0)

/-- Difference of two `HInftyAlpha` functions. -/
noncomputable def subHInfty (F G : HInftyAlpha) : HInftyAlpha :=
  mkHInftyAlpha (fun z => F z - G z)
    (F.holo.sub G.holo)
    (fun z hz => by rw [map_sub, F.real_sym z hz, G.real_sym z hz])
    ⟨F.weightedNorm + G.weightedNorm, fun z hz => by
      have h1 := F.exp_mul_norm_le_weightedNorm hz
      have h2 := G.exp_mul_norm_le_weightedNorm hz
      have htri : ‖F z - G z‖ ≤ ‖F z‖ + ‖G z‖ := norm_sub_le _ _
      have hexp : 0 ≤ Real.exp (-alphaWeight * |z.re|) := (Real.exp_pos _).le
      calc Real.exp (-alphaWeight * |z.re|) * ‖F z - G z‖
          ≤ Real.exp (-alphaWeight * |z.re|) * (‖F z‖ + ‖G z‖) := by gcongr
        _ = Real.exp (-alphaWeight * |z.re|) * ‖F z‖ + Real.exp (-alphaWeight * |z.re|) * ‖G z‖ := by ring
        _ ≤ F.weightedNorm + G.weightedNorm := by linarith⟩

lemma subHInfty_apply (F G : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    subHInfty F G z = F z - G z := mkHInftyAlpha_apply hz

lemma subHInfty_weightedNorm (F G : HInftyAlpha) :
    (subHInfty F G).weightedNorm = weightedDiffNorm F G := by
  unfold HInftyAlpha.weightedNorm weightedDiffNorm
  congr 1; ext r
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by rw [subHInfty_apply F G hz]⟩

lemma subHInfty_isOdd {F G : HInftyAlpha} (hF : IsOddOnStrip F) (hG : IsOddOnStrip G) :
    IsOddOnStrip (subHInfty F G) := fun z hz => by
  rw [subHInfty_apply F G (neg_mem_stripHalf hz), subHInfty_apply F G hz, hF z hz, hG z hz]; ring

/-- Negated-argument element `z ↦ -F (-z)` in `HInftyAlpha` with the same weighted norm. -/
noncomputable def negNegHInfty (F : HInftyAlpha) : HInftyAlpha :=
  mkHInftyAlpha (fun z => -F (-z))
    (fun z hz => ((F.holo.differentiableAt (isOpen_stripHalf.mem_nhds (neg_mem_stripHalf hz))).comp z
      differentiableAt_id.neg).neg.differentiableWithinAt)
    (fun z hz => by
      have h := F.real_sym (-z) (neg_mem_stripHalf hz)
      simp only [map_neg] at h ⊢
      rw [h])
    ⟨F.weightedNorm, fun z hz => by
      have h := F.exp_mul_norm_le_weightedNorm (neg_mem_stripHalf hz)
      simpa [norm_neg] using h⟩

lemma negNegHInfty_apply (F : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    negNegHInfty F z = -F (-z) := mkHInftyAlpha_apply hz

lemma negNegHInfty_weightedNorm (F : HInftyAlpha) : (negNegHInfty F).weightedNorm ≤ F.weightedNorm := by
  apply (negNegHInfty F).weightedNorm_le
  intro z hz
  rw [negNegHInfty_apply F hz, norm_neg]
  simpa using F.exp_mul_norm_le_weightedNorm (neg_mem_stripHalf hz)

/-- Derive Schwarz symmetry of `Γcoef` and `cCoef` from Schwarz symmetry of `φ`. -/
lemma ts_coeff_conj_of_angle_conj {d : ℕ} {C0 ε : ℝ} (sys : CompatibleTS d C0 ε)
    (φ : Fin d → (Fin d → ℂ) → ℂ)
    (hφ_holo : ∀ i, DifferentiableOn ℂ (φ i) (stripD d))
    (hφ_conj : ∀ i, ∀ ξ ∈ stripD d, starRingEnd ℂ (φ i (fun k => starRingEnd ℂ (ξ k))) = φ i ξ)
    (hΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.Γcoef i j ξ = fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ))
    (hc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, sys.cCoef i j ξ = Complex.cos (φ j ξ - φ i ξ)) :
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      starRingEnd ℂ (sys.Γcoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.Γcoef i j ξ) ∧
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      starRingEnd ℂ (sys.cCoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.cCoef i j ξ) := by
  have hconj_mem : ∀ ξ ∈ stripD d, (fun k => starRingEnd ℂ (ξ k)) ∈ stripD d := fun ξ hξ k => by
    change |(starRingEnd ℂ (ξ k)).im| < 1 / 2; simpa using hξ k
  refine ⟨fun i j hij ξ hξ => ?_, fun i j hij ξ hξ => ?_⟩
  · rw [hΓ i j hij _ (hconj_mem ξ hξ), hΓ i j hij ξ hξ, map_div₀, ← Complex.sin_conj, map_sub,
      hφ_conj j ξ hξ, hφ_conj i ξ hξ]
    congr 1
    -- Partial derivative along real unit vector `Pi.single j 1` commutes with Schwarz reflection!
    have hslice_eq : ∀ w ∈ stripHalf,
        starRingEnd ℂ (φ i (Function.update (fun k => starRingEnd ℂ (ξ k)) j (starRingEnd ℂ w))) =
          φ i (Function.update ξ j w) := by
      intro w hw
      have hmem : Function.update ξ j w ∈ stripD d := fun k => by
        by_cases hk : k = j
        · subst hk; change |w.im| < 1 / 2 at hw; simpa using hw
        · simpa [hk] using hξ k
      have hupd : Function.update (fun k => starRingEnd ℂ (ξ k)) j (starRingEnd ℂ w) =
          fun k => starRingEnd ℂ (Function.update ξ j w k) := by
        ext k; by_cases hk : k = j <;> simp [hk]
      rw [hupd, hφ_conj i _ hmem]
    have hd1 : HasDerivAt (fun w => φ i (Function.update ξ j w))
        (fderiv ℂ (φ i) ξ (Pi.single j 1)) (ξ j) := by
      have h1 := ((hφ_holo i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)).hasFDerivAt
      have hupd_eq : coordSlice ξ j (ξ j) = ξ := by ext k; by_cases hk : k = j <;> simp [coordSlice, hk]
      rw [← hupd_eq] at h1
      have hcomp := h1.comp_hasDerivAt (ξ j) (hasDerivAt_coordSlice ξ j (ξ j))
      simpa [Function.comp_def, coordSlice, hupd_eq] using hcomp
    have hd2 : HasDerivAt (fun w => φ i (Function.update (fun k => starRingEnd ℂ (ξ k)) j w))
        (fderiv ℂ (φ i) (fun k => starRingEnd ℂ (ξ k)) (Pi.single j 1)) (starRingEnd ℂ (ξ j)) := by
      have h1 := ((hφ_holo i).differentiableAt ((isOpen_stripD d).mem_nhds (hconj_mem ξ hξ))).hasFDerivAt
      have hupd_eq : coordSlice (fun k => starRingEnd ℂ (ξ k)) j (starRingEnd ℂ (ξ j)) =
          fun k => starRingEnd ℂ (ξ k) := by ext k; by_cases hk : k = j <;> simp [coordSlice, hk]
      rw [← hupd_eq] at h1
      have hcomp := h1.comp_hasDerivAt (starRingEnd ℂ (ξ j))
        (hasDerivAt_coordSlice (fun k => starRingEnd ℂ (ξ k)) j (starRingEnd ℂ (ξ j)))
      simpa [Function.comp_def, coordSlice, hupd_eq] using hcomp
    have hd2_conj : HasDerivAt (fun w => starRingEnd ℂ (φ i (Function.update (fun k => starRingEnd ℂ (ξ k)) j (starRingEnd ℂ w))))
        (starRingEnd ℂ (fderiv ℂ (φ i) (fun k => starRingEnd ℂ (ξ k)) (Pi.single j 1))) (ξ j) := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd2
      have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds |> fun ht => by simpa using ht) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
        exact fun h => ht (by simpa using congrArg (starRingEnd ℂ) h)
      have h2 := (Complex.continuous_conj.tendsto _).comp (h1.comp hconj_t)
      refine h2.congr fun t => ?_
      simp only [Function.comp_def, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hev : (fun w => starRingEnd ℂ (φ i (Function.update (fun k => starRingEnd ℂ (ξ k)) j (starRingEnd ℂ w)))) =ᶠ[𝓝 (ξ j)]
        (fun w => φ i (Function.update ξ j w)) := by
      filter_upwards [isOpen_stripHalf.mem_nhds (hξ j)] with w hw
      exact hslice_eq w hw
    exact (hd2_conj.congr_of_eventuallyEq hev.symm).unique hd1
  · rw [hc i j hij _ (hconj_mem ξ hξ), hc i j hij ξ hξ, ← Complex.cos_conj, map_sub,
      hφ_conj j ξ hξ, hφ_conj i ξ hξ]

/-- Derive `(TS_d)` coefficient symmetry from signed-permutation angle symmetry. -/
lemma ts_coeff_symm_of_angle_symm {d : ℕ} {C0 ε : ℝ} (sys : CompatibleTS d C0 ε)
    (φ : Fin d → (Fin d → ℂ) → ℂ)
    (hφ_holo : ∀ i, DifferentiableOn ℂ (φ i) (stripD d))
    (hΓ : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.Γcoef i j ξ = fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ))
    (hc : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, sys.cCoef i j ξ = Complex.cos (φ j ξ - φ i ξ))
    (π : Equiv.Perm (Fin d)) (s : Fin d → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (σ_θ : ℝ) (hστ : σ_θ = 1 ∨ σ_θ = -1)
    (hφ_lin : ∀ i, ∃ α : ℂ, ∀ ξ ∈ stripD d,
      φ (π i) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) = (σ_θ : ℂ) * φ i ξ + α)
    (hsin_sym : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      Complex.sin (φ (π j) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) -
        φ (π i) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k))) =
        (σ_θ : ℂ) * (s i : ℂ) * (s j : ℂ) * Complex.sin (φ j ξ - φ i ξ))
    (hcos_sym : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      Complex.cos (φ (π j) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) -
        φ (π i) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k))) =
        (s i : ℂ) * (s j : ℂ) * Complex.cos (φ j ξ - φ i ξ)) :
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.Γcoef (π i) (π j) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) = (s i : ℂ) * sys.Γcoef i j ξ) ∧
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
      sys.cCoef (π i) (π j) (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) =
        (s i : ℂ) * (s j : ℂ) * sys.cCoef i j ξ) := by
  let P_lin : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun ξ k => (s (π.symm k) : ℂ) * ξ (π.symm k)
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun c x => by ext k; simp; ring }
  let P : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := P_lin.toContinuousLinearMap
  have hP_mem : ∀ ξ ∈ stripD d, P ξ ∈ stripD d := fun ξ hξ k => by
    change |((s (π.symm k) : ℂ) * ξ (π.symm k)).im| < 1 / 2
    have him : ((s (π.symm k) : ℂ) * ξ (π.symm k)).im = s (π.symm k) * (ξ (π.symm k)).im := by simp
    rw [him, abs_mul]
    have habs : |s (π.symm k)| = 1 := by rcases hs (π.symm k) with h | h <;> simp [h]
    rw [habs, one_mul]; exact hξ (π.symm k)
  have hP_single : ∀ j : Fin d, P (Pi.single j 1) = (s j : ℂ) • Pi.single (π j) 1 := by
    intro j; ext k
    change (s (π.symm k) : ℂ) * (Pi.single j (1 : ℂ) : Fin d → ℂ) (π.symm k) =
      (s j : ℂ) * (Pi.single (π j) (1 : ℂ) : Fin d → ℂ) k
    by_cases hk : k = π j
    · subst hk; simp
    · have hne : π.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  refine ⟨fun i j hij ξ hξ => ?_, fun i j hij ξ hξ => ?_⟩
  · obtain ⟨α, hα⟩ := hφ_lin i
    have hcomp_eq : (fun η => φ (π i) (P η)) =ᶠ[𝓝 ξ] (fun η => (σ_θ : ℂ) * φ i η + α) := by
      filter_upwards [(isOpen_stripD d).mem_nhds hξ] with η hη
      exact hα η hη
    have hdL := ((hφ_holo (π i)).differentiableAt ((isOpen_stripD d).mem_nhds (hP_mem ξ hξ))).hasFDerivAt.comp ξ P.hasFDerivAt
    have hdR := (((hφ_holo i).differentiableAt ((isOpen_stripD d).mem_nhds hξ)).hasFDerivAt.const_mul (σ_θ : ℂ)).add_const α
    have heq_fd := (hdL.congr_of_eventuallyEq hcomp_eq.symm).unique hdR
    have hstep := congrArg (fun L => L (Pi.single j 1)) heq_fd
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hP_single j, map_smul] at hstep
    have hPeq : (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) = P ξ := rfl
    rw [hPeq, hΓ (π i) (π j) (π.injective.ne hij) (P ξ) (hP_mem ξ hξ), hΓ i j hij ξ hξ,
      ← hPeq, hsin_sym i j hij ξ hξ]
    have hsi : (s i : ℂ) ≠ 0 := by rcases hs i with h | h <;> simp [h]
    have hsj : (s j : ℂ) ≠ 0 := by rcases hs j with h | h <;> simp [h]
    have hst : (σ_θ : ℂ) ≠ 0 := by rcases hστ with h | h <;> simp [h]
    have hsi_sq : (s i : ℂ) * (s i : ℂ) = 1 := by rcases hs i with h | h <;> simp [h]
    have hsj_sq : (s j : ℂ) * (s j : ℂ) = 1 := by rcases hs j with h | h <;> simp [h]
    have hfd_val : fderiv ℂ (φ (π i)) (P ξ) (Pi.single (π j) 1) =
        (s j : ℂ) * (σ_θ : ℂ) * fderiv ℂ (φ i) ξ (Pi.single j 1) := by
      linear_combination (s j : ℂ) * hstep - fderiv ℂ (φ (π i)) (P ξ) (Pi.single (π j) 1) * hsj_sq
    rw [hPeq, hfd_val]
    have hsin_eq : (σ_θ : ℂ) * (s i : ℂ) * (s j : ℂ) * Complex.sin (φ j ξ - φ i ξ) =
        ((s j : ℂ) * (σ_θ : ℂ)) * ((s i : ℂ) * Complex.sin (φ j ξ - φ i ξ)) := by ring
    rw [hsin_eq, mul_div_mul_left _ _ (mul_ne_zero hsj hst)]
    by_cases hsn : Complex.sin (φ j ξ - φ i ξ) = 0
    · simp [hsn]
    · rcases hs i with h | h <;> simp [h, div_neg]
  · have hPeq : (fun k => (s (π.symm k) : ℂ) * ξ (π.symm k)) = P ξ := rfl
    rw [hPeq, hc (π i) (π j) (π.injective.ne hij) (P ξ) (hP_mem ξ hξ), hc i j hij ξ hξ,
      ← hPeq, hcos_sym i j hij ξ hξ]

/-- Extract the tight `4 * max ‖φ₁‖ ‖φ₃‖` bound on `Ω_{2π}` for any `(TS_3)` solution from `Lemma 3.2(1)`. -/
lemma ts3_darboux_slice_bound {C0 ε : ℝ} (hC0 : 0 ≤ C0) (hε : 0 ≤ ε)
    (hsmall : 33 * C0 * ε ≤ 1 / 2)
    (sys : CompatibleTS 3 C0 ε) {S : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hS : IsTSSolution sys S) (φ₁ φ₃ : HInftyAlpha)
    (hax0 : ∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φ₁ z)
    (hax2 : ∀ z ∈ stripHalf, S (Pi.single 2 z) 2 = φ₃ z)
    (hbdd : ∃ M : ℝ, ∀ p ∈ omega2Pi,
      Real.exp (-alphaWeight * |p.1.re|) * max ‖S ![p.1, 0, p.2] 0‖ ‖S ![p.1, 0, p.2] 2‖ ≤ M) :
    ∀ p ∈ omega2Pi,
      Real.exp (-alphaWeight * |p.1.re|) * max ‖S ![p.1, 0, p.2] 0‖ ‖S ![p.1, 0, p.2] 2‖ ≤
        4 * max φ₁.weightedNorm φ₃.weightedNorm := by
  obtain ⟨⟨UV, hUV_sol, hUV_bd⟩, hUV_uniq, hconst⟩ :=
    lemma_3_2_part1_darboux_2d_proved C0 ε hC0 hε hsmall sys φ₁ φ₃
  let emb : ℂ × ℂ → (Fin 3 → ℂ) := fun p => ![p.1, 0, p.2]
  have hemb_mem : ∀ p ∈ omega2Pi, emb p ∈ stripD 3 := fun p hp k => by
    fin_cases k
    · exact hp.1
    · change |(0 : ℂ).im| < 1 / 2; simp
    · exact hp.2.1
  have hemb_diff : Differentiable ℂ emb := by
    rw [differentiable_pi]; intro k
    fin_cases k
    · exact differentiable_fst
    · exact differentiable_const 0
    · exact differentiable_snd
  have hS_darb : DifferentiableOn ℂ (fun p : ℂ × ℂ => S (emb p) 0) omega2Pi ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ => S (emb p) 2) omega2Pi ∧
      (∃ M : ℝ, ∀ p ∈ omega2Pi,
        Real.exp (-alphaWeight * |p.1.re|) * max ‖S (emb p) 0‖ ‖S (emb p) 2‖ ≤ M) ∧
      (∀ p ∈ omega2Pi,
        S (emb p) 0 = φ₁ p.1 + ∫ t in (0 : ℝ)..1,
          sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
          (S (emb (p.1, (t : ℂ) * p.2)) 2 -
            sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * S (emb (p.1, (t : ℂ) * p.2)) 0) * p.2) ∧
      (∀ p ∈ omega2Pi,
        S (emb p) 2 = φ₃ p.2 + ∫ t in (0 : ℝ)..1,
          sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2] *
          (S (emb ((t : ℂ) * p.1, p.2)) 0 -
            sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2] * S (emb ((t : ℂ) * p.1, p.2)) 2) * p.1) := by
    refine ⟨(hS.1 0).comp hemb_diff.differentiableOn hemb_mem,
      (hS.1 2).comp hemb_diff.differentiableOn hemb_mem, hbdd, fun p hp => ?_, fun p hp => ?_⟩
    · have hseg := segInt_fderiv_eq_sub 2 (hS.1 0) (hemb_mem p hp)
      have hupd0 : Function.update (emb p) 2 0 = Pi.single 0 p.1 := by
        ext k; fin_cases k <;> simp [emb]
      have hupdt : ∀ t : ℝ, Function.update (emb p) 2 ((t : ℂ) * p.2) = emb (p.1, (t : ℂ) * p.2) := fun t => by
        ext k; fin_cases k <;> simp [emb]
      rw [hupd0, hax0 p.1 hp.1] at hseg
      unfold segInt at hseg
      have hcongr : ∫ t in (0 : ℝ)..1,
          fderiv ℂ (fun η => S η 0) (Function.update (emb p) 2 ((t : ℂ) * emb p 2)) (Pi.single 2 1) * emb p 2 =
          ∫ t in (0 : ℝ)..1,
            sys.Γcoef 0 2 ![p.1, 0, (t : ℂ) * p.2] *
            (S (emb (p.1, (t : ℂ) * p.2)) 2 -
              sys.cCoef 0 2 ![p.1, 0, (t : ℂ) * p.2] * S (emb (p.1, (t : ℂ) * p.2)) 0) * p.2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hmemt : emb (p.1, (t : ℂ) * p.2) ∈ stripD 3 := by
          rw [← hupdt t]; exact update_mul_mem_stripD (hemb_mem p hp) 2 ht
        have hemb2 : emb p 2 = p.2 := rfl
        rw [hemb2, hupdt t, hS.2 0 2 (by decide) _ hmemt]
      rw [hcongr] at hseg
      linear_combination -hseg
    · have hseg := segInt_fderiv_eq_sub 0 (hS.1 2) (hemb_mem p hp)
      have hupd0 : Function.update (emb p) 0 0 = Pi.single 2 p.2 := by
        ext k; fin_cases k <;> simp [emb]
      have hupdt : ∀ t : ℝ, Function.update (emb p) 0 ((t : ℂ) * p.1) = emb ((t : ℂ) * p.1, p.2) := fun t => by
        ext k; fin_cases k <;> simp [emb]
      rw [hupd0, hax2 p.2 hp.2.1] at hseg
      unfold segInt at hseg
      have hcongr : ∫ t in (0 : ℝ)..1,
          fderiv ℂ (fun η => S η 2) (Function.update (emb p) 0 ((t : ℂ) * emb p 0)) (Pi.single 0 1) * emb p 0 =
          ∫ t in (0 : ℝ)..1,
            sys.Γcoef 2 0 ![(t : ℂ) * p.1, 0, p.2] *
            (S (emb ((t : ℂ) * p.1, p.2)) 0 -
              sys.cCoef 2 0 ![(t : ℂ) * p.1, 0, p.2] * S (emb ((t : ℂ) * p.1, p.2)) 2) * p.1 := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hmemt : emb ((t : ℂ) * p.1, p.2) ∈ stripD 3 := by
          rw [← hupdt t]; exact update_mul_mem_stripD (hemb_mem p hp) 0 ht
        have hemb0 : emb p 0 = p.1 := rfl
        rw [hemb0, hupdt t, hS.2 2 0 (by decide) _ hmemt]
      rw [hcongr] at hseg
      linear_combination -hseg
  intro p hp
  have heq := hUV_uniq (fun q => S (emb q) 0, fun q => S (emb q) 2) UV hS_darb hUV_sol p hp
  have h1 := hUV_bd p hp
  rw [← heq.1, ← heq.2] at h1
  exact le_trans h1 hconst

/-- Multivariable Schwarz reflection on `complexPolydisk R0 δ`: a holomorphic function real on
`realPolydisk R0 δ` satisfies `conj (f (conj R)) = f R` on all of `complexPolydisk R0 δ`. -/
lemma holo_conj_of_real_on_polydisk {d : ℕ} {R0 : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (complexPolydisk R0 δ))
    (hreal : ∀ R ∈ realPolydisk R0 δ, (f (fun j => (R j : ℂ))).im = 0) :
    ∀ R ∈ complexPolydisk R0 δ, starRingEnd ℂ (f (fun j => starRingEnd ℂ (R j))) = f R := by
  have hopen : IsOpen (complexPolydisk R0 δ) := by
    have heq : complexPolydisk R0 δ = ball (fun j => (R0 j : ℂ)) δ := by
      ext R; simp [complexPolydisk, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
    rw [heq]; exact isOpen_ball
  have hind : ∀ m : ℕ, ∀ R ∈ complexPolydisk R0 δ, (∀ k : Fin d, m ≤ (k : ℕ) → (R k).im = 0) →
      starRingEnd ℂ (f (fun j => starRingEnd ℂ (R j))) = f R := by
    intro m
    induction m with
    | zero =>
      intro R hR him
      have hRreal : (fun j => (R j).re) ∈ realPolydisk R0 δ := fun j => by
        have h1 := hR j
        have h2 : R j = ((R j).re : ℂ) := Complex.ext rfl (by simp [him j (Nat.zero_le _)])
        rw [h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
        exact h1
      have hReq : R = fun j => ((R j).re : ℂ) := by
        ext j; exact Complex.ext rfl (by simp [him j (Nat.zero_le _)])
      have hRconj : (fun j => starRingEnd ℂ (R j)) = R := by
        ext j; exact Complex.ext rfl (by simp [him j (Nat.zero_le _)])
      rw [hRconj]
      have him_f : (f R).im = 0 := by rw [hReq]; exact hreal _ hRreal
      exact Complex.ext rfl (by simp [him_f])
    | succ m ih =>
      intro R hR him
      by_cases hm : m < d
      · let k₀ : Fin d := ⟨m, hm⟩
        let U : Set ℂ := ball ((R0 k₀ : ℝ) : ℂ) δ
        let g1 : ℂ → ℂ := fun z => f (Function.update R k₀ z)
        let g2 : ℂ → ℂ := fun z => starRingEnd ℂ (f (Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ z)))
        have hmaps : ∀ z ∈ U, Function.update R k₀ z ∈ complexPolydisk R0 δ := fun z hz j => by
          by_cases hj : j = k₀
          · subst hj; simpa [U, Metric.mem_ball, dist_eq_norm] using hz
          · simpa [hj] using hR j
        have hmaps_c : ∀ z ∈ U, Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ z) ∈ complexPolydisk R0 δ :=
          fun z hz j => by
            by_cases hj : j = k₀
            · subst hj
              have h1 : ‖starRingEnd ℂ z - (R0 k₀ : ℂ)‖ = ‖z - (R0 k₀ : ℂ)‖ := by
                have : starRingEnd ℂ z - (R0 k₀ : ℂ) = starRingEnd ℂ (z - (R0 k₀ : ℂ)) := by simp
                rw [this, Complex.norm_conj]
              simpa [h1, U, Metric.mem_ball, dist_eq_norm] using hz
            · have h1 : ‖starRingEnd ℂ (R j) - (R0 j : ℂ)‖ = ‖R j - (R0 j : ℂ)‖ := by
                have : starRingEnd ℂ (R j) - (R0 j : ℂ) = starRingEnd ℂ (R j - (R0 j : ℂ)) := by simp
                rw [this, Complex.norm_conj]
              simpa [hj, h1] using hR j
        have hg1_diff : DifferentiableOn ℂ g1 U := fun z hz =>
          ((hf.differentiableAt (hopen.mem_nhds (hmaps z hz))).comp z
            (hasDerivAt_coordSlice R k₀ z).differentiableAt).differentiableWithinAt
        have hg2_diff : DifferentiableOn ℂ g2 U := fun z hz => by
          have hd_raw : HasDerivAt (fun w => f (Function.update (fun j => starRingEnd ℂ (R j)) k₀ w))
              (fderiv ℂ f (Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ z)) (Pi.single k₀ 1))
              (starRingEnd ℂ z) :=
            ((hf.differentiableAt (hopen.mem_nhds (hmaps_c z hz))).hasFDerivAt.comp_hasDerivAt
              (starRingEnd ℂ z) (hasDerivAt_coordSlice (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ z)))
          have hd : HasDerivAt g2
              (starRingEnd ℂ (fderiv ℂ f (Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ z)) (Pi.single k₀ 1))) z := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd_raw
            have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                ((Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds |> fun ht => by simpa using ht) ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
              exact fun hc => ht (by simpa using congrArg (starRingEnd ℂ) hc)
            refine ((Complex.continuous_conj.tendsto _).comp (h1.comp hconj_t)).congr fun t => ?_
            simp only [Function.comp_def, smul_eq_mul, g2, map_mul, map_inv₀, map_sub, map_add,
              RingHomCompTriple.comp_apply, RingHom.id_apply]
          exact hd.differentiableAt.differentiableWithinAt
        have hfreq : ∃ᶠ z in 𝓝[≠] ((R0 k₀ : ℝ) : ℂ), g2 z = g1 z := by
          change ∃ᶠ z in 𝓝[≠] ((R0 k₀ : ℝ) : ℂ), z ∈ {w : ℂ | g2 w = g1 w}
          rw [← mem_closure_ne_iff_frequently_within, Metric.mem_closure_iff]
          intro ε hε
          let t : ℝ := min (ε / 2) (δ / 2)
          have htpos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
          have htδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
          refine ⟨((R0 k₀ + t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
          · have hmemU : ((R0 k₀ + t : ℝ) : ℂ) ∈ U := by
              rw [Metric.mem_ball, dist_eq_norm, show ((R0 k₀ + t : ℝ) : ℂ) - (R0 k₀ : ℂ) = (t : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]; exact htδ
            have hupd_eq : Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ ((R0 k₀ + t : ℝ) : ℂ)) =
                fun j => starRingEnd ℂ (Function.update R k₀ ((R0 k₀ + t : ℝ) : ℂ) j) := by
              ext j; by_cases hj : j = k₀ <;> simp [hj]
            change starRingEnd ℂ (f (Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ ((R0 k₀ + t : ℝ) : ℂ)))) =
              f (Function.update R k₀ ((R0 k₀ + t : ℝ) : ℂ))
            rw [hupd_eq]
            apply ih (Function.update R k₀ ((R0 k₀ + t : ℝ) : ℂ)) (hmaps _ hmemU)
            intro k hk
            by_cases hkk : k = k₀
            · subst hkk; simp
            · have hkgt : m + 1 ≤ (k : ℕ) := by
                have : (k : ℕ) ≠ m := fun h => hkk (Fin.ext h)
                omega
              simpa [hkk] using him k hkgt
          · simp only [mem_singleton_iff]
            intro heq
            have : t = 0 := by
              have := congrArg Complex.re heq; simp at this; linarith
            linarith
          · rw [dist_eq_norm, show ((R0 k₀ : ℝ) : ℂ) - ((R0 k₀ + t : ℝ) : ℂ) = -(t : ℂ) by push_cast; ring,
              norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        have heq_on := (hg2_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
          (hg1_diff.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hδ) hfreq
        have hRk0 : R k₀ ∈ U := by simpa [U, Metric.mem_ball, dist_eq_norm] using hR k₀
        have hres := heq_on hRk0
        have hupd1 : Function.update R k₀ (R k₀) = R := Function.update_eq_self k₀ R
        have hupd2 : Function.update (fun j => starRingEnd ℂ (R j)) k₀ (starRingEnd ℂ (R k₀)) =
            fun j => starRingEnd ℂ (R j) := Function.update_eq_self k₀ (fun j => starRingEnd ℂ (R j))
        simpa [g1, g2, hupd1, hupd2] using hres
      · exact ih R hR (fun k hk => him k (by omega))
  intro R hR
  exact hind d R hR (fun k hk => by omega)

/-- 1D Cauchy power-series expansion on `closedBall c R` in `intervalIntegral` form. -/
private lemma hasSum_cauchy_1d {g : ℂ → ℂ} {c h : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall c R)) (hh : ‖h‖ < R) :
    HasSum (fun k : ℕ =>
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
            g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k)
      (g (c + h)) := by
  have hmem : c + h ∈ ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hdiff_cl : DiffContOnCl ℂ g (ball c R) :=
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
  have hcif := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hmem
  have hcif_int : g (c + h) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)⁻¹ *
          g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [← hcif]
    unfold circleIntegral
    simp only [deriv_circleMap, circleMap, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hRe_ne : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hRne hexp_ne
    have hsub_ne : c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (c + h) ≠ 0 := by
      have hnorm : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one]
      intro h0
      have heq : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = h := by linear_combination h0
      rw [heq] at hnorm; linarith
    have h1sub : 1 - h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (c + h)) *
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      field_simp [hRe_ne]; ring
    have h1sub_ne : 1 - h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ≠ 0 := by
      rw [h1sub]; exact mul_ne_zero hsub_ne (inv_ne_zero hRe_ne)
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [h1sub]
    push_cast
    field_simp [hpi_ne, Complex.I_ne_zero, hRe_ne, hsub_ne]
    ring
  obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hg.continuousOn
  let M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ w ∈ closedBall c R, ‖g w‖ ≤ M' := fun w hw => le_trans (hM w hw) (le_max_left _ _)
  have hq : ‖h‖ / R < 1 := (div_lt_one hR).mpr hh
  have hq0 : 0 ≤ ‖h‖ / R := div_nonneg (norm_nonneg _) hR.le
  have htsum_eq : ∀ θ : ℝ,
      (1 - h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)⁻¹ *
          g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ∑' k : ℕ, (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
          g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k := by
    intro θ
    have hu : ‖h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ = ‖h‖ / R := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv]
    have hgeom : (1 - h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)⁻¹ =
        ∑' k : ℕ, (h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ k :=
      (tsum_geometric_of_norm_lt_one (hu.trans_lt hq)).symm
    rw [hgeom, ← tsum_mul_right]
    congr 1; ext k; rw [mul_pow]; ring
  have hcont_k : ∀ k : ℕ, Continuous (fun θ : ℝ =>
      (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k) := by
    intro k
    have hcirc_cont : Continuous (fun θ : ℝ => c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have hcirc_mem : ∀ θ : ℝ, c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedBall c R := fun θ => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg_cont : Continuous (fun θ : ℝ => g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
      hg.continuousOn.comp_continuous hcirc_cont hcirc_mem
    have hinv_cont : Continuous (fun θ : ℝ => ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))
    exact ((hinv_cont.pow k).mul hg_cont).mul continuous_const
  have hterm_le : ∀ k : ℕ, ∀ θ : ℝ,
      ‖(((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k‖ ≤ M' * (‖h‖ / R) ^ k := by
    intro k θ
    have hmemθ : c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc (R⁻¹ ^ k * ‖g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) * ‖h‖ ^ k
        ≤ (R⁻¹ ^ k * M') * ‖h‖ ^ k := by gcongr; exact hM' _ hmemθ
      _ = M' * (‖h‖ / R) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
  have hsum_int : HasSum (fun k : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - h * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)⁻¹ *
          g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun k θ => (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k)
      (bound := fun k _ => M' * (‖h‖ / R) ^ k)
      (fun k => (hcont_k k).aestronglyMeasurable)
      (fun k => ae_of_all _ fun θ _ => hterm_le k θ)
      (ae_of_all _ fun _ _ => (summable_geometric_of_lt_one hq0 hq).mul_left M')
      intervalIntegrable_const
      (ae_of_all _ fun θ _ => ?_)
    have hsumm : Summable (fun k : ℕ => (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        g (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h ^ k) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left M') (fun k => hterm_le k θ)
    rw [htsum_eq θ]
    exact hsumm.hasSum
  have hscaled := hsum_int.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  rw [← hcif_int] at hscaled
  refine hscaled.congr_fun fun k => ?_
  rw [intervalIntegral.integral_mul_const, mul_assoc]

/-- Recursive multivariable Cauchy coefficient `c_α` on the polydisk of radius `R` around `x₀`. -/
private noncomputable def multiCauchyCoeff :
    ∀ {d : ℕ}, ((Fin d → ℂ) → ℂ) → (Fin d → ℂ) → ℝ → (Fin d → ℕ) → ℂ
  | 0, f, _, _, _ => f Fin.elim0
  | _ + 1, f, x₀, R, α =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (α 0) *
          multiCauchyCoeff (fun y => f (Fin.cons (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) y))
            (Fin.tail x₀) R (Fin.tail α)

/-- Finite set of multi-indices `α : Fin d → ℕ` of total degree `∑ j, α j = n`. -/
private def multiIndexSet (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1))).filter (fun α => ∑ j : Fin d, α j = n)

private lemma mem_multiIndexSet {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexSet d n ↔ ∑ j : Fin d, α j = n := by
  simp only [multiIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum j
  have hle : α j ≤ ∑ k : Fin d, α k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma card_multiIndexSet_le (d n : ℕ) : (multiIndexSet d n).card ≤ (n + 1) ^ d := by
  calc (multiIndexSet d n).card
      ≤ (Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1))).card := Finset.card_filter_le _ _
    _ = (n + 1) ^ d := by simp [Fintype.card_piFinset]

private lemma norm_multiCauchyCoeff_le : ∀ {d : ℕ} (f : (Fin d → ℂ) → ℂ) (x₀ : Fin d → ℂ)
    {R M : ℝ} (_hR : 0 < R) (_hM : 0 ≤ M)
    (_hfM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) (α : Fin d → ℕ),
    ‖multiCauchyCoeff f x₀ R α‖ ≤ M * R⁻¹ ^ (∑ j : Fin d, α j)
  | 0, f, x₀, R, _, hR, _, hfM, α => by
      simp only [multiCauchyCoeff, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one]
      have h0 : Fin.elim0 ∈ closedBall x₀ R := by
        rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]; intro j; exact j.elim0
      exact hfM _ h0
  | d + 1, f, x₀, R, M, hR, hM, hfM, α => by
      unfold multiCauchyCoeff
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hbound : ∀ θ : ℝ,
          ‖((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (α 0) *
            multiCauchyCoeff (fun y => f (Fin.cons (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) y))
              (Fin.tail x₀) R (Fin.tail α)‖ ≤ M * R⁻¹ ^ (∑ j : Fin (d + 1), α j) := by
        intro θ
        have hih := norm_multiCauchyCoeff_le
          (fun y => f (Fin.cons (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) y))
          (Fin.tail x₀) hR hM (fun y hy => by
            apply hfM
            rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]
            intro j
            refine Fin.cases ?_ (fun k => ?_) j
            · simp only [Fin.cons_zero, Pi.sub_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
            · simp only [Fin.cons_succ, Pi.sub_apply]
              rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le] at hy
              exact hy k)
          (Fin.tail α)
        rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, Fin.sum_univ_succ]
        calc R⁻¹ ^ α 0 * ‖multiCauchyCoeff _ _ _ _‖
            ≤ R⁻¹ ^ α 0 * (M * R⁻¹ ^ ∑ k : Fin d, α k.succ) :=
              mul_le_mul_of_nonneg_left (by simpa [Fin.tail] using hih) (by positivity)
          _ = M * (R⁻¹ ^ α 0 * R⁻¹ ^ ∑ k : Fin d, α k.succ) := by ring
          _ = M * R⁻¹ ^ (α 0 + ∑ k : Fin d, α k.succ) := by rw [← pow_add]
      have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (α 0) *
            multiCauchyCoeff (fun y => f (Fin.cons (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) y))
              (Fin.tail x₀) R (Fin.tail α)‖ ≤
          (M * R⁻¹ ^ (∑ j : Fin (d + 1), α j)) * (2 * Real.pi) := by
        calc _ ≤ (M * R⁻¹ ^ (∑ j : Fin (d + 1), α j)) * |2 * Real.pi - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => hbound θ)
          _ = (M * R⁻¹ ^ (∑ j : Fin (d + 1), α j)) * (2 * Real.pi) := by
              rw [sub_zero, abs_of_pos (by positivity)]
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
          ≤ (2 * Real.pi)⁻¹ * ((M * R⁻¹ ^ (∑ j : Fin (d + 1), α j)) * (2 * Real.pi)) := by gcongr
        _ = M * R⁻¹ ^ (∑ j : Fin (d + 1), α j) := by field_simp [Real.pi_ne_zero]

/-- Generalized continuity of `multiCauchyCoeff` in any topological parameter `T`. -/
private lemma continuous_multiCauchyCoeff_top {T : Type*} [TopologicalSpace T] : ∀ {d : ℕ}
    {F : T → (Fin d → ℂ) → ℂ} {x₀ : Fin d → ℂ} {R : ℝ} (_hR : 0 < R)
    (_hcont : ContinuousOn (fun p : T × (Fin d → ℂ) => F p.1 p.2) (Set.univ ×ˢ closedBall x₀ R))
    (α : Fin d → ℕ),
    Continuous (fun t : T => multiCauchyCoeff (F t) x₀ R α)
  | 0, F, x₀, R, hR, hcont, α => by
      simp only [multiCauchyCoeff]
      have h0 : Fin.elim0 ∈ closedBall x₀ R := by
        rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]; intro j; exact j.elim0
      exact hcont.comp_continuous (continuous_id.prodMk continuous_const) (fun t => ⟨trivial, h0⟩)
  | d + 1, F, x₀, R, hR, hcont, α => by
      unfold multiCauchyCoeff
      refine continuous_const.mul ?_
      have hjoint : Continuous (fun p : T × ℝ =>
          ((R : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹ ^ (α 0) *
            multiCauchyCoeff
              (fun y => F p.1 (Fin.cons (x₀ 0 + (R : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) y))
              (Fin.tail x₀) R (Fin.tail α)) := by
        have h1 : Continuous (fun p : T × ℝ => ((R : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))⁻¹ ^ (α 0)) :=
          (Continuous.inv₀ (by fun_prop) (fun p => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
            (Complex.exp_ne_zero _))).pow (α 0)
        have hcons_cont : Continuous (fun q : (T × ℝ) × (Fin d → ℂ) =>
            (q.1.1, Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((q.1.2 : ℂ) * Complex.I)) q.2)) := by
          refine (continuous_fst.comp continuous_fst).prodMk ?_
          rw [continuous_pi_iff]; intro j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp only [Fin.cons_zero]; fun_prop
          · simp only [Fin.cons_succ]; exact (continuous_apply k).comp continuous_snd
        have hcont' : ContinuousOn (fun q : (T × ℝ) × (Fin d → ℂ) =>
            F q.1.1 (Fin.cons (x₀ 0 + (R : ℂ) * Complex.exp ((q.1.2 : ℂ) * Complex.I)) q.2))
            (Set.univ ×ˢ closedBall (Fin.tail x₀) R) := by
          refine hcont.comp hcons_cont.continuousOn fun q hq => ⟨trivial, ?_⟩
          rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]
          intro j; refine Fin.cases ?_ (fun k => ?_) j
          · simp only [Fin.cons_zero, Pi.sub_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
          · simp only [Fin.cons_succ, Pi.sub_apply]
            have hq2 := hq.2
            rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le] at hq2
            exact hq2 k
        exact h1.mul (continuous_multiCauchyCoeff_top hR hcont' (Fin.tail α))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)

/-- Helper: `∑_m (m + 1)^d * q^m` is summable for `0 ≤ q < 1`. -/
private lemma summable_succ_pow_mul_geom (d : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) ^ d) * q ^ m) := by
  have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ d) * q ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one (r := q) d (by rwa [Real.norm_of_nonneg hq0])
  rcases hq0.eq_or_lt with h0 | hpos
  · rw [← h0]; apply summable_of_ne_finset_zero (s := {0}); intro m hm
    simp only [Finset.mem_singleton] at hm; simp [zero_pow hm]
  · refine (((summable_nat_add_iff 1).mpr h1).mul_right q⁻¹).congr fun m => ?_
    rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hpos.ne']; push_cast; ring

/-- Helper: inductive `Fin`-indexing for any multi-index `α : Fin d → ℕ` with `∑ j, α j = n`. -/
private lemma exists_monomial_idx : ∀ {d n : ℕ} (α : Fin d → ℕ), ∑ j : Fin d, α j = n →
    ∃ idx : Fin n → Fin d, ∀ h : Fin d → ℂ, ∏ a : Fin n, h (idx a) = ∏ j : Fin d, (h j) ^ (α j)
  | 0, n, α, hα => by
      have hn : n = 0 := by simpa using hα.symm
      subst hn
      exact ⟨Fin.elim0, fun _ => by simp⟩
  | d + 1, n, α, hα => by
      let m : ℕ := ∑ k : Fin d, α k.succ
      have hnm : α 0 + m = n := by simpa [Fin.sum_univ_succ, m] using hα
      obtain ⟨idx', hidx'⟩ := exists_monomial_idx (n := m) (Fin.tail α) rfl
      let idx : Fin n → Fin (d + 1) := fun a =>
        if hlt : a.1 < α 0 then 0 else (idx' ⟨a.1 - α 0, by have := a.2; omega⟩).succ
      refine ⟨idx, fun h => ?_⟩
      subst hnm
      rw [Fin.prod_univ_add, Fin.prod_univ_succ]
      congr 1
      · have hleft : ∀ a : Fin (α 0), h (idx (Fin.castAdd m a)) = h 0 := fun a => by
          simp [idx, a.2]
        simp_rw [hleft, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · have hright : ∀ b : Fin m, h (idx (Fin.natAdd (α 0) b)) = (Fin.tail h) (idx' b) := fun b => by
          have hnot : ¬ (α 0 + b.1 < α 0) := by omega
          simp [idx, hnot, Fin.tail]
        simp_rw [hright]
        simpa [Fin.tail] using hidx' (Fin.tail h)

/-- Helper: row-wise `HasSum` step for `hasSum_multiCauchyCoeff_succ`. -/
private lemma hasSum_multiCauchyCoeff_row {d : ℕ}
    (ih : ∀ {f : (Fin d → ℂ) → ℂ} {x₀ h : Fin d → ℂ} {R : ℝ},
      0 < R → DifferentiableOn ℂ f (closedBall x₀ R) → ‖h‖ < R →
      HasSum (fun n : ℕ => ∑ α ∈ multiIndexSet d n, multiCauchyCoeff f x₀ R α * ∏ j : Fin d, (h j) ^ (α j))
        (f (x₀ + h)))
    {f : (Fin (d + 1) → ℂ) → ℂ} {x₀ h : Fin (d + 1) → ℂ} {R M : ℝ}
    (hR : 0 < R) (hM0' : 0 ≤ M) (hf : DifferentiableOn ℂ f (closedBall x₀ R))
    (hfM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) (hhtail : ‖Fin.tail h‖ < R) (k : ℕ) :
    HasSum (fun m : ℕ =>
      ∑ β ∈ multiIndexSet d m,
        multiCauchyCoeff f x₀ R (Fin.cons k β) * ((h 0) ^ k * ∏ j : Fin d, (Fin.tail h j) ^ (β j)))
      ((((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
            f (Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Fin.tail x₀ + Fin.tail h))) * (h 0) ^ k) := by
  let y : Fin d → ℂ := Fin.tail x₀ + Fin.tail h
  let Fθ : ℝ → (Fin d → ℂ) → ℂ := fun θ z =>
    f (Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z)
  have hFθ_cont : ContinuousOn (fun p : ℝ × (Fin d → ℂ) => Fθ p.1 p.2)
      (Set.univ ×ˢ closedBall (Fin.tail x₀) R) := by
    have hc : Continuous (fun p : ℝ × (Fin d → ℂ) =>
        Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)) p.2) := by
      rw [continuous_pi_iff]; intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_snd
    refine hf.continuousOn.comp hc.continuousOn fun p hp => ?_
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]; intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, Pi.sub_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
    · simp only [Fin.cons_succ, Pi.sub_apply]
      have h2 := hp.2; rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le] at h2
      exact h2 i
  have hFθ_ih : ∀ θ : ℝ, HasSum (fun m : ℕ =>
      ∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
        ∏ j : Fin d, (Fin.tail h j) ^ (β j)) (Fθ θ y) := by
    intro θ
    have hFdiff : DifferentiableOn ℂ (Fθ θ) (closedBall (Fin.tail x₀) R) := by
      have hmaps : Set.MapsTo (fun z : Fin d → ℂ =>
            Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z)
          (closedBall (Fin.tail x₀) R) (closedBall x₀ R) := fun z hz => by
        rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]; intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero, Pi.sub_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
        · simp only [Fin.cons_succ, Pi.sub_apply]
          rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le] at hz; exact hz i
      have hcd : Differentiable ℂ (fun z : Fin d → ℂ =>
          Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z) := by
        rw [differentiable_pi]; intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero]; exact differentiable_const _
        · simp only [Fin.cons_succ]; exact differentiable_apply i
      exact hf.comp hcd.differentiableOn hmaps
    exact ih hR hFdiff hhtail
  let r_tail : ℝ := ‖Fin.tail h‖ / R
  have hrt0 : 0 ≤ r_tail := div_nonneg (norm_nonneg _) hR.le
  have hrt1 : r_tail < 1 := (div_lt_one hR).mpr hhtail
  have hterm_le : ∀ m : ℕ, ∀ θ : ℝ,
      ‖((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        (∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
          ∏ j : Fin d, (Fin.tail h j) ^ (β j))‖ ≤
      R⁻¹ ^ k * M * ((m + 1 : ℝ) ^ d * r_tail ^ m) := by
    intro m θ
    rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum_le : ‖∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
        ∏ j : Fin d, (Fin.tail h j) ^ (β j)‖ ≤ M * ((m + 1 : ℝ) ^ d * r_tail ^ m) := by
      calc ‖∑ β ∈ multiIndexSet d m, _‖
          ≤ ∑ β ∈ multiIndexSet d m, ‖multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
              ∏ j : Fin d, (Fin.tail h j) ^ (β j)‖ := norm_sum_le _ _
        _ ≤ ∑ _β ∈ multiIndexSet d m, (M * r_tail ^ m) := by
            apply Finset.sum_le_sum; intro β hβ
            have hβsum : ∑ j : Fin d, β j = m := mem_multiIndexSet.mp hβ
            have hcβ := norm_multiCauchyCoeff_le (Fθ θ) (Fin.tail x₀) hR hM0' (fun z hz => by
              apply hfM; rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]
              intro j; refine Fin.cases ?_ (fun i => ?_) j
              · simp only [Fin.cons_zero, Pi.sub_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
              · simp only [Fin.cons_succ, Pi.sub_apply]
                rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le] at hz; exact hz i) β
            rw [hβsum] at hcβ
            have hprod : ‖∏ j : Fin d, (Fin.tail h j) ^ (β j)‖ ≤ ‖Fin.tail h‖ ^ m := by
              rw [norm_prod]
              calc ∏ j : Fin d, ‖(Fin.tail h j) ^ (β j)‖
                  = ∏ j : Fin d, ‖Fin.tail h j‖ ^ (β j) := by simp [norm_pow]
                _ ≤ ∏ j : Fin d, ‖Fin.tail h‖ ^ (β j) := by
                    gcongr with j _
                    exact norm_le_pi_norm (Fin.tail h) j
                _ = ‖Fin.tail h‖ ^ (∑ j : Fin d, β j) := by rw [Finset.prod_pow_eq_pow_sum]
                _ = ‖Fin.tail h‖ ^ m := by rw [hβsum]
            rw [norm_mul]
            calc ‖multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β‖ * ‖∏ j : Fin d, (Fin.tail h j) ^ (β j)‖
                ≤ (M * R⁻¹ ^ m) * ‖Fin.tail h‖ ^ m := by gcongr
              _ = M * r_tail ^ m := by dsimp only [r_tail]; rw [div_eq_mul_inv, mul_pow]; ring
        _ = ((multiIndexSet d m).card : ℝ) * (M * r_tail ^ m) := by simp
        _ ≤ ((m + 1 : ℝ) ^ d) * (M * r_tail ^ m) := by
            gcongr; exact_mod_cast card_multiIndexSet_le d m
        _ = M * ((m + 1 : ℝ) ^ d * r_tail ^ m) := by ring
    calc R⁻¹ ^ k * ‖∑ β ∈ multiIndexSet d m, _‖
        ≤ R⁻¹ ^ k * (M * ((m + 1 : ℝ) ^ d * r_tail ^ m)) := by gcongr
      _ = R⁻¹ ^ k * M * ((m + 1 : ℝ) ^ d * r_tail ^ m) := by ring
  have hpoly_sum : Summable (fun m : ℕ => R⁻¹ ^ k * M * ((m + 1 : ℝ) ^ d * r_tail ^ m)) :=
    (summable_succ_pow_mul_geom d hrt0 hrt1).mul_left (R⁻¹ ^ k * M)
  have hdom : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        (∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
          ∏ j : Fin d, (Fin.tail h j) ^ (β j)))
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k * Fθ θ y) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun m θ => ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        (∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
          ∏ j : Fin d, (Fin.tail h j) ^ (β j)))
      (bound := fun m _ => R⁻¹ ^ k * M * ((m + 1 : ℝ) ^ d * r_tail ^ m))
      (fun m => by
        have hinv : Continuous (fun θ : ℝ => ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k) :=
          (Continuous.inv₀ (by fun_prop) (fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
            (Complex.exp_ne_zero _))).pow k
        have hsum_c : Continuous (fun θ : ℝ =>
            ∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
              ∏ j : Fin d, (Fin.tail h j) ^ (β j)) :=
          continuous_finsetSum _ fun β _ =>
            (continuous_multiCauchyCoeff_top hR hFθ_cont β).mul continuous_const
        exact (hinv.mul hsum_c).aestronglyMeasurable)
      (fun m => ae_of_all _ fun θ _ => hterm_le m θ)
      (ae_of_all _ fun _ _ => hpoly_sum)
      intervalIntegrable_const
      (ae_of_all _ fun θ _ => (hFθ_ih θ).mul_left _)
  have hsc := (hdom.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)).mul_right ((h 0) ^ k)
  refine hsc.congr_fun fun m => ?_
  have hint_sum : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        (∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
          ∏ j : Fin d, (Fin.tail h j) ^ (β j)) =
      ∑ β ∈ multiIndexSet d m,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
            multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β) *
          ∏ j : Fin d, (Fin.tail h j) ^ (β j) := by
    have hrew : (fun θ : ℝ => ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
        (∑ β ∈ multiIndexSet d m, multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β *
          ∏ j : Fin d, (Fin.tail h j) ^ (β j))) =
        fun θ : ℝ => ∑ β ∈ multiIndexSet d m,
          (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
            multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β) *
            ∏ j : Fin d, (Fin.tail h j) ^ (β j) := by
      ext θ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _; ring
    rw [hrew, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro β _; rw [intervalIntegral.integral_mul_const]
    · intro β _
      have hinv : Continuous (fun θ : ℝ => ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k) :=
        (Continuous.inv₀ (by fun_prop) (fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
          (Complex.exp_ne_zero _))).pow k
      exact ((hinv.mul (continuous_multiCauchyCoeff_top hR hFθ_cont β)).mul continuous_const).intervalIntegrable _ _
  rw [hint_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro β _
  have hmc : multiCauchyCoeff f x₀ R (Fin.cons k β) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
          multiCauchyCoeff (Fθ θ) (Fin.tail x₀) R β := rfl
  rw [hmc]
  ring

private lemma hasSum_antidiagonal_of_prod {f : ℕ × ℕ → ℂ} {s : ℂ}
    (hs : Summable f) (hf : HasSum f s) :
    HasSum (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, f p) s := by
  have hfib : HasSum (fun q : Σ n : ℕ, {p : ℕ × ℕ // p.1 + p.2 = n} => f q.2.1) s :=
    (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)).hasSum_iff.mpr hf
  have hcol := hfib.sigma (fun n => (hs.subtype _).hasSum)
  refine hcol.congr_fun fun n => ?_
  let : Fintype {p : ℕ × ℕ // p.1 + p.2 = n} :=
    Fintype.ofFinset (Finset.antidiagonal n) (fun _ => Finset.mem_antidiagonal)
  rw [tsum_fintype]
  exact Finset.sum_subtype (Finset.antidiagonal n) (p := fun p => p.1 + p.2 = n)
    (fun _ => Finset.mem_antidiagonal) f

/-- Helper: inductive step for `hasSum_multiCauchyCoeff`. -/
private lemma hasSum_multiCauchyCoeff_succ {d : ℕ}
    (ih : ∀ {f : (Fin d → ℂ) → ℂ} {x₀ h : Fin d → ℂ} {R : ℝ},
      0 < R → DifferentiableOn ℂ f (closedBall x₀ R) → ‖h‖ < R →
      HasSum (fun n : ℕ => ∑ α ∈ multiIndexSet d n, multiCauchyCoeff f x₀ R α * ∏ j : Fin d, (h j) ^ (α j))
        (f (x₀ + h)))
    {f : (Fin (d + 1) → ℂ) → ℂ} {x₀ h : Fin (d + 1) → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall x₀ R)) (hh : ‖h‖ < R) :
    HasSum (fun n : ℕ => ∑ α ∈ multiIndexSet (d + 1) n, multiCauchyCoeff f x₀ R α * ∏ j : Fin (d + 1), (h j) ^ (α j))
      (f (x₀ + h)) := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hf.continuousOn
  let M := max M0 0
  have hM0' : 0 ≤ M := le_max_right _ _
  have hfM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M := fun x hx => le_trans (hM0 x hx) (le_max_left _ _)
  have hh0 : ‖h 0‖ < R := lt_of_le_of_lt (norm_le_pi_norm h 0) hh
  have hhtail : ‖Fin.tail h‖ < R := by
    rw [pi_norm_lt_iff hR]; intro k; exact lt_of_le_of_lt (norm_le_pi_norm h k.succ) hh
  let y : Fin d → ℂ := Fin.tail x₀ + Fin.tail h
  have hslice_maps : ∀ w ∈ closedBall (x₀ 0) R, Fin.cons (α := fun _ => ℂ) w y ∈ closedBall x₀ R := fun w hw => by
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]; intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [mem_closedBall, dist_eq_norm] using hw
    · simp only [Fin.cons_succ, Pi.sub_apply, y, Pi.add_apply, Fin.tail_def, add_sub_cancel_left]
      exact le_of_lt (lt_of_le_of_lt (norm_le_pi_norm h k.succ) hh)
  have hslice_diff : DifferentiableOn ℂ (fun w => f (Fin.cons (α := fun _ => ℂ) w y)) (closedBall (x₀ 0) R) :=
    fun w hw => by
      have hcons_diff : DifferentiableAt ℂ (fun z => Fin.cons (α := fun _ => ℂ) z y) w := by
        rw [differentiableAt_pi]; intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cons_zero]; exact differentiableAt_id
        · simp only [Fin.cons_succ]; exact differentiableAt_const _
      exact ((hf (Fin.cons w y) (hslice_maps w hw)).comp w hcons_diff.differentiableWithinAt hslice_maps)
  have h1d := hasSum_cauchy_1d hR hslice_diff hh0
  have hcons_eq : Fin.cons (α := fun _ => ℂ) (x₀ 0 + h 0) y = x₀ + h := by
    ext j; refine Fin.cases rfl (fun k => rfl) j
  rw [hcons_eq] at h1d
  let b : ℕ → ℕ → ℂ := fun k m =>
    ∑ β ∈ multiIndexSet d m,
      multiCauchyCoeff f x₀ R (Fin.cons k β) * ((h 0) ^ k * ∏ j : Fin d, (Fin.tail h j) ^ (β j))
  have hrow := fun k => hasSum_multiCauchyCoeff_row ih hR hM0' hf hfM hhtail k
  have hb_norm : ∀ p : ℕ × ℕ, ‖b p.1 p.2‖ ≤ M * ((p.2 + 1 : ℝ) ^ d * (‖h‖ / R) ^ (p.1 + p.2)) := by
    intro ⟨k, m⟩
    calc ‖b k m‖
        ≤ ∑ β ∈ multiIndexSet d m,
            ‖multiCauchyCoeff f x₀ R (Fin.cons k β) * ((h 0) ^ k * ∏ j : Fin d, (Fin.tail h j) ^ (β j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _β ∈ multiIndexSet d m, (M * (‖h‖ / R) ^ (k + m)) := by
          apply Finset.sum_le_sum; intro β hβ
          have hβs : ∑ j : Fin d, β j = m := mem_multiIndexSet.mp hβ
          have hc := norm_multiCauchyCoeff_le f x₀ hR hM0' hfM (Fin.cons k β)
          have hcs : ∑ j : Fin (d + 1), (Fin.cons k β) j = k + m := by
            rw [Fin.sum_univ_succ]; simp [hβs]
          rw [hcs] at hc
          have hprod : ‖(h 0) ^ k * ∏ j : Fin d, (Fin.tail h j) ^ (β j)‖ ≤ ‖h‖ ^ (k + m) := by
            rw [norm_mul, norm_pow, norm_prod, pow_add]
            have h1 : ‖h 0‖ ^ k ≤ ‖h‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h 0) k
            have h2 : ∏ j : Fin d, ‖(Fin.tail h j) ^ (β j)‖ ≤ ‖h‖ ^ m := by
              calc ∏ j : Fin d, ‖(Fin.tail h j) ^ (β j)‖
                  = ∏ j : Fin d, ‖h j.succ‖ ^ (β j) := by simp [norm_pow, Fin.tail_def]
                _ ≤ ∏ j : Fin d, ‖h‖ ^ (β j) := by
                    gcongr with j _
                    exact norm_le_pi_norm h j.succ
                _ = ‖h‖ ^ (∑ j : Fin d, β j) := by rw [Finset.prod_pow_eq_pow_sum]
                _ = ‖h‖ ^ m := by rw [hβs]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          rw [norm_mul]
          calc ‖multiCauchyCoeff f x₀ R (Fin.cons k β)‖ * ‖(h 0) ^ k * ∏ j : Fin d, (Fin.tail h j) ^ (β j)‖
              ≤ (M * R⁻¹ ^ (k + m)) * ‖h‖ ^ (k + m) := by gcongr
            _ = M * (‖h‖ / R) ^ (k + m) := by rw [div_eq_mul_inv, mul_pow]; ring
      _ = ((multiIndexSet d m).card : ℝ) * (M * (‖h‖ / R) ^ (k + m)) := by simp
      _ ≤ ((m + 1 : ℝ) ^ d) * (M * (‖h‖ / R) ^ (k + m)) := by
          gcongr; exact_mod_cast card_multiIndexSet_le d m
      _ = M * ((m + 1 : ℝ) ^ d * (‖h‖ / R) ^ (k + m)) := by ring
  have hb_summable : Summable (fun p : ℕ × ℕ => b p.1 p.2) := by
    have hq0 : 0 ≤ ‖h‖ / R := div_nonneg (norm_nonneg _) hR.le
    have hq1 : ‖h‖ / R < 1 := (div_lt_one hR).mpr hh
    have h1 : Summable (fun k : ℕ => (‖h‖ / R) ^ k) := summable_geometric_of_lt_one hq0 hq1
    have h2 : Summable (fun m : ℕ => M * ((m + 1 : ℝ) ^ d * (‖h‖ / R) ^ m)) :=
      (summable_succ_pow_mul_geom d hq0 hq1).mul_left M
    have hprod := h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => (‖h‖ / R) ^ p.1 * (M * ((p.2 + 1 : ℝ) ^ d * (‖h‖ / R) ^ p.2))) hprod ?_
    intro ⟨k, m⟩
    calc ‖b k m‖ ≤ M * ((m + 1 : ℝ) ^ d * (‖h‖ / R) ^ (k + m)) := hb_norm (k, m)
      _ = (‖h‖ / R) ^ k * (M * ((m + 1 : ℝ) ^ d * (‖h‖ / R) ^ m)) := by rw [pow_add]; ring
  have htsum_eq : ∑' p : ℕ × ℕ, b p.1 p.2 = f (x₀ + h) := by
    rw [hb_summable.tsum_prod]
    have hinner : ∀ k, (∑' m, b k m) =
        ((((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k *
              f (Fin.cons (α := fun _ => ℂ) (x₀ 0 + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) y)) * (h 0) ^ k) :=
      fun k => (hrow k).tsum_eq
    simp_rw [hinner]
    exact h1d.tsum_eq
  have hprod_hasSum : HasSum (fun p : ℕ × ℕ => b p.1 p.2) (f (x₀ + h)) := by
    rw [← htsum_eq]; exact hb_summable.hasSum
  have hgroup : HasSum (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, b p.1 p.2) (f (x₀ + h)) :=
    hasSum_antidiagonal_of_prod hb_summable hprod_hasSum
  refine hgroup.congr_fun fun n => ?_
  simp only [b]
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun q => Fin.cons q.1.1 q.2)
    (fun α => ⟨(α 0, ∑ j : Fin d, α j.succ), Fin.tail α⟩) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_multiIndexSet] at hq ⊢
    rw [Fin.sum_univ_succ]; simp [hq.1, hq.2]
  · intro α hα
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_multiIndexSet] at hα ⊢
    exact ⟨by rw [Fin.sum_univ_succ] at hα; exact hα, rfl⟩
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, mem_multiIndexSet] at hq
    apply Sigma.ext
    · ext
      · simp
      · simp [hq.2]
    · apply heq_of_eq; ext j; simp
  · intro α _
    ext j; refine Fin.cases rfl (fun k => rfl) j
  · intro q _
    rw [Fin.prod_univ_succ]; simp [Fin.tail_def]

/-- Summability & evaluation of the multivariable Cauchy power series on `ball x₀ R`. -/
private lemma hasSum_multiCauchyCoeff : ∀ {d : ℕ} {f : (Fin d → ℂ) → ℂ} {x₀ h : Fin d → ℂ} {R : ℝ}
    (_hR : 0 < R) (_hf : DifferentiableOn ℂ f (closedBall x₀ R)) (_hh : ‖h‖ < R),
    HasSum (fun n : ℕ => ∑ α ∈ multiIndexSet d n, multiCauchyCoeff f x₀ R α * ∏ j : Fin d, (h j) ^ (α j))
      (f (x₀ + h))
  | 0, f, x₀, h, R, _, _, _ => by
      have heq : x₀ + h = Fin.elim0 := by ext j; exact j.elim0
      rw [heq]
      have hterm : ∀ n : ℕ,
          (∑ α ∈ multiIndexSet 0 n, multiCauchyCoeff f x₀ R α * ∏ j : Fin 0, (h j) ^ (α j)) =
            if n = 0 then f Fin.elim0 else 0 := by
        intro n
        by_cases hn : n = 0
        · subst hn
          have huniv : multiIndexSet 0 0 = {Fin.elim0} := by
            ext α; simp only [mem_multiIndexSet, Finset.univ_eq_empty, Finset.sum_empty,
              Finset.mem_singleton, true_iff]
            ext j; exact j.elim0
          simp [huniv, multiCauchyCoeff]
        · have hempty : multiIndexSet 0 n = ∅ := by
            ext α; simp only [mem_multiIndexSet, Finset.univ_eq_empty, Finset.sum_empty,
              Finset.notMem_empty, iff_false]; exact Ne.symm hn
          simp [hempty, hn]
      simp_rw [hterm]
      exact hasSum_ite_eq 0 (f Fin.elim0)
  | _ + 1, _, _, _, _, hR, hf, hh =>
      hasSum_multiCauchyCoeff_succ (fun hR' hf' hh' => hasSum_multiCauchyCoeff hR' hf' hh') hR hf hh

/-- Every complex-differentiable function on an open subset of `Fin d → ℂ` is `AnalyticOnNhd ℂ`. -/
lemma analyticOnNhd_of_differentiableOn_fin {d : ℕ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcl : closedBall x₀ r ⊆ U := fun x hx => hball (by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hx; dsimp only [r] at hx; linarith)
  have hf_cl : DifferentiableOn ℂ f (closedBall x₀ r) := hf.mono hcl
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hf_cl.continuousOn
  let M := max M0 1
  have hM0' : 0 ≤ M := by positivity
  have hfM : ∀ x ∈ closedBall x₀ r, ‖f x‖ ≤ M := fun x hx => le_trans (hM0 x hx) (le_max_left _ _)
  have hex_mlm : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ j : Fin d, α j = n →
      ∃ L : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ,
        ‖L‖ ≤ 1 ∧ ∀ h : Fin d → ℂ, L (fun _ => h) = ∏ j : Fin d, (h j) ^ (α j) := by
    intro n α hα
    obtain ⟨idx, hidx⟩ := exists_monomial_idx α hα
    let Mlin : MultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ :=
      { toFun := fun v => ∏ a : Fin n, v a (idx a)
        map_update_add' := fun m a x y => by
          classical
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have heq1 : ∏ b ∈ Finset.univ.erase a, Function.update m a (x + y) b (idx b) =
              ∏ b ∈ Finset.univ.erase a, m b (idx b) :=
            Finset.prod_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
          have heq2 : ∏ b ∈ Finset.univ.erase a, Function.update m a x b (idx b) =
              ∏ b ∈ Finset.univ.erase a, m b (idx b) :=
            Finset.prod_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
          have heq3 : ∏ b ∈ Finset.univ.erase a, Function.update m a y b (idx b) =
              ∏ b ∈ Finset.univ.erase a, m b (idx b) :=
            Finset.prod_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
          rw [heq1, heq2, heq3]
          simp [Function.update_self, add_mul]
        map_update_smul' := fun m a c x => by
          classical
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have heq1 : ∏ b ∈ Finset.univ.erase a, Function.update m a (c • x) b (idx b) =
              ∏ b ∈ Finset.univ.erase a, m b (idx b) :=
            Finset.prod_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
          have heq2 : ∏ b ∈ Finset.univ.erase a, Function.update m a x b (idx b) =
              ∏ b ∈ Finset.univ.erase a, m b (idx b) :=
            Finset.prod_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
          rw [heq1, heq2]
          simp [Function.update_self, smul_eq_mul, mul_assoc] }
    let L : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ :=
      Mlin.mkContinuous 1 (fun v => by
        rw [one_mul, MultilinearMap.coe_mk]
        calc ‖∏ a : Fin n, v a (idx a)‖ = ∏ a : Fin n, ‖v a (idx a)‖ := norm_prod _ _
          _ ≤ ∏ a : Fin n, ‖v a‖ := by
              gcongr with a _
              exact norm_le_pi_norm (v a) (idx a))
    refine ⟨L, MultilinearMap.mkContinuous_norm_le Mlin zero_le_one _, fun h => hidx h⟩
  choose mlm hmlm_norm hmlm_eval using fun (n : ℕ) (α : {α : Fin d → ℕ // ∑ j, α j = n}) =>
    hex_mlm n α.1 α.2
  let p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ := fun n =>
    ∑ α ∈ (multiIndexSet d n).attach, multiCauchyCoeff f x₀ r α.1 • mlm n ⟨α.1, mem_multiIndexSet.mp α.2⟩
  have hr2_pos : (0 : ENNReal) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (half_pos hr)
  have hrad : ENNReal.ofReal (r / 2) ≤ p.radius := by
    have hsum_poly : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ d) * (1 / 2 : ℝ) ^ n) :=
      summable_succ_pow_mul_geom d (by norm_num) (by norm_num)
    have htend0 : Tendsto (fun n : ℕ => M * (((n + 1 : ℝ) ^ d) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using hsum_poly.tendsto_atTop_zero.const_mul M
    obtain ⟨C, hC⟩ := htend0.bddAbove_range
    apply FormalMultilinearSeries.le_radius_of_bound p (C := C)
    intro n
    have hp_le : ‖p n‖ ≤ M * ((n + 1 : ℝ) ^ d) * r⁻¹ ^ n := by
      calc ‖p n‖
          ≤ ∑ α ∈ (multiIndexSet d n).attach, ‖multiCauchyCoeff f x₀ r α.1 • mlm n ⟨α.1, mem_multiIndexSet.mp α.2⟩‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _α ∈ (multiIndexSet d n).attach, (M * r⁻¹ ^ n) := by
            apply Finset.sum_le_sum; intro α _
            rw [norm_smul]
            have hc := norm_multiCauchyCoeff_le f x₀ hr hM0' hfM α.1
            rw [mem_multiIndexSet.mp α.2] at hc
            have hn := hmlm_norm n ⟨α.1, mem_multiIndexSet.mp α.2⟩
            calc ‖multiCauchyCoeff f x₀ r α.1‖ * ‖mlm n _‖
                ≤ (M * r⁻¹ ^ n) * 1 := mul_le_mul hc hn (norm_nonneg _) (by positivity)
              _ = M * r⁻¹ ^ n := mul_one _
        _ = ((multiIndexSet d n).card : ℝ) * (M * r⁻¹ ^ n) := by simp
        _ ≤ ((n + 1 : ℝ) ^ d) * (M * r⁻¹ ^ n) := by gcongr; exact_mod_cast card_multiIndexSet_le d n
        _ = M * ((n + 1 : ℝ) ^ d) * r⁻¹ ^ n := by ring
    have hnn : ((r / 2).toNNReal : ℝ) = r / 2 := Real.coe_toNNReal _ (half_pos hr).le
    rw [hnn]
    calc ‖p n‖ * (r / 2) ^ n
        ≤ (M * ((n + 1 : ℝ) ^ d) * r⁻¹ ^ n) * (r / 2) ^ n := by gcongr
      _ = M * (((n + 1 : ℝ) ^ d) * (1 / 2 : ℝ) ^ n) := by
          have hrpow : r⁻¹ ^ n * (r / 2) ^ n = (1 / 2 : ℝ) ^ n := by
            rw [div_eq_mul_inv, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul, one_div]
          linear_combination M * ((n + 1 : ℝ) ^ d) * hrpow
      _ ≤ C := hC ⟨n, rfl⟩
  have hfps : HasFPowerSeriesOnBall f p x₀ (ENNReal.ofReal (r / 2)) :=
    { r_le := hrad
      r_pos := hr2_pos
      hasSum := fun {h} hh => by
        have hhn : ‖h‖ < r := by
          have h1 : ‖h‖ < r / 2 := by
            have he := Metric.mem_eball.mp hh
            rw [edist_zero_right] at he
            have hlt : ENNReal.ofReal ‖h‖ < ENNReal.ofReal (r / 2) := by
              simpa [ofReal_norm] using he
            exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mp hlt
          linarith
        have hsum := hasSum_multiCauchyCoeff hr hf_cl hhn
        refine hsum.congr_fun fun n => ?_
        dsimp only [p]
        rw [sum_apply, ← Finset.sum_attach (multiIndexSet d n)]
        apply Finset.sum_congr rfl; intro α _
        rw [smul_apply, hmlm_eval n ⟨α.1, mem_multiIndexSet.mp α.2⟩ h, smul_eq_mul] }
  exact hfps.analyticAt

/-- Real-analytic restriction of a holomorphic function on `complexPolydisk R0 δ` to `realPolydisk R0 δ`,
together with identification of real partial derivatives. -/
lemma analyticOnNhd_re_of_holo_realPolydisk {d : ℕ} {R0 : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (complexPolydisk R0 δ))
    (_hreal : ∀ R ∈ realPolydisk R0 δ, (f (fun j => (R j : ℂ))).im = 0) :
    AnalyticOnNhd ℝ (fun R : Fin d → ℝ => (f (fun j => (R j : ℂ))).re) (realPolydisk R0 δ) ∧
    (∀ R ∈ realPolydisk R0 δ, ∀ i : Fin d,
      fderiv ℝ (fun X : Fin d → ℝ => (f (fun j => (X j : ℂ))).re) R (Pi.single i 1) =
        (fderiv ℂ f (fun j => (R j : ℂ)) (Pi.single i 1)).re) := by
  have hopen : IsOpen (complexPolydisk R0 δ) := by
    have heq : complexPolydisk R0 δ = ball (fun j => (R0 j : ℂ)) δ := by
      ext R; simp [complexPolydisk, Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
    rw [heq]; exact isOpen_ball
  let emb : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have hemb_apply : ∀ R : Fin d → ℝ, emb R = fun j => (R j : ℂ) := fun R => by ext j; rfl
  have hemb_maps : ∀ R ∈ realPolydisk R0 δ, emb R ∈ complexPolydisk R0 δ := fun R hR j => by
    rw [hemb_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hR j
  have hAnC : AnalyticOnNhd ℂ f (complexPolydisk R0 δ) := analyticOnNhd_of_differentiableOn_fin hopen hf
  refine ⟨fun R hR => ?_, fun R hR i => ?_⟩
  · have h1 : AnalyticAt ℝ f (emb R) := (hAnC (emb R) (hemb_maps R hR)).restrictScalars
    have h2 : AnalyticAt ℝ emb R := emb.analyticAt R
    have h12 : AnalyticAt ℝ (f ∘ emb) R := h1.comp h2
    have h3 : AnalyticAt ℝ Complex.reCLM ((f ∘ emb) R) := Complex.reCLM.analyticAt _
    exact h3.comp h12
  · have hfdC : HasFDerivAt f (fderiv ℂ f (emb R)) (emb R) :=
      (hf.differentiableAt (hopen.mem_nhds (hemb_maps R hR))).hasFDerivAt
    have hfdR : HasFDerivAt (fun X : Fin d → ℝ => (f (emb X)).re)
        (Complex.reCLM.comp ((fderiv ℂ f (emb R)).restrictScalars ℝ |>.comp emb)) R :=
      Complex.reCLM.hasFDerivAt.comp R ((hfdC.restrictScalars ℝ).comp R emb.hasFDerivAt)
    have hsingle : emb (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
      ext j; by_cases hj : j = i <;> simp [hemb_apply, hj]
    have hstep := congrArg (fun L => L (Pi.single i 1)) hfdR.fderiv
    change fderiv ℝ (fun X => (f (emb X)).re) R (Pi.single i 1) =
      ((fderiv ℂ f (emb R)) (emb (Pi.single i 1))).re at hstep
    rw [hsingle] at hstep
    simpa [hemb_apply] using hstep

end BKFTorus.Proofs


