module

/-
BKFTorus/Proofs/NormalForms.lean — Local holomorphic inversion, exact Jacobians, order-2
conformal-factor expansions, angle separation, and exact `D_6`/`D_4` symmetries for
`Ψ₃` (Lemma 4.1), `Ψ₄` (Section 5.1), and `Ψ₆` (Section 6.1).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import BKFTorus.Proofs.HoloVolterraCore
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace BKFTorus.Proofs

open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 1. Shared block-lower-triangular complex IFT, order-2 Taylor, and symmetry engine -/

/-- Block-lower-triangular continuous linear equivalence on `(Fin d → ℂ) × (Fin d → ℂ)`:
`(dx, dθ) ↦ (A * dx, B dx + diag(D) dθ)`. -/
noncomputable def blockLowerTriangularEquiv {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : IsUnit A.det)
    (B : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (D : Fin d → ℂ) (hD : ∀ i, D i ≠ 0) :
    ((Fin d → ℂ) × (Fin d → ℂ)) ≃L[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)) := by
  let eLin : ((Fin d → ℂ) × (Fin d → ℂ)) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)) :=
    { toFun := fun p => (A.mulVec p.1, B p.1 + fun i => D i * p.2 i)
      invFun := fun q => (A⁻¹.mulVec q.1, fun i => (D i)⁻¹ * (q.2 i - B (A⁻¹.mulVec q.1) i))
      map_add' := fun p₁ p₂ => by
        ext i
        · simp [Matrix.mulVec_add]
        · simp [map_add, mul_add]; ring
      map_smul' := fun c p => by
        ext i
        · simp [Matrix.mulVec_smul]
        · simp [map_smul, Pi.smul_apply, smul_eq_mul]; ring
      left_inv := fun p => by
        have hinv : A⁻¹.mulVec (A.mulVec p.1) = p.1 := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
        ext i
        · exact congrFun hinv i
        · simp only [hinv, Pi.add_apply, add_sub_cancel_left]
          rw [inv_mul_cancel_left₀ (hD i)]
      right_inv := fun q => by
        have hinv : A.mulVec (A⁻¹.mulVec q.1) = q.1 := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
        ext i
        · exact congrFun hinv i
        · simp only [Pi.add_apply]
          rw [mul_inv_cancel_left₀ (hD i)]
          ring }
  refine
    { toLinearEquiv := eLin
      continuous_toFun := by
        have hA_cont : Continuous (fun v : Fin d → ℂ => A.mulVec v) :=
          LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)
        have hB_cont : Continuous B := LinearMap.continuous_of_finiteDimensional B
        have hD_cont : Continuous (fun w : Fin d → ℂ => fun i => D i * w i) := by
          rw [continuous_pi_iff]; intro i
          exact continuous_const.mul (continuous_apply i)
        exact (hA_cont.comp continuous_fst).prodMk
          ((hB_cont.comp continuous_fst).add (hD_cont.comp continuous_snd))
      continuous_invFun := by
        have hAi_cont : Continuous (fun v : Fin d → ℂ => A⁻¹.mulVec v) :=
          LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A⁻¹)
        have hB_cont : Continuous B := LinearMap.continuous_of_finiteDimensional B
        refine (hAi_cont.comp continuous_fst).prodMk ?_
        rw [continuous_pi_iff]; intro i
        exact continuous_const.mul (((continuous_apply i).comp continuous_snd).sub
          ((continuous_apply i).comp (hB_cont.comp (hAi_cont.comp continuous_fst)))) }

/-- Order-2 Taylor bound for any holomorphic function `f` on `ball x₀ (2 * δ) ⊆ Fin d → ℂ`. -/
lemma holo_taylor_order2 {d : ℕ} {f : (Fin d → ℂ) → ℂ} {x₀ : Fin d → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball x₀ (2 * δ))) :
    ∃ C : ℝ, ∀ R : Fin d → ℂ, (∀ j, ‖R j - x₀ j‖ ≤ δ) →
      ‖f R - (f x₀ + fderiv ℂ f x₀ (R - x₀))‖ ≤ C * (∑ j : Fin d, ‖R j - x₀ j‖) ^ 2 := by
  have hsub : closedBall x₀ δ ⊆ ball x₀ (2 * δ) := fun η hη => by
    rw [mem_ball]; rw [mem_closedBall] at hη; linarith
  have h1diff : ∀ j : Fin d, DifferentiableOn ℂ (fun η => fderiv ℂ f η (Pi.single j 1)) (ball x₀ (2 * δ)) :=
    fun j => differentiableOn_fderiv_single_fin isOpen_ball hf j
  have h2diff : ∀ j k : Fin d,
      DifferentiableOn ℂ (fun η => fderiv ℂ (fun ζ => fderiv ℂ f ζ (Pi.single j 1)) η (Pi.single k 1))
        (ball x₀ (2 * δ)) :=
    fun j k => differentiableOn_fderiv_single_fin isOpen_ball (h1diff j) k
  have h_each : ∀ p : Fin d × Fin d, ∃ B ≥ 0, ∀ η ∈ closedBall x₀ δ,
      ‖fderiv ℂ (fun ζ => fderiv ℂ f ζ (Pi.single p.1 1)) η (Pi.single p.2 1)‖ ≤ B := by
    intro p
    obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn
      ((h2diff p.1 p.2).continuousOn.mono hsub)
    exact ⟨max B 0, le_max_right _ _, fun η hη => le_trans (hB η hη) (le_max_left _ _)⟩
  choose Bf hBf0 hBf using h_each
  let C : ℝ := ∑ p : Fin d × Fin d, Bf p
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun p _ => hBf0 p
  refine ⟨C, fun R hR => ?_⟩
  let h : Fin d → ℂ := R - x₀
  let γ : ℝ → Fin d → ℂ := fun t => x₀ + (t : ℂ) • h
  have hh_norm : ‖h‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ.le]
    intro j; exact hR j
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedBall x₀ δ := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    have hsub' : γ t - x₀ = (t : ℂ) • h := by simp [γ]
    rw [hsub', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [hh_norm, ht.2, norm_nonneg h]
  have hγ_cont : Continuous γ := by
    dsimp [γ]
    exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ h t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • h) ((1 : ℂ) • h) t := h1.smul_const h
    simpa [γ] using h2.const_add x₀
  have hpart_lip : ∀ j : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℂ f (γ t) (Pi.single j 1) - fderiv ℂ f x₀ (Pi.single j 1)‖ ≤
        C * ∑ k : Fin d, ‖h k‖ := by
    intro j t ht
    let g : (Fin d → ℂ) → ℂ := fun η => fderiv ℂ f η (Pi.single j 1)
    have hgd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ => g (γ u)) (fderiv ℂ g (γ s) h) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hfd := ((h1diff j).differentiableAt (isOpen_ball.mem_nhds (hsub (hγ_mem s hsI)))).hasFDerivAt
      exact (hfd.restrictScalars ℝ).comp_hasDerivAt s (hγ_deriv s)
    have hg_cont : ContinuousOn (fun s : ℝ => fderiv ℂ g (γ s) h) (Set.Icc 0 t) := by
      have heq : (fun s : ℝ => fderiv ℂ g (γ s) h) =
          fun s => ∑ k : Fin d, h k * fderiv ℂ g (γ s) (Pi.single k 1) := by
        ext s; exact fderiv_apply_eq_sum_partials h
      rw [heq]
      refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
      exact (h2diff j k).continuousOn.comp hγ_cont.continuousOn
        (fun s hs => hsub (hγ_mem s ⟨hs.1, le_trans hs.2 ht.2⟩))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd
      (hg_cont.intervalIntegrable_of_Icc ht.1)
    have hγ0 : γ 0 = x₀ := by simp [γ]
    rw [hγ0] at hftc
    rw [← hftc]
    have hbd_s : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖fderiv ℂ g (γ s) h‖ ≤ C * ∑ k : Fin d, ‖h k‖ := by
      intro s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, le_trans hs.2 ht.2⟩
      rw [fderiv_apply_eq_sum_partials]
      calc ‖∑ k : Fin d, h k * fderiv ℂ g (γ s) (Pi.single k 1)‖
          ≤ ∑ k : Fin d, ‖h k * fderiv ℂ g (γ s) (Pi.single k 1)‖ := norm_sum_le _ _
        _ = ∑ k : Fin d, ‖h k‖ * ‖fderiv ℂ g (γ s) (Pi.single k 1)‖ := by
            refine Finset.sum_congr rfl fun k _ => norm_mul _ _
        _ ≤ ∑ k : Fin d, ‖h k‖ * C := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact le_trans (hBf (j, k) (γ s) (hγ_mem s hsI))
              (Finset.single_le_sum (fun p _ => hBf0 p) (Finset.mem_univ (j, k)))
        _ = C * ∑ k : Fin d, ‖h k‖ := by rw [← Finset.sum_mul, mul_comm]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
    have hta : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    calc ‖∫ s in (0 : ℝ)..t, fderiv ℂ g (γ s) h‖
        ≤ (C * ∑ k : Fin d, ‖h k‖) * |t - 0| := hint
      _ ≤ (C * ∑ k : Fin d, ‖h k‖) * 1 :=
          mul_le_mul_of_nonneg_left hta (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      _ = C * ∑ k : Fin d, ‖h k‖ := mul_one _
  have hfd_γ : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (γ s)) (fderiv ℂ f (γ t) h) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds (hsub (hγ_mem t ht)))).hasFDerivAt
    exact (hfd.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)
  have hcont_f : ContinuousOn (fun t : ℝ => fderiv ℂ f (γ t) h) (Set.Icc 0 1) := by
    have heq : (fun t : ℝ => fderiv ℂ f (γ t) h) =
        fun t => ∑ j : Fin d, h j * fderiv ℂ f (γ t) (Pi.single j 1) := by
      ext t; exact fderiv_apply_eq_sum_partials h
    rw [heq]
    refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
    exact (h1diff j).continuousOn.comp hγ_cont.continuousOn (fun t ht => hsub (hγ_mem t ht))
  have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd_γ
    (hcont_f.intervalIntegrable_of_Icc zero_le_one)
  have hγ1 : γ 1 = R := by simp [γ, h]
  have hγ0 : γ 0 = x₀ := by simp [γ]
  rw [hγ1, hγ0] at hftc_f
  have hrem : f R - (f x₀ + fderiv ℂ f x₀ h) =
      ∫ t in (0 : ℝ)..1, (fderiv ℂ f (γ t) h - fderiv ℂ f x₀ h) := by
    rw [intervalIntegral.integral_sub (hcont_f.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const,
        hftc_f]
    simp; ring
  rw [hrem]
  have hbd_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖fderiv ℂ f (γ t) h - fderiv ℂ f x₀ h‖ ≤ C * (∑ j : Fin d, ‖h j‖) ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [fderiv_apply_eq_sum_partials, fderiv_apply_eq_sum_partials, ← Finset.sum_sub_distrib]
    have hfac : ∀ j : Fin d,
        h j * fderiv ℂ f (γ t) (Pi.single j 1) - h j * fderiv ℂ f x₀ (Pi.single j 1) =
          h j * (fderiv ℂ f (γ t) (Pi.single j 1) - fderiv ℂ f x₀ (Pi.single j 1)) := fun j => by ring
    simp_rw [hfac]
    calc ‖∑ j : Fin d, h j * (fderiv ℂ f (γ t) (Pi.single j 1) - fderiv ℂ f x₀ (Pi.single j 1))‖
        ≤ ∑ j : Fin d, ‖h j * (fderiv ℂ f (γ t) (Pi.single j 1) - fderiv ℂ f x₀ (Pi.single j 1))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin d, ‖h j‖ * ‖fderiv ℂ f (γ t) (Pi.single j 1) - fderiv ℂ f x₀ (Pi.single j 1)‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j : Fin d, ‖h j‖ * (C * ∑ k : Fin d, ‖h k‖) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpart_lip j t htI) (norm_nonneg _)
      _ = C * (∑ j : Fin d, ‖h j‖) ^ 2 := by rw [← Finset.sum_mul]; ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
  simpa [h] using hint

/-- Local holomorphic IFT wrapper for block-lower-triangular normal-form maps `H(x, θ) = (R, 0)`. -/
lemma local_holo_block_ift {d : ℕ}
    (H : ((Fin d → ℂ) × (Fin d → ℂ)) → ((Fin d → ℂ) × (Fin d → ℂ)))
    (x₀ θ₀ : Fin d → ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : IsUnit A.det)
    (B : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (D : Fin d → ℂ) (hD : ∀ i, D i ≠ 0)
    (hH_cont : ContDiffAt ℂ (1 : ℕ) H (x₀, θ₀))
    (hH_deriv : HasFDerivAt H (blockLowerTriangularEquiv A hA B D hD : _ →L[ℂ] _) (x₀, θ₀))
    (hH_base : H (x₀, θ₀) = (fun _ => 1, 0)) :
    ∃ (e : OpenPartialHomeomorph ((Fin d → ℂ) × (Fin d → ℂ)) ((Fin d → ℂ) × (Fin d → ℂ)))
      (ρ : ℝ), 0 < ρ ∧
      (e : _ → _) = H ∧
      (x₀, θ₀) ∈ e.source ∧
      ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)) ∈ e.target ∧
      (∀ R : Fin d → ℂ, (∀ j, ‖R j - 1‖ < ρ) → (R, (0 : Fin d → ℂ)) ∈ e.target) ∧
      DifferentiableOn ℂ (fun R => (e.symm (R, 0)).1) (ball (fun _ => 1) ρ) ∧
      DifferentiableOn ℂ (fun R => (e.symm (R, 0)).2) (ball (fun _ => 1) ρ) ∧
      (e.symm (fun _ => 1, 0) = (x₀, θ₀)) ∧
      (∀ R : Fin d → ℂ, (∀ j, ‖R j - 1‖ < ρ) → H (e.symm (R, 0)) = (R, 0)) ∧
      (∀ w : Fin d → ℂ, A.mulVec (fderiv ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) w) = w) := by
  let M := blockLowerTriangularEquiv A hA B D hD
  have h1ne : ((1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  let e := hH_cont.toOpenPartialHomeomorph H hH_deriv h1ne
  have he_coe : (e : _ → _) = H := rfl
  have hp₀_src : (x₀, θ₀) ∈ e.source := hH_cont.mem_toOpenPartialHomeomorph_source hH_deriv h1ne
  have hbase_tgt : ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)) ∈ e.target := by
    rw [← hH_base]
    exact hH_cont.image_mem_toOpenPartialHomeomorph_target hH_deriv h1ne
  have hsymm_cont : ContDiffAt ℂ (1 : ℕ) e.symm (fun _ => 1, 0) := by
    rw [← hH_base]
    exact hH_cont.to_localInverse hH_deriv h1ne
  have hsymm_ev_diff : ∀ᶠ q in 𝓝 ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)),
      DifferentiableAt ℂ e.symm q := by
    filter_upwards [hsymm_cont.eventually (by simp)] with q hq
    exact hq.differentiableAt (by simp)
  have hnhds : e.target ∩ {q | DifferentiableAt ℂ e.symm q} ∈ 𝓝 ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)) :=
    Filter.inter_mem (e.open_target.mem_nhds hbase_tgt) hsymm_ev_diff
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_mem : ∀ R : Fin d → ℂ, (∀ j, ‖R j - 1‖ < ρ) →
      (R, (0 : Fin d → ℂ)) ∈ ball ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)) ρ := by
    intro R hR
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    rw [pi_norm_lt_iff hρ]
    intro j; exact hR j
  have hslice_diff : ∀ R ∈ ball (fun _ => 1 : Fin d → ℂ) ρ,
      DifferentiableAt ℂ (fun r : Fin d → ℂ => e.symm (r, (0 : Fin d → ℂ))) R := by
    intro R hR
    have hmem : (R, (0 : Fin d → ℂ)) ∈ ball ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact Metric.mem_ball.mp hR
    have hd : DifferentiableAt ℂ e.symm (R, (0 : Fin d → ℂ)) := (hball_sub hmem).2
    exact hd.comp R (differentiableAt_id.prodMk (differentiableAt_const _))
  refine ⟨e, ρ, hρ, he_coe, hp₀_src, hbase_tgt,
    fun R hR => (hball_sub (hball_mem R hR)).1,
    fun R hR => (differentiableAt_fst.comp R (hslice_diff R hR)).differentiableWithinAt,
    fun R hR => (differentiableAt_snd.comp R (hslice_diff R hR)).differentiableWithinAt,
    ?_, ?_, ?_⟩
  · rw [← hH_base]; exact hH_cont.localInverse_apply_image hH_deriv h1ne
  · intro R hR
    exact e.right_inv (hball_sub (hball_mem R hR)).1
  · intro w
    have hstrict := (hH_cont.hasStrictFDerivAt' hH_deriv h1ne).to_localInverse
    have hfd_symm : HasFDerivAt e.symm (M.symm : _ →L[ℂ] _) (fun _ => 1, 0) := by
      rw [← hH_base]; exact hstrict.hasFDerivAt
    have hfd_pair : HasFDerivAt (fun R : Fin d → ℂ => (R, (0 : Fin d → ℂ)))
        (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin d → ℂ)) (fun _ => 1) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hfd_comp := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)).hasFDerivAt.comp
      (fun _ => 1) (hfd_symm.comp (fun _ => 1) hfd_pair)
    have hval := congrArg (fun L => L w) hfd_comp.fderiv
    change fderiv ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) w = (M.symm (w, 0)).1 at hval
    rw [hval]
    change A.mulVec (A⁻¹.mulVec w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

/-- Local-uniqueness symmetry transfer lemma: if `T(x₀, θ₀) = (x₀, θ₀)` and
`H(T(e.symm(R, 0))) = (P R, 0)` near `1`, then `e.symm(P R, 0) = T(e.symm(R, 0))` on a small
closed polydisk around `1`. -/
lemma symm_eq_of_H_eq {d : ℕ}
    {H : ((Fin d → ℂ) × (Fin d → ℂ)) → ((Fin d → ℂ) × (Fin d → ℂ))}
    {e : OpenPartialHomeomorph ((Fin d → ℂ) × (Fin d → ℂ)) ((Fin d → ℂ) × (Fin d → ℂ))}
    {x₀ θ₀ : Fin d → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (he_coe : (e : _ → _) = H)
    (hp₀_src : (x₀, θ₀) ∈ e.source)
    (hbase_tgt : ((fun _ => 1 : Fin d → ℂ), (0 : Fin d → ℂ)) ∈ e.target)
    (hbase_eq : e.symm (fun _ => 1, 0) = (x₀, θ₀))
    (T : ((Fin d → ℂ) × (Fin d → ℂ)) → ((Fin d → ℂ) × (Fin d → ℂ)))
    (P : (Fin d → ℂ) → (Fin d → ℂ))
    (hT_cont : ContinuousAt T (x₀, θ₀))
    (hT_fix : T (x₀, θ₀) = (x₀, θ₀))
    (hH_eq : ∀ R : Fin d → ℂ, (∀ j, ‖R j - 1‖ < ρ) → H (T (e.symm (R, 0))) = (P R, 0)) :
    ∃ δ > 0, δ < ρ ∧ ∀ R : Fin d → ℂ, (∀ j, ‖R j - 1‖ ≤ δ) →
      e.symm (P R, 0) = T (e.symm (R, 0)) := by
  have hsymm_cont : ContinuousAt (fun R : Fin d → ℂ => e.symm (R, (0 : Fin d → ℂ))) (fun _ => 1) :=
    ContinuousAt.comp (f := fun R : Fin d → ℂ => (R, (0 : Fin d → ℂ)))
      (e.continuousAt_symm hbase_tgt) (continuousAt_id.prodMk continuousAt_const)
  have hcomp_cont : ContinuousAt (fun R : Fin d → ℂ => T (e.symm (R, (0 : Fin d → ℂ)))) (fun _ => 1) := by
    have hT' : ContinuousAt T (e.symm (fun _ => 1, 0)) := by rwa [hbase_eq]
    exact ContinuousAt.comp (f := fun R : Fin d → ℂ => e.symm (R, (0 : Fin d → ℂ))) hT' hsymm_cont
  have hsrc_nhds : (fun R : Fin d → ℂ => T (e.symm (R, (0 : Fin d → ℂ)))) ⁻¹' e.source ∈ 𝓝 (fun _ => 1) :=
    hcomp_cont.preimage_mem_nhds (by rw [hbase_eq, hT_fix]; exact e.open_source.mem_nhds hp₀_src)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hsrc_nhds
  refine ⟨min (r₁ / 2) (ρ / 2), lt_min (half_pos hr₁) (half_pos hρ),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ), fun R hR => ?_⟩
  have hR_lt_r₁ : R ∈ ball (fun _ => 1 : Fin d → ℂ) r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁]
    intro j
    exact lt_of_le_of_lt (hR j) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
  have hR_lt_ρ : ∀ j, ‖R j - 1‖ < ρ := fun j =>
    lt_of_le_of_lt (hR j) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ))
  have hT_mem : T (e.symm (R, 0)) ∈ e.source := hr₁_sub hR_lt_r₁
  have hHe := hH_eq R hR_lt_ρ
  calc e.symm (P R, 0) = e.symm (e (T (e.symm (R, 0)))) := by rw [he_coe, hHe]
    _ = T (e.symm (R, 0)) := e.left_inv hT_mem

/-- Coordinate projection of a `DifferentiableOn` map on `ball 1 ρ` is `DifferentiableOn`
on the open polydisk `{R | ∀ j, ‖R j - 1‖ < δ0}` for any `δ0 < ρ`. -/
lemma differentiableOn_coord_of_ball {d : ℕ} {f : (Fin d → ℂ) → (Fin d → ℂ)} {ρ δ0 : ℝ}
    (hρ : 0 < ρ) (hδ : δ0 < ρ) (hf : DifferentiableOn ℂ f (ball (fun _ => 1) ρ)) (i : Fin d) :
    DifferentiableOn ℂ (fun R => f R i) {R | ∀ j, ‖R j - 1‖ < δ0} := by
  intro R hR
  have hmem : R ∈ ball (fun _ => 1 : Fin d → ℂ) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
    intro j; exact lt_trans (hR j) hδ
  exact (differentiableAt_pi.mp (hf.differentiableAt (isOpen_ball.mem_nhds hmem)) i).differentiableWithinAt

lemma differentiableOn_coord_ball_sub {d : ℕ} {f : (Fin d → ℂ) → (Fin d → ℂ)} {ρ r : ℝ}
    (hr : r ≤ ρ) (hf : DifferentiableOn ℂ f (ball (fun _ => 1) ρ)) (i : Fin d) :
    DifferentiableOn ℂ (fun R => f R i) (ball (fun _ => 1) r) := by
  intro R hR
  exact (differentiableAt_pi.mp
    (hf.differentiableAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball hr hR))) i).differentiableWithinAt

/-- Helper: `HasDerivAt` for `g3Profile u v` in `θ`. -/
lemma hasDerivAt_g3Profile (u v θ : ℂ) :
    HasDerivAt (g3Profile u v) (-v * Complex.sin θ + u * Complex.cos θ - 3 * Complex.cos (3 * θ)) θ := by
  unfold g3Profile
  have h1 : HasDerivAt (fun t : ℂ => v * Complex.cos t) (v * (-Complex.sin θ)) θ :=
    (Complex.hasDerivAt_cos θ).const_mul v
  have h2 : HasDerivAt (fun t : ℂ => u * Complex.sin t) (u * Complex.cos θ) θ :=
    (Complex.hasDerivAt_sin θ).const_mul u
  have h3 : HasDerivAt (fun t : ℂ => Complex.sin (3 * t)) (Complex.cos (3 * θ) * 3) θ := by
    have hlin : HasDerivAt (fun t : ℂ => (3 : ℂ) * t) 3 θ := by
      simpa using (hasDerivAt_id θ).const_mul (3 : ℂ)
    exact (Complex.hasDerivAt_sin (3 * θ)).comp θ hlin
  convert (h1.add h2).sub h3 using 1
  ring

lemma deriv_g3Profile (u v θ : ℂ) :
    deriv (g3Profile u v) θ = -v * Complex.sin θ + u * Complex.cos θ - 3 * Complex.cos (3 * θ) :=
  (hasDerivAt_g3Profile u v θ).deriv

/-! ### 2. Lemma 4.1: Local holomorphic inversion of `Ψ₃` (`n = 3`) -/

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) (R : Fin 3 → ℂ) :
    let Pτ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun X => ![X 0, X 2, X 1]
    let Pc : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun X => ![X 1, X 2, X 0]
    (R ∘ σ = R) ∨ (R ∘ σ = Pτ R) ∨ (R ∘ σ = Pc R) ∨
      (R ∘ σ = Pc (Pc R)) ∨ (R ∘ σ = Pτ (Pc R)) ∨ (R ∘ σ = Pc (Pτ R)) := by
  intro Pτ Pc
  have hσ0 := σ.injective
  have h01 : σ 0 ≠ σ 1 := fun h => by have := hσ0 h; simp at this
  have h02 : σ 0 ≠ σ 2 := fun h => by have := hσ0 h; simp at this
  have h12 : σ 1 ≠ σ 2 := fun h => by have := hσ0 h; simp at this
  generalize ha : σ 0 = a; generalize hb : σ 1 = b; generalize hc : σ 2 = c
  rw [ha, hb] at h01; rw [ha, hc] at h02; rw [hb, hc] at h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  · left; ext j; fin_cases j <;> simp [ha, hb, hc]
  · right; left; ext j; fin_cases j <;> simp [Pτ, ha, hb, hc]
  · right; right; right; right; left; ext j; fin_cases j <;> simp [Pτ, Pc, ha, hb, hc]
  · right; right; left; ext j; fin_cases j <;> simp [Pc, ha, hb, hc]
  · right; right; right; left; ext j; fin_cases j <;> simp [Pc, ha, hb, hc]
  · right; right; right; right; right; ext j; fin_cases j <;> simp [Pτ, Pc, ha, hb, hc]

/-- Proved version of `BKFTorus.lemma_4_1_psi3_inversion`. -/
theorem lemma_4_1_psi3_inversion_proved :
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
      (Matrix.det J3 = -(9 * Real.sqrt 3 / 4)) ∧
      (∀ w : Fin 3 → ℂ,
        (J3.map Complex.ofReal).mulVec
          (fderiv ℂ (fun R => ![uInv R, vInv R, ΛInv R]) (fun _ => 1) w) = w) ∧
      (uInv (fun _ => 1) = 0 ∧ vInv (fun _ => 1) = 0 ∧ ΛInv (fun _ => 1) = 1) ∧
      (θInv 0 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧
       θInv 1 (fun _ => 1) = (Real.pi / 6 : ℝ) ∧
       θInv 2 (fun _ => 1) = (5 * Real.pi / 6 : ℝ)) ∧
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
      DifferentiableOn ℂ uInv Qint ∧ DifferentiableOn ℂ vInv Qint ∧ DifferentiableOn ℂ ΛInv Qint ∧
      (∀ i, DifferentiableOn ℂ (θInv i) Qint ∧ DifferentiableOn ℂ (φInv i) Qint) ∧
      (∃ C : ℝ, ∀ R ∈ QC,
        ‖ΛInv R - (1 + (2 / 9 : ℂ) * ((R 0 - 1) + (R 1 - 1) + (R 2 - 1)))‖ ≤
          C * (‖R 0 - 1‖ + ‖R 1 - 1‖ + ‖R 2 - 1‖) ^ 2) ∧
      (∀ i j, i ≠ j → ∀ R ∈ QC, (1 / 2 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖) ∧
      (∀ σ : Equiv.Perm (Fin 3), ∀ R ∈ QC, ΛInv (R ∘ σ) = ΛInv R) ∧
      (∀ R ∈ QC,
        φInv 0 ![R 0, R 2, R 1] = -φInv 0 R ∧
        φInv 1 R = φInv 0 ![R 1, R 2, R 0] + (2 * Real.pi / 3 : ℝ) ∧
        φInv 2 R = φInv 0 ![R 2, R 0, R 1] + (4 * Real.pi / 3 : ℝ)) := by
  let J3 : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![(1 : ℝ), 0, 3 / 2],
      ![-(1 / 2), -(Real.sqrt 3 / 2), 3 / 2],
      ![-(1 / 2), Real.sqrt 3 / 2, 3 / 2]]
  have hdetJ3 : Matrix.det J3 = -(9 * Real.sqrt 3 / 4) := by
    rw [Matrix.det_fin_three]
    simp [J3]; ring
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := J3.map Complex.ofReal
  have hA3_unit : IsUnit A3.det := by
    rw [isUnit_iff_ne_zero]
    have hdetC : A3.det = Complex.ofReal (Matrix.det J3) := by
      change (J3.map Complex.ofRealHom).det = Complex.ofRealHom (Matrix.det J3)
      exact (RingHom.map_det Complex.ofRealHom J3).symm
    rw [hdetC, hdetJ3]
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  let sgn : Fin 3 → ℂ := ![1, -1, -1]
  let x₀ : Fin 3 → ℂ := ![0, 0, 1]
  let θ₀ : Fin 3 → ℂ := ![(Real.pi / 2 : ℝ), (Real.pi / 6 : ℝ), (5 * Real.pi / 6 : ℝ)]
  -- Trig values at `θ₀`
  have hsin0 : Complex.sin (θ₀ 0) = 1 := by
    rw [show θ₀ 0 = ((Real.pi / 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hcos0 : Complex.cos (θ₀ 0) = 0 := by
    rw [show θ₀ 0 = ((Real.pi / 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hsin3_0 : Complex.sin (3 * θ₀ 0) = -1 := by
    have : (3 : ℂ) * θ₀ 0 = ((3 * Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_sin]
    have hr : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hr]; simp
  have hcos3_0 : Complex.cos (3 * θ₀ 0) = 0 := by
    have : (3 : ℂ) * θ₀ 0 = ((3 * Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_cos]
    have hr : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hr]; simp
  have hsin1 : Complex.sin (θ₀ 1) = 1 / 2 := by
    rw [show θ₀ 1 = ((Real.pi / 6 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sin, Real.sin_pi_div_six]; norm_num
  have hcos1 : Complex.cos (θ₀ 1) = (Real.sqrt 3 / 2 : ℝ) := by
    rw [show θ₀ 1 = ((Real.pi / 6 : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, Real.cos_pi_div_six]
  have hsin3_1 : Complex.sin (3 * θ₀ 1) = 1 := by
    have : (3 : ℂ) * θ₀ 1 = ((Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hcos3_1 : Complex.cos (3 * θ₀ 1) = 0 := by
    have : (3 : ℂ) * θ₀ 1 = ((Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hsin2 : Complex.sin (θ₀ 2) = 1 / 2 := by
    have hr : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_six]
    rw [show θ₀ 2 = ((5 * Real.pi / 6 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sin, hr]; norm_num
  have hcos2 : Complex.cos (θ₀ 2) = -((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    have hr : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_six]
    rw [show θ₀ 2 = ((5 * Real.pi / 6 : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, hr]; simp
  have hsin3_2 : Complex.sin (3 * θ₀ 2) = 1 := by
    have : (3 : ℂ) * θ₀ 2 = ((5 * Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_sin]
    have hr : Real.sin (5 * Real.pi / 2) = 1 := by
      have : 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_pi_div_two]
    rw [hr]; simp
  have hcos3_2 : Complex.cos (3 * θ₀ 2) = 0 := by
    have : (3 : ℂ) * θ₀ 2 = ((5 * Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_cos]
    have hr : Real.cos (5 * Real.pi / 2) = 0 := by
      have : 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi_div_two]
    rw [hr]; simp
  -- Define `H₃(x, θ) = (F(x, θ), G(x, θ))`
  let H3 : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) → ((Fin 3 → ℂ) × (Fin 3 → ℂ)) := fun p =>
    (fun i => sgn i * Complex.exp ((3 / 2 : ℂ) * Complex.log (p.1 2)) *
        g3Profile (p.1 0) (p.1 1) (p.2 i),
     fun i => -p.1 1 * Complex.sin (p.2 i) + p.1 0 * Complex.cos (p.2 i) - 3 * Complex.cos (3 * p.2 i))
  have hH3_base : H3 (x₀, θ₀) = (fun _ => 1, 0) := by
    ext i
    · fin_cases i
      · simp [H3, sgn, x₀, g3Profile, hsin3_0]
      · simp [H3, sgn, x₀, g3Profile, hsin3_1]
      · simp [H3, sgn, x₀, g3Profile, hsin3_2]
    · fin_cases i
      · simp [H3, x₀, hcos3_0]
      · simp [H3, x₀, hcos3_1]
      · simp [H3, x₀, hcos3_2]
  -- Holomorphic `ContDiffAt ℂ 1` of `H3` at `(x₀, θ₀)`
  have hH3_cont : ContDiffAt ℂ (1 : ℕ) H3 (x₀, θ₀) := by
    have hcd_x : ∀ k : Fin 3, ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 k) (x₀, θ₀) :=
      fun k => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).contDiff.contDiffAt
    have hcd_θ : ∀ k : Fin 3, ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.2 k) (x₀, θ₀) :=
      fun k => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).contDiff.contDiffAt
    have hlog_slit : (x₀ 2) ∈ Complex.slitPlane := by simp [x₀, Complex.slitPlane]
    have hlog_cd : ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Complex.log (p.1 2)) (x₀, θ₀) := by
      change ContDiffAt ℂ (1 : ℕ) (Complex.log ∘ fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 2) (x₀, θ₀)
      exact (Complex.contDiffAt_log hlog_slit).comp (x₀, θ₀) (hcd_x 2)
    have hexp_cd : ContDiffAt ℂ (1 : ℕ)
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Complex.exp ((3 / 2 : ℂ) * Complex.log (p.1 2))) (x₀, θ₀) :=
      (contDiffAt_const.mul hlog_cd).cexp
    refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) (contDiffAt_pi.mpr fun i => ?_)
    · exact (contDiffAt_const.mul hexp_cd).mul
        ((((hcd_x 1).mul (hcd_θ i).ccos).add ((hcd_x 0).mul (hcd_θ i).csin)).sub ((contDiffAt_const.mul (hcd_θ i)).csin))
    · exact (((hcd_x 1).neg.mul (hcd_θ i).csin).add ((hcd_x 0).mul (hcd_θ i).ccos)).sub
        (contDiffAt_const.mul ((contDiffAt_const.mul (hcd_θ i)).ccos))
  -- Block lower-triangular derivative at `(x₀, θ₀)`
  let B3 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun dx i => -dx 1 * Complex.sin (θ₀ i) + dx 0 * Complex.cos (θ₀ i)
      map_add' := fun x y => by ext i; simp; ring
      map_smul' := fun c x => by ext i; simp; ring }
  let D3 : Fin 3 → ℂ := fun i => 9 * Complex.sin (3 * θ₀ i)
  have hD3_ne : ∀ i : Fin 3, D3 i ≠ 0 := by
    intro i; fin_cases i
    · simp [D3, hsin3_0]
    · simp [D3, hsin3_1]
    · simp [D3, hsin3_2]
  have hH3_deriv : HasFDerivAt H3 (blockLowerTriangularEquiv A3 hA3_unit B3 D3 hD3_ne : _ →L[ℂ] _) (x₀, θ₀) := by
    have hd_u : HasFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 0)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))) (x₀, θ₀) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt
    have hd_v : HasFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 1)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).comp
          (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))) (x₀, θ₀) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt
    have hd_Λ : HasFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 2)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).comp
          (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))) (x₀, θ₀) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt
    have hd_θ : ∀ i : Fin 3, HasFDerivAt (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.2 i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))) (x₀, θ₀) := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).hasFDerivAt
    have hd_pow : HasFDerivAt
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Complex.exp ((3 / 2 : ℂ) * Complex.log (p.1 2)))
        ((3 / 2 : ℂ) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).comp
          (ContinuousLinearMap.fst ℂ _ _))) (x₀, θ₀) := by
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp ((3 / 2 : ℂ) * Complex.log z)) (3 / 2 : ℂ) 1 := by
        have hlog := Complex.hasDerivAt_log (by simp [Complex.slitPlane] : (1 : ℂ) ∈ Complex.slitPlane)
        have hm := hlog.const_mul (3 / 2 : ℂ)
        have he := hm.cexp
        simpa using he
      have hcomp := h1.comp_hasFDerivAt (x₀, θ₀) (by simpa [x₀] using hd_Λ)
      convert hcomp using 1
      ext p; simp [mul_comm]
    -- Check componentwise via `hasFDerivAt_prodMk` + `hasFDerivAt_pi`
    have hF_deriv : ∀ i : Fin 3, HasFDerivAt
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
          sgn i * Complex.exp ((3 / 2 : ℂ) * Complex.log (p.1 2)) * g3Profile (p.1 0) (p.1 1) (p.2 i))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          ((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp
            (blockLowerTriangularEquiv A3 hA3_unit B3 D3 hD3_ne : _ →L[ℂ] _)))
        (x₀, θ₀) := by
      intro i
      have hcos_d := (Complex.hasDerivAt_cos (θ₀ i)).comp_hasFDerivAt (x₀, θ₀) (hd_θ i)
      have hsin_d := (Complex.hasDerivAt_sin (θ₀ i)).comp_hasFDerivAt (x₀, θ₀) (hd_θ i)
      have hsin3_d := (Complex.hasDerivAt_sin (3 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 3)
      have hg_d := ((hd_v.mul hcos_d).add (hd_u.mul hsin_d)).sub hsin3_d
      have hfull : HasFDerivAt
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
            sgn i * Complex.exp ((3 / 2 : ℂ) * Complex.log (p.1 2)) * g3Profile (p.1 0) (p.1 1) (p.2 i))
          _ (x₀, θ₀) := (hd_pow.const_mul (sgn i)).mul hg_d
      convert hfull using 1
      apply ContinuousLinearMap.ext; intro p
      change (A3.mulVec p.1) i = _
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      fin_cases i
      · simp [A3, J3, sgn, x₀, g3Profile, hsin0, hcos0, hsin3_0, hcos3_0, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.map]
      · simp [A3, J3, sgn, x₀, g3Profile, hsin1, hcos1, hsin3_1, hcos3_1, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.map]
      · simp [A3, J3, sgn, x₀, g3Profile, hsin2, hcos2, hsin3_2, hcos3_2, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.map]
    have hG_deriv : ∀ i : Fin 3, HasFDerivAt
        (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
          -p.1 1 * Complex.sin (p.2 i) + p.1 0 * Complex.cos (p.2 i) - 3 * Complex.cos (3 * p.2 i))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          ((ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)).comp
            (blockLowerTriangularEquiv A3 hA3_unit B3 D3 hD3_ne : _ →L[ℂ] _)))
        (x₀, θ₀) := by
      intro i
      have hcos_d := (Complex.hasDerivAt_cos (θ₀ i)).comp_hasFDerivAt (x₀, θ₀) (hd_θ i)
      have hsin_d := (Complex.hasDerivAt_sin (θ₀ i)).comp_hasFDerivAt (x₀, θ₀) (hd_θ i)
      have hcos3_d := (Complex.hasDerivAt_cos (3 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 3)
      have hfull : HasFDerivAt
          (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) =>
            -p.1 1 * Complex.sin (p.2 i) + p.1 0 * Complex.cos (p.2 i) - 3 * Complex.cos (3 * p.2 i))
          _ (x₀, θ₀) := ((hd_v.neg.mul hsin_d).add (hd_u.mul hcos_d)).sub (hcos3_d.const_mul 3)
      convert hfull using 1
      apply ContinuousLinearMap.ext; intro p
      change B3 p.1 i + D3 i * p.2 i = _
      simp [B3, D3, x₀]; ring
    have h1 := hasFDerivAt_pi.mpr hF_deriv
    have h2 := hasFDerivAt_pi.mpr hG_deriv
    convert h1.prodMk h2 using 1
    ext p i <;> rfl
  -- Apply `local_holo_block_ift`!
  obtain ⟨e, ρ, hρ, he_coe, hp₀_src, hbase_tgt, hball_tgt, hdiff1, hdiff2, hbase_eq, hH_inv, hfderiv_A⟩ :=
    local_holo_block_ift H3 x₀ θ₀ A3 hA3_unit B3 D3 hD3_ne hH3_cont hH3_deriv hH3_base
  let uInv : (Fin 3 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 0
  let vInv : (Fin 3 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 1
  let ΛInv : (Fin 3 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 2
  let θInv : Fin 3 → (Fin 3 → ℂ) → ℂ := fun i R => (e.symm (R, 0)).2 i
  let φInv : Fin 3 → (Fin 3 → ℂ) → ℂ := ![
    fun R => θInv 0 R - (Real.pi / 2 : ℝ),
    fun R => θInv 1 R + (Real.pi / 2 : ℝ),
    fun R => θInv 2 R + (Real.pi / 2 : ℝ)]
  -- Continuity of `e.symm (R, 0)` at `1` gives `ΛInv.re > 1/2` and angle separation `‖sin(φ_j - φ_i)‖ ≥ 1/2` near `1`!
  have hsymm_cont : ContinuousAt (fun R : Fin 3 → ℂ => e.symm (R, (0 : Fin 3 → ℂ))) (fun _ => 1) :=
    ContinuousAt.comp (f := fun R : Fin 3 → ℂ => (R, (0 : Fin 3 → ℂ)))
      (e.continuousAt_symm hbase_tgt) (continuousAt_id.prodMk continuousAt_const)
  have hΛ_cont : ContinuousAt ΛInv (fun _ => 1) :=
    ((continuous_apply 2).comp continuous_fst).continuousAt.comp hsymm_cont
  have hΛ_half_ev : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 3 → ℂ), (1 / 2 : ℝ) < (ΛInv R).re := by
    have h1 : ContinuousAt (fun R => (ΛInv R).re) (fun _ => 1) := Complex.continuous_re.continuousAt.comp hΛ_cont
    have hval : (1 / 2 : ℝ) < (ΛInv (fun _ => 1)).re := by
      have : ΛInv (fun _ => 1) = 1 := by simp [ΛInv, hbase_eq, x₀]
      rw [this]; norm_num
    exact h1.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hval)
  obtain ⟨rΛ, hrΛ, hrΛ_sub⟩ := Metric.mem_nhds_iff.mp hΛ_half_ev
  have hsep_ev : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 3 → ℂ),
      ∀ i j : Fin 3, i ≠ j → (1 / 2 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖ := by
    have h_pair : ∀ p : Fin 3 × Fin 3, p.1 ≠ p.2 →
        ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 3 → ℂ), (1 / 2 : ℝ) < ‖Complex.sin (φInv p.2 R - φInv p.1 R)‖ := by
      intro ⟨i, j⟩ hij
      have hφc : ∀ k : Fin 3, ContinuousAt (φInv k) (fun _ => 1) := by
        intro k
        have hθc : ContinuousAt (θInv k) (fun _ => 1) :=
          ((continuous_apply k).comp continuous_snd).continuousAt.comp hsymm_cont
        fin_cases k
        · exact hθc.sub continuousAt_const
        · exact hθc.add continuousAt_const
        · exact hθc.add continuousAt_const
      have hcont : ContinuousAt (fun R => ‖Complex.sin (φInv j R - φInv i R)‖) (fun _ => 1) :=
        continuous_norm.continuousAt.comp (Complex.continuous_sin.continuousAt.comp ((hφc j).sub (hφc i)))
      have hval : (1 / 2 : ℝ) < ‖Complex.sin (φInv j (fun _ => 1) - φInv i (fun _ => 1))‖ := by
        have hφ0 : φInv 0 (fun _ => 1) = 0 := by simp [φInv, θInv, hbase_eq, θ₀]
        have hφ1 : φInv 1 (fun _ => 1) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
          simp [φInv, θInv, hbase_eq, θ₀]; push_cast; ring
        have hφ2 : φInv 2 (fun _ => 1) = ((4 * Real.pi / 3 : ℝ) : ℂ) := by
          simp [φInv, θInv, hbase_eq, θ₀]; push_cast; ring
        have hs3 : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
          have : (1 : ℝ) < Real.sqrt 3 := by
            rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith
        have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
          rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
        have hsin_4pi3 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
          rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
        fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [hφ1, hφ0, sub_zero, ← Complex.ofReal_sin, hsin_2pi3, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hs3
        · rw [hφ2, hφ0, sub_zero, ← Complex.ofReal_sin, hsin_4pi3, Complex.norm_real,
            Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; exact hs3
        · rw [hφ0, hφ1, zero_sub, Complex.sin_neg, norm_neg, ← Complex.ofReal_sin, hsin_2pi3,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hs3
        · rw [hφ2, hφ1, ← Complex.ofReal_sub, show (4 * Real.pi / 3 - 2 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 by ring,
            ← Complex.ofReal_sin, hsin_2pi3, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]; exact hs3
        · rw [hφ0, hφ2, zero_sub, Complex.sin_neg, norm_neg, ← Complex.ofReal_sin, hsin_4pi3,
            Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; exact hs3
        · rw [hφ1, hφ2, ← Complex.ofReal_sub, show (2 * Real.pi / 3 - 4 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring,
            Complex.ofReal_neg, Complex.sin_neg, norm_neg, ← Complex.ofReal_sin, hsin_2pi3,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hs3
      exact hcont.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hval)
    have hall : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 3 → ℂ),
        ∀ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, (1 / 2 : ℝ) < ‖Complex.sin (φInv p.1.2 R - φInv p.1.1 R)‖ :=
      Filter.eventually_all.mpr fun p => h_pair p.1 p.2
    filter_upwards [hall] with R hR i j hij
    exact le_of_lt (hR ⟨(i, j), hij⟩)
  obtain ⟨rSep, hrSep, hrSep_sub⟩ := Metric.mem_nhds_iff.mp hsep_ev
  -- Reality transfer via `symm_eq_of_H_eq` (taking `ρ' = min ρ rΛ` so `(ΛInv R).re > 1/2 > 0`)!
  let ρ' := min ρ rΛ
  have hρ' : 0 < ρ' := lt_min hρ hrΛ
  let Tconj : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) → ((Fin 3 → ℂ) × (Fin 3 → ℂ)) :=
    fun p => (fun i => starRingEnd ℂ (p.1 i), fun i => starRingEnd ℂ (p.2 i))
  have hconj_sym : ∃ δc > 0, δc < ρ' ∧ ∀ R : Fin 3 → ℂ, (∀ j, ‖R j - 1‖ ≤ δc) →
      e.symm (fun i => starRingEnd ℂ (R i), 0) = Tconj (e.symm (R, 0)) := by
    refine symm_eq_of_H_eq hρ' he_coe hp₀_src hbase_tgt hbase_eq Tconj (fun R i => starRingEnd ℂ (R i))
      ?_ ?_ ?_
    · exact ((continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
        (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd))).continuousAt
    · ext i
      · fin_cases i <;> simp [Tconj, x₀]
      · fin_cases i <;>
          simp only [Tconj, θ₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.conj_ofReal]
    · intro R hR
      have hRρ : ∀ j, ‖R j - 1‖ < ρ := fun j => lt_of_lt_of_le (hR j) (min_le_left _ _)
      have hRΛ : R ∈ ball (fun _ => 1 : Fin 3 → ℂ) rΛ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrΛ]
        intro j; exact lt_of_lt_of_le (hR j) (min_le_right _ _)
      have hΛhalf : (1 / 2 : ℝ) < (ΛInv R).re := hrΛ_sub hRΛ
      have hΛpos : (0 : ℝ) < (ΛInv R).re := by linarith
      have hH := hH_inv R hRρ
      have hlog_c : Complex.log (starRingEnd ℂ (ΛInv R)) = starRingEnd ℂ (Complex.log (ΛInv R)) := by
        apply Complex.log_conj
        intro harg
        have hre_neg : (ΛInv R).re ≤ 0 := (Complex.arg_eq_pi_iff.mp harg).1.le
        linarith
      have h32_c : starRingEnd ℂ (3 / 2 : ℂ) = (3 / 2 : ℂ) := by
        rw [map_div₀, map_ofNat, map_ofNat]
      have hsin3c : ∀ z : ℂ, Complex.sin (3 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.sin (3 * z)) := fun z => by
        rw [show (3 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (3 * z) by rw [map_mul, map_ofNat], Complex.sin_conj]
      have hcos3c : ∀ z : ℂ, Complex.cos (3 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.cos (3 * z)) := fun z => by
        rw [show (3 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (3 * z) by rw [map_mul, map_ofNat], Complex.cos_conj]
      ext i
      · have h1 := congrFun (congrArg Prod.fst hH) i
        have h1c := congrArg (starRingEnd ℂ) h1
        have hsgnc : starRingEnd ℂ (sgn i) = sgn i := by fin_cases i <;> simp [sgn]
        simp only [H3, Tconj, g3Profile, hsin3c, Complex.cos_conj, Complex.sin_conj] at h1c ⊢
        rw [show (e.symm (R, 0)).1 2 = ΛInv R from rfl, hlog_c, ← h32_c, ← map_mul, Complex.exp_conj]
        simpa [ΛInv, map_mul, map_add, map_sub, hsgnc, map_ofNat] using h1c
      · have h2 := congrFun (congrArg Prod.snd hH) i
        have h2c := congrArg (starRingEnd ℂ) h2
        simp only [H3, Tconj, hcos3c, Complex.cos_conj, Complex.sin_conj] at h2c ⊢
        simpa [map_mul, map_add, map_sub, map_neg, map_ofNat] using h2c
  obtain ⟨δc, hδc, _, hconj_eq⟩ := hconj_sym
  -- Transposition `τ : ![R 0, R 2, R 1]` symmetry via `symm_eq_of_H_eq`!
  let Tτ : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) → ((Fin 3 → ℂ) × (Fin 3 → ℂ)) :=
    fun p => (![p.1 0, -p.1 1, p.1 2], ![(Real.pi : ℂ) - p.2 0, (Real.pi : ℂ) - p.2 2, (Real.pi : ℂ) - p.2 1])
  let Pτ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun R => ![R 0, R 2, R 1]
  have hτ_sym : ∃ δτ > 0, δτ < ρ ∧ ∀ R : Fin 3 → ℂ, (∀ j, ‖R j - 1‖ ≤ δτ) →
      e.symm (Pτ R, 0) = Tτ (e.symm (R, 0)) := by
    refine symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq Tτ Pτ ?_ ?_ ?_
    · refine ((continuous_pi fun i => by fin_cases i <;> fun_prop).prodMk
        (continuous_pi fun i => by fin_cases i <;> fun_prop)).continuousAt
    · ext i
      · fin_cases i <;> simp [Tτ, x₀]
      · fin_cases i <;> simp [Tτ, θ₀] <;> push_cast <;> ring
    · intro R hR
      have hH := hH_inv R hR
      have hg_pi : ∀ u v θ : ℂ, g3Profile u (-v) ((Real.pi : ℂ) - θ) = g3Profile u v θ := by
        intro u v θ
        unfold g3Profile
        rw [Complex.cos_pi_sub, Complex.sin_pi_sub,
          show 3 * ((Real.pi : ℂ) - θ) = (Real.pi : ℂ) - 3 * θ + 2 * Real.pi by ring,
          Complex.sin_add_two_pi, Complex.sin_pi_sub]
        ring
      have hdg_pi : ∀ u v θ : ℂ,
          v * Complex.sin ((Real.pi : ℂ) - θ) + u * Complex.cos ((Real.pi : ℂ) - θ) -
            3 * Complex.cos (3 * ((Real.pi : ℂ) - θ)) =
          -(-v * Complex.sin θ + u * Complex.cos θ - 3 * Complex.cos (3 * θ)) := by
        intro u v θ
        rw [Complex.cos_pi_sub, Complex.sin_pi_sub,
          show 3 * ((Real.pi : ℂ) - θ) = (Real.pi : ℂ) - 3 * θ + 2 * Real.pi by ring,
          Complex.cos_add_two_pi, Complex.cos_pi_sub]
        ring
      ext i
      · fin_cases i
        · have h0 := congrFun (congrArg Prod.fst hH) 0
          simpa [H3, Tτ, Pτ, sgn, hg_pi] using h0
        · have h2 := congrFun (congrArg Prod.fst hH) 2
          simpa [H3, Tτ, Pτ, sgn, hg_pi] using h2
        · have h1 := congrFun (congrArg Prod.fst hH) 1
          simpa [H3, Tτ, Pτ, sgn, hg_pi] using h1
      · fin_cases i
        · have h0 := congrFun (congrArg Prod.snd hH) 0
          have h0n : -(-((e.symm (R, 0)).1 1) * Complex.sin ((e.symm (R, 0)).2 0) +
              (e.symm (R, 0)).1 0 * Complex.cos ((e.symm (R, 0)).2 0) - 3 * Complex.cos (3 * (e.symm (R, 0)).2 0)) = 0 := by
            rw [show -((e.symm (R, 0)).1 1) * Complex.sin ((e.symm (R, 0)).2 0) +
              (e.symm (R, 0)).1 0 * Complex.cos ((e.symm (R, 0)).2 0) - 3 * Complex.cos (3 * (e.symm (R, 0)).2 0) = 0 from h0, neg_zero]
          simpa [H3, Tτ, hdg_pi] using h0n
        · have h2 := congrFun (congrArg Prod.snd hH) 2
          have h2n : -(-((e.symm (R, 0)).1 1) * Complex.sin ((e.symm (R, 0)).2 2) +
              (e.symm (R, 0)).1 0 * Complex.cos ((e.symm (R, 0)).2 2) - 3 * Complex.cos (3 * (e.symm (R, 0)).2 2)) = 0 := by
            rw [show -((e.symm (R, 0)).1 1) * Complex.sin ((e.symm (R, 0)).2 2) +
              (e.symm (R, 0)).1 0 * Complex.cos ((e.symm (R, 0)).2 2) - 3 * Complex.cos (3 * (e.symm (R, 0)).2 2) = 0 from h2, neg_zero]
          simpa [H3, Tτ, hdg_pi] using h2n
        · have h1 := congrFun (congrArg Prod.snd hH) 1
          have h1n : -(-((e.symm (R, 0)).1 1) * Complex.sin ((e.symm (R, 0)).2 1) +
              (e.symm (R, 0)).1 0 * Complex.cos ((e.symm (R, 0)).2 1) - 3 * Complex.cos (3 * (e.symm (R, 0)).2 1)) = 0 := by
            rw [show -((e.symm (R, 0)).1 1) * Complex.sin ((e.symm (R, 0)).2 1) +
              (e.symm (R, 0)).1 0 * Complex.cos ((e.symm (R, 0)).2 1) - 3 * Complex.cos (3 * (e.symm (R, 0)).2 1) = 0 from h1, neg_zero]
          simpa [H3, Tτ, hdg_pi] using h1n
  obtain ⟨δτ, hδτ, _, hτ_eq⟩ := hτ_sym
  -- 3-cycle `c : ![R 1, R 2, R 0]` symmetry via `symm_eq_of_H_eq`!
  let s3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let Tc : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) → ((Fin 3 → ℂ) × (Fin 3 → ℂ)) := fun p =>
    (![-(1 / 2 : ℂ) * p.1 0 - s3 * p.1 1, s3 * p.1 0 - (1 / 2 : ℂ) * p.1 1, p.1 2],
     ![p.2 1 + ((Real.pi / 3 : ℝ) : ℂ), p.2 2 - ((2 * Real.pi / 3 : ℝ) : ℂ), p.2 0 + ((Real.pi / 3 : ℝ) : ℂ)])
  let Pc : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun R => ![R 1, R 2, R 0]
  have hc_sym : ∃ δcy > 0, δcy < ρ ∧ ∀ R : Fin 3 → ℂ, (∀ j, ‖R j - 1‖ ≤ δcy) →
      e.symm (Pc R, 0) = Tc (e.symm (R, 0)) := by
    refine symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq Tc Pc ?_ ?_ ?_
    · refine ((continuous_pi fun i => by fin_cases i <;> fun_prop).prodMk
        (continuous_pi fun i => by fin_cases i <;> fun_prop)).continuousAt
    · ext i
      · fin_cases i <;> simp [Tc, x₀]
      · fin_cases i <;> simp [Tc, θ₀] <;> push_cast <;> ring
    · intro R hR
      have hH := hH_inv R hR
      have hcos_p3 : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num
      have hsin_p3 : Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = s3 := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
      have hs3_sq : s3 ^ 2 = 3 / 4 := by
        dsimp [s3]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hg_p3 : ∀ u v θ : ℂ,
          g3Profile (-(1 / 2 : ℂ) * u - s3 * v) (s3 * u - (1 / 2 : ℂ) * v) (θ + ((Real.pi / 3 : ℝ) : ℂ)) =
            -g3Profile u v θ := by
        intro u v θ
        unfold g3Profile
        rw [Complex.cos_add, Complex.sin_add, hcos_p3, hsin_p3,
          show 3 * (θ + ((Real.pi / 3 : ℝ) : ℂ)) = 3 * θ + (Real.pi : ℂ) by push_cast; ring,
          Complex.sin_add_pi]
        linear_combination (-u * Complex.sin θ - v * Complex.cos θ) * hs3_sq
      have hg_m2p3 : ∀ u v θ : ℂ,
          g3Profile (-(1 / 2 : ℂ) * u - s3 * v) (s3 * u - (1 / 2 : ℂ) * v) (θ - ((2 * Real.pi / 3 : ℝ) : ℂ)) =
            g3Profile u v θ := by
        intro u v θ
        have hsh : θ - ((2 * Real.pi / 3 : ℝ) : ℂ) = (θ + ((Real.pi / 3 : ℝ) : ℂ)) - (Real.pi : ℂ) := by
          push_cast; ring
        rw [hsh]
        have hneg : ∀ a b w : ℂ, g3Profile a b (w - (Real.pi : ℂ)) = -g3Profile a b w := by
          intro a b w; unfold g3Profile
          rw [Complex.cos_sub_pi, Complex.sin_sub_pi,
            show 3 * (w - (Real.pi : ℂ)) = (3 * w - (Real.pi : ℂ)) - 2 * Real.pi by ring,
            Complex.sin_sub_two_pi, Complex.sin_sub_pi]
          ring
        rw [hneg, hg_p3, neg_neg]
      have hdg_p3 : ∀ u v θ : ℂ,
          -(s3 * u - (1 / 2 : ℂ) * v) * Complex.sin (θ + ((Real.pi / 3 : ℝ) : ℂ)) +
            (-(1 / 2 : ℂ) * u - s3 * v) * Complex.cos (θ + ((Real.pi / 3 : ℝ) : ℂ)) -
            3 * Complex.cos (3 * (θ + ((Real.pi / 3 : ℝ) : ℂ))) =
          -(-v * Complex.sin θ + u * Complex.cos θ - 3 * Complex.cos (3 * θ)) := by
        intro u v θ
        rw [Complex.cos_add, Complex.sin_add, hcos_p3, hsin_p3,
          show 3 * (θ + ((Real.pi / 3 : ℝ) : ℂ)) = 3 * θ + (Real.pi : ℂ) by push_cast; ring,
          Complex.cos_add_pi]
        linear_combination (-u * Complex.cos θ + v * Complex.sin θ) * hs3_sq
      have hdg_m2p3 : ∀ u v θ : ℂ,
          -(s3 * u - (1 / 2 : ℂ) * v) * Complex.sin (θ - ((2 * Real.pi / 3 : ℝ) : ℂ)) +
            (-(1 / 2 : ℂ) * u - s3 * v) * Complex.cos (θ - ((2 * Real.pi / 3 : ℝ) : ℂ)) -
            3 * Complex.cos (3 * (θ - ((2 * Real.pi / 3 : ℝ) : ℂ))) =
          -v * Complex.sin θ + u * Complex.cos θ - 3 * Complex.cos (3 * θ) := by
        intro u v θ
        have hsh : θ - ((2 * Real.pi / 3 : ℝ) : ℂ) = (θ + ((Real.pi / 3 : ℝ) : ℂ)) - (Real.pi : ℂ) := by
          push_cast; ring
        rw [hsh, Complex.sin_sub_pi, Complex.cos_sub_pi,
          show 3 * (θ + ((Real.pi / 3 : ℝ) : ℂ) - (Real.pi : ℂ)) =
            (3 * (θ + ((Real.pi / 3 : ℝ) : ℂ)) - (Real.pi : ℂ)) - 2 * Real.pi by ring,
          Complex.cos_sub_two_pi, Complex.cos_sub_pi]
        linear_combination -hdg_p3 u v θ
      ext i
      · fin_cases i
        · have h1 := congrFun (congrArg Prod.fst hH) 1
          simp only [H3, Tc, Pc, sgn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hg_p3] at h1 ⊢
          linear_combination h1
        · have h2 := congrFun (congrArg Prod.fst hH) 2
          simp only [H3, Tc, Pc, sgn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hg_m2p3] at h2 ⊢
          exact h2
        · have h0 := congrFun (congrArg Prod.fst hH) 0
          simp only [H3, Tc, Pc, sgn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hg_p3] at h0 ⊢
          linear_combination h0
      · fin_cases i
        · have h1 := congrFun (congrArg Prod.snd hH) 1
          simp only [H3, Tc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hdg_p3] at h1 ⊢
          linear_combination -h1
        · have h2 := congrFun (congrArg Prod.snd hH) 2
          simp only [H3, Tc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hdg_m2p3] at h2 ⊢
          exact h2
        · have h0 := congrFun (congrArg Prod.snd hH) 0
          simp only [H3, Tc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hdg_p3] at h0 ⊢
          linear_combination -h0
  obtain ⟨δcy, hδcy, _, hc_eq⟩ := hc_sym
  -- Pick `δ0` small enough for ALL conditions simultaneously (including `2 * δ0 < ρ` for Taylor)!
  let δ0 : ℝ := min (min (ρ / 3) (1 / 8)) (min (min (rΛ / 2) (rSep / 2)) (min δc (min δτ δcy)))
  have hδ0_pos : 0 < δ0 := by
    dsimp [δ0]; positivity
  have hδ0_lt_quarter : δ0 < 1 / 4 := by
    have : δ0 ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have h2δ0_le_ρ : 2 * δ0 ≤ ρ := by
    have : δ0 ≤ ρ / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hδ0_lt_ρ : δ0 < ρ := by linarith
  have hδ0_lt_rΛ : δ0 < rΛ := by
    have : δ0 ≤ rΛ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hδ0_lt_rSep : δ0 < rSep := by
    have : δ0 ≤ rSep / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hδ0_le_δc : δ0 ≤ δc := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ0_le_δτ : δ0 ≤ δτ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ0_le_δcy : δ0 ≤ δcy := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨δ0, ⟨hδ0_pos, hδ0_lt_quarter⟩, uInv, vInv, ΛInv, θInv, φInv, hdetJ3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `fderiv` identity with `J3`
    intro w
    have hvec_eq : (fun R => ![uInv R, vInv R, ΛInv R]) = fun R => (e.symm (R, 0)).1 := by
      ext R i; fin_cases i <;> rfl
    rw [hvec_eq]
    exact hfderiv_A w
  · -- Basepoint `(uInv, vInv, ΛInv)`
    simp [uInv, vInv, ΛInv, hbase_eq, x₀]
  · -- Basepoint `θInv`
    simp [θInv, hbase_eq, θ₀]
  · -- Critical-angle equation on `QC`
    intro R hR i
    rw [deriv_g3Profile]
    have hH := hH_inv R (fun j => lt_of_le_of_lt (hR j) hδ0_lt_ρ)
    exact congrFun (congrArg Prod.snd hH) i
  · -- Reality & real Riemann-invariant equations on `Qreal`
    intro R hR
    let rc : Fin 3 → ℂ := fun j => (R j : ℂ)
    have hrc_QC : ∀ j, ‖rc j - 1‖ ≤ δ0 := fun j => by
      have : rc j - 1 = ((R j - 1 : ℝ) : ℂ) := by simp [rc]
      rw [this, Complex.norm_real, Real.norm_eq_abs]; exact hR j
    have hrc_conj : (fun j => starRingEnd ℂ (rc j)) = rc := by ext j; simp [rc]
    have hT_eq := hconj_eq rc (fun j => le_trans (hrc_QC j) hδ0_le_δc)
    rw [hrc_conj] at hT_eq
    have him0 : ∀ z : ℂ, starRingEnd ℂ z = z → z.im = 0 := fun z hz => by
      have := congrArg Complex.im hz; simp at this; linarith
    have hu_im : (uInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 0).symm
    have hv_im : (vInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 1).symm
    have hΛ_im : (ΛInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 2).symm
    have hθ_im : ∀ i : Fin 3, (θInv i rc).im = 0 := fun i =>
      him0 _ (congrFun (congrArg Prod.snd hT_eq) i).symm
    have hφ_im : ∀ i : Fin 3, (φInv i rc).im = 0 := fun i => by
      fin_cases i <;> simp [φInv, hθ_im]
    have hΛ_re : 1 / 2 < (ΛInv rc).re := hrΛ_sub (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrΛ]
      intro j; exact lt_of_le_of_lt (hrc_QC j) hδ0_lt_rΛ)
    have hΛ_eq_re : ΛInv rc = ((ΛInv rc).re : ℂ) := Complex.ext rfl (by simp [hΛ_im])
    have hpow_re : Complex.exp ((3 / 2 : ℂ) * Complex.log (ΛInv rc)) =
        (((ΛInv rc).re ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      have hpos : 0 < (ΛInv rc).re := by linarith
      conv_lhs => rw [hΛ_eq_re]
      rw [← Complex.ofReal_log hpos.le, Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hH := hH_inv rc (fun j => lt_of_le_of_lt (hrc_QC j) hδ0_lt_ρ)
    have hre_eq : ∀ i : Fin 3,
        (sgn i * (((ΛInv rc).re ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          g3Profile (uInv rc) (vInv rc) (θInv i rc)).re = R i := by
      intro i
      have hi := congrFun (congrArg Prod.fst hH) i
      dsimp only [H3] at hi
      rw [show (e.symm (rc, 0)).1 2 = ΛInv rc from rfl, hpow_re] at hi
      have := congrArg Complex.re hi
      simpa [rc] using this
    refine ⟨hu_im, hv_im, hΛ_im, hΛ_re, fun i => ⟨hθ_im i, hφ_im i⟩, ?_, ?_, ?_⟩
    · simpa [sgn] using hre_eq 0
    · simpa [sgn] using hre_eq 1
    · simpa [sgn] using hre_eq 2
  · -- `φInv` defining equations on `QC`
    intro R _; simp [φInv]
  · -- `DifferentiableOn ℂ uInv Qint`
    exact differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 0
  · -- `DifferentiableOn ℂ vInv Qint`
    exact differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 1
  · -- `DifferentiableOn ℂ ΛInv Qint`
    exact differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 2
  · -- `DifferentiableOn ℂ (θInv i) Qint ∧ DifferentiableOn ℂ (φInv i) Qint`
    intro i
    have hθd : DifferentiableOn ℂ (θInv i) {R : Fin 3 → ℂ | ∀ j, ‖R j - 1‖ < δ0} :=
      differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff2 i
    refine ⟨hθd, ?_⟩
    fin_cases i
    · exact hθd.sub (differentiableOn_const _)
    · exact hθd.add (differentiableOn_const _)
    · exact hθd.add (differentiableOn_const _)
  · -- First-order expansion eq. (6) for `ΛInv`
    have hΛ_ball : DifferentiableOn ℂ ΛInv (ball (fun _ => 1 : Fin 3 → ℂ) (2 * δ0)) :=
      differentiableOn_coord_ball_sub h2δ0_le_ρ hdiff1 2
    obtain ⟨C, hC⟩ := holo_taylor_order2 hδ0_pos hΛ_ball
    have hΛ_fderiv : ∀ w : Fin 3 → ℂ, fderiv ℂ ΛInv (fun _ => 1) w = (2 / 9 : ℂ) * (w 0 + w 1 + w 2) := by
      intro w
      have hfd1 : DifferentiableAt ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) :=
        hdiff1.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).hasFDerivAt.comp
        (fun _ => 1) hfd1.hasFDerivAt
      have hproj : fderiv ℂ ΛInv (fun _ => 1) w = fderiv ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) w 2 :=
        congrArg (fun L => L w) hcomp.fderiv
      rw [hproj]
      set v := fderiv ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) w
      have hv := hfderiv_A w
      have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      simp [A3, J3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map] at h0 h1 h2
      push_cast at h0 h1 h2
      linear_combination (2 / 9 : ℂ) * (h0 + h1 + h2)
    refine ⟨C, fun R hR => ?_⟩
    have huse := hC R hR
    have hΛ1 : ΛInv (fun _ => 1) = 1 := by simp [ΛInv, hbase_eq, x₀]
    rw [hΛ1, hΛ_fderiv] at huse
    simpa [Fin.sum_univ_three] using huse
  · -- Angle separation `‖sin(φ_j - φ_i)‖ ≥ 1/2`
    intro i j hij R hR
    exact hrSep_sub (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrSep]
      intro k; exact lt_of_le_of_lt (hR k) hδ0_lt_rSep) i j hij
  · -- `S_3`-invariance of `ΛInv` on `QC`
    have hΛ_τ : ∀ R : Fin 3 → ℂ, (∀ j, ‖R j - 1‖ ≤ δ0) → ΛInv (Pτ R) = ΛInv R := fun R hR => by
      have h := congrFun (congrArg Prod.fst (hτ_eq R (fun j => le_trans (hR j) hδ0_le_δτ))) 2
      simpa [ΛInv, Tτ] using h
    have hΛ_c : ∀ R : Fin 3 → ℂ, (∀ j, ‖R j - 1‖ ≤ δ0) → ΛInv (Pc R) = ΛInv R := fun R hR => by
      have h := congrFun (congrArg Prod.fst (hc_eq R (fun j => le_trans (hR j) hδ0_le_δcy))) 2
      simpa [ΛInv, Tc] using h
    intro σ R hR
    have hR_Pc : ∀ j, ‖Pc R j - 1‖ ≤ δ0 := fun j => by
      fin_cases j <;> simp only [Pc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] <;> exact hR _
    have hR_Pτ : ∀ j, ‖Pτ R j - 1‖ ≤ δ0 := fun j => by
      fin_cases j <;> simp only [Pτ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] <;> exact hR _
    have hcases := perm_fin3_cases σ R
    rcases hcases with h | h | h | h | h | h
    · rw [h]
    · rw [h, hΛ_τ R hR]
    · rw [h, hΛ_c R hR]
    · rw [h, hΛ_c (Pc R) hR_Pc, hΛ_c R hR]
    · rw [h, hΛ_τ (Pc R) hR_Pc, hΛ_c R hR]
    · rw [h, hΛ_c (Pτ R) hR_Pτ, hΛ_τ R hR]
  · -- Exact `D_6` angle symmetries eq. (7)
    intro R hR
    have hτ := hτ_eq R (fun j => le_trans (hR j) hδ0_le_δτ)
    have hc1 := hc_eq R (fun j => le_trans (hR j) hδ0_le_δcy)
    have hR_Pc : ∀ j, ‖Pc R j - 1‖ ≤ δ0 := fun j => by fin_cases j <;> simp only [Pc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> exact hR _
    have hc2 := hc_eq (Pc R) (fun j => le_trans (hR_Pc j) hδ0_le_δcy)
    have hPc2 : Pc (Pc R) = ![R 2, R 0, R 1] := by ext j; fin_cases j <;> simp [Pc]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun (congrArg Prod.snd hτ) 0
      simp only [Tτ, Pτ, Matrix.cons_val_zero] at h0
      change θInv 0 ![R 0, R 2, R 1] - (Real.pi / 2 : ℝ) = -(θInv 0 R - (Real.pi / 2 : ℝ))
      dsimp [θInv] at h0 ⊢
      rw [h0]; push_cast; ring
    · have h0 := congrFun (congrArg Prod.snd hc1) 0
      simp only [Tc, Pc, Matrix.cons_val_zero] at h0
      change θInv 1 R + (Real.pi / 2 : ℝ) = (θInv 0 ![R 1, R 2, R 0] - (Real.pi / 2 : ℝ)) + (2 * Real.pi / 3 : ℝ)
      dsimp [θInv] at h0 ⊢
      rw [h0]; push_cast; ring
    · have h0 := congrFun (congrArg Prod.snd hc2) 0
      have h1 := congrFun (congrArg Prod.snd hc1) 1
      simp only [Tc, Pc, hPc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons] at h0 h1
      change θInv 2 R + (Real.pi / 2 : ℝ) = (θInv 0 ![R 2, R 0, R 1] - (Real.pi / 2 : ℝ)) + (4 * Real.pi / 3 : ℝ)
      dsimp [θInv] at h0 h1 ⊢
      rw [h0, h1]; push_cast; ring

/-! ### 3. Section 5.1: Local holomorphic inversion of `Ψ₄` (`n = 4`) -/

lemma hasDerivAt_g4Profile (w0 u v θ : ℂ) :
    HasDerivAt (g4Profile w0 u v)
      (-2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ)) θ := by
  unfold g4Profile
  have h0 : HasDerivAt (fun _ : ℂ => w0) 0 θ := hasDerivAt_const θ w0
  have h2lin : HasDerivAt (fun t : ℂ => (2 : ℂ) * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℂ)
  have h4lin : HasDerivAt (fun t : ℂ => (4 : ℂ) * t) 4 θ := by
    simpa using (hasDerivAt_id θ).const_mul (4 : ℂ)
  have h1 := ((Complex.hasDerivAt_cos (2 * θ)).comp θ h2lin).const_mul u
  have h2 := ((Complex.hasDerivAt_sin (2 * θ)).comp θ h2lin).const_mul v
  have h3 := (Complex.hasDerivAt_cos (4 * θ)).comp θ h4lin
  have h := ((h0.add h1).add h2).add h3
  refine h.congr_deriv ?_
  ring

lemma deriv_g4Profile (w0 u v θ : ℂ) :
    deriv (g4Profile w0 u v) θ =
      -2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ) :=
  (hasDerivAt_g4Profile w0 u v θ).deriv

/-- Proved version of `BKFTorus.sec5_1_psi4_inversion`. -/
theorem sec5_1_psi4_inversion_proved :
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
      (∀ R ∈ QC,
        let R_Sy : Fin 4 → ℂ := ![R 0, R 1, R 3, R 2]
        let R_Sxy : Fin 4 → ℂ := ![R 1, R 0, R 2, R 3]
        ΛInv R_Sy = ΛInv R ∧ ΛInv R_Sxy = ΛInv R ∧
        θInv 0 R_Sy = -θInv 0 R ∧ θInv 1 R_Sy = (Real.pi : ℝ) - θInv 1 R ∧
        θInv 2 R_Sy = (Real.pi : ℝ) - θInv 3 R ∧ θInv 3 R_Sy = (Real.pi : ℝ) - θInv 2 R ∧
        θInv 0 R_Sxy = (Real.pi / 2 : ℝ) - θInv 1 R ∧ θInv 1 R_Sxy = (Real.pi / 2 : ℝ) - θInv 0 R ∧
        θInv 2 R_Sxy = (Real.pi / 2 : ℝ) - θInv 2 R ∧ θInv 3 R_Sxy = (3 * Real.pi / 2 : ℝ) - θInv 3 R) := by
  let J4 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![(1 : ℝ), 1, 0, 2],
      ![1, -1, 0, 2],
      ![-1, 0, -1, 2],
      ![-1, 0, 1, 2]]
  have hdetJ4 : Matrix.det J4 = 16 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, J4, Matrix.submatrix, Fin.succAbove]
    norm_num
  let A4 : Matrix (Fin 4) (Fin 4) ℂ := J4.map Complex.ofReal
  have hA4_unit : IsUnit A4.det := by
    rw [isUnit_iff_ne_zero]
    have hdetC : A4.det = Complex.ofReal (Matrix.det J4) := by
      change (J4.map Complex.ofRealHom).det = Complex.ofRealHom (Matrix.det J4)
      exact (RingHom.map_det Complex.ofRealHom J4).symm
    rw [hdetC, hdetJ4]; norm_num
  let sgn : Fin 4 → ℂ := ![1, 1, -1, -1]
  let x₀ : Fin 4 → ℂ := ![0, 0, 0, 1]
  let θ₀ : Fin 4 → ℂ := ![0, (Real.pi / 2 : ℝ), (Real.pi / 4 : ℝ), (3 * Real.pi / 4 : ℝ)]
  -- Trig values at `θ₀`
  have hc2_0 : Complex.cos (2 * θ₀ 0) = 1 := by simp [θ₀]
  have hs2_0 : Complex.sin (2 * θ₀ 0) = 0 := by simp [θ₀]
  have hc4_0 : Complex.cos (4 * θ₀ 0) = 1 := by simp [θ₀]
  have hs4_0 : Complex.sin (4 * θ₀ 0) = 0 := by simp [θ₀]
  have hc2_1 : Complex.cos (2 * θ₀ 1) = -1 := by
    have : 2 * θ₀ 1 = (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.cos_pi]
  have hs2_1 : Complex.sin (2 * θ₀ 1) = 0 := by
    have : 2 * θ₀ 1 = (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.sin_pi]
  have hc4_1 : Complex.cos (4 * θ₀ 1) = 1 := by
    have : 4 * θ₀ 1 = 2 * (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.cos_two_pi]
  have hs4_1 : Complex.sin (4 * θ₀ 1) = 0 := by
    have : 4 * θ₀ 1 = 2 * (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.sin_two_pi]
  have hc2_2 : Complex.cos (2 * θ₀ 2) = 0 := by
    have : 2 * θ₀ 2 = ((Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hs2_2 : Complex.sin (2 * θ₀ 2) = 1 := by
    have : 2 * θ₀ 2 = ((Real.pi / 2 : ℝ) : ℂ) := by simp [θ₀]; ring
    rw [this, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hc4_2 : Complex.cos (4 * θ₀ 2) = -1 := by
    have : 4 * θ₀ 2 = (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.cos_pi]
  have hs4_2 : Complex.sin (4 * θ₀ 2) = 0 := by
    have : 4 * θ₀ 2 = (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.sin_pi]
  have hc2_3 : Complex.cos (2 * θ₀ 3) = 0 := by
    have : 2 * θ₀ 3 = ((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.cos_add_pi, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hs2_3 : Complex.sin (2 * θ₀ 3) = -1 := by
    have : 2 * θ₀ 3 = ((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.sin_add_pi, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hc4_3 : Complex.cos (4 * θ₀ 3) = -1 := by
    have : 4 * θ₀ 3 = (Real.pi : ℂ) + 2 * (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.cos_add_two_pi, Complex.cos_pi]
  have hs4_3 : Complex.sin (4 * θ₀ 3) = 0 := by
    have : 4 * θ₀ 3 = (Real.pi : ℂ) + 2 * (Real.pi : ℂ) := by simp [θ₀]; ring
    rw [this, Complex.sin_add_two_pi, Complex.sin_pi]
  -- Define `H₄(x, θ)`
  let H4 : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) → ((Fin 4 → ℂ) × (Fin 4 → ℂ)) := fun p =>
    (fun i => sgn i * (p.1 3) ^ 2 * g4Profile (p.1 0) (p.1 1) (p.1 2) (p.2 i),
     fun i => -2 * p.1 1 * Complex.sin (2 * p.2 i) + 2 * p.1 2 * Complex.cos (2 * p.2 i) - 4 * Complex.sin (4 * p.2 i))
  have hH4_base : H4 (x₀, θ₀) = (fun _ => 1, 0) := by
    ext i
    · fin_cases i
      · simp [H4, sgn, x₀, g4Profile, hc4_0]
      · simp [H4, sgn, x₀, g4Profile, hc4_1]
      · simp [H4, sgn, x₀, g4Profile, hc4_2]
      · simp [H4, sgn, x₀, g4Profile, hc4_3]
    · fin_cases i
      · simp [H4, x₀, hs4_0]
      · simp [H4, x₀, hs4_1]
      · simp [H4, x₀, hs4_2]
      · simp [H4, x₀, hs4_3]
  have hH4_cont : ContDiffAt ℂ (1 : ℕ) H4 (x₀, θ₀) := by
    have hcd_x : ∀ k : Fin 4, ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => p.1 k) (x₀, θ₀) :=
      fun k => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))).contDiff.contDiffAt
    have hcd_θ : ∀ k : Fin 4, ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => p.2 k) (x₀, θ₀) :=
      fun k => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))).contDiff.contDiffAt
    refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) (contDiffAt_pi.mpr fun i => ?_)
    · exact (contDiffAt_const.mul ((hcd_x 3).pow 2)).mul
        ((((hcd_x 0).add ((hcd_x 1).mul ((contDiffAt_const.mul (hcd_θ i)).ccos))).add
          ((hcd_x 2).mul ((contDiffAt_const.mul (hcd_θ i)).csin))).add
          ((contDiffAt_const.mul (hcd_θ i)).ccos))
    · exact ((((contDiffAt_const.mul (hcd_x 1)).mul ((contDiffAt_const.mul (hcd_θ i)).csin)).add
        ((contDiffAt_const.mul (hcd_x 2)).mul ((contDiffAt_const.mul (hcd_θ i)).ccos))).sub
        (contDiffAt_const.mul ((contDiffAt_const.mul (hcd_θ i)).csin)))
  let B4 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun dx i => -2 * dx 1 * Complex.sin (2 * θ₀ i) + 2 * dx 2 * Complex.cos (2 * θ₀ i)
      map_add' := fun x y => by ext i; simp; ring
      map_smul' := fun c x => by ext i; simp; ring }
  let D4 : Fin 4 → ℂ := fun i => -16 * Complex.cos (4 * θ₀ i)
  have hD4_ne : ∀ i : Fin 4, D4 i ≠ 0 := by
    intro i; fin_cases i
    · simp [D4, hc4_0]
    · simp [D4, hc4_1]
    · simp [D4, hc4_2]
    · simp [D4, hc4_3]
  have hH4_deriv : HasFDerivAt H4 (blockLowerTriangularEquiv A4 hA4_unit B4 D4 hD4_ne : _ →L[ℂ] _) (x₀, θ₀) := by
    have hd_x : ∀ k : Fin 4, HasFDerivAt (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => p.1 k)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
          (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))) (x₀, θ₀) := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))).hasFDerivAt
    have hd_θ : ∀ k : Fin 4, HasFDerivAt (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => p.2 k)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
          (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))) (x₀, θ₀) := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → ℂ))).hasFDerivAt
    have hF_deriv : ∀ i : Fin 4, HasFDerivAt
        (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => sgn i * (p.1 3) ^ 2 * g4Profile (p.1 0) (p.1 1) (p.1 2) (p.2 i))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp
          ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).comp
            (blockLowerTriangularEquiv A4 hA4_unit B4 D4 hD4_ne : _ →L[ℂ] _))) (x₀, θ₀) := by
      intro i
      have hpow := ((hd_x 3).pow 2).const_mul (sgn i)
      have hc2 := (Complex.hasDerivAt_cos (2 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 2)
      have hs2 := (Complex.hasDerivAt_sin (2 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 2)
      have hc4 := (Complex.hasDerivAt_cos (4 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 4)
      have hg := (((hd_x 0).add ((hd_x 1).mul hc2)).add ((hd_x 2).mul hs2)).add hc4
      have hfull : HasFDerivAt
          (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => sgn i * (p.1 3) ^ 2 * g4Profile (p.1 0) (p.1 1) (p.1 2) (p.2 i))
          _ (x₀, θ₀) := hpow.mul hg
      convert hfull using 1
      apply ContinuousLinearMap.ext; intro p
      change (A4.mulVec p.1) i = _
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      fin_cases i
      · simp [A4, J4, sgn, x₀, g4Profile, hc2_0, hs2_0, hc4_0, hs4_0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map]
        try (push_cast; ring)
      · simp [A4, J4, sgn, x₀, g4Profile, hc2_1, hs2_1, hc4_1, hs4_1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map]
        try (push_cast; ring)
      · simp [A4, J4, sgn, x₀, g4Profile, hc2_2, hs2_2, hc4_2, hs4_2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map]
        try (push_cast; ring)
      · simp [A4, J4, sgn, x₀, g4Profile, hc2_3, hs2_3, hc4_3, hs4_3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map]
        try (push_cast; ring)
    have hG_deriv : ∀ i : Fin 4, HasFDerivAt
        (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
          -2 * p.1 1 * Complex.sin (2 * p.2 i) + 2 * p.1 2 * Complex.cos (2 * p.2 i) - 4 * Complex.sin (4 * p.2 i))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp
          ((ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).comp
            (blockLowerTriangularEquiv A4 hA4_unit B4 D4 hD4_ne : _ →L[ℂ] _))) (x₀, θ₀) := by
      intro i
      have hc2 := (Complex.hasDerivAt_cos (2 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 2)
      have hs2 := (Complex.hasDerivAt_sin (2 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 2)
      have hs4 := (Complex.hasDerivAt_sin (4 * θ₀ i)).comp_hasFDerivAt (x₀, θ₀) ((hd_θ i).const_mul 4)
      have hfull : HasFDerivAt
          (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
            -2 * p.1 1 * Complex.sin (2 * p.2 i) + 2 * p.1 2 * Complex.cos (2 * p.2 i) - 4 * Complex.sin (4 * p.2 i))
          _ (x₀, θ₀) := ((((hd_x 1).const_mul (-2)).mul hs2).add (((hd_x 2).const_mul 2).mul hc2)).sub (hs4.const_mul 4)
      convert hfull using 1
      apply ContinuousLinearMap.ext; intro p
      change B4 p.1 i + D4 i * p.2 i = _
      simp [B4, D4, x₀]; ring
    convert (hasFDerivAt_pi.mpr hF_deriv).prodMk (hasFDerivAt_pi.mpr hG_deriv) using 1
    ext p i <;> rfl
  obtain ⟨e, ρ, hρ, he_coe, hp₀_src, hbase_tgt, hball_tgt, hdiff1, hdiff2, hbase_eq, hH_inv, hfderiv_A⟩ :=
    local_holo_block_ift H4 x₀ θ₀ A4 hA4_unit B4 D4 hD4_ne hH4_cont hH4_deriv hH4_base
  let w0Inv : (Fin 4 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 0
  let uInv : (Fin 4 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 1
  let vInv : (Fin 4 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 2
  let ΛInv : (Fin 4 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 3
  let θInv : Fin 4 → (Fin 4 → ℂ) → ℂ := fun i R => (e.symm (R, 0)).2 i
  let φInv : Fin 4 → (Fin 4 → ℂ) → ℂ := ![
    fun R => θInv 0 R + (Real.pi / 2 : ℝ),
    fun R => θInv 1 R - (Real.pi / 2 : ℝ),
    fun R => θInv 2 R - (Real.pi / 2 : ℝ),
    fun R => θInv 3 R - (Real.pi / 2 : ℝ)]
  have hsymm_cont : ContinuousAt (fun R : Fin 4 → ℂ => e.symm (R, (0 : Fin 4 → ℂ))) (fun _ => 1) :=
    ContinuousAt.comp (f := fun R : Fin 4 → ℂ => (R, (0 : Fin 4 → ℂ)))
      (e.continuousAt_symm hbase_tgt) (continuousAt_id.prodMk continuousAt_const)
  have hΛ_half_ev : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 4 → ℂ), (1 / 2 : ℝ) < (ΛInv R).re := by
    have h1 : ContinuousAt (fun R => (ΛInv R).re) (fun _ => 1) :=
      Complex.continuous_re.continuousAt.comp (((continuous_apply 3).comp continuous_fst).continuousAt.comp hsymm_cont)
    have hval : (1 / 2 : ℝ) < (ΛInv (fun _ => 1)).re := by
      have : ΛInv (fun _ => 1) = 1 := by simp [ΛInv, hbase_eq, x₀]
      rw [this]; norm_num
    exact h1.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hval)
  obtain ⟨rΛ, hrΛ, hrΛ_sub⟩ := Metric.mem_nhds_iff.mp hΛ_half_ev
  -- Angle separation `‖sin(φ_j - φ_i)‖ ≥ 1/2` (basepoints are `π/2, 0, -π/4, π/4`, pairwise sin is `±1` or `±√2/2`, all `> 1/2`!)
  have hsep_ev : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 4 → ℂ),
      ∀ i j : Fin 4, i ≠ j → (1 / 2 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖ := by
    have h_pair : ∀ p : Fin 4 × Fin 4, p.1 ≠ p.2 →
        ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 4 → ℂ), (1 / 2 : ℝ) < ‖Complex.sin (φInv p.2 R - φInv p.1 R)‖ := by
      intro ⟨i, j⟩ hij
      have hφc : ∀ k : Fin 4, ContinuousAt (φInv k) (fun _ => 1) := fun k => by
        have hθc : ContinuousAt (θInv k) (fun _ => 1) :=
          ((continuous_apply k).comp continuous_snd).continuousAt.comp hsymm_cont
        fin_cases k
        · exact hθc.add continuousAt_const
        · exact hθc.sub continuousAt_const
        · exact hθc.sub continuousAt_const
        · exact hθc.sub continuousAt_const
      have hcont : ContinuousAt (fun R => ‖Complex.sin (φInv j R - φInv i R)‖) (fun _ => 1) :=
        continuous_norm.continuousAt.comp (Complex.continuous_sin.continuousAt.comp ((hφc j).sub (hφc i)))
      have hval : (1 / 2 : ℝ) < ‖Complex.sin (φInv j (fun _ => 1) - φInv i (fun _ => 1))‖ := by
        let mk : Fin 4 → ℤ := ![2, 0, -1, 1]
        have hφ_mk : ∀ k : Fin 4, φInv k (fun _ => 1) = (((mk k : ℝ) * (Real.pi / 4) : ℝ) : ℂ) := by
          intro k; fin_cases k <;> simp [φInv, θInv, hbase_eq, θ₀, mk] <;> push_cast <;> ring
        rw [hφ_mk j, hφ_mk i, ← Complex.ofReal_sub, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
        have hdiff_eq : (mk j : ℝ) * (Real.pi / 4) - (mk i : ℝ) * (Real.pi / 4) =
            ((mk j - mk i : ℤ) : ℝ) * (Real.pi / 4) := by push_cast; ring
        rw [hdiff_eq]
        have hsin_mod4 : ∀ m : ℤ, ¬(4 ∣ m) → (1 / 2 : ℝ) < |Real.sin ((m : ℝ) * (Real.pi / 4))| := by
          intro m hm
          let r : ℤ := m % 4
          have hq : m = r + 4 * (m / 4) := by dsimp [r]; omega
          have hshift : (m : ℝ) * (Real.pi / 4) = (r : ℝ) * (Real.pi / 4) + ((m / 4 : ℤ) : ℝ) * Real.pi := by
            conv_lhs => rw [hq]
            push_cast; ring
          rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
          have hr_range : r = 1 ∨ r = 2 ∨ r = 3 := by
            have h1 : 0 ≤ r := Int.emod_nonneg m (by norm_num)
            have h2 : r < 4 := Int.emod_lt_of_pos m (by norm_num)
            have h0 : r ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
            omega
          have hs2 : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
            have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
            linarith
          rcases hr_range with h | h | h <;> rw [h]
          · rw [show ((1 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi / 4 by push_cast; ring,
              Real.sin_pi_div_four, abs_of_pos (by positivity)]; exact hs2
          · rw [show ((2 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi / 2 by push_cast; ring,
              Real.sin_pi_div_two]; norm_num
          · rw [show ((3 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by push_cast; ring,
              Real.sin_pi_sub, Real.sin_pi_div_four, abs_of_pos (by positivity)]; exact hs2
        apply hsin_mod4
        fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
        all_goals decide
      exact hcont.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hval)
    have hall : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 4 → ℂ),
        ∀ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}, (1 / 2 : ℝ) < ‖Complex.sin (φInv p.1.2 R - φInv p.1.1 R)‖ :=
      Filter.eventually_all.mpr fun p => h_pair p.1 p.2
    filter_upwards [hall] with R hR i j hij
    exact le_of_lt (hR ⟨(i, j), hij⟩)
  obtain ⟨rSep, hrSep, hrSep_sub⟩ := Metric.mem_nhds_iff.mp hsep_ev
  -- Reality symmetry via `symm_eq_of_H_eq`
  let Tconj : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) → ((Fin 4 → ℂ) × (Fin 4 → ℂ)) :=
    fun p => (fun i => starRingEnd ℂ (p.1 i), fun i => starRingEnd ℂ (p.2 i))
  obtain ⟨δc, hδc, _, hconj_eq⟩ := symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq Tconj
    (fun R i => starRingEnd ℂ (R i))
    ((continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd))).continuousAt
    (by
      ext i
      · fin_cases i <;> simp [Tconj, x₀]
      · fin_cases i <;> simp [Tconj, θ₀, map_ofNat])
    (by
      intro R hR
      have hH := hH_inv R hR
      have hc2c : ∀ z : ℂ, Complex.cos (2 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.cos (2 * z)) := fun z => by
        rw [show (2 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (2 * z) by rw [map_mul, map_ofNat], Complex.cos_conj]
      have hs2c : ∀ z : ℂ, Complex.sin (2 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.sin (2 * z)) := fun z => by
        rw [show (2 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (2 * z) by rw [map_mul, map_ofNat], Complex.sin_conj]
      have hc4c : ∀ z : ℂ, Complex.cos (4 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.cos (4 * z)) := fun z => by
        rw [show (4 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (4 * z) by rw [map_mul, map_ofNat], Complex.cos_conj]
      have hs4c : ∀ z : ℂ, Complex.sin (4 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.sin (4 * z)) := fun z => by
        rw [show (4 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (4 * z) by rw [map_mul, map_ofNat], Complex.sin_conj]
      ext i
      · have h1 := congrArg (starRingEnd ℂ) (congrFun (congrArg Prod.fst hH) i)
        have hsgnc : starRingEnd ℂ (sgn i) = sgn i := by fin_cases i <;> simp [sgn]
        simp only [H4, Tconj, g4Profile, hc2c, hs2c, hc4c] at h1 ⊢
        simpa [hsgnc, map_mul, map_add, map_sub, map_pow, map_ofNat] using h1
      · have h2 := congrArg (starRingEnd ℂ) (congrFun (congrArg Prod.snd hH) i)
        simp only [H4, Tconj, hc2c, hs2c, hs4c] at h2 ⊢
        simpa [map_mul, map_add, map_sub, map_neg, map_ofNat] using h2)
  -- `S_y` symmetry `![R 0, R 1, R 3, R 2]`
  let TSy : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) → ((Fin 4 → ℂ) × (Fin 4 → ℂ)) := fun p =>
    (![p.1 0, p.1 1, -p.1 2, p.1 3],
     ![-p.2 0, (Real.pi : ℂ) - p.2 1, (Real.pi : ℂ) - p.2 3, (Real.pi : ℂ) - p.2 2])
  let PSy : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun R => ![R 0, R 1, R 3, R 2]
  obtain ⟨δSy, hδSy, _, hSy_eq⟩ := symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq TSy PSy
    ((continuous_pi fun i => by fin_cases i <;> fun_prop).prodMk
      (continuous_pi fun i => by fin_cases i <;> fun_prop)).continuousAt
    (by ext i <;> fin_cases i <;> simp [TSy, x₀, θ₀] <;> push_cast <;> ring)
    (by
      intro R hR
      have hH := hH_inv R hR
      have hg_neg : ∀ w0 u v θ : ℂ, g4Profile w0 u (-v) (-θ) = g4Profile w0 u v θ := by
        intro w0 u v θ; unfold g4Profile
        rw [show 2 * (-θ) = -(2 * θ) by ring, show 4 * (-θ) = -(4 * θ) by ring,
          Complex.cos_neg, Complex.sin_neg, Complex.cos_neg]; ring
      have hg_pi : ∀ w0 u v θ : ℂ, g4Profile w0 u (-v) ((Real.pi : ℂ) - θ) = g4Profile w0 u v θ := by
        intro w0 u v θ; unfold g4Profile
        rw [show 2 * ((Real.pi : ℂ) - θ) = -(2 * θ) + 2 * Real.pi by ring,
          show 4 * ((Real.pi : ℂ) - θ) = -(4 * θ) + 2 * (2 * Real.pi) by ring,
          Complex.cos_add_two_pi, Complex.sin_add_two_pi,
          show -(4 * θ) + 2 * (2 * (Real.pi : ℂ)) = (-(4 * θ) + 2 * Real.pi) + 2 * Real.pi by ring,
          Complex.cos_add_two_pi, Complex.cos_add_two_pi,
          Complex.cos_neg, Complex.sin_neg, Complex.cos_neg]; ring
      have hdg_neg : ∀ u v θ : ℂ,
          -2 * u * Complex.sin (2 * (-θ)) + 2 * (-v) * Complex.cos (2 * (-θ)) - 4 * Complex.sin (4 * (-θ)) =
            -(-2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ)) := by
        intro u v θ
        rw [show 2 * (-θ) = -(2 * θ) by ring, show 4 * (-θ) = -(4 * θ) by ring,
          Complex.sin_neg, Complex.cos_neg, Complex.sin_neg]; ring
      have hdg_pi : ∀ u v θ : ℂ,
          -2 * u * Complex.sin (2 * ((Real.pi : ℂ) - θ)) + 2 * (-v) * Complex.cos (2 * ((Real.pi : ℂ) - θ)) -
            4 * Complex.sin (4 * ((Real.pi : ℂ) - θ)) =
            -(-2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ)) := by
        intro u v θ
        rw [show 2 * ((Real.pi : ℂ) - θ) = -(2 * θ) + 2 * Real.pi by ring,
          show 4 * ((Real.pi : ℂ) - θ) = (-(4 * θ) + 2 * Real.pi) + 2 * Real.pi by ring,
          Complex.sin_add_two_pi, Complex.cos_add_two_pi, Complex.sin_add_two_pi, Complex.sin_add_two_pi,
          Complex.sin_neg, Complex.cos_neg, Complex.sin_neg]; ring
      ext i
      · fin_cases i
        · simpa [H4, TSy, PSy, sgn, hg_neg] using congrFun (congrArg Prod.fst hH) 0
        · simpa [H4, TSy, PSy, sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 1
        · simpa [H4, TSy, PSy, sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 3
        · simpa [H4, TSy, PSy, sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 2
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have h0 := congrFun (congrArg Prod.snd hH) 0
          dsimp only [H4, TSy, Pi.zero_apply] at h0 ⊢
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
          rw [hdg_neg]; linear_combination -h0
        · have h1 := congrFun (congrArg Prod.snd hH) 1
          dsimp only [H4, TSy, Pi.zero_apply] at h1 ⊢
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
          rw [hdg_pi]; linear_combination -h1
        · have h3 := congrFun (congrArg Prod.snd hH) 3
          dsimp only [H4, TSy, Pi.zero_apply] at h3 ⊢
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
          rw [hdg_pi]; linear_combination -h3
        · have h2 := congrFun (congrArg Prod.snd hH) 2
          change -2 * (e.symm (R, 0)).1 1 * Complex.sin (2 * ((Real.pi : ℂ) - (e.symm (R, 0)).2 2)) +
            2 * (-(e.symm (R, 0)).1 2) * Complex.cos (2 * ((Real.pi : ℂ) - (e.symm (R, 0)).2 2)) -
            4 * Complex.sin (4 * ((Real.pi : ℂ) - (e.symm (R, 0)).2 2)) = 0
          rw [hdg_pi, neg_eq_zero]; exact h2)
  -- `S_{xy}` symmetry `![R 1, R 0, R 2, R 3]`
  let TSxy : ((Fin 4 → ℂ) × (Fin 4 → ℂ)) → ((Fin 4 → ℂ) × (Fin 4 → ℂ)) := fun p =>
    (![p.1 0, -p.1 1, p.1 2, p.1 3],
     ![(Real.pi : ℂ) / 2 - p.2 1, (Real.pi : ℂ) / 2 - p.2 0,
       (Real.pi : ℂ) / 2 - p.2 2, 3 * (Real.pi : ℂ) / 2 - p.2 3])
  let PSxy : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun R => ![R 1, R 0, R 2, R 3]
  obtain ⟨δSxy, hδSxy, _, hSxy_eq⟩ := symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq TSxy PSxy
    ((continuous_pi fun i => by fin_cases i <;> fun_prop).prodMk
      (continuous_pi fun i => by fin_cases i <;> fun_prop)).continuousAt
    (by ext i <;> fin_cases i <;> simp [TSxy, x₀, θ₀] <;> push_cast <;> ring)
    (by
      intro R hR
      have hH := hH_inv R hR
      have hg_p2 : ∀ w0 u v θ : ℂ, g4Profile w0 (-u) v ((Real.pi : ℂ) / 2 - θ) = g4Profile w0 u v θ := by
        intro w0 u v θ; unfold g4Profile
        rw [show 2 * ((Real.pi : ℂ) / 2 - θ) = (Real.pi : ℂ) - 2 * θ by ring,
          show 4 * ((Real.pi : ℂ) / 2 - θ) = -(4 * θ) + 2 * Real.pi by ring,
          Complex.cos_pi_sub, Complex.sin_pi_sub, Complex.cos_add_two_pi, Complex.cos_neg]; ring
      have hg_3p2 : ∀ w0 u v θ : ℂ, g4Profile w0 (-u) v (3 * (Real.pi : ℂ) / 2 - θ) = g4Profile w0 u v θ := by
        intro w0 u v θ
        have hsh : 3 * (Real.pi : ℂ) / 2 - θ = ((Real.pi : ℂ) / 2 - θ) + Real.pi := by ring
        have hper : ∀ a b c w : ℂ, g4Profile a b c (w + Real.pi) = g4Profile a b c w := by
          intro a b c w; unfold g4Profile
          rw [show 2 * (w + Real.pi) = 2 * w + 2 * Real.pi by ring,
            show 4 * (w + Real.pi) = (4 * w + 2 * Real.pi) + 2 * Real.pi by ring,
            Complex.cos_add_two_pi, Complex.sin_add_two_pi, Complex.cos_add_two_pi, Complex.cos_add_two_pi]
        rw [hsh, hper, hg_p2]
      have hdg_p2 : ∀ u v θ : ℂ,
          -2 * (-u) * Complex.sin (2 * ((Real.pi : ℂ) / 2 - θ)) +
            2 * v * Complex.cos (2 * ((Real.pi : ℂ) / 2 - θ)) -
            4 * Complex.sin (4 * ((Real.pi : ℂ) / 2 - θ)) =
          -(-2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ)) := by
        intro u v θ
        rw [show 2 * ((Real.pi : ℂ) / 2 - θ) = (Real.pi : ℂ) - 2 * θ by ring,
          show 4 * ((Real.pi : ℂ) / 2 - θ) = -(4 * θ) + 2 * Real.pi by ring,
          Complex.sin_pi_sub, Complex.cos_pi_sub, Complex.sin_add_two_pi, Complex.sin_neg]; ring
      have hdg_3p2 : ∀ u v θ : ℂ,
          -2 * (-u) * Complex.sin (2 * (3 * (Real.pi : ℂ) / 2 - θ)) +
            2 * v * Complex.cos (2 * (3 * (Real.pi : ℂ) / 2 - θ)) -
            4 * Complex.sin (4 * (3 * (Real.pi : ℂ) / 2 - θ)) =
          -(-2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ)) := by
        intro u v θ
        rw [show 2 * (3 * (Real.pi : ℂ) / 2 - θ) = ((Real.pi : ℂ) - 2 * θ) + 2 * Real.pi by ring,
          show 4 * (3 * (Real.pi : ℂ) / 2 - θ) = ((-(4 * θ) + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi by ring,
          Complex.sin_add_two_pi, Complex.cos_add_two_pi, Complex.sin_add_two_pi, Complex.sin_add_two_pi,
          Complex.sin_add_two_pi, Complex.sin_pi_sub, Complex.cos_pi_sub, Complex.sin_neg]; ring
      ext i
      · fin_cases i
        · simpa [H4, TSxy, PSxy, sgn, hg_p2] using congrFun (congrArg Prod.fst hH) 1
        · simpa [H4, TSxy, PSxy, sgn, hg_p2] using congrFun (congrArg Prod.fst hH) 0
        · simpa [H4, TSxy, PSxy, sgn, hg_p2] using congrFun (congrArg Prod.fst hH) 2
        · simpa [H4, TSxy, PSxy, sgn, hg_3p2] using congrFun (congrArg Prod.fst hH) 3
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have h1 := congrFun (congrArg Prod.snd hH) 1
          dsimp only [H4, TSxy, Pi.zero_apply] at h1 ⊢
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
          rw [hdg_p2]; linear_combination -h1
        · have h0 := congrFun (congrArg Prod.snd hH) 0
          dsimp only [H4, TSxy, Pi.zero_apply] at h0 ⊢
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
          rw [hdg_p2]; linear_combination -h0
        · have h2 := congrFun (congrArg Prod.snd hH) 2
          dsimp only [H4, TSxy, Pi.zero_apply] at h2 ⊢
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
          rw [hdg_p2]; linear_combination -h2
        · have h3 := congrFun (congrArg Prod.snd hH) 3
          change -2 * (-(e.symm (R, 0)).1 1) * Complex.sin (2 * (3 * (Real.pi : ℂ) / 2 - (e.symm (R, 0)).2 3)) +
            2 * (e.symm (R, 0)).1 2 * Complex.cos (2 * (3 * (Real.pi : ℂ) / 2 - (e.symm (R, 0)).2 3)) -
            4 * Complex.sin (4 * (3 * (Real.pi : ℂ) / 2 - (e.symm (R, 0)).2 3)) = 0
          rw [hdg_3p2, neg_eq_zero]; exact h3)
  let δ0 : ℝ := min (min (ρ / 3) (1 / 8)) (min (min (rΛ / 2) (rSep / 2)) (min δc (min δSy δSxy)))
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
  have hδ0_lt_quarter : δ0 < 1 / 4 := by
    have : δ0 ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
  have h2δ0_le_ρ : 2 * δ0 ≤ ρ := by
    have : δ0 ≤ ρ / 3 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
  have hδ0_lt_ρ : δ0 < ρ := by linarith
  have hδ0_lt_rΛ : δ0 < rΛ := by
    have : δ0 ≤ rΛ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)); linarith
  have hδ0_lt_rSep : δ0 < rSep := by
    have : δ0 ≤ rSep / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)); linarith
  have hδ0_le_δc : δ0 ≤ δc := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ0_le_δSy : δ0 ≤ δSy := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ0_le_δSxy : δ0 ≤ δSxy := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hQint_sub : {R : Fin 4 → ℂ | ∀ j, ‖R j - 1‖ < δ0} ⊆ ball (fun _ => 1 : Fin 4 → ℂ) ρ := fun R hR => by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]; intro j; exact lt_trans (hR j) hδ0_lt_ρ
  refine ⟨δ0, ⟨hδ0_pos, hδ0_lt_quarter⟩, w0Inv, uInv, vInv, ΛInv, θInv, φInv, hdetJ4, ?_, ?_, ?_, ?_, ?_, ?_,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 0,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 1,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 2,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 3,
    ?_, ?_, ?_, ?_⟩
  · intro w
    have hvec_eq : (fun R => ![w0Inv R, uInv R, vInv R, ΛInv R]) = fun R => (e.symm (R, 0)).1 := by
      ext R i; fin_cases i <;> rfl
    rw [hvec_eq]; exact hfderiv_A w
  · simp [w0Inv, uInv, vInv, ΛInv, hbase_eq, x₀]
  · simp [θInv, hbase_eq, θ₀]
  · intro R hR i
    rw [deriv_g4Profile]
    exact congrFun (congrArg Prod.snd (hH_inv R (fun j => lt_of_le_of_lt (hR j) hδ0_lt_ρ))) i
  · intro R hR
    let rc : Fin 4 → ℂ := fun j => (R j : ℂ)
    have hrc_QC : ∀ j, ‖rc j - 1‖ ≤ δ0 := fun j => by
      have : rc j - 1 = ((R j - 1 : ℝ) : ℂ) := by simp [rc]
      rw [this, Complex.norm_real, Real.norm_eq_abs]; exact hR j
    have hrc_conj : (fun j => starRingEnd ℂ (rc j)) = rc := by ext j; simp [rc]
    have hT_eq := hconj_eq rc (fun j => le_trans (hrc_QC j) hδ0_le_δc)
    rw [hrc_conj] at hT_eq
    have him0 : ∀ z : ℂ, starRingEnd ℂ z = z → z.im = 0 := fun z hz => by
      have := congrArg Complex.im hz; simp at this; linarith
    have hw0_im : (w0Inv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 0).symm
    have hu_im : (uInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 1).symm
    have hv_im : (vInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 2).symm
    have hΛ_im : (ΛInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 3).symm
    have hθ_im : ∀ i : Fin 4, (θInv i rc).im = 0 := fun i =>
      him0 _ (congrFun (congrArg Prod.snd hT_eq) i).symm
    have hφ_im : ∀ i : Fin 4, (φInv i rc).im = 0 := fun i => by fin_cases i <;> simp [φInv, hθ_im]
    have hΛ_re : 1 / 2 < (ΛInv rc).re := hrΛ_sub (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrΛ]
      intro j; exact lt_of_le_of_lt (hrc_QC j) hδ0_lt_rΛ)
    have hΛ_eq_re : ΛInv rc = ((ΛInv rc).re : ℂ) := Complex.ext rfl (by simp [hΛ_im])
    have hH := hH_inv rc (fun j => lt_of_le_of_lt (hrc_QC j) hδ0_lt_ρ)
    have hre_eq : ∀ i : Fin 4,
        (sgn i).re * ((ΛInv rc).re ^ 2) *
          (g4Profile (w0Inv rc) (uInv rc) (vInv rc) (θInv i rc)).re = R i := fun i => by
      have hi := congrFun (congrArg Prod.fst hH) i
      dsimp only [H4] at hi
      have hsgni : sgn i = ((sgn i).re : ℂ) := by fin_cases i <;> simp [sgn]
      rw [show (e.symm (rc, 0)).1 3 = ΛInv rc from rfl, hΛ_eq_re, ← Complex.ofReal_pow, hsgni,
        ← Complex.ofReal_mul] at hi
      have hre := congrArg Complex.re hi
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      simpa [rc, w0Inv, uInv, vInv, θInv] using hre
    refine ⟨hw0_im, hu_im, hv_im, hΛ_im, hΛ_re, fun i => ⟨hθ_im i, hφ_im i⟩, ?_, ?_, ?_, ?_⟩
    · simpa [sgn] using hre_eq 0
    · simpa [sgn] using hre_eq 1
    · simpa [sgn] using hre_eq 2
    · simpa [sgn] using hre_eq 3
  · intro R _; simp [φInv]
  · intro i
    have hθd : DifferentiableOn ℂ (θInv i) {R : Fin 4 → ℂ | ∀ j, ‖R j - 1‖ < δ0} :=
      differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff2 i
    refine ⟨hθd, ?_⟩
    fin_cases i
    · exact hθd.add (differentiableOn_const _)
    · exact hθd.sub (differentiableOn_const _)
    · exact hθd.sub (differentiableOn_const _)
    · exact hθd.sub (differentiableOn_const _)
  · have hΛ_ball : DifferentiableOn ℂ ΛInv (ball (fun _ => 1 : Fin 4 → ℂ) (2 * δ0)) :=
      differentiableOn_coord_ball_sub h2δ0_le_ρ hdiff1 3
    obtain ⟨C, hC⟩ := holo_taylor_order2 hδ0_pos hΛ_ball
    have hΛ_fderiv : ∀ w : Fin 4 → ℂ, fderiv ℂ ΛInv (fun _ => 1) w = (1 / 8 : ℂ) * ∑ j : Fin 4, w j := by
      intro w
      have hfd1 : DifferentiableAt ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) :=
        hdiff1.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3).hasFDerivAt.comp
        (fun _ => 1) hfd1.hasFDerivAt
      have hproj : fderiv ℂ ΛInv (fun _ => 1) w = fderiv ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) w 3 :=
        congrArg (fun L => L w) hcomp.fderiv
      have hv := hfderiv_A w
      have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2; have h3 := congrFun hv 3
      simp [A4, J4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map] at h0 h1 h2 h3
      push_cast at h0 h1 h2 h3
      rw [hproj, Fin.sum_univ_four]
      linear_combination (1 / 8 : ℂ) * (h0 + h1 + h2 + h3)
    refine ⟨C, fun R hR => ?_⟩
    have huse := hC R hR
    have hΛ1 : ΛInv (fun _ => 1) = 1 := by simp [ΛInv, hbase_eq, x₀]
    rw [hΛ1, hΛ_fderiv] at huse
    simpa using huse
  · intro i j hij R hR
    exact hrSep_sub (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrSep]
      intro k; exact lt_of_le_of_lt (hR k) hδ0_lt_rSep) i j hij
  · intro R hR
    have hSy := hSy_eq R (fun j => le_trans (hR j) hδ0_le_δSy)
    have hSxy := hSxy_eq R (fun j => le_trans (hR j) hδ0_le_δSxy)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ΛInv, TSy, PSy] using congrFun (congrArg Prod.fst hSy) 3
    · simpa [ΛInv, TSxy, PSxy] using congrFun (congrArg Prod.fst hSxy) 3
    · simpa [θInv, TSy, PSy] using congrFun (congrArg Prod.snd hSy) 0
    · simpa [θInv, TSy, PSy] using congrFun (congrArg Prod.snd hSy) 1
    · simpa [θInv, TSy, PSy] using congrFun (congrArg Prod.snd hSy) 2
    · simpa [θInv, TSy, PSy] using congrFun (congrArg Prod.snd hSy) 3
    · have h0 := congrFun (congrArg Prod.snd hSxy) 0
      simp only [θInv, TSxy, PSxy, Matrix.cons_val_zero] at h0 ⊢; rw [h0]; push_cast; ring
    · have h1 := congrFun (congrArg Prod.snd hSxy) 1
      simp only [θInv, TSxy, PSxy, Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢; rw [h1]; push_cast; ring
    · have h2 := congrFun (congrArg Prod.snd hSxy) 2
      simp only [θInv, TSxy, PSxy, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2 ⊢; rw [h2]; push_cast; ring
    · have h3 := congrFun (congrArg Prod.snd hSxy) 3
      simp only [θInv, TSxy, PSxy, Matrix.cons_val_succ, Matrix.cons_val_zero] at h3 ⊢; rw [h3]; push_cast; ring

/-! ### 4. Section 6.1: Local holomorphic inversion of `Ψ₆` (`n = 6`) -/

lemma hasDerivAt_g6Profile (w0 u2 v2 u4 v4 θ : ℂ) :
    HasDerivAt (g6Profile w0 u2 v2 u4 v4)
      (-2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) -
        6 * Complex.sin (6 * θ)) θ := by
  unfold g6Profile
  have h0 : HasDerivAt (fun _ : ℂ => w0) 0 θ := hasDerivAt_const θ w0
  have h2lin : HasDerivAt (fun t : ℂ => (2 : ℂ) * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul (2 : ℂ)
  have h4lin : HasDerivAt (fun t : ℂ => (4 : ℂ) * t) 4 θ := by simpa using (hasDerivAt_id θ).const_mul (4 : ℂ)
  have h6lin : HasDerivAt (fun t : ℂ => (6 : ℂ) * t) 6 θ := by simpa using (hasDerivAt_id θ).const_mul (6 : ℂ)
  have h1 := ((Complex.hasDerivAt_cos (2 * θ)).comp θ h2lin).const_mul u2
  have h2 := ((Complex.hasDerivAt_sin (2 * θ)).comp θ h2lin).const_mul v2
  have h3 := ((Complex.hasDerivAt_cos (4 * θ)).comp θ h4lin).const_mul u4
  have h4 := ((Complex.hasDerivAt_sin (4 * θ)).comp θ h4lin).const_mul v4
  have h5 := (Complex.hasDerivAt_cos (6 * θ)).comp θ h6lin
  have h := ((((h0.add h1).add h2).add h3).add h4).add h5
  refine h.congr_deriv ?_
  ring

lemma deriv_g6Profile (w0 u2 v2 u4 v4 θ : ℂ) :
    deriv (g6Profile w0 u2 v2 u4 v4) θ =
      -2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) -
        6 * Complex.sin (6 * θ) :=
  (hasDerivAt_g6Profile w0 u2 v2 u4 v4 θ).deriv

private noncomputable abbrev J6_mat : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![(-1 : ℝ), 1, 0, -1, 0, 3],
    ![-1, -(1 / 2), -(Real.sqrt 3 / 2), 1 / 2, -(Real.sqrt 3 / 2), 3],
    ![-1, -(1 / 2), Real.sqrt 3 / 2, 1 / 2, Real.sqrt 3 / 2, 3],
    ![1, 1, 0, 1, 0, 3],
    ![1, -(1 / 2), -(Real.sqrt 3 / 2), -(1 / 2), Real.sqrt 3 / 2, 3],
    ![1, -(1 / 2), Real.sqrt 3 / 2, -(1 / 2), -(Real.sqrt 3 / 2), 3]]

private lemma abs_det_J6_mat : |Matrix.det J6_mat| = 162 := by
  have hmul : J6_mat.transpose * J6_mat = Matrix.diagonal ![(6 : ℝ), 3, 3, 3, 3, 54] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;>
      simp [J6_mat, Matrix.transpose, Matrix.diagonal] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hsq : (Matrix.det J6_mat) ^ 2 = (162 : ℝ) ^ 2 := by
    calc (Matrix.det J6_mat) ^ 2 = Matrix.det J6_mat.transpose * Matrix.det J6_mat := by
          rw [Matrix.det_transpose, sq]
      _ = Matrix.det (J6_mat.transpose * J6_mat) := (Matrix.det_mul _ _).symm
      _ = Matrix.det (Matrix.diagonal ![(6 : ℝ), 3, 3, 3, 3, 54]) := by rw [hmul]
      _ = ∏ k : Fin 6, (![(6 : ℝ), 3, 3, 3, 3, 54] k) := Matrix.det_diagonal
      _ = (162 : ℝ) ^ 2 := by simp [Fin.prod_univ_six]; norm_num
  have habs : |Matrix.det J6_mat| = |(162 : ℝ)| := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
  simpa [abs_of_pos (by norm_num : (0 : ℝ) < 162)] using habs

private noncomputable abbrev H6_sgn : Fin 6 → ℂ := ![-1, -1, -1, 1, 1, 1]
private noncomputable abbrev H6_x0 : Fin 6 → ℂ := ![0, 0, 0, 0, 0, 1]
private noncomputable abbrev H6_θ0 : Fin 6 → ℂ :=
  ![(Real.pi / 2 : ℝ), (Real.pi / 6 : ℝ), (5 * Real.pi / 6 : ℝ),
    0, (2 * Real.pi / 3 : ℝ), (Real.pi / 3 : ℝ)]
private noncomputable abbrev H6_s3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)

private noncomputable abbrev H6_fun :
    ((Fin 6 → ℂ) × (Fin 6 → ℂ)) → ((Fin 6 → ℂ) × (Fin 6 → ℂ)) := fun p =>
  (fun i => H6_sgn i * (p.1 5) ^ 3 * g6Profile (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) (p.2 i),
   fun i => -2 * p.1 1 * Complex.sin (2 * p.2 i) + 2 * p.1 2 * Complex.cos (2 * p.2 i) -
     4 * p.1 3 * Complex.sin (4 * p.2 i) + 4 * p.1 4 * Complex.cos (4 * p.2 i) - 6 * Complex.sin (6 * p.2 i))

private lemma H6_trig :
    (Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = 1 / 2) ∧
    (Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = H6_s3) ∧
    (Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = -(1 / 2)) ∧
    (Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = H6_s3) ∧
    (Complex.cos ((4 * Real.pi / 3 : ℝ) : ℂ) = -(1 / 2)) ∧
    (Complex.sin ((4 * Real.pi / 3 : ℝ) : ℂ) = -H6_s3) ∧
    (Complex.cos ((5 * Real.pi / 3 : ℝ) : ℂ) = 1 / 2) ∧
    (Complex.sin ((5 * Real.pi / 3 : ℝ) : ℂ) = -H6_s3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num
  · rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
  · have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [← Complex.ofReal_cos, this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [← Complex.ofReal_sin, this, Real.sin_pi_sub, Real.sin_pi_div_three]
  · have : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
    rw [← Complex.ofReal_cos, this, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · have : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
    rw [← Complex.ofReal_sin, this, Real.sin_add_pi, Real.sin_pi_div_three]; simp [H6_s3]
  · have : (5 * Real.pi / 3 : ℝ) = -(Real.pi / 3) + 2 * Real.pi := by ring
    rw [← Complex.ofReal_cos, this, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]; norm_num
  · have : (5 * Real.pi / 3 : ℝ) = -(Real.pi / 3) + 2 * Real.pi := by ring
    rw [← Complex.ofReal_sin, this, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_three]; simp [H6_s3]

private lemma H6_trig_eval :
    (∀ i : Fin 6, Complex.cos (2 * H6_θ0 i) = ![-1, 1 / 2, 1 / 2, 1, -(1 / 2), -(1 / 2)] i) ∧
    (∀ i : Fin 6, Complex.sin (2 * H6_θ0 i) = ![0, H6_s3, -H6_s3, 0, -H6_s3, H6_s3] i) ∧
    (∀ i : Fin 6, Complex.cos (4 * H6_θ0 i) = ![1, -(1 / 2), -(1 / 2), 1, -(1 / 2), -(1 / 2)] i) ∧
    (∀ i : Fin 6, Complex.sin (4 * H6_θ0 i) = ![0, H6_s3, -H6_s3, 0, H6_s3, -H6_s3] i) ∧
    (∀ i : Fin 6, Complex.cos (6 * H6_θ0 i) = H6_sgn i) ∧
    (∀ i : Fin 6, Complex.sin (6 * H6_θ0 i) = 0) := by
  obtain ⟨hc_p3, hs_p3, hc_2p3, hs_2p3, hc_4p3, hs_4p3, hc_5p3, hs_5p3⟩ := H6_trig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show 2 * H6_θ0 0 = (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.cos_pi]; rfl
    · rw [show 2 * H6_θ0 1 = ((Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hc_p3]; rfl
    · rw [show 2 * H6_θ0 2 = ((5 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hc_5p3]; rfl
    · simp [H6_θ0]
    · rw [show 2 * H6_θ0 4 = ((4 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hc_4p3]; rfl
    · rw [show 2 * H6_θ0 5 = ((2 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hc_2p3]; rfl
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show 2 * H6_θ0 0 = (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.sin_pi]; rfl
    · rw [show 2 * H6_θ0 1 = ((Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hs_p3]; rfl
    · rw [show 2 * H6_θ0 2 = ((5 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hs_5p3]; rfl
    · simp [H6_θ0]
    · rw [show 2 * H6_θ0 4 = ((4 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hs_4p3]; rfl
    · rw [show 2 * H6_θ0 5 = ((2 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hs_2p3]; rfl
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show 4 * H6_θ0 0 = 2 * (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.cos_two_pi]; rfl
    · rw [show 4 * H6_θ0 1 = ((2 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hc_2p3]; rfl
    · rw [show 4 * H6_θ0 2 = ((4 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi by simp [H6_θ0]; push_cast; ring,
        Complex.cos_add_two_pi, hc_4p3]; rfl
    · simp [H6_θ0]
    · rw [show 4 * H6_θ0 4 = ((2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi by simp [H6_θ0]; push_cast; ring,
        Complex.cos_add_two_pi, hc_2p3]; rfl
    · rw [show 4 * H6_θ0 5 = ((4 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hc_4p3]; rfl
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show 4 * H6_θ0 0 = 2 * (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.sin_two_pi]; rfl
    · rw [show 4 * H6_θ0 1 = ((2 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hs_2p3]; rfl
    · rw [show 4 * H6_θ0 2 = ((4 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi by simp [H6_θ0]; push_cast; ring,
        Complex.sin_add_two_pi, hs_4p3]; rfl
    · simp [H6_θ0]
    · rw [show 4 * H6_θ0 4 = ((2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi by simp [H6_θ0]; push_cast; ring,
        Complex.sin_add_two_pi, hs_2p3]; rfl
    · rw [show 4 * H6_θ0 5 = ((4 * Real.pi / 3 : ℝ) : ℂ) by simp [H6_θ0]; ring, hs_4p3]; rfl
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show 6 * H6_θ0 0 = (Real.pi : ℂ) + 2 * Real.pi by simp [H6_θ0]; ring,
        Complex.cos_add_two_pi, Complex.cos_pi]; rfl
    · rw [show 6 * H6_θ0 1 = (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.cos_pi]; rfl
    · rw [show 6 * H6_θ0 2 = ((Real.pi : ℂ) + 2 * Real.pi) + 2 * Real.pi by simp [H6_θ0]; ring,
        Complex.cos_add_two_pi, Complex.cos_add_two_pi, Complex.cos_pi]; rfl
    · simp [H6_θ0, H6_sgn]
    · rw [show 6 * H6_θ0 4 = (2 * (Real.pi : ℂ)) + 2 * Real.pi by simp [H6_θ0]; ring,
        Complex.cos_add_two_pi, Complex.cos_two_pi]; rfl
    · rw [show 6 * H6_θ0 5 = 2 * (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.cos_two_pi]; rfl
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show 6 * H6_θ0 0 = (Real.pi : ℂ) + 2 * Real.pi by simp [H6_θ0]; ring,
        Complex.sin_add_two_pi, Complex.sin_pi]
    · rw [show 6 * H6_θ0 1 = (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.sin_pi]
    · rw [show 6 * H6_θ0 2 = ((Real.pi : ℂ) + 2 * Real.pi) + 2 * Real.pi by simp [H6_θ0]; ring,
        Complex.sin_add_two_pi, Complex.sin_add_two_pi, Complex.sin_pi]
    · simp [H6_θ0]
    · rw [show 6 * H6_θ0 4 = (2 * (Real.pi : ℂ)) + 2 * Real.pi by simp [H6_θ0]; ring,
        Complex.sin_add_two_pi, Complex.sin_two_pi]
    · rw [show 6 * H6_θ0 5 = 2 * (Real.pi : ℂ) by simp [H6_θ0]; ring, Complex.sin_two_pi]

private lemma hasFDerivAt_H6_fun
    (hA6_unit : IsUnit (J6_mat.map Complex.ofReal).det)
    (B6 : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
    (hB6 : ∀ dx i, B6 dx i = -2 * dx 1 * Complex.sin (2 * H6_θ0 i) + 2 * dx 2 * Complex.cos (2 * H6_θ0 i) -
      4 * dx 3 * Complex.sin (4 * H6_θ0 i) + 4 * dx 4 * Complex.cos (4 * H6_θ0 i))
    (D6 : Fin 6 → ℂ) (hD6 : ∀ i, D6 i = -36 * Complex.cos (6 * H6_θ0 i))
    (hD6_ne : ∀ i, D6 i ≠ 0) :
    HasFDerivAt H6_fun
      (blockLowerTriangularEquiv (J6_mat.map Complex.ofReal) hA6_unit B6 D6 hD6_ne : _ →L[ℂ] _)
      (H6_x0, H6_θ0) := by
  obtain ⟨hcos2, hsin2, hcos4, hsin4, hcos6, hsin6⟩ := H6_trig_eval
  have hd_x : ∀ k : Fin 6, HasFDerivAt (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => p.1 k)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 6 → ℂ) (Fin 6 → ℂ))) (H6_x0, H6_θ0) := fun k =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
      (ContinuousLinearMap.fst ℂ (Fin 6 → ℂ) (Fin 6 → ℂ))).hasFDerivAt
  have hd_θ : ∀ k : Fin 6, HasFDerivAt (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => p.2 k)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 6 → ℂ) (Fin 6 → ℂ))) (H6_x0, H6_θ0) := fun k =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
      (ContinuousLinearMap.snd ℂ (Fin 6 → ℂ) (Fin 6 → ℂ))).hasFDerivAt
  have hF_deriv : ∀ i : Fin 6, HasFDerivAt
      (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) =>
        H6_sgn i * (p.1 5) ^ 3 * g6Profile (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) (p.2 i))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i).comp
        ((ContinuousLinearMap.fst ℂ (Fin 6 → ℂ) (Fin 6 → ℂ)).comp
          (blockLowerTriangularEquiv (J6_mat.map Complex.ofReal) hA6_unit B6 D6 hD6_ne : _ →L[ℂ] _)))
      (H6_x0, H6_θ0) := by
    intro i
    have hpow := ((hd_x 5).pow 3).const_mul (H6_sgn i)
    have hc2 := (Complex.hasDerivAt_cos (2 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 2)
    have hs2 := (Complex.hasDerivAt_sin (2 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 2)
    have hc4 := (Complex.hasDerivAt_cos (4 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 4)
    have hs4 := (Complex.hasDerivAt_sin (4 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 4)
    have hc6 := (Complex.hasDerivAt_cos (6 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 6)
    have hg := (((((hd_x 0).add ((hd_x 1).mul hc2)).add ((hd_x 2).mul hs2)).add
      ((hd_x 3).mul hc4)).add ((hd_x 4).mul hs4)).add hc6
    have hfull : HasFDerivAt
        (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) =>
          H6_sgn i * (p.1 5) ^ 3 * g6Profile (p.1 0) (p.1 1) (p.1 2) (p.1 3) (p.1 4) (p.2 i))
        _ (H6_x0, H6_θ0) := hpow.mul hg
    convert hfull using 1
    apply ContinuousLinearMap.ext; intro p
    change ((J6_mat.map Complex.ofReal).mulVec p.1) i = _
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      Function.comp_apply, smul_eq_mul, g6Profile]
    simp only [hcos2 i, hsin2 i, hcos4 i, hsin4 i, hcos6 i, hsin6 i]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals
      simp [J6_mat, H6_sgn, H6_s3, H6_x0, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map]
      try (push_cast; ring)
  have hG_deriv : ∀ i : Fin 6, HasFDerivAt
      (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) =>
        -2 * p.1 1 * Complex.sin (2 * p.2 i) + 2 * p.1 2 * Complex.cos (2 * p.2 i) -
          4 * p.1 3 * Complex.sin (4 * p.2 i) + 4 * p.1 4 * Complex.cos (4 * p.2 i) - 6 * Complex.sin (6 * p.2 i))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i).comp
        ((ContinuousLinearMap.snd ℂ (Fin 6 → ℂ) (Fin 6 → ℂ)).comp
          (blockLowerTriangularEquiv (J6_mat.map Complex.ofReal) hA6_unit B6 D6 hD6_ne : _ →L[ℂ] _)))
      (H6_x0, H6_θ0) := by
    intro i
    have hc2 := (Complex.hasDerivAt_cos (2 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 2)
    have hs2 := (Complex.hasDerivAt_sin (2 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 2)
    have hc4 := (Complex.hasDerivAt_cos (4 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 4)
    have hs4 := (Complex.hasDerivAt_sin (4 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 4)
    have hs6 := (Complex.hasDerivAt_sin (6 * H6_θ0 i)).comp_hasFDerivAt (H6_x0, H6_θ0) ((hd_θ i).const_mul 6)
    have hfull : HasFDerivAt
        (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) =>
          -2 * p.1 1 * Complex.sin (2 * p.2 i) + 2 * p.1 2 * Complex.cos (2 * p.2 i) -
            4 * p.1 3 * Complex.sin (4 * p.2 i) + 4 * p.1 4 * Complex.cos (4 * p.2 i) - 6 * Complex.sin (6 * p.2 i))
        _ (H6_x0, H6_θ0) := ((((((hd_x 1).const_mul (-2)).mul hs2).add (((hd_x 2).const_mul 2).mul hc2)).sub
      (((hd_x 3).const_mul 4).mul hs4)).add (((hd_x 4).const_mul 4).mul hc4)).sub (hs6.const_mul 6)
    convert hfull using 1
    apply ContinuousLinearMap.ext; intro p
    change B6 p.1 i + D6 i * p.2 i = _
    rw [hB6, hD6]
    simp [H6_x0]; ring
  convert (hasFDerivAt_pi.mpr hF_deriv).prodMk (hasFDerivAt_pi.mpr hG_deriv) using 1
  ext p i <;> rfl

private noncomputable abbrev H6_TSy :
    ((Fin 6 → ℂ) × (Fin 6 → ℂ)) → ((Fin 6 → ℂ) × (Fin 6 → ℂ)) := fun p =>
  (![p.1 0, p.1 1, -p.1 2, p.1 3, -p.1 4, p.1 5],
   ![(Real.pi : ℂ) - p.2 0, (Real.pi : ℂ) - p.2 2, (Real.pi : ℂ) - p.2 1,
     -p.2 3, (Real.pi : ℂ) - p.2 5, (Real.pi : ℂ) - p.2 4])

private noncomputable abbrev H6_PSy : (Fin 6 → ℂ) → (Fin 6 → ℂ) :=
  fun R => ![R 0, R 2, R 1, R 3, R 5, R 4]

private lemma H6_Sy_invariance (p : (Fin 6 → ℂ) × (Fin 6 → ℂ)) (R : Fin 6 → ℂ)
    (hH : H6_fun p = (R, 0)) : H6_fun (H6_TSy p) = (H6_PSy R, 0) := by
  have hg_neg : ∀ w0 u2 v2 u4 v4 θ : ℂ,
      g6Profile w0 u2 (-v2) u4 (-v4) (-θ) = g6Profile w0 u2 v2 u4 v4 θ := by
    intro w0 u2 v2 u4 v4 θ; unfold g6Profile
    rw [show 2 * (-θ) = -(2 * θ) by ring, show 4 * (-θ) = -(4 * θ) by ring,
      show 6 * (-θ) = -(6 * θ) by ring,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, Complex.cos_neg]; ring
  have hg_pi : ∀ w0 u2 v2 u4 v4 θ : ℂ,
      g6Profile w0 u2 (-v2) u4 (-v4) ((Real.pi : ℂ) - θ) = g6Profile w0 u2 v2 u4 v4 θ := by
    intro w0 u2 v2 u4 v4 θ; unfold g6Profile
    rw [show 2 * ((Real.pi : ℂ) - θ) = -(2 * θ) + 2 * Real.pi by ring,
      show 4 * ((Real.pi : ℂ) - θ) = (-(4 * θ) + 2 * Real.pi) + 2 * Real.pi by ring,
      show 6 * ((Real.pi : ℂ) - θ) = ((-(6 * θ) + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi by ring,
      Complex.cos_add_two_pi, Complex.sin_add_two_pi,
      Complex.cos_add_two_pi, Complex.cos_add_two_pi, Complex.sin_add_two_pi, Complex.sin_add_two_pi,
      Complex.cos_add_two_pi, Complex.cos_add_two_pi, Complex.cos_add_two_pi,
      Complex.cos_neg, Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, Complex.cos_neg]; ring
  have hdg_neg : ∀ u2 v2 u4 v4 θ : ℂ,
      -2 * u2 * Complex.sin (2 * (-θ)) + 2 * (-v2) * Complex.cos (2 * (-θ)) -
        4 * u4 * Complex.sin (4 * (-θ)) + 4 * (-v4) * Complex.cos (4 * (-θ)) - 6 * Complex.sin (6 * (-θ)) =
      -(-2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) - 6 * Complex.sin (6 * θ)) := by
    intro u2 v2 u4 v4 θ
    rw [show 2 * (-θ) = -(2 * θ) by ring, show 4 * (-θ) = -(4 * θ) by ring,
      show 6 * (-θ) = -(6 * θ) by ring,
      Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, Complex.cos_neg, Complex.sin_neg]; ring
  have hdg_pi : ∀ u2 v2 u4 v4 θ : ℂ,
      -2 * u2 * Complex.sin (2 * ((Real.pi : ℂ) - θ)) + 2 * (-v2) * Complex.cos (2 * ((Real.pi : ℂ) - θ)) -
        4 * u4 * Complex.sin (4 * ((Real.pi : ℂ) - θ)) + 4 * (-v4) * Complex.cos (4 * ((Real.pi : ℂ) - θ)) -
        6 * Complex.sin (6 * ((Real.pi : ℂ) - θ)) =
      -(-2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) - 6 * Complex.sin (6 * θ)) := by
    intro u2 v2 u4 v4 θ
    rw [show 2 * ((Real.pi : ℂ) - θ) = -(2 * θ) + 2 * Real.pi by ring,
      show 4 * ((Real.pi : ℂ) - θ) = (-(4 * θ) + 2 * Real.pi) + 2 * Real.pi by ring,
      show 6 * ((Real.pi : ℂ) - θ) = ((-(6 * θ) + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi by ring,
      Complex.sin_add_two_pi, Complex.cos_add_two_pi,
      Complex.sin_add_two_pi, Complex.sin_add_two_pi, Complex.cos_add_two_pi, Complex.cos_add_two_pi,
      Complex.sin_add_two_pi, Complex.sin_add_two_pi, Complex.sin_add_two_pi,
      Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, Complex.cos_neg, Complex.sin_neg]; ring
  ext i
  · fin_cases i
    · simpa [H6_fun, H6_TSy, H6_PSy, H6_sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 0
    · simpa [H6_fun, H6_TSy, H6_PSy, H6_sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 2
    · simpa [H6_fun, H6_TSy, H6_PSy, H6_sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 1
    · simpa [H6_fun, H6_TSy, H6_PSy, H6_sgn, hg_neg] using congrFun (congrArg Prod.fst hH) 3
    · simpa [H6_fun, H6_TSy, H6_PSy, H6_sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 5
    · simpa [H6_fun, H6_TSy, H6_PSy, H6_sgn, hg_pi] using congrFun (congrArg Prod.fst hH) 4
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h0 := congrFun (congrArg Prod.snd hH) 0
      change -2 * p.1 1 * Complex.sin (2 * ((Real.pi : ℂ) - p.2 0)) + 2 * (-p.1 2) * Complex.cos (2 * ((Real.pi : ℂ) - p.2 0)) -
        4 * p.1 3 * Complex.sin (4 * ((Real.pi : ℂ) - p.2 0)) + 4 * (-p.1 4) * Complex.cos (4 * ((Real.pi : ℂ) - p.2 0)) -
        6 * Complex.sin (6 * ((Real.pi : ℂ) - p.2 0)) = 0
      rw [hdg_pi, neg_eq_zero]; exact h0
    · have h2 := congrFun (congrArg Prod.snd hH) 2
      change -2 * p.1 1 * Complex.sin (2 * ((Real.pi : ℂ) - p.2 2)) + 2 * (-p.1 2) * Complex.cos (2 * ((Real.pi : ℂ) - p.2 2)) -
        4 * p.1 3 * Complex.sin (4 * ((Real.pi : ℂ) - p.2 2)) + 4 * (-p.1 4) * Complex.cos (4 * ((Real.pi : ℂ) - p.2 2)) -
        6 * Complex.sin (6 * ((Real.pi : ℂ) - p.2 2)) = 0
      rw [hdg_pi, neg_eq_zero]; exact h2
    · have h1 := congrFun (congrArg Prod.snd hH) 1
      change -2 * p.1 1 * Complex.sin (2 * ((Real.pi : ℂ) - p.2 1)) + 2 * (-p.1 2) * Complex.cos (2 * ((Real.pi : ℂ) - p.2 1)) -
        4 * p.1 3 * Complex.sin (4 * ((Real.pi : ℂ) - p.2 1)) + 4 * (-p.1 4) * Complex.cos (4 * ((Real.pi : ℂ) - p.2 1)) -
        6 * Complex.sin (6 * ((Real.pi : ℂ) - p.2 1)) = 0
      rw [hdg_pi, neg_eq_zero]; exact h1
    · have h3 := congrFun (congrArg Prod.snd hH) 3
      change -2 * p.1 1 * Complex.sin (2 * (-p.2 3)) + 2 * (-p.1 2) * Complex.cos (2 * (-p.2 3)) -
        4 * p.1 3 * Complex.sin (4 * (-p.2 3)) + 4 * (-p.1 4) * Complex.cos (4 * (-p.2 3)) -
        6 * Complex.sin (6 * (-p.2 3)) = 0
      rw [hdg_neg, neg_eq_zero]; exact h3
    · have h5 := congrFun (congrArg Prod.snd hH) 5
      change -2 * p.1 1 * Complex.sin (2 * ((Real.pi : ℂ) - p.2 5)) + 2 * (-p.1 2) * Complex.cos (2 * ((Real.pi : ℂ) - p.2 5)) -
        4 * p.1 3 * Complex.sin (4 * ((Real.pi : ℂ) - p.2 5)) + 4 * (-p.1 4) * Complex.cos (4 * ((Real.pi : ℂ) - p.2 5)) -
        6 * Complex.sin (6 * ((Real.pi : ℂ) - p.2 5)) = 0
      rw [hdg_pi, neg_eq_zero]; exact h5
    · have h4 := congrFun (congrArg Prod.snd hH) 4
      change -2 * p.1 1 * Complex.sin (2 * ((Real.pi : ℂ) - p.2 4)) + 2 * (-p.1 2) * Complex.cos (2 * ((Real.pi : ℂ) - p.2 4)) -
        4 * p.1 3 * Complex.sin (4 * ((Real.pi : ℂ) - p.2 4)) + 4 * (-p.1 4) * Complex.cos (4 * ((Real.pi : ℂ) - p.2 4)) -
        6 * Complex.sin (6 * ((Real.pi : ℂ) - p.2 4)) = 0
      rw [hdg_pi, neg_eq_zero]; exact h4

private noncomputable abbrev H6_TC :
    ((Fin 6 → ℂ) × (Fin 6 → ℂ)) → ((Fin 6 → ℂ) × (Fin 6 → ℂ)) := fun p =>
  (![p.1 0, -(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2, H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2,
     -(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4, -H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4, p.1 5],
   ![p.2 1 + (Real.pi : ℂ) / 3, p.2 2 - 2 * (Real.pi : ℂ) / 3, p.2 0 + (Real.pi : ℂ) / 3,
     p.2 4 - 2 * (Real.pi : ℂ) / 3, p.2 5 + (Real.pi : ℂ) / 3, p.2 3 + (Real.pi : ℂ) / 3])

private noncomputable abbrev H6_PC : (Fin 6 → ℂ) → (Fin 6 → ℂ) :=
  fun R => ![R 1, R 2, R 0, R 4, R 5, R 3]

private lemma H6_C_invariance (p : (Fin 6 → ℂ) × (Fin 6 → ℂ)) (R : Fin 6 → ℂ)
    (hH : H6_fun p = (R, 0)) : H6_fun (H6_TC p) = (H6_PC R, 0) := by
  obtain ⟨_, _, hc_2p3, hs_2p3, hc_4p3, hs_4p3, _, _⟩ := H6_trig
  have hs3_sq : H6_s3 ^ 2 = 3 / 4 := by
    dsimp [H6_s3]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hg_p3 : ∀ w0 u2 v2 u4 v4 θ : ℂ,
      g6Profile w0 (-(1 / 2 : ℂ) * u2 - H6_s3 * v2) (H6_s3 * u2 - (1 / 2 : ℂ) * v2)
        (-(1 / 2 : ℂ) * u4 + H6_s3 * v4) (-H6_s3 * u4 - (1 / 2 : ℂ) * v4) (θ + (Real.pi : ℂ) / 3) =
      g6Profile w0 u2 v2 u4 v4 θ := by
    intro w0 u2 v2 u4 v4 θ; unfold g6Profile
    rw [show 2 * (θ + (Real.pi : ℂ) / 3) = 2 * θ + ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      show 4 * (θ + (Real.pi : ℂ) / 3) = 4 * θ + ((4 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      show 6 * (θ + (Real.pi : ℂ) / 3) = 6 * θ + 2 * Real.pi by ring,
      Complex.cos_add, Complex.sin_add, Complex.cos_add, Complex.sin_add, Complex.cos_add_two_pi,
      hc_2p3, hs_2p3, hc_4p3, hs_4p3]
    linear_combination (u2 * Complex.cos (2 * θ) + v2 * Complex.sin (2 * θ) +
      u4 * Complex.cos (4 * θ) + v4 * Complex.sin (4 * θ)) * hs3_sq
  have hg_per : ∀ w0 u2 v2 u4 v4 w : ℂ,
      g6Profile w0 u2 v2 u4 v4 (w - (Real.pi : ℂ)) = g6Profile w0 u2 v2 u4 v4 w := by
    intro w0 u2 v2 u4 v4 w; unfold g6Profile
    rw [show 2 * (w - Real.pi) = 2 * w - 2 * Real.pi by ring,
      show 4 * (w - Real.pi) = (4 * w - 2 * Real.pi) - 2 * Real.pi by ring,
      show 6 * (w - Real.pi) = ((6 * w - 2 * Real.pi) - 2 * Real.pi) - 2 * Real.pi by ring,
      Complex.cos_sub_two_pi, Complex.sin_sub_two_pi,
      Complex.cos_sub_two_pi, Complex.cos_sub_two_pi, Complex.sin_sub_two_pi, Complex.sin_sub_two_pi,
      Complex.cos_sub_two_pi, Complex.cos_sub_two_pi, Complex.cos_sub_two_pi]
  have hg_m2p3 : ∀ w0 u2 v2 u4 v4 θ : ℂ,
      g6Profile w0 (-(1 / 2 : ℂ) * u2 - H6_s3 * v2) (H6_s3 * u2 - (1 / 2 : ℂ) * v2)
        (-(1 / 2 : ℂ) * u4 + H6_s3 * v4) (-H6_s3 * u4 - (1 / 2 : ℂ) * v4) (θ - 2 * (Real.pi : ℂ) / 3) =
      g6Profile w0 u2 v2 u4 v4 θ := by
    intro w0 u2 v2 u4 v4 θ
    rw [show θ - 2 * (Real.pi : ℂ) / 3 = (θ + (Real.pi : ℂ) / 3) - Real.pi by ring, hg_per, hg_p3]
  have hdg_p3 : ∀ u2 v2 u4 v4 θ : ℂ,
      -2 * (-(1 / 2 : ℂ) * u2 - H6_s3 * v2) * Complex.sin (2 * (θ + (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * u2 - (1 / 2 : ℂ) * v2) * Complex.cos (2 * (θ + (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * u4 + H6_s3 * v4) * Complex.sin (4 * (θ + (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * u4 - (1 / 2 : ℂ) * v4) * Complex.cos (4 * (θ + (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (θ + (Real.pi : ℂ) / 3)) =
      -2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) - 6 * Complex.sin (6 * θ) := by
    intro u2 v2 u4 v4 θ
    rw [show 2 * (θ + (Real.pi : ℂ) / 3) = 2 * θ + ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      show 4 * (θ + (Real.pi : ℂ) / 3) = 4 * θ + ((4 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      show 6 * (θ + (Real.pi : ℂ) / 3) = 6 * θ + 2 * Real.pi by ring,
      Complex.cos_add, Complex.sin_add, Complex.cos_add, Complex.sin_add, Complex.sin_add_two_pi,
      hc_2p3, hs_2p3, hc_4p3, hs_4p3]
    linear_combination (-2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
      4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ)) * hs3_sq
  have hdg_m2p3 : ∀ u2 v2 u4 v4 θ : ℂ,
      -2 * (-(1 / 2 : ℂ) * u2 - H6_s3 * v2) * Complex.sin (2 * (θ - 2 * (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * u2 - (1 / 2 : ℂ) * v2) * Complex.cos (2 * (θ - 2 * (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * u4 + H6_s3 * v4) * Complex.sin (4 * (θ - 2 * (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * u4 - (1 / 2 : ℂ) * v4) * Complex.cos (4 * (θ - 2 * (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (θ - 2 * (Real.pi : ℂ) / 3)) =
      -2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) - 6 * Complex.sin (6 * θ) := by
    intro u2 v2 u4 v4 θ
    rw [show 2 * (θ - 2 * (Real.pi : ℂ) / 3) = 2 * (θ + (Real.pi : ℂ) / 3) - 2 * Real.pi by ring,
      show 4 * (θ - 2 * (Real.pi : ℂ) / 3) = (4 * (θ + (Real.pi : ℂ) / 3) - 2 * Real.pi) - 2 * Real.pi by ring,
      show 6 * (θ - 2 * (Real.pi : ℂ) / 3) = ((6 * (θ + (Real.pi : ℂ) / 3) - 2 * Real.pi) - 2 * Real.pi) - 2 * Real.pi by ring,
      Complex.sin_sub_two_pi, Complex.cos_sub_two_pi,
      Complex.sin_sub_two_pi, Complex.sin_sub_two_pi, Complex.cos_sub_two_pi, Complex.cos_sub_two_pi,
      Complex.sin_sub_two_pi, Complex.sin_sub_two_pi, Complex.sin_sub_two_pi]
    exact hdg_p3 u2 v2 u4 v4 θ
  ext i
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h1 := congrFun (congrArg Prod.fst hH) 1
      change (-1 : ℂ) * (p.1 5) ^ 3 * g6Profile (p.1 0) (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2)
        (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4)
        (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) (p.2 1 + (Real.pi : ℂ) / 3) = R 1
      rw [hg_p3]; exact h1
    · have h2 := congrFun (congrArg Prod.fst hH) 2
      change (-1 : ℂ) * (p.1 5) ^ 3 * g6Profile (p.1 0) (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2)
        (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4)
        (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) (p.2 2 - 2 * (Real.pi : ℂ) / 3) = R 2
      rw [hg_m2p3]; exact h2
    · have h0 := congrFun (congrArg Prod.fst hH) 0
      change (-1 : ℂ) * (p.1 5) ^ 3 * g6Profile (p.1 0) (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2)
        (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4)
        (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) (p.2 0 + (Real.pi : ℂ) / 3) = R 0
      rw [hg_p3]; exact h0
    · have h4 := congrFun (congrArg Prod.fst hH) 4
      change (1 : ℂ) * (p.1 5) ^ 3 * g6Profile (p.1 0) (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2)
        (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4)
        (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) (p.2 4 - 2 * (Real.pi : ℂ) / 3) = R 4
      rw [hg_m2p3]; exact h4
    · have h5 := congrFun (congrArg Prod.fst hH) 5
      change (1 : ℂ) * (p.1 5) ^ 3 * g6Profile (p.1 0) (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2)
        (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4)
        (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) (p.2 5 + (Real.pi : ℂ) / 3) = R 5
      rw [hg_p3]; exact h5
    · have h3 := congrFun (congrArg Prod.fst hH) 3
      change (1 : ℂ) * (p.1 5) ^ 3 * g6Profile (p.1 0) (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2)
        (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4)
        (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) (p.2 3 + (Real.pi : ℂ) / 3) = R 3
      rw [hg_p3]; exact h3
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h1 := congrFun (congrArg Prod.snd hH) 1
      change -2 * (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2) * Complex.sin (2 * (p.2 1 + (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) * Complex.cos (2 * (p.2 1 + (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4) * Complex.sin (4 * (p.2 1 + (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) * Complex.cos (4 * (p.2 1 + (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (p.2 1 + (Real.pi : ℂ) / 3)) = 0
      rw [hdg_p3]; exact h1
    · have h2 := congrFun (congrArg Prod.snd hH) 2
      change -2 * (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2) * Complex.sin (2 * (p.2 2 - 2 * (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) * Complex.cos (2 * (p.2 2 - 2 * (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4) * Complex.sin (4 * (p.2 2 - 2 * (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) * Complex.cos (4 * (p.2 2 - 2 * (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (p.2 2 - 2 * (Real.pi : ℂ) / 3)) = 0
      rw [hdg_m2p3]; exact h2
    · have h0 := congrFun (congrArg Prod.snd hH) 0
      change -2 * (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2) * Complex.sin (2 * (p.2 0 + (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) * Complex.cos (2 * (p.2 0 + (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4) * Complex.sin (4 * (p.2 0 + (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) * Complex.cos (4 * (p.2 0 + (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (p.2 0 + (Real.pi : ℂ) / 3)) = 0
      rw [hdg_p3]; exact h0
    · have h4 := congrFun (congrArg Prod.snd hH) 4
      change -2 * (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2) * Complex.sin (2 * (p.2 4 - 2 * (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) * Complex.cos (2 * (p.2 4 - 2 * (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4) * Complex.sin (4 * (p.2 4 - 2 * (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) * Complex.cos (4 * (p.2 4 - 2 * (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (p.2 4 - 2 * (Real.pi : ℂ) / 3)) = 0
      rw [hdg_m2p3]; exact h4
    · have h5 := congrFun (congrArg Prod.snd hH) 5
      change -2 * (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2) * Complex.sin (2 * (p.2 5 + (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) * Complex.cos (2 * (p.2 5 + (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4) * Complex.sin (4 * (p.2 5 + (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) * Complex.cos (4 * (p.2 5 + (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (p.2 5 + (Real.pi : ℂ) / 3)) = 0
      rw [hdg_p3]; exact h5
    · have h3 := congrFun (congrArg Prod.snd hH) 3
      change -2 * (-(1 / 2 : ℂ) * p.1 1 - H6_s3 * p.1 2) * Complex.sin (2 * (p.2 3 + (Real.pi : ℂ) / 3)) +
        2 * (H6_s3 * p.1 1 - (1 / 2 : ℂ) * p.1 2) * Complex.cos (2 * (p.2 3 + (Real.pi : ℂ) / 3)) -
        4 * (-(1 / 2 : ℂ) * p.1 3 + H6_s3 * p.1 4) * Complex.sin (4 * (p.2 3 + (Real.pi : ℂ) / 3)) +
        4 * (-H6_s3 * p.1 3 - (1 / 2 : ℂ) * p.1 4) * Complex.cos (4 * (p.2 3 + (Real.pi : ℂ) / 3)) -
        6 * Complex.sin (6 * (p.2 3 + (Real.pi : ℂ) / 3)) = 0
      rw [hdg_p3]; exact h3

/-- Proved version of `BKFTorus.sec6_1_psi6_inversion`. -/
theorem sec6_1_psi6_inversion_proved :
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
  let J6 : Matrix (Fin 6) (Fin 6) ℝ := J6_mat
  have hdetJ6 : |Matrix.det J6| = 162 := abs_det_J6_mat
  let A6 : Matrix (Fin 6) (Fin 6) ℂ := J6.map Complex.ofReal
  have hA6_unit : IsUnit A6.det := by
    rw [isUnit_iff_ne_zero]
    have hdetC : A6.det = Complex.ofReal (Matrix.det J6) := by
      change (J6.map Complex.ofRealHom).det = Complex.ofRealHom (Matrix.det J6)
      exact (RingHom.map_det Complex.ofRealHom J6).symm
    rw [hdetC]
    exact Complex.ofReal_ne_zero.mpr (fun h => by rw [h, abs_zero] at hdetJ6; norm_num at hdetJ6)
  let sgn : Fin 6 → ℂ := H6_sgn
  let x₀ : Fin 6 → ℂ := H6_x0
  let θ₀ : Fin 6 → ℂ := H6_θ0
  let s3 : ℂ := H6_s3
  obtain ⟨_, _, hc_2p3, hs_2p3, hc_4p3, hs_4p3, _, _⟩ := H6_trig
  obtain ⟨_, _, _, _, hcos6, hsin6⟩ := H6_trig_eval
  let H6 := H6_fun
  have hH6_base : H6 (x₀, θ₀) = (fun _ => 1, 0) := by
    ext i
    · have hc6 := hcos6 i
      simp [H6, H6_fun, x₀, H6_x0, θ₀, g6Profile, hc6]
      fin_cases i <;> simp [H6_sgn]
    · have hs6 := hsin6 i
      simp [H6, H6_fun, x₀, H6_x0, θ₀, hs6]
  have hH6_cont : ContDiffAt ℂ (1 : ℕ) H6 (x₀, θ₀) := by
    have hcd_x : ∀ k : Fin 6, ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => p.1 k) (x₀, θ₀) :=
      fun k => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ (Fin 6 → ℂ) (Fin 6 → ℂ))).contDiff.contDiffAt
    have hcd_θ : ∀ k : Fin 6, ContDiffAt ℂ (1 : ℕ) (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => p.2 k) (x₀, θ₀) :=
      fun k => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ (Fin 6 → ℂ) (Fin 6 → ℂ))).contDiff.contDiffAt
    refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) (contDiffAt_pi.mpr fun i => ?_)
    · exact (contDiffAt_const.mul ((hcd_x 5).pow 3)).mul
        ((((((hcd_x 0).add ((hcd_x 1).mul ((contDiffAt_const.mul (hcd_θ i)).ccos))).add
          ((hcd_x 2).mul ((contDiffAt_const.mul (hcd_θ i)).csin))).add
          ((hcd_x 3).mul ((contDiffAt_const.mul (hcd_θ i)).ccos))).add
          ((hcd_x 4).mul ((contDiffAt_const.mul (hcd_θ i)).csin))).add
          ((contDiffAt_const.mul (hcd_θ i)).ccos))
    · exact ((((((contDiffAt_const.mul (hcd_x 1)).mul ((contDiffAt_const.mul (hcd_θ i)).csin)).add
        ((contDiffAt_const.mul (hcd_x 2)).mul ((contDiffAt_const.mul (hcd_θ i)).ccos))).sub
        ((contDiffAt_const.mul (hcd_x 3)).mul ((contDiffAt_const.mul (hcd_θ i)).csin))).add
        ((contDiffAt_const.mul (hcd_x 4)).mul ((contDiffAt_const.mul (hcd_θ i)).ccos))).sub
        (contDiffAt_const.mul ((contDiffAt_const.mul (hcd_θ i)).csin)))
  let B6 : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
    { toFun := fun dx i =>
        -2 * dx 1 * Complex.sin (2 * θ₀ i) + 2 * dx 2 * Complex.cos (2 * θ₀ i) -
        4 * dx 3 * Complex.sin (4 * θ₀ i) + 4 * dx 4 * Complex.cos (4 * θ₀ i)
      map_add' := fun x y => by ext i; simp; ring
      map_smul' := fun c x => by ext i; simp; ring }
  let D6 : Fin 6 → ℂ := fun i => -36 * Complex.cos (6 * θ₀ i)
  have hD6_ne : ∀ i : Fin 6, D6 i ≠ 0 := by
    intro i; dsimp only [D6]; rw [hcos6 i]; fin_cases i <;> simp [H6_sgn]
  have hH6_deriv : HasFDerivAt H6 (blockLowerTriangularEquiv A6 hA6_unit B6 D6 hD6_ne : _ →L[ℂ] _) (x₀, θ₀) :=
    hasFDerivAt_H6_fun hA6_unit B6 (fun _ _ => rfl) D6 (fun _ => rfl) hD6_ne
  obtain ⟨e, ρ, hρ, he_coe, hp₀_src, hbase_tgt, hball_tgt, hdiff1, hdiff2, hbase_eq, hH_inv, hfderiv_A⟩ :=
    local_holo_block_ift H6 x₀ θ₀ A6 hA6_unit B6 D6 hD6_ne hH6_cont hH6_deriv hH6_base
  let w0Inv : (Fin 6 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 0
  let u2Inv : (Fin 6 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 1
  let v2Inv : (Fin 6 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 2
  let u4Inv : (Fin 6 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 3
  let v4Inv : (Fin 6 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 4
  let ΛInv : (Fin 6 → ℂ) → ℂ := fun R => (e.symm (R, 0)).1 5
  let θInv : Fin 6 → (Fin 6 → ℂ) → ℂ := fun i R => (e.symm (R, 0)).2 i
  let φInv : Fin 6 → (Fin 6 → ℂ) → ℂ := ![
    fun R => θInv 0 R - (Real.pi / 2 : ℝ),
    fun R => θInv 1 R + (Real.pi / 2 : ℝ),
    fun R => θInv 2 R + (Real.pi / 2 : ℝ),
    fun R => θInv 3 R + (Real.pi / 2 : ℝ),
    fun R => θInv 4 R + (Real.pi / 2 : ℝ),
    fun R => θInv 5 R - (Real.pi / 2 : ℝ)]
  have hsymm_cont : ContinuousAt (fun R : Fin 6 → ℂ => e.symm (R, (0 : Fin 6 → ℂ))) (fun _ => 1) :=
    ContinuousAt.comp (f := fun R : Fin 6 → ℂ => (R, (0 : Fin 6 → ℂ)))
      (e.continuousAt_symm hbase_tgt) (continuousAt_id.prodMk continuousAt_const)
  have hΛ_half_ev : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 6 → ℂ), (1 / 2 : ℝ) < (ΛInv R).re := by
    have h1 : ContinuousAt (fun R => (ΛInv R).re) (fun _ => 1) :=
      Complex.continuous_re.continuousAt.comp (((continuous_apply 5).comp continuous_fst).continuousAt.comp hsymm_cont)
    have hval : (1 / 2 : ℝ) < (ΛInv (fun _ => 1)).re := by
      have : ΛInv (fun _ => 1) = 1 := by simp [ΛInv, hbase_eq, x₀]
      rw [this]; norm_num
    exact h1.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hval)
  obtain ⟨rΛ, hrΛ, hrΛ_sub⟩ := Metric.mem_nhds_iff.mp hΛ_half_ev
  -- Angle separation `‖sin(φ_j - φ_i)‖ ≥ 1/4` (basepoints are `0, 2π/3, 4π/3, π/2, 7π/6, -π/6`,
  -- all distinct mod `π` at multiples of `π/6`, so `|sin(φ_j - φ_i)| ∈ {1/2, √3/2, 1}`, all `> 1/4`!)
  have hsep_ev : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 6 → ℂ),
      ∀ i j : Fin 6, i ≠ j → (1 / 4 : ℝ) ≤ ‖Complex.sin (φInv j R - φInv i R)‖ := by
    have h_pair : ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 →
        ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 6 → ℂ), (1 / 4 : ℝ) < ‖Complex.sin (φInv p.2 R - φInv p.1 R)‖ := by
      intro ⟨i, j⟩ hij
      have hφc : ∀ k : Fin 6, ContinuousAt (φInv k) (fun _ => 1) := fun k => by
        have hθc : ContinuousAt (θInv k) (fun _ => 1) :=
          ((continuous_apply k).comp continuous_snd).continuousAt.comp hsymm_cont
        fin_cases k
        · exact hθc.sub continuousAt_const
        · exact hθc.add continuousAt_const
        · exact hθc.add continuousAt_const
        · exact hθc.add continuousAt_const
        · exact hθc.add continuousAt_const
        · exact hθc.sub continuousAt_const
      have hcont : ContinuousAt (fun R => ‖Complex.sin (φInv j R - φInv i R)‖) (fun _ => 1) :=
        continuous_norm.continuousAt.comp (Complex.continuous_sin.continuousAt.comp ((hφc j).sub (hφc i)))
      have hval : (1 / 4 : ℝ) < ‖Complex.sin (φInv j (fun _ => 1) - φInv i (fun _ => 1))‖ := by
        -- Write `φInv k (fun _ => 1) = (m_k : ℤ) * (π / 6)` with `m = ![0, 4, 8, 3, 7, -1]`!
        let mk : Fin 6 → ℤ := ![0, 4, 8, 3, 7, -1]
        have hφ_mk : ∀ k : Fin 6, φInv k (fun _ => 1) = (((mk k : ℝ) * (Real.pi / 6) : ℝ) : ℂ) := by
          intro k; fin_cases k <;> simp [φInv, θInv, hbase_eq, θ₀, mk] <;> push_cast <;> ring
        rw [hφ_mk j, hφ_mk i, ← Complex.ofReal_sub, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
        have hdiff_eq : (mk j : ℝ) * (Real.pi / 6) - (mk i : ℝ) * (Real.pi / 6) =
            ((mk j - mk i : ℤ) : ℝ) * (Real.pi / 6) := by push_cast; ring
        rw [hdiff_eq]
        -- For any `m : ℤ` not divisible by 6, `|sin(m * π/6)| ≥ 1/2 > 1/4`!
        have hsin_mod6 : ∀ m : ℤ, ¬(6 ∣ m) → (1 / 4 : ℝ) < |Real.sin ((m : ℝ) * (Real.pi / 6))| := by
          intro m hm
          let r : ℤ := m % 6
          have hq : m = r + 6 * (m / 6) := by dsimp [r]; omega
          have hshift : (m : ℝ) * (Real.pi / 6) = (r : ℝ) * (Real.pi / 6) + ((m / 6 : ℤ) : ℝ) * Real.pi := by
            conv_lhs => rw [hq]
            push_cast; ring
          rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
          have hr_range : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
            have h1 : 0 ≤ r := Int.emod_nonneg m (by norm_num)
            have h2 : r < 6 := Int.emod_lt_of_pos m (by norm_num)
            have h0 : r ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
            omega
          have hs3_gt : (1 / 4 : ℝ) < Real.sqrt 3 / 2 := by
            have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
            linarith
          rcases hr_range with h | h | h | h | h <;> rw [h]
          · simp [Real.sin_pi_div_six]; norm_num
          · rw [show ((2 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 3 by push_cast; ring,
              Real.sin_pi_div_three, abs_of_pos (by positivity)]; exact hs3_gt
          · rw [show ((3 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring,
              Real.sin_pi_div_two]; norm_num
          · rw [show ((4 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 3 by push_cast; ring,
              Real.sin_pi_sub, Real.sin_pi_div_three, abs_of_pos (by positivity)]; exact hs3_gt
          · rw [show ((5 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 6 by push_cast; ring,
              Real.sin_pi_sub, Real.sin_pi_div_six]; norm_num
        apply hsin_mod6
        fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
        all_goals decide
      exact hcont.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hval)
    have hall : ∀ᶠ R in 𝓝 (fun _ => 1 : Fin 6 → ℂ),
        ∀ p : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}, (1 / 4 : ℝ) < ‖Complex.sin (φInv p.1.2 R - φInv p.1.1 R)‖ :=
      Filter.eventually_all.mpr fun p => h_pair p.1 p.2
    filter_upwards [hall] with R hR i j hij
    exact le_of_lt (hR ⟨(i, j), hij⟩)
  obtain ⟨rSep, hrSep, hrSep_sub⟩ := Metric.mem_nhds_iff.mp hsep_ev
  -- Reality symmetry via `symm_eq_of_H_eq`
  let Tconj : ((Fin 6 → ℂ) × (Fin 6 → ℂ)) → ((Fin 6 → ℂ) × (Fin 6 → ℂ)) :=
    fun p => (fun i => starRingEnd ℂ (p.1 i), fun i => starRingEnd ℂ (p.2 i))
  obtain ⟨δc, hδc, _, hconj_eq⟩ := symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq Tconj
    (fun R i => starRingEnd ℂ (R i))
    ((continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd))).continuousAt
    (by
      ext i
      · fin_cases i <;> simp [Tconj, x₀]
      · fin_cases i <;> simp [Tconj, θ₀, map_ofNat])
    (by
      intro R hR
      have hH := hH_inv R hR
      have hc2c : ∀ z : ℂ, Complex.cos (2 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.cos (2 * z)) := fun z => by
        rw [show (2 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (2 * z) by rw [map_mul, map_ofNat], Complex.cos_conj]
      have hs2c : ∀ z : ℂ, Complex.sin (2 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.sin (2 * z)) := fun z => by
        rw [show (2 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (2 * z) by rw [map_mul, map_ofNat], Complex.sin_conj]
      have hc4c : ∀ z : ℂ, Complex.cos (4 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.cos (4 * z)) := fun z => by
        rw [show (4 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (4 * z) by rw [map_mul, map_ofNat], Complex.cos_conj]
      have hs4c : ∀ z : ℂ, Complex.sin (4 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.sin (4 * z)) := fun z => by
        rw [show (4 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (4 * z) by rw [map_mul, map_ofNat], Complex.sin_conj]
      have hc6c : ∀ z : ℂ, Complex.cos (6 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.cos (6 * z)) := fun z => by
        rw [show (6 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (6 * z) by rw [map_mul, map_ofNat], Complex.cos_conj]
      have hs6c : ∀ z : ℂ, Complex.sin (6 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.sin (6 * z)) := fun z => by
        rw [show (6 : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (6 * z) by rw [map_mul, map_ofNat], Complex.sin_conj]
      ext i
      · have h1 := congrArg (starRingEnd ℂ) (congrFun (congrArg Prod.fst hH) i)
        have hsgnc : starRingEnd ℂ (H6_sgn i) = H6_sgn i := by fin_cases i <;> simp [H6_sgn]
        simp only [H6, H6_fun, Tconj, g6Profile, hc2c, hs2c, hc4c, hs4c, hc6c] at h1 ⊢
        simpa [hsgnc, map_mul, map_add, map_sub, map_pow, map_ofNat] using h1
      · have h2 := congrArg (starRingEnd ℂ) (congrFun (congrArg Prod.snd hH) i)
        simp only [H6, H6_fun, Tconj, hc2c, hs2c, hc4c, hs4c, hs6c] at h2 ⊢
        simpa [map_mul, map_add, map_sub, map_neg, map_ofNat] using h2)
  -- `S_y` symmetry `R_Sy = ![R 0, R 2, R 1, R 3, R 5, R 4]`
  let TSy := H6_TSy
  let PSy := H6_PSy
  obtain ⟨δSy, hδSy, _, hSy_eq⟩ := symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq TSy PSy
    ((continuous_pi fun i => by fin_cases i <;> fun_prop).prodMk
      (continuous_pi fun i => by fin_cases i <;> fun_prop)).continuousAt
    (by ext i <;> fin_cases i <;> simp [TSy, H6_TSy, x₀, θ₀] <;> push_cast <;> ring)
    (fun R hR => H6_Sy_invariance (e.symm (R, 0)) R (hH_inv R hR))
  -- `C_3` rotation symmetry `R_C = ![R 1, R 2, R 0, R 4, R 5, R 3]`
  let TC := H6_TC
  let PC := H6_PC
  obtain ⟨δC, hδC, _, hC_eq⟩ := symm_eq_of_H_eq hρ he_coe hp₀_src hbase_tgt hbase_eq TC PC
    ((continuous_pi fun i => by fin_cases i <;> fun_prop).prodMk
      (continuous_pi fun i => by fin_cases i <;> fun_prop)).continuousAt
    (by ext i <;> fin_cases i <;> simp [TC, H6_TC, x₀, θ₀] <;> push_cast <;> ring)
    (fun R hR => H6_C_invariance (e.symm (R, 0)) R (hH_inv R hR))
  let δ0 : ℝ := min (min (ρ / 3) (1 / 8)) (min (min (rΛ / 2) (rSep / 2)) (min δc (min δSy δC)))
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
  have hδ0_lt_quarter : δ0 < 1 / 4 := by
    have : δ0 ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
  have h2δ0_le_ρ : 2 * δ0 ≤ ρ := by
    have : δ0 ≤ ρ / 3 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
  have hδ0_lt_ρ : δ0 < ρ := by linarith
  have hδ0_lt_rΛ : δ0 < rΛ := by
    have : δ0 ≤ rΛ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)); linarith
  have hδ0_lt_rSep : δ0 < rSep := by
    have : δ0 ≤ rSep / 2 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)); linarith
  have hδ0_le_δc : δ0 ≤ δc := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ0_le_δSy : δ0 ≤ δSy := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ0_le_δC : δ0 ≤ δC := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hQint_sub : {R : Fin 6 → ℂ | ∀ j, ‖R j - 1‖ < δ0} ⊆ ball (fun _ => 1 : Fin 6 → ℂ) ρ := fun R hR => by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]; intro j; exact lt_trans (hR j) hδ0_lt_ρ
  refine ⟨δ0, ⟨hδ0_pos, hδ0_lt_quarter⟩, w0Inv, u2Inv, v2Inv, u4Inv, v4Inv, ΛInv, θInv, φInv, hdetJ6, ?_, ?_, ?_, ?_, ?_, ?_,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 0,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 1,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 2,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 3,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 4,
    differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff1 5,
    ?_, ?_, ?_, ?_⟩
  · intro w
    have hvec_eq : (fun R => ![w0Inv R, u2Inv R, v2Inv R, u4Inv R, v4Inv R, ΛInv R]) = fun R => (e.symm (R, 0)).1 := by
      ext R i; fin_cases i <;> rfl
    rw [hvec_eq]; exact hfderiv_A w
  · simp [w0Inv, u2Inv, v2Inv, u4Inv, v4Inv, ΛInv, hbase_eq, x₀]
  · simp [θInv, hbase_eq, θ₀]
  · intro R hR i
    rw [deriv_g6Profile]
    exact congrFun (congrArg Prod.snd (hH_inv R (fun j => lt_of_le_of_lt (hR j) hδ0_lt_ρ))) i
  · intro R hR
    let rc : Fin 6 → ℂ := fun j => (R j : ℂ)
    have hrc_QC : ∀ j, ‖rc j - 1‖ ≤ δ0 := fun j => by
      have : rc j - 1 = ((R j - 1 : ℝ) : ℂ) := by simp [rc]
      rw [this, Complex.norm_real, Real.norm_eq_abs]; exact hR j
    have hrc_conj : (fun j => starRingEnd ℂ (rc j)) = rc := by ext j; simp [rc]
    have hT_eq := hconj_eq rc (fun j => le_trans (hrc_QC j) hδ0_le_δc)
    rw [hrc_conj] at hT_eq
    have him0 : ∀ z : ℂ, starRingEnd ℂ z = z → z.im = 0 := fun z hz => by
      have := congrArg Complex.im hz; simp at this; linarith
    have hw0_im : (w0Inv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 0).symm
    have hu2_im : (u2Inv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 1).symm
    have hv2_im : (v2Inv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 2).symm
    have hu4_im : (u4Inv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 3).symm
    have hv4_im : (v4Inv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 4).symm
    have hΛ_im : (ΛInv rc).im = 0 := him0 _ (congrFun (congrArg Prod.fst hT_eq) 5).symm
    have hθ_im : ∀ i : Fin 6, (θInv i rc).im = 0 := fun i =>
      him0 _ (congrFun (congrArg Prod.snd hT_eq) i).symm
    have hφ_im : ∀ i : Fin 6, (φInv i rc).im = 0 := fun i => by fin_cases i <;> simp [φInv, hθ_im]
    have hΛ_re : 1 / 2 < (ΛInv rc).re := hrΛ_sub (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrΛ]
      intro j; exact lt_of_le_of_lt (hrc_QC j) hδ0_lt_rΛ)
    have hΛ_eq_re : ΛInv rc = ((ΛInv rc).re : ℂ) := Complex.ext rfl (by simp [hΛ_im])
    have hH := hH_inv rc (fun j => lt_of_le_of_lt (hrc_QC j) hδ0_lt_ρ)
    have hre_eq : ∀ i : Fin 6,
        (sgn i).re * ((ΛInv rc).re ^ 3) *
          (g6Profile (w0Inv rc) (u2Inv rc) (v2Inv rc) (u4Inv rc) (v4Inv rc) (θInv i rc)).re = R i := fun i => by
      have hi := congrFun (congrArg Prod.fst hH) i
      dsimp only [H6, H6_fun] at hi
      have hsgni : H6_sgn i = ((sgn i).re : ℂ) := by fin_cases i <;> simp [sgn, H6_sgn]
      rw [show (e.symm (rc, 0)).1 5 = ΛInv rc from rfl, hΛ_eq_re, ← Complex.ofReal_pow, hsgni,
        ← Complex.ofReal_mul] at hi
      have hre := congrArg Complex.re hi
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      simpa [rc, w0Inv, u2Inv, v2Inv, u4Inv, v4Inv, θInv] using hre
    refine ⟨hw0_im, hu2_im, hv2_im, hu4_im, hv4_im, hΛ_im, hΛ_re, fun i => ⟨hθ_im i, hφ_im i⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sgn] using hre_eq 0
    · simpa [sgn] using hre_eq 1
    · simpa [sgn] using hre_eq 2
    · simpa [sgn] using hre_eq 3
    · simpa [sgn] using hre_eq 4
    · simpa [sgn] using hre_eq 5
  · intro R _; simp [φInv]
  · intro i
    have hθd : DifferentiableOn ℂ (θInv i) {R : Fin 6 → ℂ | ∀ j, ‖R j - 1‖ < δ0} :=
      differentiableOn_coord_of_ball hρ hδ0_lt_ρ hdiff2 i
    refine ⟨hθd, ?_⟩
    fin_cases i
    · exact hθd.sub (differentiableOn_const _)
    · exact hθd.add (differentiableOn_const _)
    · exact hθd.add (differentiableOn_const _)
    · exact hθd.add (differentiableOn_const _)
    · exact hθd.add (differentiableOn_const _)
    · exact hθd.sub (differentiableOn_const _)
  · have hΛ_ball : DifferentiableOn ℂ ΛInv (ball (fun _ => 1 : Fin 6 → ℂ) (2 * δ0)) :=
      differentiableOn_coord_ball_sub h2δ0_le_ρ hdiff1 5
    obtain ⟨C, hC⟩ := holo_taylor_order2 hδ0_pos hΛ_ball
    have hΛ_fderiv : ∀ w : Fin 6 → ℂ, fderiv ℂ ΛInv (fun _ => 1) w = (1 / 18 : ℂ) * ∑ j : Fin 6, w j := by
      intro w
      have hfd1 : DifferentiableAt ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) :=
        hdiff1.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 5).hasFDerivAt.comp
        (fun _ => 1) hfd1.hasFDerivAt
      have hproj : fderiv ℂ ΛInv (fun _ => 1) w = fderiv ℂ (fun R => (e.symm (R, 0)).1) (fun _ => 1) w 5 :=
        congrArg (fun L => L w) hcomp.fderiv
      have hv := hfderiv_A w
      have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
      have h3 := congrFun hv 3; have h4 := congrFun hv 4; have h5 := congrFun hv 5
      simp [A6, J6, J6_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map] at h0 h1 h2 h3 h4 h5
      push_cast at h0 h1 h2 h3 h4 h5
      rw [hproj, Fin.sum_univ_six]
      linear_combination (1 / 18 : ℂ) * (h0 + h1 + h2 + h3 + h4 + h5)
    refine ⟨C, fun R hR => ?_⟩
    have huse := hC R hR
    have hΛ1 : ΛInv (fun _ => 1) = 1 := by simp [ΛInv, hbase_eq, x₀]
    rw [hΛ1, hΛ_fderiv] at huse
    simpa using huse
  · intro i j hij R hR
    exact hrSep_sub (by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrSep]
      intro k; exact lt_of_le_of_lt (hR k) hδ0_lt_rSep) i j hij
  · intro R hR
    have hSy := hSy_eq R (fun j => le_trans (hR j) hδ0_le_δSy)
    have hC1 := hC_eq R (fun j => le_trans (hR j) hδ0_le_δC)
    have hR_PC : ∀ j, ‖PC R j - 1‖ ≤ δ0 := fun j => by
      fin_cases j <;> simp only [PC, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons] <;> exact hR _
    have hC2 := hC_eq (PC R) (fun j => le_trans (hR_PC j) hδ0_le_δC)
    have hPC2 : PC (PC R) = ![R 2, R 0, R 1, R 5, R 3, R 4] := by ext j; fin_cases j <;> simp [PC]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ΛInv, TC, PC] using congrFun (congrArg Prod.fst hC1) 5
    · simpa [ΛInv, TSy, PSy] using congrFun (congrArg Prod.fst hSy) 5
    · have h0 := congrFun (congrArg Prod.snd hC1) 0
      dsimp [θInv, TC, PC] at h0 ⊢; rw [h0]; push_cast; ring
    · have h0 := congrFun (congrArg Prod.snd hC2) 0
      have h1 := congrFun (congrArg Prod.snd hC1) 1
      rw [hPC2] at h0
      dsimp [θInv, TC, PC] at h0 h1 ⊢; rw [h0, h1]; push_cast; ring
    · have h3 := congrFun (congrArg Prod.snd hC1) 3
      dsimp [θInv, TC, PC] at h3 ⊢; rw [h3]; push_cast; ring
    · have h3 := congrFun (congrArg Prod.snd hC2) 3
      have h4 := congrFun (congrArg Prod.snd hC1) 4
      rw [hPC2] at h3
      dsimp [θInv, TC, PC] at h3 h4 ⊢; rw [h3, h4]; push_cast; ring
    · have h0 := congrFun (congrArg Prod.snd hSy) 0
      change θInv 0 ![R 0, R 2, R 1, R 3, R 5, R 4] - (Real.pi / 2 : ℝ) = -(θInv 0 R - (Real.pi / 2 : ℝ))
      dsimp [θInv, TSy, PSy] at h0 ⊢; rw [h0]; push_cast; ring
    · have h3 := congrFun (congrArg Prod.snd hSy) 3
      change θInv 3 ![R 0, R 2, R 1, R 3, R 5, R 4] + (Real.pi / 2 : ℝ) =
        (Real.pi : ℝ) - (θInv 3 R + (Real.pi / 2 : ℝ))
      dsimp [θInv, TSy, PSy] at h3 ⊢; rw [h3]; push_cast; ring

end BKFTorus.Proofs
