module

/-
BKFTorus/Proofs/Theorem13Sextic.lean — Theorem 1.3: Real-analytic minimal-degree-6
Morse--Bott disproof on 𝕋²_hex and Gromov--Hausdorff topological embedding of B_N^{MB}.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.MainTheoremsCommon
public import BKFTorus.Proofs.QuasiperiodicityN6

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate ContDiff
open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 5. Sextic (`n = 6` on `𝕋²_hex`) counterexample, Morse--Bott 24 circles, and Theorem 1.3 -/

private lemma vec6_0 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 0 = a0 := rfl
private lemma vec6_1 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 1 = a1 := rfl
private lemma vec6_2 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 2 = a2 := rfl
private lemma vec6_3 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 3 = a3 := rfl
private lemma vec6_4 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 4 = a4 := rfl
private lemma vec6_5 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) 5 = a5 := rfl

/-- Algebraic identities for the sextic (`n = 6`) homogeneous polynomial `cF` matching `g6Profile`. -/
private lemma sextic_evalHomogMom_eq (w0 u2 v2 u4 v4 : ℂ → ℝ) :
    let cF : Fin 7 → ℂ → ℝ :=
      ![fun z => w0 z - u2 z + u4 z - 1,
        fun z => 2 * v2 z - 4 * v4 z,
        fun z => 3 * w0 z - u2 z - 5 * u4 z + 15,
        fun z => 4 * v2 z,
        fun z => 3 * w0 z + u2 z - 5 * u4 z - 15,
        fun z => 2 * v2 z + 4 * v4 z,
        fun z => w0 z + u2 z + u4 z + 1]
    let Q : Fin 5 → ℂ → ℝ :=
      ![fun z => w0 z - u2 z + u4 z,
        fun z => 2 * v2 z - 4 * v4 z,
        fun z => 2 * w0 z - 6 * u4 z,
        fun z => 2 * v2 z + 4 * v4 z,
        fun z => w0 z + u2 z + u4 z]
    (∀ q, evalHomogMom 6 cF q = riemannFn 6 ![-1, 0, 15, 0, -15, 0, 1] Q q) ∧
    (∀ q, evalHomogMom 6 cF q = ((1 : ℂ) * q.2 ^ 6).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 4 Q q) ∧
    (∀ z t, evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      w0 z + u2 z * Real.cos (2 * t) + v2 z * Real.sin (2 * t) +
      u4 z * Real.cos (4 * t) + v4 z * Real.sin (4 * t) + Real.cos (6 * t)) := by
  dsimp only
  let cF : Fin 7 → ℂ → ℝ :=
    ![fun z => w0 z - u2 z + u4 z - 1,
      fun z => 2 * v2 z - 4 * v4 z,
      fun z => 3 * w0 z - u2 z - 5 * u4 z + 15,
      fun z => 4 * v2 z,
      fun z => 3 * w0 z + u2 z - 5 * u4 z - 15,
      fun z => 2 * v2 z + 4 * v4 z,
      fun z => w0 z + u2 z + u4 z + 1]
  let Q : Fin 5 → ℂ → ℝ :=
    ![fun z => w0 z - u2 z + u4 z,
      fun z => 2 * v2 z - 4 * v4 z,
      fun z => 2 * w0 z - 6 * u4 z,
      fun z => 2 * v2 z + 4 * v4 z,
      fun z => w0 z + u2 z + u4 z]
  have h1 : ∀ q, evalHomogMom 6 cF q = riemannFn 6 ![-1, 0, 15, 0, -15, 0, 1] Q q := fun ⟨z, p⟩ => by
    unfold riemannFn evalHomogMom
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cF, Q,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, Nat.reduceSub, pow_zero, mul_one, one_mul, zero_mul, add_zero]
    ring
  have h2 : ∀ q, evalHomogMom 6 cF q = ((1 : ℂ) * q.2 ^ 6).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 4 Q q := fun ⟨z, p⟩ => by
    rw [h1 (z, p)]
    unfold riemannFn evalHomogMom
    have hp6 : ((1 : ℂ) * p ^ 6).re = p.re ^ 6 - 15 * p.re ^ 4 * p.im ^ 2 + 15 * p.re ^ 2 * p.im ^ 4 - p.im ^ 6 := by
      rw [one_mul, show p ^ 6 = (p * p) * (p * p) * (p * p) by ring]
      simp only [Complex.mul_re, Complex.mul_im]; ring
    rw [hp6]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Q,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, Nat.reduceSub, pow_zero, mul_one, one_mul, zero_mul, add_zero]
    ring
  have h3 : ∀ z t, evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      w0 z + u2 z * Real.cos (2 * t) + v2 z * Real.sin (2 * t) +
      u4 z * Real.cos (4 * t) + v4 z * Real.sin (4 * t) + Real.cos (6 * t) := fun z t => by
    rw [h2]
    have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
    have hp6 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 6 = ⟨Real.cos (6 * t), Real.sin (6 * t)⟩ := by
      rw [hu, ← Complex.exp_nat_mul,
        show (6 : ℕ) * ((t : ℂ) * Complex.I) = ((6 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
    rw [hp6]
    have hc2 := Real.cos_sq_add_sin_sq t
    have hcos2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
    have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
    have hcos4 : Real.cos (4 * t) = Real.cos (2 * t) ^ 2 - Real.sin (2 * t) ^ 2 := by
      rw [show 4 * t = 2 * (2 * t) by ring]; exact Real.cos_two_mul' (2 * t)
    have hsin4 : Real.sin (4 * t) = 2 * Real.sin (2 * t) * Real.cos (2 * t) := by
      rw [show 4 * t = 2 * (2 * t) by ring]; exact Real.sin_two_mul (2 * t)
    simp only [evalHomogMom, Fin.sum_univ_succ, Fin.sum_univ_zero, Q,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, pow_zero, mul_one, one_mul, add_zero, hc2]
    rw [hcos4, hsin4, hcos2, hsin2]
    linear_combination (w0 z * (Real.cos t ^ 2 + Real.sin t ^ 2 + 1) + u2 z * (Real.cos t ^ 2 - Real.sin t ^ 2) +
      2 * v2 z * Real.sin t * Real.cos t) * hc2
  exact ⟨h1, h2, h3⟩

/-- Build `HodographInput 6 GammaHex` from `quasiperiodicity_n6_uniform` on `[-RboxHex, RboxHex]^6`. -/
private lemma sextic_mkHodographInput (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (S : (Fin 6 → ℂ) → (Fin 6 → ℂ))
    (hφ_close : max (weightedDiffNorm φA phi0HInfty) (weightedDiffNorm φB phi0HInfty) ≤
      6048 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm)
    (hS_sol : IsTSSolution (mkSys6 B hM.le gA gB hgA hgB hε0.le hεM) S)
    (hS_ax : ∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                              S (Pi.single 2 z) 2 = φA z ∧ S (Pi.single 3 z) 3 = φB z ∧
                              S (Pi.single 4 z) 4 = φB z ∧ S (Pi.single 5 z) 5 = φB z)
    (hS_qp : ∀ ξ ∈ stripD 6, ∀ i : Fin 6,
      S ![ξ 0 + (TA6 : ℂ), ξ 1, ξ 2 - (TA6 : ℂ), ξ 3 + (TB6 : ℂ), ξ 4 - 2 * (TB6 : ℂ), ξ 5 + (TB6 : ℂ)] i -
        S ξ i = (GammaHex.e1.re : ℂ) * Complex.cos (B.φNF i (eval6 gA gB ε ξ)) +
                (GammaHex.e1.im : ℂ) * Complex.sin (B.φNF i (eval6 gA gB ε ξ)) ∧
      S ![ξ 0 + (TA6 : ℂ), ξ 1 - (TA6 : ℂ), ξ 2, ξ 3 - (TB6 : ℂ), ξ 4 - (TB6 : ℂ), ξ 5 + 2 * (TB6 : ℂ)] i -
        S ξ i = (GammaHex.e2.re : ℂ) * Complex.cos (B.φNF i (eval6 gA gB ε ξ)) +
                (GammaHex.e2.im : ℂ) * Complex.sin (B.φNF i (eval6 gA gB ε ξ)))
    (hS_conj : ∀ ξ ∈ stripD 6, ∀ i : Fin 6,
      starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i)
    (hsmall_box : 3 * (5 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) * C0OfN6 B M * ε ≤ 1 / 2)
    {C_S K_η : ℝ}
    (hCS_eq : C_S = 2 * (Real.exp (alphaWeight * (RboxHex + 1 / 4)) *
      (6048 * A6Const * C0OfN6 B M * phi0HInfty.weightedNorm) +
      3 * (5 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) ^ 2 * C0OfN6 B M))
    (hKη_ge : 2 * max (B.Kφ * M * (2 * RboxHex + 2)) C_S ≤ K_η)
    (hη_lt : K_η * ε < Real.pi / 16)
    (hφd_sm : B.Mφ_der * (18 * M) * ε ≤ 1 / (8 * (6 : ℝ) * (RboxHex + 1)))
    (hSd_sm : 8 * C_S * ε ≤ 1 / (4 * (6 : ℝ))) :
    ∃ I : HodographInput 6 GammaHex,
      I.C0 = C0OfN6 B M ∧ I.ε = ε ∧ I.φ0 = phi0Base6 ∧
      I.φang = (fun i ξ => B.φNF i (eval6 gA gB ε ξ)) ∧ I.S = S ∧
      I.τ1 = ![TA6, 0, -TA6, TB6, -(2 * TB6), TB6] ∧
      I.τ2 = ![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6] ∧
      I.R_box = RboxHex ∧ I.η0 = K_η * ε := by
  have hC0_pos : 0 < C0OfN6 B M := C0OfN6_pos B hM.le
  have hR_pos : 0 < RboxHex := by unfold RboxHex; linarith [norm_nonneg GammaHex.e1, norm_nonneg GammaHex.e2]
  have hA6_nn : 0 ≤ A6Const := by unfold A6Const; positivity
  have hCS_nn : 0 ≤ C_S := by rw [hCS_eq]; have := phi0HInfty.weightedNorm_nonneg; positivity
  have hKη_nn : 0 ≤ K_η := le_trans (mul_nonneg (by norm_num) (le_trans hCS_nn (le_max_right _ _))) hKη_ge
  have hEv_maps : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval6_mem_closed B gA gB hgA hgB hε0.le hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hS_box : ∀ ξ ∈ complexBox 6 (RboxHex + 1 / 4) (3 / 8), ∀ m : Fin 6, ‖S ξ m - ξ m‖ ≤ C_S * ε := by
    rw [hCS_eq]
    have hKax_nn : 0 ≤ 6048 * A6Const * C0OfN6 B M * phi0HInfty.weightedNorm := by
      have := phi0HInfty.weightedNorm_nonneg; positivity
    let φax : Fin 6 → HInftyAlpha := ![φA, φA, φA, φB, φB, φB]
    have hax : ∀ m : Fin 6, ∀ z ∈ stripHalf, S (Pi.single m z) m = φax m z := fun m z hz => by
      fin_cases m <;> dsimp [φax]
      · exact (hS_ax z hz).1
      · exact (hS_ax z hz).2.1
      · exact (hS_ax z hz).2.2.1
      · exact (hS_ax z hz).2.2.2.1
      · exact (hS_ax z hz).2.2.2.2.1
      · exact (hS_ax z hz).2.2.2.2.2
    have hcl : ∀ m : Fin 6, weightedDiffNorm (φax m) phi0HInfty ≤
        (6048 * A6Const * C0OfN6 B M * phi0HInfty.weightedNorm) * ε := fun m => by
      fin_cases m <;> dsimp [φax]
      · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
    have hbd := ts_box_diff_id_bound (d := 6) (R := RboxHex + 1 / 4) (by omega) hC0_pos.le hε0.le (by linarith) hKax_nn
      hS_sol φax hax hcl (by norm_num; linarith only [hsmall_box])
    intro ξ hξ m
    exact (hbd ξ hξ m).trans (le_of_eq (by norm_num))
  have hS_der : ∀ i j : Fin 6, ∀ ξ : Fin 6 → ℝ, (∀ m, |ξ m| ≤ RboxHex) →
      ‖fderiv ℂ (fun η => S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤ 1 / (4 * (6 : ℝ)) := by
    intro i j ξ hξ
    have hF_holo : DifferentiableOn ℂ (fun η : Fin 6 → ℂ => S η i - η i) (stripD 6) :=
      (hS_sol.1 i).sub (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) i).differentiable.differentiableOn
    have hbox_mem : (fun m => (ξ m : ℂ)) ∈ complexBox 6 ((RboxHex + 1 / 4) - 1 / 4) (1 / 4) := fun m => by
      simp only [add_sub_cancel_right, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨hξ m, by norm_num⟩
    have h1 := holo_box_deriv_bound hF_holo (R := RboxHex + 1 / 4) (M_F := C_S * ε) (by linarith)
      (mul_nonneg hCS_nn hε0.le) (fun η hη => hS_box η hη i) _ hbox_mem j
    exact h1.trans (by linarith only [hSd_sm])
  have hscA := admissible_scaled_bounds gA hM.le hgA (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hscB := admissible_scaled_bounds gB hM.le hgB (s := Real.sqrt 3) (r := 1 / 10)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    (by have : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith)
  have hφ_der : ∀ i j : Fin 6, ∀ ξ : Fin 6 → ℝ, (∀ m, |ξ m| ≤ RboxHex) →
      ‖fderiv ℂ (fun η => B.φNF i (eval6 gA gB ε η)) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤
        1 / (8 * (6 : ℝ) * (RboxHex + 1)) := by
    intro i j ξ _
    have hξc : (fun m => (ξ m : ℂ)) ∈ stripD 6 := fun m => by show |((ξ m : ℂ)).im| < 1 / 2; simp
    have hfd := fderiv_comp_eval6 (B.φ_holo i) gA gB ε hξc (hEv_open _ hξc) j
    have hcd_le : ‖eval6CoordDeriv gA gB ε j (ξ j : ℂ)‖ ≤ 18 * M * ε := by
      by_cases hj : (j : ℕ) < 3
      · simp only [eval6CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε0.le]
        have h2 := hscA.2.2.2 (ξ j : ℂ) (hξc j); simp only [Complex.ofReal_one, one_mul] at h2
        have h2' : ‖deriv gA (ξ j : ℂ)‖ ≤ 18 * M := by linarith
        calc ε * ‖deriv gA (ξ j : ℂ)‖ ≤ ε * (18 * M) := mul_le_mul_of_nonneg_left h2' hε0.le
          _ = 18 * M * ε := by ring
      · simp only [eval6CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε0.le]
        have h2 := hscB.2.2.2 (ξ j : ℂ) (hξc j)
        have hs3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h2' : ‖deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ j : ℂ)‖ ≤ 18 * M := by nlinarith
        calc ε * ‖deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ j : ℂ)‖ ≤ ε * (18 * M) :=
              mul_le_mul_of_nonneg_left h2' hε0.le
          _ = 18 * M * ε := by ring
    rw [hfd, norm_mul]
    exact (mul_le_mul (B.φ_der_bound i j _ (hEv_maps _ hξc)) hcd_le (norm_nonneg _) B.hMφ_der_nonneg).trans
      (by linarith only [hφd_sm])
  have hφ_real : ∀ i, ∀ ξ : Fin 6 → ℝ, (B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ)))).im = 0 := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    let R : Fin 6 → ℝ := fun j => if (j : ℕ) < 3 then 1 + ε * (gA (ξ j)).re else 1 + ε * (gB (Real.sqrt 3 * ξ j)).re
    have hRc : eval6 gA gB ε (fun j => (ξ j : ℂ)) = fun j => (R j : ℂ) := by
      ext j; by_cases hj : (j : ℕ) < 3
      · have hgx : gA (ξ j : ℂ) = ((gA (ξ j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (ξ j)])
        dsimp only [eval6, R]; rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
      · have hgx : gB ((Real.sqrt 3 * ξ j : ℝ) : ℂ) = ((gB ((Real.sqrt 3 * ξ j : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 3 * ξ j))
        dsimp only [eval6, R]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
          show (Real.sqrt 3 : ℂ) * (ξ j : ℂ) = ((Real.sqrt 3 * ξ j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
    have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
      have h := hEv_maps _ hξc j; rw [hRc] at h
      have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
      linarith [B.hδ1_pos]
    rw [hRc]; exact ((B.real_eqs R hRbd).2.2.2.2.2.2.2.1 i).2
  have hS_real : ∀ i, ∀ ξ : Fin 6 → ℝ, (S (fun j => (ξ j : ℂ)) i).im = 0 := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    have hc := hS_conj (fun j => (ξ j : ℂ)) hξc i
    have hv : (fun k => starRingEnd ℂ ((ξ k : ℂ))) = fun k => (ξ k : ℂ) := by ext k; simp
    rw [hv] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him; linarith
  have hφ_base : ∀ i : Fin 6, B.φNF i (fun _ => 1) = (phi0Base6 i : ℂ) := by
    have h2cl : (fun _ : Fin 6 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun _ => by simp [B.hδ1_pos.le]
    have hfe := B.φ_eq_θ (fun _ => 1) h2cl
    intro i; fin_cases i <;> dsimp [phi0Base6]
    · rw [hfe.1, B.θ_base.1]; push_cast; ring
    · rw [hfe.2.1, B.θ_base.2.1]; push_cast; ring
    · rw [hfe.2.2.1, B.θ_base.2.2.1]; push_cast; ring
    · rw [hfe.2.2.2.1, B.θ_base.2.2.2.1]; push_cast; ring
    · rw [hfe.2.2.2.2.1, B.θ_base.2.2.2.2.1]; push_cast; ring
    · rw [hfe.2.2.2.2.2, B.θ_base.2.2.2.2.2]; push_cast; ring
  have hφ_close_r : ∀ i, ∀ ξ : Fin 6 → ℝ, |(B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ)))).re - phi0Base6 i| ≤
      K_η * ε / (2 * RboxHex + 2) := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    have h1 : ‖B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ))) - (phi0Base6 i : ℂ)‖ ≤ B.Kφ * (M * ε) := by
      rw [← hφ_base i]
      have hlip := B.φ_lip i _ (hEv_maps _ hξc) (fun _ => 1) (fun _ => by simp [B.hδ1_pos.le])
      have hdist : ‖eval6 gA gB ε (fun j => (ξ j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε0.le)]; intro j
        by_cases hj : (j : ℕ) < 3
        · simp only [Pi.sub_apply, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
          exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξ j : ℂ)).im| < 1; simp)) hε0.le).trans_eq (mul_comm _ _)
        · simp only [Pi.sub_apply, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 3 : ℂ) * (ξ j : ℂ)).im| < 1; simp)) hε0.le).trans_eq (mul_comm _ _)
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist B.hKφ_nonneg)
    have hre : |(B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ)))).re - phi0Base6 i| ≤
        ‖B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ))) - (phi0Base6 i : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ))) - (phi0Base6 i : ℂ))
    have hK : B.Kφ * M * (2 * RboxHex + 2) ≤ K_η / 2 := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_left (B.Kφ * M * (2 * RboxHex + 2)) C_S) (by norm_num)) hKη_ge
      linarith
    have hden : 0 < 2 * RboxHex + 2 := by linarith
    have hdiv : B.Kφ * (M * ε) ≤ K_η * ε / (2 * RboxHex + 2) := by rw [le_div_iff₀ hden]; nlinarith [hε0, hK]
    exact (hre.trans h1).trans hdiv
  have hS_close_r : ∀ i, ∀ ξ : Fin 6 → ℝ, (∀ j, |ξ j| ≤ RboxHex) →
      |(S (fun j => (ξ j : ℂ)) i).re - ξ i| ≤ K_η * ε / 2 := by
    intro i ξ hξ
    have hbox : (fun j => (ξ j : ℂ)) ∈ complexBox 6 (RboxHex + 1 / 4) (3 / 8) := fun j => by
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hξ j], by norm_num⟩
    have h1 := (Complex.abs_re_le_norm (S (fun j => (ξ j : ℂ)) i - (ξ i : ℂ))).trans (hS_box _ hbox i)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    have hK : C_S ≤ K_η / 2 := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_right (B.Kφ * M * (2 * RboxHex + 2)) C_S) (by norm_num)) hKη_ge
      linarith
    exact h1.trans (by nlinarith [hε0, hK])
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_cne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3_ne
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hper_gB : ∀ (z : ℂ) (k : ℤ), z ∈ stripOne → gB (z + (k : ℝ) * (2 * Real.pi)) = gB z := by
    intro z k hz
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have hzm : z + ((m : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
        show |(z + ((m : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
        have : (z + ((m : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by simp [Complex.add_im, Complex.mul_im]
        rw [this]; exact hz
      rw [show z + ((((m : ℤ) + 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) = (z + ((m : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
        gB.periodic _ hzm]; simpa using ih
    | pred m ih =>
      have hzm : z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
        show |(z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
        have : (z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by simp [Complex.add_im, Complex.mul_im]
        rw [this]; exact hz
      have hst := gB.periodic _ hzm
      rw [show (z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi =
        z + (((-(m : ℤ) : ℤ) : ℝ) : ℂ) * (2 * Real.pi) by push_cast; ring] at hst
      rw [← hst]; exact ih
  refine ⟨{
    hd := by omega
    C0 := C0OfN6 B M
    ε := ε
    hC0 := hC0_pos.le
    hε := hε0.le
    sys := mkSys6 B hM.le gA gB hgA hgB hε0.le hεM
    φ0 := phi0Base6
    φang := fun i ξ => B.φNF i (eval6 gA gB ε ξ)
    S := S
    τ1 := ![TA6, 0, -TA6, TB6, -(2 * TB6), TB6]
    τ2 := ![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6]
    R_box := RboxHex
    η0 := K_η * ε
    hη0_nn := mul_nonneg hKη_nn hε0.le
    hη0_lt := hη_lt
    hR_box := le_rfl
    φ_holo := fun i => (B.φ_holo i).comp (eval6_diff_on gA gB ε) hEv_open
    φ_real := hφ_real
    sin_ne := fun i j hij ξ hξ hz => by
      have hlo := B.sin_lower i j hij (eval6 gA gB ε ξ) (hEv_maps ξ hξ)
      rw [hz, norm_zero] at hlo; linarith
    Γ_eq := fun _ _ _ _ _ => rfl
    c_eq := fun _ _ _ _ _ => rfl
    S_sol := hS_sol
    S_real := hS_real
    τ1_flat := fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [phi0Base6, GammaHex, TA6, TB6, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
      · simp [Real.cos_zero, Real.sin_zero]
      · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
      · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
      · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      · rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_six, Real.sin_pi_div_six]; field_simp [hs3_ne]; ring_nf; rw [hs3_sq]; ring
      · rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
        field_simp [hs3_ne]; ring_nf; rw [hs3_sq]; ring
    τ2_flat := fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [phi0Base6, GammaHex, TA6, TB6, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
      · simp [Real.cos_zero, Real.sin_zero]
      · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
      · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
      · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      · rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_six, Real.sin_pi_div_six]; field_simp [hs3_ne]; ring_nf; rw [hs3_sq]; ring
      · rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
        field_simp [hs3_ne]; ring_nf; rw [hs3_sq]; ring
    φ_per1 := fun i ξ => by
      congr 1; ext j; dsimp only [eval6]; fin_cases j <;> dsimp [TA6, TB6]
      · congr 2; push_cast; exact gA.periodic (ξ 0 : ℂ) (by show |((ξ 0 : ℂ)).im| < 1; simp)
      · simp
      · congr 2
        have h := gA.periodic ((ξ 2 : ℂ) - 2 * Real.pi) (by show |((ξ 2 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ 3 + 2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ 3 : ℂ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ 1 (by show |((Real.sqrt 3 : ℂ) * (ξ 3 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ 4 + -(2 * (2 * Real.pi / Real.sqrt 3)) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ 4 : ℂ) + ((-2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ (-2) (by show |((Real.sqrt 3 : ℂ) * (ξ 4 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ 5 + 2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ 5 : ℂ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ 1 (by show |((Real.sqrt 3 : ℂ) * (ξ 5 : ℂ)).im| < 1; simp)
    φ_per2 := fun i ξ => by
      congr 1; ext j; dsimp only [eval6]; fin_cases j <;> dsimp [TA6, TB6]
      · congr 2; push_cast; exact gA.periodic (ξ 0 : ℂ) (by show |((ξ 0 : ℂ)).im| < 1; simp)
      · congr 2
        have h := gA.periodic ((ξ 1 : ℂ) - 2 * Real.pi) (by show |((ξ 1 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
      · simp
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ 3 + -(2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ 3 : ℂ) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ (-1) (by show |((Real.sqrt 3 : ℂ) * (ξ 3 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ 4 + -(2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ 4 : ℂ) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ (-1) (by show |((Real.sqrt 3 : ℂ) * (ξ 4 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ 5 + 2 * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ 5 : ℂ) + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ 2 (by show |((Real.sqrt 3 : ℂ) * (ξ 5 : ℂ)).im| < 1; simp)
    S_qp1 := fun i ξ => by
      have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
      have hq := (hS_qp _ hξc i).1
      have hv : (![(ξ 0 : ℂ) + (TA6 : ℂ), (ξ 1 : ℂ), (ξ 2 : ℂ) - (TA6 : ℂ), (ξ 3 : ℂ) + (TB6 : ℂ),
          (ξ 4 : ℂ) - 2 * (TB6 : ℂ), (ξ 5 : ℂ) + (TB6 : ℂ)] : Fin 6 → ℂ) =
          fun j => ((ξ j + (![TA6, 0, -TA6, TB6, -(2 * TB6), TB6] : Fin 6 → ℝ) j : ℝ) : ℂ) := by
        ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hv] at hq
      have hφc : B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ))) = ((B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hφ_real i ξ])
      have hre := congrArg Complex.re hq
      rw [hφc, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      exact hre
    S_qp2 := fun i ξ => by
      have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
      have hq := (hS_qp _ hξc i).2
      have hv : (![(ξ 0 : ℂ) + (TA6 : ℂ), (ξ 1 : ℂ) - (TA6 : ℂ), (ξ 2 : ℂ), (ξ 3 : ℂ) - (TB6 : ℂ),
          (ξ 4 : ℂ) - (TB6 : ℂ), (ξ 5 : ℂ) + 2 * (TB6 : ℂ)] : Fin 6 → ℂ) =
          fun j => ((ξ j + (![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6] : Fin 6 → ℝ) j : ℝ) : ℂ) := by
        ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hv] at hq
      have hφc : B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ))) = ((B.φNF i (eval6 gA gB ε (fun j => (ξ j : ℂ)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hφ_real i ξ])
      have hre := congrArg Complex.re hq
      rw [hφc, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      exact hre
    φ_close := hφ_close_r
    S_close := hS_close_r
    φ_der_small := hφ_der
    S_der_small := hS_der
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- Given a recovered `n = 6` hodograph map `ξ` from `real_hodograph_recovery`, build
`(Λ, cF, θ)` and prove `D_6`-invariance, `IsFirstIntegral`, `FunctionallyIndependentOnEnergy`,
and `IsMorseBottCriticalCircles ... 24` (for Morse--Bott profiles). -/
private lemma sextic_from_hodograph (B : Psi6BaseData) {M : ℝ} (_hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε * M ≤ B.δ1)
    (I : HodographInput 6 GammaHex)
    (hI_φ0 : I.φ0 = phi0Base6)
    (hI_φang : I.φang = fun i ξ => B.φNF i (eval6 gA gB ε ξ))
    (hI_τ1 : I.τ1 = ![TA6, 0, -TA6, TB6, -(2 * TB6), TB6])
    (hI_τ2 : I.τ2 = ![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6])
    (hS_sym : ∀ ξ ∈ stripD 6, ∀ i : Fin 6,
      I.S (fun k => -ξ k) i = -I.S ξ i ∧
      I.S (fun k => ξ (permC3.symm k)) (permC3 i) = I.S ξ i ∧
      (sSy6 i : ℂ) * I.S (fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)) (permSy6 i) = I.S ξ i)
    (ξ : ℂ → Fin 6 → ℝ)
    (hξ_an : AnalyticOnNhd ℝ ξ Set.univ)
    (hξ_close : ∀ z i, |ξ z i - flatProj I.φ0 z i| ≤ 2 * I.η0)
    (hξ_res : ∀ z i, hodoRes I z (ξ z) i = 0)
    (hξ_uniq : ∀ z, ∀ η ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4),
      (∀ i, hodoRes I z η i = 0) → η = ξ z)
    (hξ_eq1 : ∀ z, ξ (z + GammaHex.e1) = fun i => ξ z i + I.τ1 i)
    (hξ_eq2 : ∀ z, ξ (z + GammaHex.e2) = fun i => ξ z i + I.τ2 i)
    (hξ_RIn : ∀ z i, Real.sin (I.φang i (fun j => (ξ z j : ℂ))).re * partialX (fun w => ξ w i) z -
      Real.cos (I.φang i (fun j => (ξ z j : ℂ))).re * partialY (fun w => ξ w i) z = 0)
    (hξ_diag : ∀ z i (v : ℂ), ∃ d_i : ℝ, |d_i + 1| ≤ 1 / 2 ∧
      (v.re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
        v.im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) +
        d_i * fderiv ℝ (fun w => ξ w i) z v = 0)
    (huv_small : ∀ z : ℂ,
      ‖B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ + ‖B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ +
      ‖B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ + ‖B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ < 1 / 2) :
    let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let w0fun : ℂ → ℝ := fun z => (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let u2fun : ℂ → ℝ := fun z => (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let v2fun : ℂ → ℝ := fun z => (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let u4fun : ℂ → ℝ := fun z => (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let v4fun : ℂ → ℝ := fun z => (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let cF : Fin 7 → ℂ → ℝ :=
      ![fun z => w0fun z - u2fun z + u4fun z - 1,
        fun z => 2 * v2fun z - 4 * v4fun z,
        fun z => 3 * w0fun z - u2fun z - 5 * u4fun z + 15,
        fun z => 4 * v2fun z,
        fun z => 3 * w0fun z + u2fun z - 5 * u4fun z - 15,
        fun z => 2 * v2fun z + 4 * v4fun z,
        fun z => w0fun z + u2fun z + u4fun z + 1]
    let θ : Fin 6 → ℂ → ℝ := fun i z => (B.θNF i (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
    AnalyticOnNhd ℝ Λfun Set.univ ∧
    (∀ z, 1 / 2 < Λfun z) ∧
    IsLatticePeriodic GammaHex Λfun ∧
    IsD6Invariant Λfun ∧
    (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
    (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaHex (θ i)) ∧
    (∀ (z : ℂ) (i : Fin 6),
      let g6z : ℝ → ℝ := fun t => evalHomogMom 6 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if (i : ℕ) < 3 then -1 else 1
      let target : ℝ := if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re
      deriv g6z (θ i z) = 0 ∧ sgn * g6z (θ i z) = target) ∧
    IsFirstIntegral Λfun (evalHomogMom 6 cF) ∧
    (∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 6 cF) E) ∧
    ((∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
     (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
      ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λfun (evalHomogMom 6 cF) E 24) := by
  dsimp only
  let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let w0fun : ℂ → ℝ := fun z => (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let u2fun : ℂ → ℝ := fun z => (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let v2fun : ℂ → ℝ := fun z => (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let u4fun : ℂ → ℝ := fun z => (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let v4fun : ℂ → ℝ := fun z => (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let cF : Fin 7 → ℂ → ℝ :=
    ![fun z => w0fun z - u2fun z + u4fun z - 1,
      fun z => 2 * v2fun z - 4 * v4fun z,
      fun z => 3 * w0fun z - u2fun z - 5 * u4fun z + 15,
      fun z => 4 * v2fun z,
      fun z => 3 * w0fun z + u2fun z - 5 * u4fun z - 15,
      fun z => 2 * v2fun z + 4 * v4fun z,
      fun z => w0fun z + u2fun z + u4fun z + 1]
  let θ : Fin 6 → ℂ → ℝ := fun i z => (B.θNF i (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0.le hεM hζ
  have hEv_open : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ζ hζ)
  have hreal_an : ∀ (H : (Fin 6 → ℂ) → ℂ),
      DifferentiableOn ℂ H (complexPolydisk (fun _ => 1) B.δ0) →
      (∀ R : Fin 6 → ℝ, (∀ j, |R j - 1| ≤ 2 * B.δ1) → (H (fun j => (R j : ℂ))).im = 0) →
      AnalyticOnNhd ℝ (fun z : ℂ => (H (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re) Set.univ := by
    intro H hH hH_real
    have hcomp : DifferentiableOn ℂ (fun ζ => H (eval6 gA gB ε ζ)) (stripD 6) :=
      hH.comp (eval6_diff_on gA gB ε) hEv_open
    have hreal : ∀ η : Fin 6 → ℝ, (H (eval6 gA gB ε (fun j => (η j : ℂ)))).im = 0 := fun η => by
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 6 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      let R : Fin 6 → ℝ := fun j => if (j : ℕ) < 3 then 1 + ε * (gA (η j)).re else 1 + ε * (gB (Real.sqrt 3 * η j)).re
      have hRc : eval6 gA gB ε (fun j => (η j : ℂ)) = fun j => (R j : ℂ) := by
        ext j; by_cases hj : (j : ℕ) < 3
        · have hgx : gA (η j : ℂ) = ((gA (η j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (η j)])
          dsimp only [eval6, R]; rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
        · have hgx : gB ((Real.sqrt 3 * η j : ℝ) : ℂ) = ((gB ((Real.sqrt 3 * η j : ℝ) : ℂ)).re : ℂ) :=
            Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 3 * η j))
          dsimp only [eval6, R]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
            show (Real.sqrt 3 : ℂ) * (η j : ℂ) = ((Real.sqrt 3 * η j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
      have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
        have h := hEv_maps _ hηc j; rw [hRc] at h
        have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
        linarith [B.hδ1_pos]
      rw [hRc]; exact hH_real R hRbd
    have han_R := (analyticOnNhd_re_of_holo_stripD hcomp hreal).1
    intro z _; exact (han_R (ξ z) (Set.mem_univ _)).comp (hξ_an z (Set.mem_univ _))
  -- Periodicity of `z ↦ eval6 gA gB ε (ξ z)` under `GammaHex`
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_cne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast hs3_ne
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hper_gB : ∀ (z : ℂ) (k : ℤ), z ∈ stripOne → gB (z + (k : ℝ) * (2 * Real.pi)) = gB z := by
    intro z k hz
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have hzm : z + ((m : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
        show |(z + ((m : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
        have : (z + ((m : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by simp [Complex.add_im, Complex.mul_im]
        rw [this]; exact hz
      rw [show z + ((((m : ℤ) + 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) = (z + ((m : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
        gB.periodic _ hzm]; simpa using ih
    | pred m ih =>
      have hzm : z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
        show |(z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
        have : (z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by simp [Complex.add_im, Complex.mul_im]
        rw [this]; exact hz
      have hst := gB.periodic _ hzm
      rw [show (z + (((-(m : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi =
        z + (((-(m : ℤ) : ℤ) : ℝ) : ℂ) * (2 * Real.pi) by push_cast; ring] at hst
      rw [← hst]; exact ih
  have hEv_per : IsLatticePeriodic GammaHex (fun z => eval6 gA gB ε (fun j => (ξ z j : ℂ))) := by
    have hstep1 : ∀ z, eval6 gA gB ε (fun j => (ξ (z + GammaHex.e1) j : ℂ)) = eval6 gA gB ε (fun j => (ξ z j : ℂ)) := fun z => by
      rw [hξ_eq1, hI_τ1]; ext j; dsimp only [eval6]; fin_cases j <;> dsimp [TA6, TB6]
      · congr 2; push_cast; exact gA.periodic (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      · simp
      · congr 2
        have h := gA.periodic ((ξ z 2 : ℂ) - 2 * Real.pi) (by show |((ξ z 2 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ z 3 + 2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ 1 (by show |((Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ z 4 + -(2 * (2 * Real.pi / Real.sqrt 3)) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ) + ((-2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ (-2) (by show |((Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ z 5 + 2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ) + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ 1 (by show |((Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ)).im| < 1; simp)
    have hstep2 : ∀ z, eval6 gA gB ε (fun j => (ξ (z + GammaHex.e2) j : ℂ)) = eval6 gA gB ε (fun j => (ξ z j : ℂ)) := fun z => by
      rw [hξ_eq2, hI_τ2]; ext j; dsimp only [eval6]; fin_cases j <;> dsimp [TA6, TB6]
      · congr 2; push_cast; exact gA.periodic (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      · congr 2
        have h := gA.periodic ((ξ z 1 : ℂ) - 2 * Real.pi) (by show |((ξ z 1 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
      · simp
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ z 3 + -(2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ (-1) (by show |((Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ z 4 + -(2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ) + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ (-1) (by show |((Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 3 : ℂ) * ((ξ z 5 + 2 * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) =
            (Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ) + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hs3_cne]]
        exact hper_gB _ 2 (by show |((Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ)).im| < 1; simp)
    have h1 : ∀ (k : ℤ) (z : ℂ), eval6 gA gB ε (fun j => (ξ (z + (k : ℝ) • GammaHex.e1) j : ℂ)) = eval6 gA gB ε (fun j => (ξ z j : ℂ)) := by
      intro k; induction k using Int.induction_on with
      | zero => intro z; simp
      | succ m ih =>
        intro z; have ihm := ih z; rw [Int.cast_natCast] at ihm
        rw [show z + (((m : ℤ) + 1 : ℤ) : ℝ) • GammaHex.e1 = (z + (m : ℝ) • GammaHex.e1) + GammaHex.e1 by
          push_cast; rw [add_smul, one_smul, add_assoc], hstep1, ihm]
      | pred m ih =>
        intro z; have h := hstep1 (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaHex.e1)
        rw [show (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaHex.e1) + GammaHex.e1 = z + ((-(m : ℤ) : ℤ) : ℝ) • GammaHex.e1 by
          push_cast; rw [sub_smul, one_smul]; abel] at h
        rw [← h]; exact ih z
    have h2 : ∀ (k : ℤ) (z : ℂ), eval6 gA gB ε (fun j => (ξ (z + (k : ℝ) • GammaHex.e2) j : ℂ)) = eval6 gA gB ε (fun j => (ξ z j : ℂ)) := by
      intro k; induction k using Int.induction_on with
      | zero => intro z; simp
      | succ m ih =>
        intro z; have ihm := ih z; rw [Int.cast_natCast] at ihm
        rw [show z + (((m : ℤ) + 1 : ℤ) : ℝ) • GammaHex.e2 = (z + (m : ℝ) • GammaHex.e2) + GammaHex.e2 by
          push_cast; rw [add_smul, one_smul, add_assoc], hstep2, ihm]
      | pred m ih =>
        intro z; have h := hstep2 (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaHex.e2)
        rw [show (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaHex.e2) + GammaHex.e2 = z + ((-(m : ℤ) : ℤ) : ℝ) • GammaHex.e2 by
          push_cast; rw [sub_smul, one_smul]; abel] at h
        rw [← h]; exact ih z
    intro z m n; exact (h2 n (z + (m : ℝ) • GammaHex.e1)).trans (h1 m z)
  have hΛ_an : AnalyticOnNhd ℝ Λfun Set.univ := hreal_an B.ΛNF B.Λ_holo (fun R hR => (B.real_eqs R hR).2.2.2.2.2.1)
  have hw0_an : AnalyticOnNhd ℝ w0fun Set.univ := hreal_an B.w0NF B.w0_holo (fun R hR => (B.real_eqs R hR).1)
  have hu2_an : AnalyticOnNhd ℝ u2fun Set.univ := hreal_an B.u2NF B.u2_holo (fun R hR => (B.real_eqs R hR).2.1)
  have hv2_an : AnalyticOnNhd ℝ v2fun Set.univ := hreal_an B.v2NF B.v2_holo (fun R hR => (B.real_eqs R hR).2.2.1)
  have hu4_an : AnalyticOnNhd ℝ u4fun Set.univ := hreal_an B.u4NF B.u4_holo (fun R hR => (B.real_eqs R hR).2.2.2.1)
  have hv4_an : AnalyticOnNhd ℝ v4fun Set.univ := hreal_an B.v4NF B.v4_holo (fun R hR => (B.real_eqs R hR).2.2.2.2.1)
  have hθ_an : ∀ i, AnalyticOnNhd ℝ (θ i) Set.univ := fun i =>
    hreal_an (B.θNF i) (B.θ_holo i) (fun R hR => ((B.real_eqs R hR).2.2.2.2.2.2.2.1 i).1)
  have hΛ_per : IsLatticePeriodic GammaHex Λfun := fun z m n => congrArg (fun R => (B.ΛNF R).re) (hEv_per z m n)
  have hw0_per : IsLatticePeriodic GammaHex w0fun := fun z m n => congrArg (fun R => (B.w0NF R).re) (hEv_per z m n)
  have hu2_per : IsLatticePeriodic GammaHex u2fun := fun z m n => congrArg (fun R => (B.u2NF R).re) (hEv_per z m n)
  have hv2_per : IsLatticePeriodic GammaHex v2fun := fun z m n => congrArg (fun R => (B.v2NF R).re) (hEv_per z m n)
  have hu4_per : IsLatticePeriodic GammaHex u4fun := fun z m n => congrArg (fun R => (B.u4NF R).re) (hEv_per z m n)
  have hv4_per : IsLatticePeriodic GammaHex v4fun := fun z m n => congrArg (fun R => (B.v4NF R).re) (hEv_per z m n)
  have hθ_per : ∀ i, IsLatticePeriodic GammaHex (θ i) := fun i z m n => congrArg (fun R => (B.θNF i R).re) (hEv_per z m n)
  have hcF_ok : ∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j) := fun j => by
    fin_cases j <;> dsimp [cF]
    · exact ⟨fun z _ => (((hw0_an z (Set.mem_univ _)).sub (hu2_an z (Set.mem_univ _))).add (hu4_an z (Set.mem_univ _))).sub analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n, hu2_per z m n, hu4_per z m n]⟩
    · exact ⟨fun z _ => (analyticAt_const.mul (hv2_an z (Set.mem_univ _))).sub (analyticAt_const.mul (hv4_an z (Set.mem_univ _))),
        fun z m n => by dsimp only; rw [hv2_per z m n, hv4_per z m n]⟩
    · exact ⟨fun z _ => (((analyticAt_const.mul (hw0_an z (Set.mem_univ _))).sub (hu2_an z (Set.mem_univ _))).sub
          (analyticAt_const.mul (hu4_an z (Set.mem_univ _)))).add analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n, hu2_per z m n, hu4_per z m n]⟩
    · exact ⟨fun z _ => analyticAt_const.mul (hv2_an z (Set.mem_univ _)), fun z m n => by dsimp only; rw [hv2_per z m n]⟩
    · exact ⟨fun z _ => (((analyticAt_const.mul (hw0_an z (Set.mem_univ _))).add (hu2_an z (Set.mem_univ _))).sub
          (analyticAt_const.mul (hu4_an z (Set.mem_univ _)))).sub analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n, hu2_per z m n, hu4_per z m n]⟩
    · exact ⟨fun z _ => (analyticAt_const.mul (hv2_an z (Set.mem_univ _))).add (analyticAt_const.mul (hv4_an z (Set.mem_univ _))),
        fun z m n => by dsimp only; rw [hv2_per z m n, hv4_per z m n]⟩
    · exact ⟨fun z _ => (((hw0_an z (Set.mem_univ _)).add (hu2_an z (Set.mem_univ _))).add (hu4_an z (Set.mem_univ _))).add analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n, hu2_per z m n, hu4_per z m n]⟩
  have hRz : ∀ z : ℂ,
      let R : Fin 6 → ℝ := fun j => if (j : ℕ) < 3 then 1 + ε * (gA (ξ z j)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z j)).re
      eval6 gA gB ε (fun j => (ξ z j : ℂ)) = (fun j => (R j : ℂ)) ∧ (∀ j, |R j - 1| ≤ 2 * B.δ1) := by
    intro z
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    let R : Fin 6 → ℝ := fun j => if (j : ℕ) < 3 then 1 + ε * (gA (ξ z j)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z j)).re
    have hRc : eval6 gA gB ε (fun j => (ξ z j : ℂ)) = fun j => (R j : ℂ) := by
      ext j; by_cases hj : (j : ℕ) < 3
      · have hgx : gA (ξ z j : ℂ) = ((gA (ξ z j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (ξ z j)])
        dsimp only [eval6, R]; rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
      · have hgx : gB ((Real.sqrt 3 * ξ z j : ℝ) : ℂ) = ((gB ((Real.sqrt 3 * ξ z j : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 3 * ξ z j))
        dsimp only [eval6, R]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
          show (Real.sqrt 3 : ℂ) * (ξ z j : ℂ) = ((Real.sqrt 3 * ξ z j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
    refine ⟨hRc, fun j => ?_⟩
    have h := hEv_maps _ hξc j; rw [hRc] at h
    have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
    linarith [B.hδ1_pos]
  have hΛ_gt : ∀ z, 1 / 2 < Λfun z := fun z => by
    dsimp only [Λfun]; rw [(hRz z).1]; exact (B.real_eqs _ (hRz z).2).2.2.2.2.2.2.1
  have hΛ_pos : ∀ z, 0 < Λfun z := fun z => lt_trans (by norm_num) (hΛ_gt z)
  -- `D_6`-invariance of `Λfun` (`rot120`, `reflY`, `-z` → `reflX`) via hodograph uniqueness
  have hD6 : IsD6Invariant Λfun := by
    have hneg_ξ : ∀ z, ξ (-z) = fun i => -ξ z i := by
      intro z
      let η : Fin 6 → ℝ := fun i => -ξ z i
      have hEv_neg : eval6 gA gB ε (fun j => (η j : ℂ)) = eval6 gA gB ε (fun j => (ξ z j : ℂ)) := by
        ext j; by_cases hj : (j : ℕ) < 3
        · simp only [eval6, η, ite_eq_left_iff.mpr (fun h => absurd hj h)]
          congr 2; simpa using gA.even (ξ z j : ℂ) (by show |((ξ z j : ℂ)).im| < 1; simp)
        · simp only [eval6, η, ite_eq_right_iff.mpr (fun h => absurd h hj)]
          congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z j : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z j : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z j : ℂ)).im| < 1; simp)
      have hη_res : ∀ i, hodoRes I (-z) η i = 0 := fun i => by
        unfold hodoRes
        have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
        have hS := (hS_sym _ hξc i).1
        have hSre : (I.S (fun j => (η j : ℂ)) i).re = -(I.S (fun j => (ξ z j : ℂ)) i).re := by
          have hv : (fun j => (η j : ℂ)) = fun j => -((ξ z j : ℂ)) := by ext j; simp [η]
          rw [hv, hS]; simp
        have hφ : I.φang i (fun j => (η j : ℂ)) = I.φang i (fun j => (ξ z j : ℂ)) := by rw [hI_φang]; dsimp only; rw [hEv_neg]
        rw [hφ, hSre, Complex.neg_re, Complex.neg_im]; have hr0 := hξ_res z i; unfold hodoRes at hr0; linarith
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (-z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        have hf : flatProj I.φ0 (-z) i = -flatProj I.φ0 z i := by unfold flatProj; simp; ring
        rw [hf, show η i - -flatProj I.φ0 z i = -(ξ z i - flatProj I.φ0 z i) by dsimp only [η]; ring, abs_neg]
        linarith [hξ_close z i, I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (-z) η hη_ball hη_res).symm
    have hΛ_neg : ∀ z, Λfun (-z) = Λfun z := fun z => by
      dsimp only [Λfun]; rw [hneg_ξ z]; congr 2; ext j; by_cases hj : (j : ℕ) < 3
      · simp only [eval6, ite_eq_left_iff.mpr (fun h => absurd hj h)]
        congr 2; simpa using gA.even (ξ z j : ℂ) (by show |((ξ z j : ℂ)).im| < 1; simp)
      · simp only [eval6, ite_eq_right_iff.mpr (fun h => absurd h hj)]
        congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z j : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z j : ℂ)) by push_cast; ring]
        exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z j : ℂ)).im| < 1; simp)
    -- `C_3` action on `B.φNF`
    let αC3 : Fin 6 → ℝ := ![4 * Real.pi / 3, -(2 * Real.pi / 3), -(2 * Real.pi / 3),
      -(2 * Real.pi / 3), -(2 * Real.pi / 3), 4 * Real.pi / 3]
    have hφ_C3 : ∀ i : Fin 6, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
        (B.φNF (permC3 i) ![R 1, R 2, R 0, R 4, R 5, R 3]).re = (B.φNF i R).re + αC3 i := by
      intro i R hR
      let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
      let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
      have hR_C : R_C ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
        fin_cases j <;> dsimp [R_C]; exact hR 1; exact hR 2; exact hR 0; exact hR 4; exact hR 5; exact hR 3
      have hR_2 : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR j).trans (by linarith [B.hδ1_pos])
      have hRC_2 : R_C ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR_C j).trans (by linarith [B.hδ1_pos])
      have hφR := B.φ_eq_θ R hR_2; have hφRC := B.φ_eq_θ R_C hRC_2
      have hdR := B.D6_sym R hR; have hdRC := B.D6_sym R_C hR_C
      have hRCC : (![R_C 1, R_C 2, R_C 0, R_C 4, R_C 5, R_C 3] : Fin 6 → ℂ) = R_C2 := by ext j; fin_cases j <;> rfl
      have hRCC2 : (![R_C 2, R_C 0, R_C 1, R_C 5, R_C 3, R_C 4] : Fin 6 → ℂ) = R := by ext j; fin_cases j <;> rfl
      have hEq : B.φNF (permC3 i) R_C = B.φNF i R + (αC3 i : ℂ) := by
        fin_cases i <;> dsimp [permC3, αC3]
        · have h1 := hdRC.2.2.2.1; rw [hRCC2] at h1; rw [hφRC.2.2.1, hφR.1, h1]; push_cast; ring
        · have h1 := hdR.2.2.1; rw [hφRC.1, hφR.2.1, h1]; push_cast; ring
        · have h1 := hdRC.2.2.1; rw [hRCC] at h1; have h2 := hdR.2.2.2.1; rw [hφRC.2.1, hφR.2.2.1, h1, h2]; push_cast; ring
        · have h1 := hdRC.2.2.2.2.2.1; rw [hRCC2] at h1; rw [hφRC.2.2.2.2.2, hφR.2.2.2.1, h1]; push_cast; ring
        · have h1 := hdR.2.2.2.2.1; rw [hφRC.2.2.2.1, hφR.2.2.2.2.1, h1]; push_cast; ring
        · have h1 := hdRC.2.2.2.2.1; rw [hRCC] at h1; have h2 := hdR.2.2.2.2.2.1; rw [hφRC.2.2.2.2.1, hφR.2.2.2.2.2, h1, h2]; push_cast; ring
      simpa using congrArg Complex.re hEq
    have hrot_trig : ∀ (w : ℂ) (α : ℝ),
        (rot120 w).re * Real.cos (α + 2 * Real.pi / 3) + (rot120 w).im * Real.sin (α + 2 * Real.pi / 3) =
          w.re * Real.cos α + w.im * Real.sin α := fun w α => by
      have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [Real.cos_add, Real.sin_add, hc, hs]
      simp only [rot120, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hs3_sq]; ring
    have hrot_ξ : ∀ z, ξ (rot120 z) = fun k => ξ z (permC3 k) := by
      intro z
      let η : Fin 6 → ℝ := fun k => ξ z (permC3 k)
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 6 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      let R := eval6 gA gB ε (fun j => (ξ z j : ℂ))
      let Rη := eval6 gA gB ε (fun j => (η j : ℂ))
      have hRη_eq : (![Rη 1, Rη 2, Rη 0, Rη 4, Rη 5, Rη 3] : Fin 6 → ℂ) = R := by
        ext j; fin_cases j <;> rfl
      have hη_res : ∀ i, hodoRes I (rot120 z) η i = 0 := by
        intro i; unfold hodoRes
        have hS_eq : I.S (fun k => (η k : ℂ)) i = I.S (fun k => (ξ z k : ℂ)) (permC3 i) := by
          have hs := (hS_sym (fun k => (η k : ℂ)) hηc i).2.1
          have hv : (fun k => (η (permC3.symm k) : ℂ)) = fun k => (ξ z k : ℂ) := by ext k; fin_cases k <;> rfl
          rw [hv] at hs; exact hs.symm
        have hφ_eq : (I.φang i (fun k => (η k : ℂ))).re = (I.φang (permC3 i) (fun k => (ξ z k : ℂ))).re - αC3 i := by
          rw [hI_φang]; dsimp only
          have h := hφ_C3 i Rη (hEv_maps _ hηc); rw [hRη_eq] at h; linarith
        rw [hS_eq, hφ_eq]
        have hcs : Real.cos ((I.φang (permC3 i) (fun k => (ξ z k : ℂ))).re - αC3 i) =
            Real.cos ((I.φang (permC3 i) (fun k => (ξ z k : ℂ))).re + 2 * Real.pi / 3) ∧
            Real.sin ((I.φang (permC3 i) (fun k => (ξ z k : ℂ))).re - αC3 i) =
            Real.sin ((I.φang (permC3 i) (fun k => (ξ z k : ℂ))).re + 2 * Real.pi / 3) := by
          fin_cases i <;> dsimp [αC3]
          · rw [show (I.φang (permC3 0) _).re - 4 * Real.pi / 3 = ((I.φang (permC3 0) _).re + 2 * Real.pi / 3) - 2 * Real.pi by ring,
              Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact ⟨rfl, rfl⟩
          · exact ⟨by ring_nf, by ring_nf⟩
          · exact ⟨by ring_nf, by ring_nf⟩
          · exact ⟨by ring_nf, by ring_nf⟩
          · exact ⟨by ring_nf, by ring_nf⟩
          · rw [show (I.φang (permC3 5) _).re - 4 * Real.pi / 3 = ((I.φang (permC3 5) _).re + 2 * Real.pi / 3) - 2 * Real.pi by ring,
              Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact ⟨rfl, rfl⟩
        rw [hcs.1, hcs.2, hrot_trig]
        exact hξ_res z (permC3 i)
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (rot120 z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        have hfl : flatProj I.φ0 (rot120 z) i = flatProj I.φ0 z (permC3 i) := by
          rw [hI_φ0]; unfold flatProj
          have hφj : phi0Base6 i = phi0Base6 (permC3 i) + 2 * Real.pi / 3 -
              (if i = 0 ∨ i = 5 then 2 * Real.pi else 0) := by
            fin_cases i <;> simp [permC3, phi0Base6] <;> ring
          rw [hφj]
          by_cases hi : i = 0 ∨ i = 5
          · simp only [hi, ↓reduceIte, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact hrot_trig z (phi0Base6 (permC3 i))
          · simp only [hi, ↓reduceIte, sub_zero]; exact hrot_trig z (phi0Base6 (permC3 i))
        rw [hfl]; dsimp only [η]; linarith [hξ_close z (permC3 i), I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (rot120 z) η hη_ball hη_res).symm
    -- `S_y` reflection on `ξ`
    let αSy6 : Fin 6 → ℝ := ![0, 2 * Real.pi, 2 * Real.pi, Real.pi, Real.pi, Real.pi]
    have hφ_Sy : ∀ i : Fin 6, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
        (B.φNF (permSy6 i) ![R 0, R 2, R 1, R 3, R 5, R 4]).re = -(B.φNF i R).re + αSy6 i := by
      intro i R hR
      let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
      let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
      let R_Sy : Fin 6 → ℂ := ![R 0, R 2, R 1, R 3, R 5, R 4]
      have hR_C : R_C ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
        fin_cases j <;> dsimp [R_C]; exact hR 1; exact hR 2; exact hR 0; exact hR 4; exact hR 5; exact hR 3
      have hR_C2 : R_C2 ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
        fin_cases j <;> dsimp [R_C2]; exact hR 2; exact hR 0; exact hR 1; exact hR 5; exact hR 3; exact hR 4
      have hR_Sy : R_Sy ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
        fin_cases j <;> dsimp [R_Sy]; exact hR 0; exact hR 2; exact hR 1; exact hR 3; exact hR 5; exact hR 4
      have hRSy_C : (![R_Sy 1, R_Sy 2, R_Sy 0, R_Sy 4, R_Sy 5, R_Sy 3] : Fin 6 → ℂ) =
          ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] := by ext j; fin_cases j <;> rfl
      have hRSy_C2 : (![R_Sy 2, R_Sy 0, R_Sy 1, R_Sy 5, R_Sy 3, R_Sy 4] : Fin 6 → ℂ) =
          ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] := by ext j; fin_cases j <;> rfl
      have h2 := fun (X : Fin 6 → ℂ) (hX : X ∈ closedComplexPolydisk (fun _ => 1) B.δ1) =>
        B.φ_eq_θ X (fun j => (hX j).trans (by linarith [B.hδ1_pos]))
      have hdR := B.D6_sym R hR; have hdRC := B.D6_sym R_C hR_C
      have hdRC2 := B.D6_sym R_C2 hR_C2; have hdRSy := B.D6_sym R_Sy hR_Sy
      have hφR := h2 R hR; have hφRC := h2 R_C hR_C; have hφRC2 := h2 R_C2 hR_C2; have hφRSy := h2 R_Sy hR_Sy
      have hEq : B.φNF (permSy6 i) R_Sy = -B.φNF i R + (αSy6 i : ℂ) := by
        fin_cases i <;> dsimp [permSy6, αSy6]
        · rw [hdR.2.2.2.2.2.2.1]; ring
        · have hA : B.φNF 2 R_Sy = B.φNF 0 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] + (4 * Real.pi / 3 : ℂ) := by
            have h3 := h2 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] (fun j => by
              fin_cases j <;> dsimp; exact hR_C 0; exact hR_C 2; exact hR_C 1; exact hR_C 3; exact hR_C 5; exact hR_C 4)
            have h4 := hdRSy.2.2.2.1; rw [hRSy_C2] at h4; rw [hφRSy.2.2.1, h3.1, h4]; push_cast; ring
          have hB := hdRC.2.2.2.2.2.2.1
          have hC : B.φNF 0 R_C = B.φNF 1 R - (2 * Real.pi / 3 : ℂ) := by rw [hφRC.1, hφR.2.1, hdR.2.2.1]; push_cast; ring
          push_cast; linear_combination hA + hB - hC
        · have hA : B.φNF 1 R_Sy = B.φNF 0 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] + (2 * Real.pi / 3 : ℂ) := by
            have h3 := h2 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] (fun j => by
              fin_cases j <;> dsimp; exact hR_C2 0; exact hR_C2 2; exact hR_C2 1; exact hR_C2 3; exact hR_C2 5; exact hR_C2 4)
            have h4 := hdRSy.2.2.1; rw [hRSy_C] at h4; rw [hφRSy.2.1, h3.1, h4]; push_cast; ring
          have hB := hdRC2.2.2.2.2.2.2.1
          have hC : B.φNF 0 R_C2 = B.φNF 2 R - (4 * Real.pi / 3 : ℂ) := by rw [hφRC2.1, hφR.2.2.1, hdR.2.2.2.1]; push_cast; ring
          push_cast; linear_combination hA + hB - hC
        · rw [hdR.2.2.2.2.2.2.2]; ring
        · have hA : B.φNF 5 R_Sy = B.φNF 3 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] - (2 * Real.pi / 3 : ℂ) := by
            have h3 := h2 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] (fun j => by
              fin_cases j <;> dsimp; exact hR_C 0; exact hR_C 2; exact hR_C 1; exact hR_C 3; exact hR_C 5; exact hR_C 4)
            have h4 := hdRSy.2.2.2.2.2.1; rw [hRSy_C2] at h4; rw [hφRSy.2.2.2.2.2, h3.2.2.2.1, h4]; push_cast; ring
          have hB := hdRC.2.2.2.2.2.2.2
          have hC : B.φNF 3 R_C = B.φNF 4 R - (2 * Real.pi / 3 : ℂ) := by rw [hφRC.2.2.2.1, hφR.2.2.2.2.1, hdR.2.2.2.2.1]; push_cast; ring
          linear_combination hA + hB - hC
        · have hA : B.φNF 4 R_Sy = B.φNF 3 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] + (2 * Real.pi / 3 : ℂ) := by
            have h3 := h2 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] (fun j => by
              fin_cases j <;> dsimp; exact hR_C2 0; exact hR_C2 2; exact hR_C2 1; exact hR_C2 3; exact hR_C2 5; exact hR_C2 4)
            have h4 := hdRSy.2.2.2.2.1; rw [hRSy_C] at h4; rw [hφRSy.2.2.2.2.1, h3.2.2.2.1, h4]; push_cast; ring
          have hB := hdRC2.2.2.2.2.2.2.2
          have hC : B.φNF 3 R_C2 = B.φNF 5 R + (2 * Real.pi / 3 : ℂ) := by rw [hφRC2.2.2.2.1, hφR.2.2.2.2.2, hdR.2.2.2.2.2.1]; push_cast; ring
          linear_combination hA + hB - hC
      simpa using congrArg Complex.re hEq
    have hSy_ξ : ∀ z, ξ (reflY z) = fun k => sSy6 (permSy6.symm k) * ξ z (permSy6.symm k) := by
      intro z
      let η : Fin 6 → ℝ := fun k => sSy6 (permSy6.symm k) * ξ z (permSy6.symm k)
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      let R := eval6 gA gB ε (fun j => (ξ z j : ℂ))
      have hEv_Sy : eval6 gA gB ε (fun j => (η j : ℂ)) = ![R 0, R 2, R 1, R 3, R 5, R 4] := by
        ext j; fin_cases j <;> dsimp [eval6, η, permSy6, sSy6, R] <;> simp only [one_mul, neg_mul]
        · congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z 3 : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ)).im| < 1; simp)
        · congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z 5 : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ)).im| < 1; simp)
        · congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z 4 : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ)).im| < 1; simp)
      have hη_res : ∀ i, hodoRes I (reflY z) η i = 0 := by
        intro i; unfold hodoRes
        let j : Fin 6 := permSy6 i
        have hji : permSy6 j = i := by fin_cases i <;> rfl
        have hS_eq : (I.S (fun k => (η k : ℂ)) i).re = sSy6 j * (I.S (fun k => (ξ z k : ℂ)) j).re := by
          have hs := (hS_sym (fun k => (ξ z k : ℂ)) hξc j).2.2
          have hv : (fun k => (sSy6 (permSy6.symm k) : ℂ) * (ξ z (permSy6.symm k) : ℂ)) = fun k => (η k : ℂ) := by
            ext k; simp [η]
          rw [hv, hji] at hs
          have hre := congrArg Complex.re hs
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
          have hsq : ∀ k : Fin 6, sSy6 k * sSy6 k = 1 := fun k => by fin_cases k <;> norm_num [sSy6]
          linear_combination sSy6 j * hre - (I.S (fun k => (η k : ℂ)) i).re * hsq j
        have hφ_eq : (I.φang i (fun k => (η k : ℂ))).re = -(I.φang j (fun k => (ξ z k : ℂ))).re + αSy6 j := by
          rw [hI_φang]; dsimp only; rw [hEv_Sy, ← hji]; exact hφ_Sy j R (hEv_maps _ hξc)
        rw [hS_eq, hφ_eq]
        have hre : (reflY z).re = z.re := by simp [reflY]
        have him : (reflY z).im = -z.im := by simp [reflY]
        rw [hre, him]
        have hr0 := hξ_res z j; unfold hodoRes at hr0
        fin_cases i <;> dsimp [j, permSy6, sSy6, αSy6] at hr0 ⊢
        · simp [Real.cos_neg, Real.sin_neg]; linarith
        · simp [Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]; linarith
        · simp [Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]; linarith
        · rw [show -(I.φang 3 _).re + Real.pi = Real.pi - (I.φang 3 _).re by ring, Real.cos_pi_sub, Real.sin_pi_sub]; linarith
        · rw [show -(I.φang 5 _).re + Real.pi = Real.pi - (I.φang 5 _).re by ring, Real.cos_pi_sub, Real.sin_pi_sub]; linarith
        · rw [show -(I.φang 4 _).re + Real.pi = Real.pi - (I.φang 4 _).re by ring, Real.cos_pi_sub, Real.sin_pi_sub]; linarith
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (reflY z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        have hfl : flatProj I.φ0 (reflY z) i = sSy6 (permSy6.symm i) * flatProj I.φ0 z (permSy6.symm i) := by
          rw [hI_φ0]; unfold flatProj phi0Base6
          have hre : (reflY z).re = z.re := by simp [reflY]
          have him : (reflY z).im = -z.im := by simp [reflY]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [hre, him, permSy6, sSy6, Equiv.symm_mk, Equiv.coe_fn_mk,
              vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
          · simp [Real.cos_zero, Real.sin_zero]
          · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
              Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi]; ring
          · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
              Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi]; ring
          · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
          · rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
              Real.cos_neg, Real.sin_neg]; ring
          · rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
              Real.cos_neg, Real.sin_neg]; ring
        rw [hfl]; dsimp only [η]; rw [← mul_sub, abs_mul,
          show |sSy6 (permSy6.symm i)| = 1 by fin_cases i <;> norm_num [permSy6, sSy6], one_mul]
        linarith [hξ_close z (permSy6.symm i), I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (reflY z) η hη_ball hη_res).symm
    have hΛ_Sy : ∀ z, Λfun (reflY z) = Λfun z := fun z => by
      dsimp only [Λfun]; rw [hSy_ξ z]
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      let R := eval6 gA gB ε (fun j => (ξ z j : ℂ))
      have hEv_Sy : eval6 gA gB ε (fun j => ((sSy6 (permSy6.symm j) * ξ z (permSy6.symm j) : ℝ) : ℂ)) =
          ![R 0, R 2, R 1, R 3, R 5, R 4] := by
        ext j; fin_cases j <;> dsimp [eval6, permSy6, sSy6, R] <;> simp only [one_mul, neg_mul]
        · congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z 3 : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z 3 : ℂ)).im| < 1; simp)
        · congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z 5 : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z 5 : ℂ)).im| < 1; simp)
        · congr 2; rw [show (Real.sqrt 3 : ℂ) * ((-ξ z 4 : ℝ) : ℂ) = -((Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 3 : ℂ) * (ξ z 4 : ℂ)).im| < 1; simp)
      rw [hEv_Sy, (B.D6_sym R (hEv_maps _ hξc)).2.1]
    refine ⟨fun z => ?_, hΛ_Sy, fun z => ?_⟩
    · dsimp only [Λfun]; rw [hrot_ξ z]
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      let R := eval6 gA gB ε (fun j => (ξ z j : ℂ))
      let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
      have hR_C : R_C ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
        fin_cases j <;> dsimp [R_C]; exact hEv_maps _ hξc 1; exact hEv_maps _ hξc 2; exact hEv_maps _ hξc 0
        exact hEv_maps _ hξc 4; exact hEv_maps _ hξc 5; exact hEv_maps _ hξc 3
      have hEv_rot : eval6 gA gB ε (fun j => (ξ z (permC3 j) : ℂ)) = ![R_C 1, R_C 2, R_C 0, R_C 4, R_C 5, R_C 3] := by
        ext j; fin_cases j <;> rfl
      rw [hEv_rot, (B.D6_sym R_C hR_C).1, (B.D6_sym R (hEv_maps _ hξc)).1]
    · have href : reflX z = -reflY z := by apply Complex.ext <;> simp [reflX, reflY]
      rw [href, hΛ_neg, hΛ_Sy]
  -- Critical-angle and Riemann-invariant identities at every `z`
  have hgn_eq : ∀ z t, evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      (g6Profile (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
                 (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
                 (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
                 (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
                 (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re := by
    intro z t
    rw [(sextic_evalHomogMom_eq w0fun u2fun v2fun u4fun v4fun).2.2 z t]
    have hre := B.real_eqs _ (hRz z).2
    have hw_c : B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))) = (w0fun z : ℂ) := Complex.ext rfl (by dsimp only [w0fun]; rw [(hRz z).1]; exact hre.1)
    have hu2_c : B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))) = (u2fun z : ℂ) := Complex.ext rfl (by dsimp only [u2fun]; rw [(hRz z).1]; exact hre.2.1)
    have hv2_c : B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))) = (v2fun z : ℂ) := Complex.ext rfl (by dsimp only [v2fun]; rw [(hRz z).1]; exact hre.2.2.1)
    have hu4_c : B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))) = (u4fun z : ℂ) := Complex.ext rfl (by dsimp only [u4fun]; rw [(hRz z).1]; exact hre.2.2.2.1)
    have hv4_c : B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))) = (v4fun z : ℂ) := Complex.ext rfl (by dsimp only [v4fun]; rw [(hRz z).1]; exact hre.2.2.2.2.1)
    rw [hw_c, hu2_c, hv2_c, hu4_c, hv4_c]; unfold g6Profile
    have hc2 : (Complex.cos (2 * (t : ℂ))).re = Real.cos (2 * t) := by
      rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.cos_ofReal_re]
    have hs2 : (Complex.sin (2 * (t : ℂ))).re = Real.sin (2 * t) := by
      rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.sin_ofReal_re]
    have hc4 : (Complex.cos (4 * (t : ℂ))).re = Real.cos (4 * t) := by
      rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring, Complex.cos_ofReal_re]
    have hs4 : (Complex.sin (4 * (t : ℂ))).re = Real.sin (4 * t) := by
      rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring, Complex.sin_ofReal_re]
    have hc6 : (Complex.cos (6 * (t : ℂ))).re = Real.cos (6 * t) := by
      rw [show (6 : ℂ) * (t : ℂ) = ((6 * t : ℝ) : ℂ) by push_cast; ring, Complex.cos_ofReal_re]
    simp [hc2, hs2, hc4, hs4, hc6]
  have hcrit_unit : ∀ z i,
      deriv (fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0 ∧
      deriv (deriv (fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0 ∧
      (if (i : ℕ) < 3 then (-1 : ℝ) else 1) * (Real.sqrt (Λfun z)) ^ 6 *
        evalHomogMom 6 cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) =
        (if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re) := by
    intro z i
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have h2cl : eval6 gA gB ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
    have hre := B.real_eqs _ (hRz z).2
    have hθ_c : B.θNF i (eval6 gA gB ε (fun j => (ξ z j : ℂ))) = (θ i z : ℂ) :=
      Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.2.2.1 i).1)
    have hcrit_c := B.crit _ h2cl i
    rw [hθ_c] at hcrit_c
    have hcrit_r : deriv (fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0 := by
      rw [show (fun t : ℝ => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩)) =
          fun t : ℝ => (g6Profile (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re from funext (hgn_eq z)]
      have hdiff_c : DifferentiableAt ℂ (g6Profile (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))) (θ i z : ℂ) := by
        unfold g6Profile
        exact (((((differentiableAt_const _).add ((differentiableAt_const _).mul
          (Complex.differentiableAt_cos.comp _ ((differentiableAt_const _).mul differentiableAt_id)))).add
          ((differentiableAt_const _).mul (Complex.differentiableAt_sin.comp _ ((differentiableAt_const _).mul differentiableAt_id)))).add
          ((differentiableAt_const _).mul (Complex.differentiableAt_cos.comp _ ((differentiableAt_const _).mul differentiableAt_id)))).add
          ((differentiableAt_const _).mul (Complex.differentiableAt_sin.comp _ ((differentiableAt_const _).mul differentiableAt_id)))).add
          (Complex.differentiableAt_cos.comp _ ((differentiableAt_const _).mul differentiableAt_id))
      have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ i z)
        ((hdiff_c.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (θ i z) Complex.ofRealCLM.hasDerivAt)
      have hcd : deriv (fun t : ℝ => (g6Profile (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re) (θ i z) =
          (deriv (g6Profile (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))) (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ))))) (θ i z : ℂ)).re := by
        simpa [Function.comp_def, smul_eq_mul] using hc.deriv
      rw [hcd, hcrit_c, Complex.zero_re]
    have hnondeg_r : deriv (deriv (fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0 := by
      let R : Fin 6 → ℝ := fun j => if (j : ℕ) < 3 then 1 + ε * (gA (ξ z j)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z j)).re
      have hR_open : R ∈ realPolydisk (fun _ => 1) (2 * B.δ1) := fun j => by
        have h := hEv_maps _ hξc j; rw [(hRz z).1] at h
        have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
        linarith [B.hδ1_pos]
      have hnd := B.g6_second_deriv_ne i R hR_open
      dsimp only at hnd
      have hfn : tsarevNormalG 6 1 ⟨(B.u4NF (fun j => (R j : ℂ))).re, -(B.v4NF (fun j => (R j : ℂ))).re⟩
          ![(B.w0NF (fun j => (R j : ℂ))).re - (B.u2NF (fun j => (R j : ℂ))).re,
            2 * (B.v2NF (fun j => (R j : ℂ))).re,
            (B.w0NF (fun j => (R j : ℂ))).re + (B.u2NF (fun j => (R j : ℂ))).re] =
          fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) := by
        funext t
        rw [(sextic_evalHomogMom_eq w0fun u2fun v2fun u4fun v4fun).2.2 z t]
        have hw_eq : (B.w0NF (fun j => (R j : ℂ))).re = w0fun z := by dsimp only [w0fun]; rw [(hRz z).1]
        have hu2_eq : (B.u2NF (fun j => (R j : ℂ))).re = u2fun z := by dsimp only [u2fun]; rw [(hRz z).1]
        have hv2_eq : (B.v2NF (fun j => (R j : ℂ))).re = v2fun z := by dsimp only [v2fun]; rw [(hRz z).1]
        have hu4_eq : (B.u4NF (fun j => (R j : ℂ))).re = u4fun z := by dsimp only [u4fun]; rw [(hRz z).1]
        have hv4_eq : (B.v4NF (fun j => (R j : ℂ))).re = v4fun z := by dsimp only [v4fun]; rw [(hRz z).1]
        rw [hw_eq, hu2_eq, hv2_eq, hu4_eq, hv4_eq]
        unfold tsarevNormalG tsarevNormalF evalHomogMom
        have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I]; apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        have hp4 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 4 = ⟨Real.cos (4 * t), Real.sin (4 * t)⟩ := by
          rw [hu, ← Complex.exp_nat_mul, show (4 : ℕ) * ((t : ℂ) * Complex.I) = ((4 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        have hp6 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 6 = ⟨Real.cos (6 * t), Real.sin (6 * t)⟩ := by
          rw [hu, ← Complex.exp_nat_mul, show (6 : ℕ) * ((t : ℂ) * Complex.I) = ((6 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        have hc2 := Real.cos_sq_add_sin_sq t
        have hcos2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
        have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
        simp only [hp4, hp6, show 4 ≤ 6 by decide, ↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.reduceSub,
          hc2, one_mul, one_pow, pow_zero, mul_one, add_zero, Complex.mul_re]
        rw [hcos2, hsin2]; linear_combination w0fun z * hc2
      rw [hfn] at hnd
      have hθ_eq : (B.θNF i (fun j => (R j : ℂ))).re = θ i z := by dsimp only [θ]; rw [(hRz z).1]
      rwa [hθ_eq] at hnd
    have hval_r : (if (i : ℕ) < 3 then (-1 : ℝ) else 1) * (Real.sqrt (Λfun z)) ^ 6 *
        evalHomogMom 6 cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) =
        (if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re) := by
      have hpow : (Real.sqrt (Λfun z)) ^ 6 = (Λfun z) ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (hΛ_pos z).le]
      rw [hpow, hgn_eq z (θ i z), ← hθ_c]
      dsimp only [Λfun]; rw [(hRz z).1]
      fin_cases i
      · simpa using hre.2.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨hcrit_r, hnondeg_r, hval_r⟩
  -- Profile binding at `E = 1 / 2`
  have hbind : ∀ (z : ℂ) (i : Fin 6),
      let g6z : ℝ → ℝ := fun t => evalHomogMom 6 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if (i : ℕ) < 3 then -1 else 1
      let target : ℝ := if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re
      deriv g6z (θ i z) = 0 ∧ sgn * g6z (θ i z) = target := by
    intro z i
    have hfact : ∀ t : ℝ, evalHomogMom 6 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        (Real.sqrt (Λfun z)) ^ 6 * evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) := fun t => by
      have hexp : Complex.exp ((t : ℂ) * Complex.I) = ⟨Real.cos t, Real.sin t⟩ := by
        rw [Complex.exp_mul_I]; apply Complex.ext <;>
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      rw [hexp]
      simp only [evalHomogMom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_pow]
      have hpow : (Real.sqrt (Λfun z)) ^ (6 - (j : ℕ)) * (Real.sqrt (Λfun z)) ^ (j : ℕ) = (Real.sqrt (Λfun z)) ^ 6 := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
      linear_combination cF j z * Real.cos t ^ (j : ℕ) * Real.sin t ^ (6 - (j : ℕ)) * hpow
    refine ⟨?_, ?_⟩
    · rw [show (fun t : ℝ => evalHomogMom 6 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          fun t : ℝ => (Real.sqrt (Λfun z)) ^ 6 * evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext hfact,
        deriv_const_mul_field, (hcrit_unit z i).1, mul_zero]
    · dsimp only; rw [hfact (θ i z), ← mul_assoc]; exact (hcrit_unit z i).2.2
  -- First integral `{H, F} = 0` via `lemma_2_1_riemann_invariant_equiv_proved` + `(RIn)`
  let Q6 : Fin 5 → ℂ → ℝ :=
    ![fun z => w0fun z - u2fun z + u4fun z,
      fun z => 2 * v2fun z - 4 * v4fun z,
      fun z => 2 * w0fun z - 6 * u4fun z,
      fun z => 2 * v2fun z + 4 * v4fun z,
      fun z => w0fun z + u2fun z + u4fun z]
  have hQ6_c1 : ∀ j : Fin 5, ContDiff ℝ 1 (Q6 j) := fun j => by
    fin_cases j <;> dsimp [Q6]
    · exact contDiff_iff_contDiffAt.mpr fun z => (((hw0_an z (Set.mem_univ _)).sub (hu2_an z (Set.mem_univ _))).add (hu4_an z (Set.mem_univ _))).contDiffAt
    · exact contDiff_iff_contDiffAt.mpr fun z => ((analyticAt_const.mul (hv2_an z (Set.mem_univ _))).sub (analyticAt_const.mul (hv4_an z (Set.mem_univ _)))).contDiffAt
    · exact contDiff_iff_contDiffAt.mpr fun z => ((analyticAt_const.mul (hw0_an z (Set.mem_univ _))).sub (analyticAt_const.mul (hu4_an z (Set.mem_univ _)))).contDiffAt
    · exact contDiff_iff_contDiffAt.mpr fun z => ((analyticAt_const.mul (hv2_an z (Set.mem_univ _))).add (analyticAt_const.mul (hv4_an z (Set.mem_univ _)))).contDiffAt
    · exact contDiff_iff_contDiffAt.mpr fun z => (((hw0_an z (Set.mem_univ _)).add (hu2_an z (Set.mem_univ _))).add (hu4_an z (Set.mem_univ _))).contDiffAt
  have hQ6_per : ∀ j : Fin 5, IsLatticePeriodic GammaHex (Q6 j) := fun j => by
    fin_cases j <;> dsimp [Q6]
    · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu2_per z m n, hu4_per z m n]
    · exact fun z m n => by dsimp only; rw [hv2_per z m n, hv4_per z m n]
    · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu4_per z m n]
    · exact fun z m n => by dsimp only; rw [hv2_per z m n, hv4_per z m n]
    · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu2_per z m n, hu4_per z m n]
  have hfirstInt : IsFirstIntegral Λfun (evalHomogMom 6 cF) := by
    have hΛ_c1 : ContDiff ℝ 1 Λfun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    have hgn_riem : ∀ z t, riemannGn 6 ![-1, 0, 15, 0, -15, 0, 1] Q6 z t = evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) := fun z t => by
      have h := (sextic_evalHomogMom_eq w0fun u2fun v2fun u4fun v4fun).1 (z, ⟨Real.cos t, Real.sin t⟩)
      rw [h]; unfold riemannFn riemannGn; simp [Q6, Real.cos_sq_add_sin_sq]
    have hθ_dist : ∀ i j : Fin 6, i ≠ j → ∀ z, Real.sin (θ j z - θ i z) ≠ 0 := by
      intro i j hij z hz
      have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 6 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
      have h2open : eval6 gA gB ε (fun m => (ξ z m : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun m => (hEv_maps _ hξc m).trans_lt (by linarith [B.hδ1_pos])
      have hne := B.sin_θ_ne i j hij _ h2open
      have hre := B.real_eqs _ (hRz z).2
      have hi_c : B.θNF i (eval6 gA gB ε (fun m => (ξ z m : ℂ))) = (θ i z : ℂ) :=
        Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.2.2.1 i).1)
      have hj_c : B.θNF j (eval6 gA gB ε (fun m => (ξ z m : ℂ))) = (θ j z : ℂ) :=
        Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.2.2.1 j).1)
      rw [hi_c, hj_c, ← Complex.ofReal_sub, ← Complex.ofReal_sin, hz, Complex.ofReal_zero] at hne
      exact hne rfl
    have hL21 := (lemma_2_1_riemann_invariant_equiv_proved (by omega : 2 ≤ 6) GammaHex Λfun hΛ_c1 hΛ_per hΛ_pos
      ![-1, 0, 15, 0, -15, 0, 1] Q6 hQ6_c1 hQ6_per θ
      (fun i => continuous_iff_continuousAt.mpr fun z => (hθ_an i z (Set.mem_univ _)).continuousAt)
      (fun i z m k => ⟨0, by simpa [Complex.real_smul] using hθ_per i z m k⟩)
      (fun i z => by
        rw [show riemannGn 6 ![-1, 0, 15, 0, -15, 0, 1] Q6 z = fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext (hgn_riem z)]
        exact (hcrit_unit z i).1)
      (fun i z => by
        rw [show riemannGn 6 ![-1, 0, 15, 0, -15, 0, 1] Q6 z = fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext (hgn_riem z)]
        exact (hcrit_unit z i).2.1)
      hθ_dist).2.2
    intro z p
    rw [show evalHomogMom 6 cF = riemannFn 6 ![-1, 0, 15, 0, -15, 0, 1] Q6 from funext (sextic_evalHomogMom_eq w0fun u2fun v2fun u4fun v4fun).1]
    refine (hL21 z).mpr (fun i => ?_) p
    let sgn : ℝ := if (i : ℕ) < 3 then -1 else 1
    let g_i : ℝ → ℝ := fun t => if (i : ℕ) < 3 then sgn * (1 + ε * (gA (t : ℂ)).re)
      else sgn * (1 + ε * (gB ((Real.sqrt 3 * t : ℝ) : ℂ)).re)
    have hri_eq : (fun w => Λfun w ^ (((6 : ℕ) : ℝ) / 2) * riemannGn 6 ![-1, 0, 15, 0, -15, 0, 1] Q6 w (θ i w)) =
        fun w => g_i (ξ w i) := by
      funext w; rw [hgn_riem w (θ i w)]
      have hpow : (Real.sqrt (Λfun w)) ^ 6 = (Λfun w) ^ (((6 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hΛ_pos w).le]; norm_num
      have hv := (hcrit_unit w i).2.2; rw [hpow] at hv
      have hsq : sgn * sgn = 1 := by fin_cases i <;> simp [sgn]
      have hm := congrArg (fun x => sgn * x) hv
      dsimp only [sgn, g_i] at hm hsq ⊢
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul] at hm
      by_cases hi : (i : ℕ) < 3
      · simp only [hi, ↓reduceIte] at hm ⊢; exact hm
      · simp only [hi, ↓reduceIte, Complex.ofReal_mul] at hm ⊢; exact hm
    dsimp only; rw [hri_eq]
    have hξi_at : DifferentiableAt ℝ (fun w => ξ w i) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).analyticAt _ |>.comp (hξ_an z (Set.mem_univ _))).differentiableAt
    have hg_at : DifferentiableAt ℝ g_i (ξ z i) := by
      by_cases hi : (i : ℕ) < 3
      · have heq : g_i = fun t : ℝ => sgn * (1 + ε * (gA (t : ℂ)).re) := funext fun t => by simp [g_i, hi]
        rw [heq]
        have h1 : DifferentiableAt ℂ gA (ξ z i : ℂ) := gA.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((ξ z i : ℂ)).im| < 1; simp))
        exact (differentiableAt_const sgn).mul ((differentiableAt_const 1).add ((differentiableAt_const ε).mul
          (Complex.reCLM.differentiableAt.comp (ξ z i) ((h1.restrictScalars ℝ).comp (ξ z i) Complex.ofRealCLM.differentiableAt))))
      · have heq : g_i = fun t : ℝ => sgn * (1 + ε * (gB ((Real.sqrt 3 * t : ℝ) : ℂ)).re) := funext fun t => by simp [g_i, hi]
        rw [heq]
        have h1 : DifferentiableAt ℂ gB ((Real.sqrt 3 * ξ z i : ℝ) : ℂ) :=
          gB.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |(((Real.sqrt 3 * ξ z i : ℝ) : ℂ)).im| < 1; simp))
        have hmul : DifferentiableAt ℝ (fun t : ℝ => ((Real.sqrt 3 * t : ℝ) : ℂ)) (ξ z i) :=
          Complex.ofRealCLM.differentiableAt.comp (ξ z i) ((differentiableAt_const (Real.sqrt 3)).mul differentiableAt_id)
        exact (differentiableAt_const sgn).mul ((differentiableAt_const 1).add ((differentiableAt_const ε).mul
          (Complex.reCLM.differentiableAt.comp (ξ z i) ((h1.restrictScalars ℝ).comp (ξ z i) hmul))))
    have hcx : partialX (fun w => g_i (ξ w i)) z = deriv g_i (ξ z i) * partialX (fun w => ξ w i) z := by
      have hc := (hg_at.hasDerivAt.comp_hasFDerivAt z hξi_at.hasFDerivAt).fderiv
      simpa [Function.comp_def, partialX, smul_eq_mul, mul_comm] using congrArg (fun L => L 1) hc
    have hcy : partialY (fun w => g_i (ξ w i)) z = deriv g_i (ξ z i) * partialY (fun w => ξ w i) z := by
      have hc := (hg_at.hasDerivAt.comp_hasFDerivAt z hξi_at.hasFDerivAt).fderiv
      simpa [Function.comp_def, partialY, smul_eq_mul, mul_comm] using congrArg (fun L => L Complex.I) hc
    rw [hcx, hcy]
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have h2cl : eval6 gA gB ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
    have hfe := B.φ_eq_θ _ h2cl
    have hRIn := hξ_RIn z i; rw [hI_φang] at hRIn
    have htr : Real.cos (θ i z) * partialX (fun w => ξ w i) z + Real.sin (θ i z) * partialY (fun w => ξ w i) z = 0 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · have h := congrArg Complex.re hfe.1; simp only [Complex.sub_re, Complex.ofReal_re] at h
        rw [show θ 0 z = (B.φNF 0 (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re + Real.pi / 2 by dsimp only [θ]; linarith,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith only [hRIn]
      · have h := congrArg Complex.re hfe.2.1; simp only [Complex.add_re, Complex.ofReal_re] at h
        rw [show θ 1 z = (B.φNF 1 (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 by dsimp only [θ]; linarith,
          Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
      · have h := congrArg Complex.re hfe.2.2.1; simp only [Complex.add_re, Complex.ofReal_re] at h
        rw [show θ 2 z = (B.φNF 2 (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 by dsimp only [θ]; linarith,
          Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
      · have h := congrArg Complex.re hfe.2.2.2.1; simp only [Complex.add_re, Complex.ofReal_re] at h
        rw [show θ 3 z = (B.φNF 3 (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 by dsimp only [θ]; linarith,
          Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
      · have h := congrArg Complex.re hfe.2.2.2.2.1; simp only [Complex.add_re, Complex.ofReal_re] at h
        rw [show θ 4 z = (B.φNF 4 (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 by dsimp only [θ]; linarith,
          Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
      · have h := congrArg Complex.re hfe.2.2.2.2.2; simp only [Complex.sub_re, Complex.ofReal_re] at h
        rw [show θ 5 z = (B.φNF 5 (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re + Real.pi / 2 by dsimp only [θ]; linarith,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith only [hRIn]
    linear_combination deriv g_i (ξ z i) * htr
  -- Functional independence on every positive energy surface
  have hfuncInd : ∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 6 cF) E := fun E hE => by
    have hΛ_c1 : ContDiff ℝ 1 Λfun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    rw [show evalHomogMom 6 cF = fun q => ((1 : ℂ) * q.2 ^ 6).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 4 Q6 q from
      funext (sextic_evalHomogMom_eq w0fun u2fun v2fun u4fun v4fun).2.1]
    exact theorem_2_3_part4_functional_independence_proved (by omega : 3 ≤ 6) GammaHex Λfun
      hΛ_c1 hΛ_per hΛ_pos 1 one_ne_zero Q6 hQ6_c1 hQ6_per E hE
  -- Morse--Bott 24 critical circles
  have hMB : (∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
      (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
      ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λfun (evalHomogMom 6 cF) E 24 := by
    intro hgA_crit hgB_crit E hE
    let v_per : Fin 6 → ℂ :=
      ![GammaHex.e1 - GammaHex.e2, GammaHex.e1, GammaHex.e2,
        GammaHex.e1 + GammaHex.e2, GammaHex.e1 - (2 : ℝ) • GammaHex.e2, (2 : ℝ) • GammaHex.e1 - GammaHex.e2]
    let v_trans : Fin 6 → ℂ :=
      ![GammaHex.e1, -GammaHex.e2, -GammaHex.e1, GammaHex.e1, -GammaHex.e2, GammaHex.e1]
    have hM_in : MorseBottInput 6 GammaHex Λfun cF E := {
      hn := by omega
      hE := hE
      hΛ_an := hΛ_an
      hΛ_pos := hΛ_pos
      hΛ_per := hΛ_per
      hcF_an := fun j => (hcF_ok j).1
      hcF_per := fun j => (hcF_ok j).2
      ξ := ξ
      hξ_an := fun i z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).analyticAt _).comp (hξ_an z (Set.mem_univ _))
      θ := θ
      hθ_an := hθ_an
      hθ_per := hθ_per
      s_scale := ![1, 1, 1, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3]
      hs_pos := fun i => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> positivity
      sgn := ![-1, -1, -1, 1, 1, 1]
      hsgn := fun i => by fin_cases i <;> simp
      g_prof := fun i u => if (i : ℕ) < 3 then (gA (u : ℂ)).re else (gB (u : ℂ)).re
      hg_an := fun i u _ => by
        by_cases hi : (i : ℕ) < 3
        · simp only [hi, ↓reduceIte]
          have h1 : AnalyticAt ℂ gA (u : ℂ) :=
            gA.holo.analyticAt (isOpen_stripOne.mem_nhds (by show |((u : ℂ)).im| < 1; simp))
          exact (Complex.reCLM.analyticAt _).comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt u))
        · simp only [hi, ↓reduceIte]
          have h1 : AnalyticAt ℂ gB (u : ℂ) :=
            gB.holo.analyticAt (isOpen_stripOne.mem_nhds (by show |((u : ℂ)).im| < 1; simp))
          exact (Complex.reCLM.analyticAt _).comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt u))
      ε := ε
      hε := hε0
      hθ_crit := fun z i => (hcrit_unit z i).1
      hθ_nondeg := fun z i => (hcrit_unit z i).2.1
      hθ_exhaust := fun z => by
        let gz : ℝ → ℝ := fun t => evalHomogMom 6 cF (z, ⟨Real.cos t, Real.sin t⟩)
        have hgz_eq : gz = fun t => w0fun z + u2fun z * Real.cos (2 * t) + v2fun z * Real.sin (2 * t) +
            u4fun z * Real.cos (4 * t) + v4fun z * Real.sin (4 * t) + Real.cos (6 * t) :=
          funext ((sextic_evalHomogMom_eq w0fun u2fun v2fun u4fun v4fun).2.2 z)
        have hgz_c2 : ContDiff ℝ 2 gz := by
          rw [hgz_eq]
          exact (((((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
            (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
            (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
            (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
            (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
        have hgz_d1 : ∀ t, deriv gz t = -2 * u2fun z * Real.sin (2 * t) + 2 * v2fun z * Real.cos (2 * t) -
            4 * u4fun z * Real.sin (4 * t) + 4 * v4fun z * Real.cos (4 * t) - 6 * Real.sin (6 * t) := fun t => by
          rw [hgz_eq]
          have ha2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          have ha4 : HasDerivAt (fun s => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have ha6 : HasDerivAt (fun s => 6 * s) 6 t := by simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
          have h1 : HasDerivAt (fun s => w0fun z + u2fun z * Real.cos (2 * s) + v2fun z * Real.sin (2 * s) +
              u4fun z * Real.cos (4 * s) + v4fun z * Real.sin (4 * s) + Real.cos (6 * s))
              (0 + u2fun z * (-Real.sin (2 * t) * 2) + v2fun z * (Real.cos (2 * t) * 2) +
               u4fun z * (-Real.sin (4 * t) * 4) + v4fun z * (Real.cos (4 * t) * 4) + (-Real.sin (6 * t) * 6)) t :=
            (((((hasDerivAt_const t (w0fun z)).add (((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul (u2fun z))).add
              (((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul (v2fun z))).add
              (((Real.hasDerivAt_cos (4 * t)).comp t ha4).const_mul (u4fun z))).add
              (((Real.hasDerivAt_sin (4 * t)).comp t ha4).const_mul (v4fun z))).add
              ((Real.hasDerivAt_cos (6 * t)).comp t ha6)
          rw [h1.deriv]; ring
        have hgz_d2 : ∀ t, deriv (deriv gz) t = -4 * u2fun z * Real.cos (2 * t) - 4 * v2fun z * Real.sin (2 * t) -
            16 * u4fun z * Real.cos (4 * t) - 16 * v4fun z * Real.sin (4 * t) - 36 * Real.cos (6 * t) := fun t => by
          rw [show deriv gz = fun s => -2 * u2fun z * Real.sin (2 * s) + 2 * v2fun z * Real.cos (2 * s) -
            4 * u4fun z * Real.sin (4 * s) + 4 * v4fun z * Real.cos (4 * s) - 6 * Real.sin (6 * s) from funext hgz_d1]
          have ha2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          have ha4 : HasDerivAt (fun s => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have ha6 : HasDerivAt (fun s => 6 * s) 6 t := by simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
          have h1 : HasDerivAt (fun s => -2 * u2fun z * Real.sin (2 * s) + 2 * v2fun z * Real.cos (2 * s) -
              4 * u4fun z * Real.sin (4 * s) + 4 * v4fun z * Real.cos (4 * s) - 6 * Real.sin (6 * s))
              (-2 * u2fun z * (Real.cos (2 * t) * 2) + 2 * v2fun z * (-Real.sin (2 * t) * 2) -
               4 * u4fun z * (Real.cos (4 * t) * 4) + 4 * v4fun z * (-Real.sin (4 * t) * 4) - 6 * (Real.cos (6 * t) * 6)) t :=
            ((((((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul (-2 * u2fun z)).add
              (((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul (2 * v2fun z))).sub
              (((Real.hasDerivAt_sin (4 * t)).comp t ha4).const_mul (4 * u4fun z))).add
              (((Real.hasDerivAt_cos (4 * t)).comp t ha4).const_mul (4 * v4fun z))).sub
              (((Real.hasDerivAt_sin (6 * t)).comp t ha6).const_mul (6 : ℝ))
          rw [h1.deriv]; ring
        have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
        have huv_b : |u2fun z| + |v2fun z| + |u4fun z| + |v4fun z| < 1 / 2 := by
          have h1 := huv_small z
          have ha : |u2fun z| ≤ ‖B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          have hb : |v2fun z| ≤ ‖B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          have hc : |u4fun z| ≤ ‖B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          have hd : |v4fun z| ≤ ‖B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          linarith
        let hθ0 : Fin 6 → ℝ := ![Real.pi / 2, Real.pi / 6, 5 * Real.pi / 6, 0, 2 * Real.pi / 3, Real.pi / 3]
        refine trig_crit_exhaust_of_small_pert (n := 6) (by omega) 0 hgz_c2
          (fun t => by
            rw [hgz_d1 t]; simp only [sub_zero]
            have heq : -2 * u2fun z * Real.sin (2 * t) + 2 * v2fun z * Real.cos (2 * t) -
                4 * u4fun z * Real.sin (4 * t) + 4 * v4fun z * Real.cos (4 * t) - 6 * Real.sin (6 * t) -
                -((6 : ℕ) : ℝ) * Real.sin (((6 : ℕ) : ℝ) * t) =
                (-2 * u2fun z * Real.sin (2 * t) + 2 * v2fun z * Real.cos (2 * t)) +
                (-4 * u4fun z * Real.sin (4 * t) + 4 * v4fun z * Real.cos (4 * t)) := by push_cast; ring
            rw [heq]
            have ht1 := abs_add_le (-2 * u2fun z * Real.sin (2 * t) + 2 * v2fun z * Real.cos (2 * t))
              (-4 * u4fun z * Real.sin (4 * t) + 4 * v4fun z * Real.cos (4 * t))
            have ht2 := abs_add_le (-2 * u2fun z * Real.sin (2 * t)) (2 * v2fun z * Real.cos (2 * t))
            have ht3 := abs_add_le (-4 * u4fun z * Real.sin (4 * t)) (4 * v4fun z * Real.cos (4 * t))
            have h1 : |-2 * u2fun z * Real.sin (2 * t)| ≤ 2 * |u2fun z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            have h2 : |2 * v2fun z * Real.cos (2 * t)| ≤ 2 * |v2fun z| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            have h3 : |-4 * u4fun z * Real.sin (4 * t)| ≤ 4 * |u4fun z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            have h4 : |4 * v4fun z * Real.cos (4 * t)| ≤ 4 * |v4fun z| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            push_cast; linarith [abs_nonneg (u2fun z), abs_nonneg (v2fun z)])
          (fun t => by
            rw [hgz_d2 t]; simp only [sub_zero]
            have heq : -4 * u2fun z * Real.cos (2 * t) - 4 * v2fun z * Real.sin (2 * t) -
                16 * u4fun z * Real.cos (4 * t) - 16 * v4fun z * Real.sin (4 * t) - 36 * Real.cos (6 * t) -
                -(((6 : ℕ) : ℝ) ^ 2) * Real.cos (((6 : ℕ) : ℝ) * t) =
                (-4 * u2fun z * Real.cos (2 * t) + (-4 * v2fun z * Real.sin (2 * t))) +
                (-16 * u4fun z * Real.cos (4 * t) + (-16 * v4fun z * Real.sin (4 * t))) := by push_cast; ring
            rw [heq]
            have ht1 := abs_add_le (-4 * u2fun z * Real.cos (2 * t) + (-4 * v2fun z * Real.sin (2 * t)))
              (-16 * u4fun z * Real.cos (4 * t) + (-16 * v4fun z * Real.sin (4 * t)))
            have ht2 := abs_add_le (-4 * u2fun z * Real.cos (2 * t)) (-4 * v2fun z * Real.sin (2 * t))
            have ht3 := abs_add_le (-16 * u4fun z * Real.cos (4 * t)) (-16 * v4fun z * Real.sin (4 * t))
            have h1 : |-4 * u2fun z * Real.cos (2 * t)| ≤ 4 * |u2fun z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            have h2 : |-4 * v2fun z * Real.sin (2 * t)| ≤ 4 * |v2fun z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            have h3 : |-16 * u4fun z * Real.cos (4 * t)| ≤ 16 * |u4fun z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            have h4 : |-16 * v4fun z * Real.sin (4 * t)| ≤ 16 * |v4fun z| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            push_cast; linarith [abs_nonneg (u2fun z), abs_nonneg (v2fun z)])
          (fun i => θ i z) hθ0
          (fun i => by
            fin_cases i <;> dsimp [hθ0]
            · exact ⟨3, by push_cast; ring⟩
            · exact ⟨1, by push_cast; ring⟩
            · exact ⟨5, by push_cast; ring⟩
            · exact ⟨0, by simp⟩
            · exact ⟨4, by push_cast; ring⟩
            · exact ⟨2, by push_cast; ring⟩)
          (fun k => by
            have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
            rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
            · refine ⟨3, k / 6, ?_⟩
              have hk : (k : ℝ) = 6 * ((k / 6 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 6 * (k / 6))
              dsimp [hθ0]; rw [hk]; ring
            · refine ⟨1, k / 6, ?_⟩
              have hk : (k : ℝ) = 6 * ((k / 6 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : k = 6 * (k / 6) + 1)
              dsimp [hθ0]; rw [hk]; ring
            · refine ⟨5, k / 6, ?_⟩
              have hk : (k : ℝ) = 6 * ((k / 6 : ℤ) : ℝ) + 2 := by exact_mod_cast (by omega : k = 6 * (k / 6) + 2)
              dsimp [hθ0]; rw [hk]; ring
            · refine ⟨0, k / 6, ?_⟩
              have hk : (k : ℝ) = 6 * ((k / 6 : ℤ) : ℝ) + 3 := by exact_mod_cast (by omega : k = 6 * (k / 6) + 3)
              dsimp [hθ0]; rw [hk]; ring
            · refine ⟨4, k / 6, ?_⟩
              have hk : (k : ℝ) = 6 * ((k / 6 : ℤ) : ℝ) + 4 := by exact_mod_cast (by omega : k = 6 * (k / 6) + 4)
              dsimp [hθ0]; rw [hk]; ring
            · refine ⟨2, k / 6, ?_⟩
              have hk : (k : ℝ) = 6 * ((k / 6 : ℤ) : ℝ) + 5 := by exact_mod_cast (by omega : k = 6 * (k / 6) + 5)
              dsimp [hθ0]; rw [hk]; ring)
          (fun i => by
            have h2cl : eval6 gA gB ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
              fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
            have hfe := B.φ_eq_θ _ h2cl
            have hcl := (Complex.abs_re_le_norm _).trans_lt (B.φ_close i _ (hEv_maps _ hξc))
            have hre_diff : |θ i z - hθ0 i| = |(B.φNF i (eval6 gA gB ε (fun j => (ξ z j : ℂ))) - (phi0Base6 i : ℂ)).re| := by
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
              · have h := congrArg Complex.re hfe.1; simp only [Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base6, vec6_0] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.1; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base6, vec6_1] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2.1; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base6, vec6_2] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2.2.1; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base6, vec6_3] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2.2.2.1; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base6, vec6_4] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2.2.2.2; simp only [Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base6, vec6_5] at *; congr 1; linarith
            rw [hre_diff]; push_cast; linarith)
          (fun i => (hcrit_unit z i).1)
          (fun t m => by
            rw [hgz_d1 (t + (m : ℝ) * Real.pi), hgz_d1 t,
              show 2 * (t + (m : ℝ) * Real.pi) = 2 * t + ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
              show 4 * (t + (m : ℝ) * Real.pi) = 4 * t + ((4 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
              show 6 * (t + (m : ℝ) * Real.pi) = 6 * t + ((6 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
              Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
            have h2m : (-1 : ℝ) ^ (2 * m) = 1 := by rw [zpow_mul]; norm_num
            have h4m : (-1 : ℝ) ^ (4 * m) = 1 := by rw [zpow_mul]; norm_num
            have h6m : (-1 : ℝ) ^ (6 * m) = 1 := by rw [zpow_mul]; norm_num
            rw [h2m, h4m, h6m]; simp)
      hθ_sep := fun z i j hij k h => by
        have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 6 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
        have h2open : eval6 gA gB ε (fun m => (ξ z m : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * B.δ1) :=
          fun m => (hEv_maps _ hξc m).trans_lt (by linarith [B.hδ1_pos])
        have hne := B.sin_θ_ne j i hij.symm _ h2open
        have hre := B.real_eqs _ (hRz z).2
        have hi_c : B.θNF i (eval6 gA gB ε (fun m => (ξ z m : ℂ))) = (θ i z : ℂ) :=
          Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.2.2.1 i).1)
        have hj_c : B.θNF j (eval6 gA gB ε (fun m => (ξ z m : ℂ))) = (θ j z : ℂ) :=
          Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.2.2.1 j).1)
        rw [hi_c, hj_c, ← Complex.ofReal_sub, ← Complex.ofReal_sin, h,
          show θ j z + (k : ℝ) * Real.pi - θ j z = (k : ℝ) * Real.pi by ring,
          Real.sin_int_mul_pi, Complex.ofReal_zero] at hne
        exact hne rfl
      hR_val := fun z i => by
        have hv := (hcrit_unit z i).2.2
        fin_cases i <;> simpa [Complex.ofReal_mul] using hv
      hg_crit := fun i => by fin_cases i <;> dsimp <;> first | exact hgA_crit | exact hgB_crit
      v_per := v_per
      v_trans := v_trans
      hv_basis_mem := fun i => by
        fin_cases i <;> dsimp [v_per, v_trans]
        · exact ⟨⟨1, -1, by simp [sub_eq_add_neg]⟩, ⟨1, 0, by simp⟩⟩
        · exact ⟨⟨1, 0, by simp⟩, ⟨0, -1, by simp⟩⟩
        · exact ⟨⟨0, 1, by simp⟩, ⟨-1, 0, by simp⟩⟩
        · exact ⟨⟨1, 1, by simp⟩, ⟨1, 0, by simp⟩⟩
        · exact ⟨⟨1, -2, by push_cast; rw [one_smul, neg_smul]; abel⟩, ⟨0, -1, by simp⟩⟩
        · exact ⟨⟨2, -1, by simp only [Complex.real_smul]; push_cast; ring⟩, ⟨1, 0, by simp⟩⟩
      hv_basis_iff := fun i γ => by
        constructor
        · rintro ⟨m, k, rfl⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [v_per, v_trans, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
          · exact ⟨-k, m + k, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨m, -k, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨k, -m, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨k, m - k, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨m, -(2 * m + k), by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨-k, m + 2 * k, by simp only [Complex.real_smul]; push_cast; ring⟩
        · rintro ⟨p, q, rfl⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [v_per, v_trans, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
          · exact ⟨p + q, -p, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨p, -q, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨-q, p, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨p + q, p, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨p, -(2 * p + q), by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨2 * p + q, -p, by simp only [Complex.real_smul]; push_cast; ring⟩
      hv_linind := fun i a b h => by
        have hΓ_li : ∀ x y : ℝ, x • GammaHex.e1 + y • GammaHex.e2 = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
          have hre : (x + y) * (2 * Real.pi) = 0 := by
            have := congrArg Complex.re hxy
            simp only [GammaHex, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at this; linarith
          have him : (x - y) * (2 * Real.pi / Real.sqrt 3) = 0 := by
            have := congrArg Complex.im hxy
            simp only [GammaHex, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at this; linarith
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          have htb : 2 * Real.pi / Real.sqrt 3 ≠ 0 := div_ne_zero hpi hs3_ne
          have h1 : x + y = 0 := (mul_eq_zero.mp hre).resolve_right hpi
          have h2 : x - y = 0 := (mul_eq_zero.mp him).resolve_right htb
          exact ⟨by linarith, by linarith⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp [v_per, v_trans] at h
        · have h1 := hΓ_li (a + b) (-a) (by simp only [Complex.real_smul] at h ⊢; push_cast; linear_combination h)
          exact ⟨by linarith, by linarith⟩
        · have h1 := hΓ_li a (-b) (by simp only [Complex.real_smul] at h ⊢; push_cast; linear_combination h)
          exact ⟨h1.1, by linarith [h1.2]⟩
        · have h1 := hΓ_li (-b) a (by simp only [Complex.real_smul] at h ⊢; push_cast; linear_combination h)
          exact ⟨h1.2, by linarith [h1.1]⟩
        · have h1 := hΓ_li (a + b) a (by simp only [Complex.real_smul] at h ⊢; push_cast; linear_combination h)
          exact ⟨h1.2, by linarith [h1.1, h1.2]⟩
        · have h1 := hΓ_li a (-(2 * a + b)) (by simp only [Complex.real_smul] at h ⊢; push_cast; linear_combination h)
          exact ⟨h1.1, by linarith [h1.1, h1.2]⟩
        · have h1 := hΓ_li (2 * a + b) (-a) (by simp only [Complex.real_smul] at h ⊢; push_cast; linear_combination h)
          exact ⟨by linarith [h1.2], by linarith [h1.1, h1.2]⟩
      hv_per_eq := fun i z => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [v_per, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        · have h1 := congrFun (hξ_eq1 (z - GammaHex.e2)) 0
          have h2 := congrFun (hξ_eq2 (z - GammaHex.e2)) 0
          rw [sub_add_cancel] at h2; rw [hI_τ1] at h1; rw [hI_τ2] at h2
          simp only [vec6_0] at h1 h2
          rw [show z + (GammaHex.e1 - GammaHex.e2) = (z - GammaHex.e2) + GammaHex.e1 by abel, h1, h2]
        · have h1 := congrFun (hξ_eq1 z) 1; rw [hI_τ1] at h1; simpa [vec6_1] using h1
        · have h2 := congrFun (hξ_eq2 z) 2; rw [hI_τ2] at h2; simpa [vec6_2] using h2
        · have h1 := congrFun (hξ_eq1 (z + GammaHex.e2)) 3
          have h2 := congrFun (hξ_eq2 z) 3
          rw [hI_τ1] at h1; rw [hI_τ2] at h2
          simp only [vec6_3] at h1 h2
          rw [show z + (GammaHex.e1 + GammaHex.e2) = (z + GammaHex.e2) + GammaHex.e1 by abel, h1, h2]; ring
        · have h1 := congrFun (hξ_eq1 (z - (2 : ℝ) • GammaHex.e2)) 4
          have h2a := congrFun (hξ_eq2 (z - (2 : ℝ) • GammaHex.e2)) 4
          have h2b := congrFun (hξ_eq2 (z - GammaHex.e2)) 4
          rw [sub_add_cancel] at h2b
          rw [show (z - (2 : ℝ) • GammaHex.e2) + GammaHex.e2 = z - GammaHex.e2 by rw [two_smul]; abel] at h2a
          rw [hI_τ1] at h1; rw [hI_τ2] at h2a h2b
          simp only [vec6_4] at h1 h2a h2b
          rw [show z + (GammaHex.e1 - (2 : ℝ) • GammaHex.e2) = (z - (2 : ℝ) • GammaHex.e2) + GammaHex.e1 by abel, h1]
          congr 1; linarith
        · have h1a := congrFun (hξ_eq1 (z - GammaHex.e2)) 5
          have h1b := congrFun (hξ_eq1 (z - GammaHex.e2 + GammaHex.e1)) 5
          have h2 := congrFun (hξ_eq2 (z - GammaHex.e2)) 5
          rw [sub_add_cancel] at h2
          rw [hI_τ1] at h1a h1b; rw [hI_τ2] at h2
          simp only [vec6_5] at h1a h1b h2
          rw [show z + ((2 : ℝ) • GammaHex.e1 - GammaHex.e2) = (z - GammaHex.e2 + GammaHex.e1) + GammaHex.e1 by rw [two_smul]; abel,
            h1b, h1a]
          congr 1; linarith
      hv_trans_eq := fun i z => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [v_trans, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        · have h1 := congrFun (hξ_eq1 z) 0; rw [hI_τ1] at h1; simpa [TA6, vec6_0] using h1
        · have h2 := congrFun (hξ_eq2 (z - GammaHex.e2)) 1
          rw [sub_add_cancel, hI_τ2] at h2; simp only [vec6_1] at h2
          rw [show z + -GammaHex.e2 = z - GammaHex.e2 by abel]; dsimp only [TA6] at h2; linarith
        · have h1 := congrFun (hξ_eq1 (z - GammaHex.e1)) 2
          rw [sub_add_cancel, hI_τ1] at h1; simp only [vec6_2] at h1
          rw [show z + -GammaHex.e1 = z - GammaHex.e1 by abel]; dsimp only [TA6] at h1; linarith
        · have h1 := congrFun (hξ_eq1 z) 3; rw [hI_τ1] at h1
          simp only [vec6_3] at h1
          rw [h1]; dsimp only [TB6]; field_simp [hs3_ne]
        · have h2 := congrFun (hξ_eq2 (z - GammaHex.e2)) 4
          rw [sub_add_cancel, hI_τ2] at h2; simp only [vec6_4] at h2
          rw [show z + -GammaHex.e2 = z - GammaHex.e2 by abel]
          have hmul : Real.sqrt 3 * TB6 = 2 * Real.pi := by dsimp only [TB6]; field_simp [hs3_ne]
          linear_combination -Real.sqrt 3 * h2 + hmul
        · have h1 := congrFun (hξ_eq1 z) 5; rw [hI_τ1] at h1
          simp only [vec6_5] at h1
          rw [h1]; dsimp only [TB6]; field_simp [hs3_ne]
      hv_trans_pos := fun i z => by
        have hfd : fderiv ℝ (fun w => (![(1 : ℝ), 1, 1, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3] : Fin 6 → ℝ) i * ξ w i) z (v_trans i) =
            (![(1 : ℝ), 1, 1, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3] : Fin 6 → ℝ) i * fderiv ℝ (fun w => ξ w i) z (v_trans i) := by
          have hd : DifferentiableAt ℝ (fun w => ξ w i) z :=
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).analyticAt _).comp (hξ_an z (Set.mem_univ _))).differentiableAt
          have h1 := hd.hasFDerivAt.const_mul ((![(1 : ℝ), 1, 1, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3] : Fin 6 → ℝ) i)
          rw [h1.fderiv]; simp [smul_eq_mul]
        rw [hfd]
        have hs_pos : 0 < (![(1 : ℝ), 1, 1, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3] : Fin 6 → ℝ) i := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> positivity
        refine mul_pos hs_pos ?_
        obtain ⟨d_i, hd_bd, hd_eq⟩ := hξ_diag z i (v_trans i)
        have hdot0 : 2 * Real.pi / Real.sqrt 3 ≤ (v_trans i).re * Real.cos (phi0Base6 i) + (v_trans i).im * Real.sin (phi0Base6 i) := by
          have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hdiv_le : 2 * Real.pi / Real.sqrt 3 ≤ 2 * Real.pi := div_le_self (by positivity) hs3_ge
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [v_trans, phi0Base6, GammaHex, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
          · simp only [Real.cos_zero, Real.sin_zero]; linarith
          · simp only [Complex.neg_re, Complex.neg_im]
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
              Real.cos_pi_div_three, Real.sin_pi_div_three]
            have heq : -(2 * Real.pi) * -(1 / 2 : ℝ) + -(-(2 * Real.pi / Real.sqrt 3)) * (Real.sqrt 3 / 2) = 2 * Real.pi := by
              field_simp [hs3_ne]; ring
            linarith
          · simp only [Complex.neg_re, Complex.neg_im]
            rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
              Real.cos_pi_div_three, Real.sin_pi_div_three]
            have heq : -(2 * Real.pi) * -(1 / 2 : ℝ) + -(2 * Real.pi / Real.sqrt 3) * -(Real.sqrt 3 / 2) = 2 * Real.pi := by
              field_simp [hs3_ne]; ring
            linarith
          · simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith
          · simp only [Complex.neg_re, Complex.neg_im]
            rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
              Real.cos_pi_div_six, Real.sin_pi_div_six]
            have heq : -(2 * Real.pi) * -(Real.sqrt 3 / 2) + -(-(2 * Real.pi / Real.sqrt 3)) * -(1 / 2 : ℝ) = 2 * Real.pi / Real.sqrt 3 := by
              field_simp [hs3_ne]; ring_nf; rw [hs3_sq]; ring
            linarith
          · rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
            have heq : 2 * Real.pi * (Real.sqrt 3 / 2) + 2 * Real.pi / Real.sqrt 3 * -(1 / 2 : ℝ) = 2 * Real.pi / Real.sqrt 3 := by
              field_simp [hs3_ne]; ring_nf; rw [hs3_sq]; ring
            linarith
        have hφ_c : |(I.φang i (fun m => (ξ z m : ℂ))).re - phi0Base6 i| < Real.pi / 24 := by
          rw [hI_φang]; dsimp only
          have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 6 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
          exact (Complex.abs_re_le_norm _).trans_lt (B.φ_close i _ (hEv_maps _ hξc))
        have hre_le : |(v_trans i).re| ≤ 2 * Real.pi := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [v_trans, vec6_2, vec6_3, vec6_4, vec6_5, GammaHex, abs_of_pos Real.pi_pos]
        have him_le : |(v_trans i).im| ≤ 2 * Real.pi := by
          have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hdiv : 2 * Real.pi / Real.sqrt 3 ≤ 2 * Real.pi := div_le_self (by positivity) hs3_ge
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [v_trans, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, GammaHex, Complex.neg_im, abs_neg] <;>
            (rw [abs_of_pos (div_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num)))]; exact hdiv)
        have hcos_d : |Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base6 i)| ≤ Real.pi / 24 := by
          have hc : |Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base6 i)| ≤
              |(I.φang i (fun m => (ξ z m : ℂ))).re - phi0Base6 i| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
          exact hc.trans hφ_c.le
        have hsin_d : |Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base6 i)| ≤ Real.pi / 24 := by
          have hs : |Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base6 i)| ≤
              |(I.φang i (fun m => (ξ z m : ℂ))).re - phi0Base6 i| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _
          exact hs.trans hφ_c.le
        have hdiff_dot : |((v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
            (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) -
            ((v_trans i).re * Real.cos (phi0Base6 i) + (v_trans i).im * Real.sin (phi0Base6 i))| ≤
            4 * Real.pi * (Real.pi / 24) := by
          rw [show ((v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
              (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) -
              ((v_trans i).re * Real.cos (phi0Base6 i) + (v_trans i).im * Real.sin (phi0Base6 i)) =
              (v_trans i).re * (Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base6 i)) +
              (v_trans i).im * (Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base6 i)) by ring]
          have h1 := abs_add_le ((v_trans i).re * (Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base6 i)))
            ((v_trans i).im * (Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base6 i)))
          rw [abs_mul, abs_mul] at h1
          have ha := mul_le_mul hre_le hcos_d (abs_nonneg _) (by positivity)
          have hb := mul_le_mul him_le hsin_d (abs_nonneg _) (by positivity)
          linarith
        have hdot_pos : 0 < (v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
            (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re := by
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have hlo : Real.pi < 2 * Real.pi / Real.sqrt 3 := by
            rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith [Real.pi_pos]
          nlinarith [(abs_le.mp hdiff_dot).1, hdot0, hlo, Real.pi_pos]
        have hd_neg : d_i ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hd_bd).2]
        nlinarith only [hd_eq, hdot_pos, hd_neg]
    }
    exact morse_bott_4n_critical_circles hM_in
  exact ⟨hΛ_an, hΛ_gt, hΛ_per, hD6, hcF_ok, fun i => ⟨hθ_an i, hθ_per i⟩, hbind, hfirstInt, hfuncInd, hMB⟩

set_option maxHeartbeats 1600000 in
/-- Uniform-in-`M` sextic (`n = 6`) counterexample, gradient bound, & Lipschitz stability engine. -/
theorem sextic_uniform_construction (B : Psi6BaseData) {M : ℝ} (hM : 0 < M) :
    ∃ (εM C_Λ K_E : ℝ) (_ : 0 < εM) (_ : 0 ≤ C_Λ) (_ : 0 ≤ K_E)
      (Λof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, ConformalFactor GammaHex)
      (cFof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, Fin 7 → ℂ → ℝ)
      (ξof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, ℂ → Fin 6 → ℝ)
      (θof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, Fin 6 → ℂ → ℝ),
      (∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
          (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
        let Λ := Λof gA gB hgA hgB ε hε
        let cF := cFof gA gB hgA hgB ε hε
        let ξ := ξof gA gB hgA hgB ε hε
        let θ := θof gA gB hgA hgB ε hε
        let F := evalHomogMom 6 cF
        AnalyticOnNhd ℝ Λ Set.univ ∧
        IsD6Invariant Λ.toFun ∧
        (∀ z, 1 / 2 ≤ Λ z) ∧
        (∀ z, |Λ z - 1| ≤ C_Λ * ε) ∧
        (∀ z, Real.sqrt (partialX Λ z ^ 2 + partialY Λ z ^ 2) ≤ C_Λ * ε) ∧
        (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
        (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) ∧
        (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaHex (θ i)) ∧
        (∀ z, ξ (z + GammaHex.e1) =
          ![ξ z 0 + 2 * Real.pi, ξ z 1, ξ z 2 - 2 * Real.pi,
            ξ z 3 + 2 * Real.pi / Real.sqrt 3, ξ z 4 - 2 * (2 * Real.pi / Real.sqrt 3), ξ z 5 + 2 * Real.pi / Real.sqrt 3]) ∧
        (∀ z, ξ (z + GammaHex.e2) =
          ![ξ z 0 + 2 * Real.pi, ξ z 1 - 2 * Real.pi, ξ z 2,
            ξ z 3 - 2 * Real.pi / Real.sqrt 3, ξ z 4 - 2 * Real.pi / Real.sqrt 3, ξ z 5 + 2 * (2 * Real.pi / Real.sqrt 3)]) ∧
        (∀ z, |ξ z 0 - z.re| < Real.pi / 2 ∧
              |ξ z 1 - (-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
              |ξ z 2 - (-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
              |ξ z 3 - z.im| < Real.pi / 2 ∧
              |ξ z 4 - (-(Real.sqrt 3 / 2) * z.re - (1 / 2 : ℝ) * z.im)| < Real.pi / 2 ∧
              |ξ z 5 - ((Real.sqrt 3 / 2) * z.re - (1 / 2 : ℝ) * z.im)| < Real.pi / 2) ∧
        (∀ (z : ℂ) (i : Fin 6),
          let g6z : ℝ → ℝ := fun t => F (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          let sgn : ℝ := if (i : ℕ) < 3 then -1 else 1
          let target : ℝ := if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re
          deriv g6z (θ i z) = 0 ∧ sgn * g6z (θ i z) = target) ∧
        IsFirstIntegral Λ F ∧
        (∀ E > 0, FunctionallyIndependentOnEnergy Λ F E) ∧
        (∀ z, |Λ z - (1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
          (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
          (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re))| ≤ K_E * ε ^ 2) ∧
        ((∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                   (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                    deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
         (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                   (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                    deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
          ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λ F E 24)) ∧
      (∀ (gA₁ gA₂ gB : AdmissibleProfile)
         (hgA₁ : ∀ z ∈ stripOne, ‖gA₁ z‖ ≤ M) (hgA₂ : ∀ z ∈ stripOne, ‖gA₂ z‖ ≤ M)
         (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
         (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM) (Δg : ℝ), 0 ≤ Δg →
         (∀ z ∈ stripOne, ‖gA₁ z - gA₂ z‖ ≤ Δg) →
         (∀ z, |Λof gA₁ gB hgA₁ hgB ε hε z - Λof gA₂ gB hgA₂ hgB ε hε z| ≤ K_E * ε * Δg) ∧
         (∀ z,
           let lin (gA : AdmissibleProfile) : ℝ :=
             1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
               (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
               (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
               (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
               (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
               (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
           |(Λof gA₁ gB hgA₁ hgB ε hε z - lin gA₁) - (Λof gA₂ gB hgA₂ hgB ε hε z - lin gA₂)| ≤ K_E * ε ^ 2 * Δg)) := by
  let C0 : ℝ := C0OfN6 B M
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hR_pos : 0 < RboxHex := by unfold RboxHex; linarith [norm_nonneg GammaHex.e1, norm_nonneg GammaHex.e2]
  have hA6_pos : 0 < A6Const := by unfold A6Const; positivity
  obtain ⟨hε0_pos, _, _, K_lip, hKlip_nn, _, φOf, Sof, hAll, hLip⟩ := quasiperiodicity_n6_uniform B hM
  let ε0 : ℝ := min (B.δ1 / M) (1 / (6048 * A6Const * C0))
  obtain ⟨_, Ku2, _, _, _, hKu2_nn, _, _, _, hu2_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.u2_holo
  obtain ⟨_, Kv2, _, _, _, hKv2_nn, _, _, _, hv2_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.v2_holo
  obtain ⟨_, Ku4, _, _, _, hKu4_nn, _, _, _, hu4_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.u4_holo
  obtain ⟨_, Kv4, _, _, _, hKv4_nn, _, _, _, hv4_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.v4_holo
  obtain ⟨_, _, MΛ_der, _, _, _, hMΛd_nn, _, _, _, hΛ_der_bd, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.Λ_holo
  have hΛ_der1 : ∀ j : Fin 6, fderiv ℂ B.ΛNF (fun _ => 1) (Pi.single j 1) = (1 / 18 : ℂ) :=
    fderiv_eq_of_quad_approx B.hδ1_pos B.hδ1_lt B.hCquad_nonneg B.Λ_holo (fun _ => (1 / 18 : ℂ)) (fun R hR => by
      have h := B.Λ_quad R hR; rw [Finset.mul_sum] at h; exact h)
  obtain ⟨K_Q, hKQ_nn, hQ_lip⟩ := holo_order2_remainder_lipschitz B.hδ1_pos B.hδ1_lt B.Λ_holo (fun _ => (1 / 18 : ℂ)) hΛ_der1
  let C_S : ℝ := 2 * (Real.exp (alphaWeight * (RboxHex + 1 / 4)) * (6048 * A6Const * C0 * phi0HInfty.weightedNorm) +
    3 * (5 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) ^ 2 * C0)
  have hCS_nn : 0 ≤ C_S := by have := phi0HInfty.weightedNorm_nonneg; positivity
  let K_η : ℝ := 2 * max (B.Kφ * M * (2 * RboxHex + 2)) C_S + 1
  have hKη_pos : 0 < K_η := by have : 0 ≤ max (B.Kφ * M * (2 * RboxHex + 2)) C_S := le_trans hCS_nn (le_max_right _ _); linarith
  let ε1 : ℝ := min ε0 (1 / (30 * (RboxHex + 1 / 4 + 3 / 8) * C0))
  let ε2 : ℝ := min (Real.pi / (32 * K_η)) (1 / (864 * (RboxHex + 1) * (B.Mφ_der * M + 1)))
  let ε3 : ℝ := min (1 / (192 * (C_S + 1))) (1 / (4 * ((Ku2 + Kv2 + Ku4 + Kv4) * M + 1)))
  let εM : ℝ := min ε1 (min ε2 ε3)
  have hεM_pos : 0 < εM := by
    have h1 : 0 < ε1 := lt_min hε0_pos (by positivity)
    have h2 : 0 < ε2 := lt_min (div_pos Real.pi_pos (by positivity)) (by have := B.hMφ_der_nonneg; positivity)
    have h3 : 0 < ε3 := lt_min (by positivity) (by positivity)
    exact lt_min h1 (lt_min h2 h3)
  have hεM_le_ε0 : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → ε ∈ Set.Ioc 0 ε0 := fun hε =>
    ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεM_le_δ1 : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → ε * M ≤ B.δ1 := fun hε =>
    (le_div_iff₀ hM).mp ((hεM_le_ε0 hε).2.trans (min_le_left _ _))
  have hsmall_box_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 3 * (5 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) * C0 * ε ≤ 1 / 2 := fun {ε} hε => by
    have h1 : ε ≤ 1 / (30 * (RboxHex + 1 / 4 + 3 / 8) * C0) := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 30 * (RboxHex + 1 / 4 + 3 / 8) * C0)).mp h1; linarith only [h2]
  have hη_lt_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → K_η * ε < Real.pi / 16 := fun {ε} hε => by
    have h1 : ε ≤ Real.pi / (32 * K_η) := hε.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 32 * K_η)).mp h1; nlinarith [Real.pi_pos]
  have hφd_sm_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → B.Mφ_der * (18 * M) * ε ≤ 1 / (8 * (6 : ℝ) * (RboxHex + 1)) := fun {ε} hε => by
    have h1 : ε ≤ 1 / (864 * (RboxHex + 1) * (B.Mφ_der * M + 1)) :=
      hε.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hden : 0 < 864 * (RboxHex + 1) * (B.Mφ_der * M + 1) := by have := B.hMφ_der_nonneg; positivity
    have h2 := (le_div_iff₀ hden).mp h1
    rw [le_div_iff₀ (by positivity : 0 < 8 * (6 : ℝ) * (RboxHex + 1))]
    nlinarith [hε.1, hR_pos, B.hMφ_der_nonneg, hM]
  have hSd_sm_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 8 * C_S * ε ≤ 1 / (4 * (6 : ℝ)) := fun {ε} hε => by
    have h1 : ε ≤ 1 / (192 * (C_S + 1)) := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 192 * (C_S + 1))).mp h1; nlinarith [hε.1, hCS_nn]
  have hI_ex : ∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
      (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
      ∃ I : HodographInput 6 GammaHex,
        I.C0 = C0 ∧ I.ε = ε ∧ I.φ0 = phi0Base6 ∧
        I.φang = (fun i ξ => B.φNF i (eval6 gA gB ε ξ)) ∧ I.S = Sof gA gB hgA hgB ε (hεM_le_ε0 hε) ∧
        I.τ1 = ![TA6, 0, -TA6, TB6, -(2 * TB6), TB6] ∧
        I.τ2 = ![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6] ∧
        I.R_box = RboxHex ∧ I.η0 = K_η * ε := fun gA gB hgA hgB ε hε => by
    have hA := hAll gA gB hgA hgB ε (hεM_le_ε0 hε)
    exact sextic_mkHodographInput B hM gA gB hgA hgB hε.1 (hεM_le_δ1 hε)
      (φOf gA gB hgA hgB ε (hεM_le_ε0 hε)).1 (φOf gA gB hgA hgB ε (hεM_le_ε0 hε)).2
      (Sof gA gB hgA hgB ε (hεM_le_ε0 hε))
      hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.1
      (fun ξ hξ i => (hA.2.2.2.2.2.2.2.2.2.2 ξ hξ i).1)
      (hsmall_box_of hε) rfl (by dsimp only [K_η, C_S, C0]; linarith) (hη_lt_of hε) (hφd_sm_of hε) (hSd_sm_of hε)
  let Iof := fun gA gB hgA hgB ε hε => Classical.choose (hI_ex gA gB hgA hgB ε hε)
  have hIof := fun gA gB hgA hgB ε hε => Classical.choose_spec (hI_ex gA gB hgA hgB ε hε)
  let ξof := fun gA gB hgA hgB ε hε => Classical.choose (real_hodograph_recovery (Iof gA gB hgA hgB ε hε))
  have hξof := fun gA gB hgA hgB ε hε => Classical.choose_spec (real_hodograph_recovery (Iof gA gB hgA hgB ε hε))
  have hfrom : ∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
      (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
      let ξ := ξof gA gB hgA hgB ε hε
      let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let w0fun : ℂ → ℝ := fun z => (B.w0NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let u2fun : ℂ → ℝ := fun z => (B.u2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let v2fun : ℂ → ℝ := fun z => (B.v2NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let u4fun : ℂ → ℝ := fun z => (B.u4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let v4fun : ℂ → ℝ := fun z => (B.v4NF (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let cF : Fin 7 → ℂ → ℝ :=
        ![fun z => w0fun z - u2fun z + u4fun z - 1,
          fun z => 2 * v2fun z - 4 * v4fun z,
          fun z => 3 * w0fun z - u2fun z - 5 * u4fun z + 15,
          fun z => 4 * v2fun z,
          fun z => 3 * w0fun z + u2fun z - 5 * u4fun z - 15,
          fun z => 2 * v2fun z + 4 * v4fun z,
          fun z => w0fun z + u2fun z + u4fun z + 1]
      let θ : Fin 6 → ℂ → ℝ := fun i z => (B.θNF i (eval6 gA gB ε (fun j => (ξ z j : ℂ)))).re
      AnalyticOnNhd ℝ Λfun Set.univ ∧ (∀ z, 1 / 2 < Λfun z) ∧ IsLatticePeriodic GammaHex Λfun ∧
      IsD6Invariant Λfun ∧
      (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
      (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaHex (θ i)) ∧
      (∀ (z : ℂ) (i : Fin 6),
        let g6z : ℝ → ℝ := fun t => evalHomogMom 6 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        let sgn : ℝ := if (i : ℕ) < 3 then -1 else 1
        let target : ℝ := if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re
        deriv g6z (θ i z) = 0 ∧ sgn * g6z (θ i z) = target) ∧
      IsFirstIntegral Λfun (evalHomogMom 6 cF) ∧
      (∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 6 cF) E) ∧
      ((∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                 (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                  deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
       (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                 (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                  deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
        ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λfun (evalHomogMom 6 cF) E 24) := by
    intro gA gB hgA hgB ε hε
    have hA := hAll gA gB hgA hgB ε (hεM_le_ε0 hε)
    have hI := hIof gA gB hgA hgB ε hε
    have hξ := hξof gA gB hgA hgB ε hε
    have hR1_of : ∀ z : ℂ, ‖eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
      intro z; rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε.1.le)]; intro j
      by_cases hj : (j : ℕ) < 3
      · simp only [Pi.sub_apply, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h),
          add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      · simp only [Pi.sub_apply, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj),
          add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 3 : ℂ) * (ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
    have h1_mem : (fun _ : Fin 6 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun _ => by simp [B.hδ1_pos.le]
    have huv_sm : ∀ z : ℂ,
        ‖B.u2NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ +
        ‖B.v2NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ +
        ‖B.u4NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ +
        ‖B.v4NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ < 1 / 2 := by
      intro z
      have hξc : (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) ∈ stripD 6 := fun j => by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1 / 2; simp
      have hR := eval6_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) hξc
      have hu2 : ‖B.u2NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ ≤ Ku2 * (M * ε) := by
        simpa [B.base_vals.2.1] using (hu2_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) hKu2_nn)
      have hv2 : ‖B.v2NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ ≤ Kv2 * (M * ε) := by
        simpa [B.base_vals.2.2.1] using (hv2_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) hKv2_nn)
      have hu4 : ‖B.u4NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ ≤ Ku4 * (M * ε) := by
        simpa [B.base_vals.2.2.2.1] using (hu4_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) hKu4_nn)
      have hv4 : ‖B.v4NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ ≤ Kv4 * (M * ε) := by
        simpa [B.base_vals.2.2.2.2.1] using (hv4_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) hKv4_nn)
      have h3 : ε ≤ 1 / (4 * ((Ku2 + Kv2 + Ku4 + Kv4) * M + 1)) :=
        hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h4 := (le_div_iff₀ (by positivity : 0 < 4 * ((Ku2 + Kv2 + Ku4 + Kv4) * M + 1))).mp h3
      nlinarith [hε.1]
    exact sextic_from_hodograph B hM gA gB hgA hgB hε.1 (hεM_le_δ1 hε) (Iof gA gB hgA hgB ε hε)
      hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.2.1 hI.2.2.2.2.2.2.1
      (fun ζ hζ i => by
        rw [hI.2.2.2.2.1]
        have hs := hA.2.2.2.2.2.2.2.2.2.2 ζ hζ i
        exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)
      (ξof gA gB hgA hgB ε hε) hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2.1 hξ.2.2.2.2.1 hξ.2.2.2.2.2.1
      hξ.2.2.2.2.2.2.1 hξ.2.2.2.2.2.2.2.2.2 huv_sm
  let Λof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 εM, ConformalFactor GammaHex :=
    fun gA gB hgA hgB ε hε =>
      { toFun := fun z => (B.ΛNF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
        continuous := continuous_iff_continuousAt.mpr fun z => ((hfrom gA gB hgA hgB ε hε).1 z (Set.mem_univ _)).continuousAt
        periodic := (hfrom gA gB hgA hgB ε hε).2.2.1
        pos := fun z => lt_trans (by norm_num) ((hfrom gA gB hgA hgB ε hε).2.1 z) }
  let cFof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 εM, Fin 7 → ℂ → ℝ :=
    fun gA gB hgA hgB ε hε =>
      let w0fun := fun z => (B.w0NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      let u2fun := fun z => (B.u2NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      let v2fun := fun z => (B.v2NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      let u4fun := fun z => (B.u4NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      let v4fun := fun z => (B.v4NF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      ![fun z => w0fun z - u2fun z + u4fun z - 1,
        fun z => 2 * v2fun z - 4 * v4fun z,
        fun z => 3 * w0fun z - u2fun z - 5 * u4fun z + 15,
        fun z => 4 * v2fun z,
        fun z => 3 * w0fun z + u2fun z - 5 * u4fun z - 15,
        fun z => 2 * v2fun z + 4 * v4fun z,
        fun z => w0fun z + u2fun z + u4fun z + 1]
  let θof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 εM, Fin 6 → ℂ → ℝ :=
    fun gA gB hgA hgB ε hε i z => (B.θNF i (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
  -- Explicit uniform constants (`C_Λ` covers both `|Λ - 1|` and `‖∇Λ‖`!)
  let C_Λ : ℝ := max (B.KΛ * M) (864 * MΛ_der * M)
  let M_S2 : ℝ := C_S * εM + (RboxHex + 3 / 8)
  let K_Sdiff : ℝ := 2 * (Real.exp (alphaWeight * RboxHex) * K_lip +
    (5 : ℝ) * (RboxHex + 3 / 8) * (3 * K_lip + C0 * εM * K_lip) * M_S2)
  let K_res : ℝ := RboxHex * B.Kφ + K_Sdiff
  let K_ξ : ℝ := 2 * K_res
  let K_E1 : ℝ := 36 * B.Cquad * M ^ 2 + 4 * M * K_η
  let K_E2 : ℝ := B.KΛ * (1 + 4 * M * K_ξ * εM)
  let K_E3 : ℝ := K_Q * M * (1 + 4 * M * K_ξ * εM) + 4 * K_η + 2 * M * K_ξ
  let K_E : ℝ := max K_E1 (max K_E2 K_E3)
  have hCΛ_nn : 0 ≤ C_Λ := le_trans (mul_nonneg B.hKΛ_nonneg hM.le) (le_max_left _ _)
  have hMS2_nn : 0 ≤ M_S2 := by positivity
  have hKSdiff_nn : 0 ≤ K_Sdiff := by positivity
  have hKres_nn : 0 ≤ K_res := by have := B.hKφ_nonneg; positivity
  have hKξ_nn : 0 ≤ K_ξ := by positivity
  have hKE1_nn : 0 ≤ K_E1 := by have := B.hCquad_nonneg; positivity
  have hKE_nn : 0 ≤ K_E := le_trans hKE1_nn (le_max_left _ _)
  have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hflat6 : ∀ z : ℂ,
      flatProj phi0Base6 z 0 = z.re ∧
      flatProj phi0Base6 z 1 = -(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im ∧
      flatProj phi0Base6 z 2 = -(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im ∧
      flatProj phi0Base6 z 3 = z.im ∧
      flatProj phi0Base6 z 4 = -(Real.sqrt 3 / 2) * z.re - (1 / 2 : ℝ) * z.im ∧
      flatProj phi0Base6 z 5 = (Real.sqrt 3 / 2) * z.re - (1 / 2 : ℝ) * z.im := by
    intro z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold flatProj phi0Base6
    · simp
    · simp only [vec6_1,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp only [vec6_2,
        show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp [vec6_3]
    · simp only [vec6_4,
        show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    · simp only [vec6_5,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  refine ⟨εM, C_Λ, K_E, hεM_pos, hCΛ_nn, hKE_nn, Λof, cFof, ξof, θof, ?_, ?_⟩
  · -- Part (A): Per-profile properties
    intro gA gB hgA hgB ε hε
    have hf := hfrom gA gB hgA hgB ε hε
    have hI := hIof gA gB hgA hgB ε hε
    have hξ := hξof gA gB hgA hgB ε hε
    have hξc : ∀ z, (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) ∈ stripD 6 := fun z j => by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1 / 2; simp
    refine ⟨hf.1, hf.2.2.2.1, fun z => (hf.2.1 z).le, ?_, ?_, hf.2.2.2.2.1,
      fun i z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).analyticAt _).comp (hξ.1 z (Set.mem_univ _)),
      hf.2.2.2.2.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, ?_, hf.2.2.2.2.2.2.2.2.2⟩
    · -- `|Λ z - 1| ≤ C_Λ * ε`
      intro z
      have hR := eval6_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) (hξc z)
      have h1_mem : (fun _ : Fin 6 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun _ => by simp [B.hδ1_pos.le]
      have hdist : ‖eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε.1.le)]; intro j
        by_cases hj : (j : ℕ) < 3
        · simp only [Pi.sub_apply, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        · simp only [Pi.sub_apply, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 3 : ℂ) * (ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have h1 := (Complex.abs_re_le_norm (B.ΛNF (eval6 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ))) - 1)).trans
        (by simpa [B.base_vals.2.2.2.2.2] using (B.Λ_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left hdist B.hKΛ_nonneg))
      have hle : B.KΛ * M ≤ C_Λ := le_max_left _ _
      exact h1.trans (by nlinarith [hle, hε.1])
    · -- `Real.sqrt (partialX Λ z ^ 2 + partialY Λ z ^ 2) ≤ C_Λ * ε`
      intro z
      let ξz := ξof gA gB hgA hgB ε hε z
      have hscA := admissible_scaled_bounds gA hM.le hgA (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      have hscB := admissible_scaled_bounds gB hM.le hgB (s := Real.sqrt 3) (r := 1 / 10)
        (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
        (by have : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
            linarith)
      have hEv_open : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
        fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (eval6_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) hζ)
      have hΛ_comp_holo : DifferentiableOn ℂ (fun ζ => B.ΛNF (eval6 gA gB ε ζ)) (stripD 6) :=
        B.Λ_holo.comp (eval6_diff_on gA gB ε) hEv_open
      have hΛ_real : ∀ η : Fin 6 → ℝ, (B.ΛNF (eval6 gA gB ε (fun j => (η j : ℂ)))).im = 0 := fun η => by
        have hηc : (fun j => (η j : ℂ)) ∈ stripD 6 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
        let R : Fin 6 → ℝ := fun j => if (j : ℕ) < 3 then 1 + ε * (gA (η j)).re else 1 + ε * (gB (Real.sqrt 3 * η j)).re
        have hRc : eval6 gA gB ε (fun j => (η j : ℂ)) = fun j => (R j : ℂ) := by
          ext j; by_cases hj : (j : ℕ) < 3
          · have hgx : gA (η j : ℂ) = ((gA (η j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (η j)])
            dsimp only [eval6, R]; rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
          · have hgx : gB ((Real.sqrt 3 * η j : ℝ) : ℂ) = ((gB ((Real.sqrt 3 * η j : ℝ) : ℂ)).re : ℂ) :=
              Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 3 * η j))
            dsimp only [eval6, R]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
              show (Real.sqrt 3 : ℂ) * (η j : ℂ) = ((Real.sqrt 3 * η j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
        have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
          have h := eval6_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) hηc j; rw [hRc] at h
          have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
          linarith [B.hδ1_pos]
        rw [hRc]; exact (B.real_eqs R hRbd).2.2.2.2.2.1
      have hΛ_an_R := analyticOnNhd_re_of_holo_stripD hΛ_comp_holo hΛ_real
      have hΛ_R_at : DifferentiableAt ℝ (fun η : Fin 6 → ℝ => (B.ΛNF (eval6 gA gB ε (fun j => (η j : ℂ)))).re) ξz :=
        (hΛ_an_R.1 ξz (Set.mem_univ _)).differentiableAt
      have hξ_at : DifferentiableAt ℝ (ξof gA gB hgA hgB ε hε) z := (hξ.1 z (Set.mem_univ _)).differentiableAt
      have hdir_bd : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ (Λof gA gB hgA hgB ε hε).toFun z v| ≤ 432 * MΛ_der * M * ε := by
        intro v hv
        have hc := (hΛ_R_at.hasFDerivAt.comp z hξ_at.hasFDerivAt).fderiv
        have hfv : fderiv ℝ (Λof gA gB hgA hgB ε hε).toFun z v =
            fderiv ℝ (fun η : Fin 6 → ℝ => (B.ΛNF (eval6 gA gB ε (fun j => (η j : ℂ)))).re) ξz (fderiv ℝ (ξof gA gB hgA hgB ε hε) z v) :=
          congrArg (fun L => L v) hc
        rw [hfv]
        have hdecomp : fderiv ℝ (ξof gA gB hgA hgB ε hε) z v =
            ∑ j : Fin 6, (fderiv ℝ (ξof gA gB hgA hgB ε hε) z v j) • Pi.single j (1 : ℝ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum]
        have hterm : ∀ j : Fin 6, |fderiv ℝ (fun η : Fin 6 → ℝ => (B.ΛNF (eval6 gA gB ε (fun m => (η m : ℂ)))).re) ξz
            ((fderiv ℝ (ξof gA gB hgA hgB ε hε) z v j) • Pi.single j (1 : ℝ))| ≤ 72 * MΛ_der * M * ε := fun j => by
          rw [map_smul, smul_eq_mul, abs_mul, hΛ_an_R.2 ξz j]
          have hξj : |fderiv ℝ (ξof gA gB hgA hgB ε hε) z v j| ≤ 4 := by
            have hpi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) j).hasFDerivAt.comp z hξ_at.hasFDerivAt).fderiv
            have heq : fderiv ℝ (ξof gA gB hgA hgB ε hε) z v j = fderiv ℝ (fun w => ξof gA gB hgA hgB ε hε w j) z v :=
              (congrArg (fun L => L v) hpi).symm
            rw [heq, ← Real.norm_eq_abs]
            exact (ContinuousLinearMap.le_opNorm _ v).trans (by rw [hv, mul_one]; exact hξ.2.2.2.2.2.2.2.2.1 z j)
          have hfd_c := fderiv_comp_eval6 B.Λ_holo gA gB ε (hξc z) (hEv_open _ (hξc z)) j
          have hcd_le : ‖eval6CoordDeriv gA gB ε j (ξz j : ℂ)‖ ≤ 18 * M * ε := by
            by_cases hj : (j : ℕ) < 3
            · simp only [eval6CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
              have h2 := hscA.2.2.2 (ξz j : ℂ) (hξc z j); simp only [Complex.ofReal_one, one_mul] at h2
              have h2' : ‖deriv gA (ξz j : ℂ)‖ ≤ 18 * M := by linarith
              exact (mul_le_mul_of_nonneg_left h2' hε.1.le).trans_eq (by ring)
            · simp only [eval6CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
              have h2 := hscB.2.2.2 (ξz j : ℂ) (hξc z j)
              have hs3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              have h2' : ‖deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξz j : ℂ)‖ ≤ 18 * M := by nlinarith
              exact (mul_le_mul_of_nonneg_left h2' hε.1.le).trans_eq (by ring)
          have hΛj : |(fderiv ℂ (fun η => B.ΛNF (eval6 gA gB ε η)) (fun m => (ξz m : ℂ)) (Pi.single j 1)).re| ≤ MΛ_der * (18 * M * ε) := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [hfd_c, norm_mul]
            exact mul_le_mul (hΛ_der_bd j _ (eval6_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) (hξc z)))
              hcd_le (norm_nonneg _) hMΛd_nn
          exact (mul_le_mul hξj hΛj (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        calc |∑ j : Fin 6, _| ≤ ∑ j : Fin 6, |fderiv ℝ (fun η : Fin 6 → ℝ => (B.ΛNF (eval6 gA gB ε (fun m => (η m : ℂ)))).re) ξz
                ((fderiv ℝ (ξof gA gB hgA hgB ε hε) z v j) • Pi.single j (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 6, (72 * MΛ_der * M * ε) := Finset.sum_le_sum fun j _ => hterm j
          _ = 432 * MΛ_der * M * ε := by simp [Finset.sum_const]; ring
      have hx := hdir_bd 1 (by simp)
      have hy := hdir_bd Complex.I (by simp)
      have hsq : partialX (Λof gA gB hgA hgB ε hε).toFun z ^ 2 + partialY (Λof gA gB hgA hgB ε hε).toFun z ^ 2 ≤
          (864 * MΛ_der * M * ε) ^ 2 := by
        have hx2 : partialX (Λof gA gB hgA hgB ε hε).toFun z ^ 2 ≤ (432 * MΛ_der * M * ε) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        have hy2 : partialY (Λof gA gB hgA hgB ε hε).toFun z ^ 2 ≤ (432 * MΛ_der * M * ε) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
        nlinarith [sq_nonneg (432 * MΛ_der * M * ε)]
      have hε_pos : 0 < ε := hε.1
      have hsr : Real.sqrt (partialX (Λof gA gB hgA hgB ε hε).toFun z ^ 2 + partialY (Λof gA gB hgA hgB ε hε).toFun z ^ 2) ≤
          864 * MΛ_der * M * ε :=
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hle : 864 * MΛ_der * M ≤ C_Λ := le_max_right _ _
      exact hsr.trans (by nlinarith [hle, hε.1])
    · intro z
      have hτ1 : (Iof gA gB hgA hgB ε hε).τ1 = ![TA6, 0, -TA6, TB6, -(2 * TB6), TB6] := hI.2.2.2.2.2.1
      ext i
      have h1 : ξof gA gB hgA hgB ε hε (z + GammaHex.e1) i = ξof gA gB hgA hgB ε hε z i + (Iof gA gB hgA hgB ε hε).τ1 i :=
        congrFun (hξ.2.2.2.2.1 z) i
      rw [h1, hτ1]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [TA6, TB6, vec6_2, vec6_3, vec6_4, vec6_5, sub_eq_add_neg]
    · intro z
      have hτ2 : (Iof gA gB hgA hgB ε hε).τ2 = ![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6] := hI.2.2.2.2.2.2.1
      ext i
      have h1 : ξof gA gB hgA hgB ε hε (z + GammaHex.e2) i = ξof gA gB hgA hgB ε hε z i + (Iof gA gB hgA hgB ε hε).τ2 i :=
        congrFun (hξ.2.2.2.2.2.1 z) i
      rw [h1, hτ2]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [TA6, TB6, vec6_2, vec6_3, vec6_4, vec6_5, sub_eq_add_neg]
    · intro z
      have hφ0 : (Iof gA gB hgA hgB ε hε).φ0 = phi0Base6 := hI.2.2.1
      have hη0 : (Iof gA gB hgA hgB ε hε).η0 = K_η * ε := hI.2.2.2.2.2.2.2.2
      have hcl : ∀ i : Fin 6, |ξof gA gB hgA hgB ε hε z i - flatProj phi0Base6 z i| ≤ 2 * (K_η * ε) := fun i => by
        have h : |ξof gA gB hgA hgB ε hε z i - flatProj (Iof gA gB hgA hgB ε hε).φ0 z i| ≤ 2 * (Iof gA gB hgA hgB ε hε).η0 := hξ.2.1 z i
        rwa [hφ0, hη0] at h
      have hlt := hη_lt_of hε
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← (hflat6 z).1]; linarith [hcl 0, Real.pi_pos]
      · rw [← (hflat6 z).2.1]; linarith [hcl 1, Real.pi_pos]
      · rw [← (hflat6 z).2.2.1]; linarith [hcl 2, Real.pi_pos]
      · rw [← (hflat6 z).2.2.2.1]; linarith [hcl 3, Real.pi_pos]
      · rw [← (hflat6 z).2.2.2.2.1]; linarith [hcl 4, Real.pi_pos]
      · rw [← (hflat6 z).2.2.2.2.2]; linarith [hcl 5, Real.pi_pos]
    · -- `O(ε²)` first-order expansion of `Λ`
      intro z
      have hR := eval6_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) (hξc z)
      have hq := (Complex.abs_re_le_norm _).trans (B.Λ_quad _ hR)
      let ξz := ξof gA gB hgA hgB ε hε z
      have hq_re : (B.ΛNF (eval6 gA gB ε (fun j => (ξz j : ℂ))) -
          (1 + (1 / 18 : ℂ) * ∑ j : Fin 6, (eval6 gA gB ε (fun j => (ξz j : ℂ)) j - 1))).re =
          Λof gA gB hgA hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re + (gA (ξz 2 : ℂ)).re +
            (gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re)) := by
        have h118 : (1 / 18 : ℂ) = ((1 / 18 : ℝ) : ℂ) := by norm_num
        rw [Fin.sum_univ_six, h118]
        dsimp only [Λof, ξz, eval6]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl,
          Nat.reduceLT, ↓reduceIte, add_sub_cancel_left, Complex.ofReal_mul]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, zero_mul, sub_zero]
        ring
      have hsum_R : ∑ j : Fin 6, ‖eval6 gA gB ε (fun m => (ξz m : ℂ)) j - 1‖ ≤ 6 * M * ε := by
        have h1 : ∀ j : Fin 6, ‖eval6 gA gB ε (fun m => (ξz m : ℂ)) j - 1‖ ≤ M * ε := fun j => by
          by_cases hj : (j : ℕ) < 3
          · simp only [eval6, ite_eq_left_iff.mpr (fun h => absurd hj h), add_sub_cancel_left,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξz j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
          · simp only [eval6, ite_eq_right_iff.mpr (fun h => absurd h hj), add_sub_cancel_left,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 3 : ℂ) * (ξz j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        rw [Fin.sum_univ_six]; linarith [h1 0, h1 1, h1 2, h1 3, h1 4, h1 5]
      rw [hq_re] at hq
      have hq' : |Λof gA gB hgA hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re + (gA (ξz 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re))| ≤
          36 * B.Cquad * M ^ 2 * ε ^ 2 := by
        have hsq : (∑ j : Fin 6, ‖eval6 gA gB ε (fun m => (ξz m : ℂ)) j - 1‖) ^ 2 ≤ (6 * M * ε) ^ 2 := by
          gcongr
        calc _ ≤ B.Cquad * (6 * M * ε) ^ 2 := hq.trans (mul_le_mul_of_nonneg_left hsq B.hCquad_nonneg)
          _ = 36 * B.Cquad * M ^ 2 * ε ^ 2 := by ring
      have hφ0 : (Iof gA gB hgA hgB ε hε).φ0 = phi0Base6 := hI.2.2.1
      have hη0 : (Iof gA gB hgA hgB ε hε).η0 = K_η * ε := hI.2.2.2.2.2.2.2.2
      have hcl_i : ∀ i : Fin 6, |ξz i - flatProj phi0Base6 z i| ≤ 2 * (K_η * ε) := fun i => by
        have h : |ξz i - flatProj (Iof gA gB hgA hgB ε hε).φ0 z i| ≤ 2 * (Iof gA gB hgA hgB ε hε).η0 := hξ.2.1 z i
        rwa [hφ0, hη0] at h
      have hε_pos : 0 < ε := hε.1
      have hdA : ∀ i : Fin 6, |(gA (ξz i : ℂ)).re - (gA (flatProj phi0Base6 z i : ℂ)).re| ≤ 8 * M * K_η * ε := fun i => by
        have h1 := admissible_real_lip gA hM.le (s := 1) one_pos hgA (ξz i) (flatProj phi0Base6 z i)
        simp only [one_mul, mul_one] at h1
        calc _ ≤ 2 * M * |ξz i - flatProj phi0Base6 z i| := h1
          _ ≤ 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left (hcl_i i) (by positivity)
          _ ≤ 8 * M * K_η * ε := by
            have hnn : 0 ≤ M * K_η * ε := mul_nonneg (mul_nonneg hM.le hKη_pos.le) hε_pos.le
            linarith only [hnn]
      have hdB : ∀ i : Fin 6, |(gB ((Real.sqrt 3 * ξz i : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z i : ℝ) : ℂ)).re| ≤
          8 * M * K_η * ε := fun i => by
        have h1 := admissible_real_lip gB hM.le (s := Real.sqrt 3) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξz i) (flatProj phi0Base6 z i)
        calc _ ≤ 2 * Real.sqrt 3 * M * |ξz i - flatProj phi0Base6 z i| := h1
          _ ≤ 2 * 2 * M * |ξz i - flatProj phi0Base6 z i| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
          _ ≤ 2 * 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left (hcl_i i) (by positivity)
          _ = 8 * M * K_η * ε := by ring
      have hf4 : Real.sqrt 3 * flatProj phi0Base6 z 4 = -(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im := by
        rw [(hflat6 z).2.2.2.2.1]; ring_nf; rw [hs3_sq]; ring
      have hf5 : Real.sqrt 3 * flatProj phi0Base6 z 5 = (3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im := by
        rw [(hflat6 z).2.2.2.2.2]; ring_nf; rw [hs3_sq]; ring
      rw [← hf4, ← hf5, ← (hflat6 z).2.2.1, ← (hflat6 z).2.1, ← (hflat6 z).2.2.2.1, ← (hflat6 z).1]
      have hlin_diff : |(1 / 18 : ℝ) * ε * (((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) +
          ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re) +
          ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 5 : ℝ) : ℂ)).re))| ≤
          4 * M * K_η * ε ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 18 : ℝ) * ε)]
        have hsum_le : |((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) +
            ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re) +
            ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 5 : ℝ) : ℂ)).re)| ≤
            48 * M * K_η * ε := by
          have ht1 := abs_add_le ((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re)
          have ht2 := abs_add_le (((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re))
            ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re)
          have ht3 := abs_add_le ((((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re)) +
            ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re))
            ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re)
          have ht4 := abs_add_le (((((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re)) +
            ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re)) +
            ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re))
            ((gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re)
          have ht5 := abs_add_le ((((((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re)) +
            ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re)) +
            ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re)) +
            ((gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re))
            ((gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 5 : ℝ) : ℂ)).re)
          have ha0 := hdA 0; have ha1 := hdA 1; have ha2 := hdA 2
          have hb3 := hdB 3; have hb4 := hdB 4; have hb5 := hdB 5
          linarith only [ht1, ht2, ht3, ht4, ht5, ha0, ha1, ha2, hb3, hb4, hb5]
        have hnn : 0 ≤ M * K_η * ε ^ 2 := mul_nonneg (mul_nonneg hM.le hKη_pos.le) (sq_nonneg ε)
        calc (1 / 18 : ℝ) * ε * _ ≤ (1 / 18 : ℝ) * ε * (48 * M * K_η * ε) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ 4 * M * K_η * ε ^ 2 := by linarith only [hnn]
      have heq : Λof gA gB hgA hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA (flatProj phi0Base6 z 0 : ℂ)).re +
          (gA (flatProj phi0Base6 z 1 : ℂ)).re + (gA (flatProj phi0Base6 z 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re +
          (gB ((Real.sqrt 3 * flatProj phi0Base6 z 5 : ℝ) : ℂ)).re)) =
          (Λof gA gB hgA hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re + (gA (ξz 2 : ℂ)).re +
            (gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re))) +
          (1 / 18 : ℝ) * ε * (((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) +
            ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re) +
            ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 5 : ℝ) : ℂ)).re)) := by ring
      rw [heq]
      have htri := abs_add_le
        (Λof gA gB hgA hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re + (gA (ξz 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re)))
        ((1 / 18 : ℝ) * ε * (((gA (ξz 0 : ℂ)).re - (gA (flatProj phi0Base6 z 0 : ℂ)).re) +
          ((gA (ξz 1 : ℂ)).re - (gA (flatProj phi0Base6 z 1 : ℂ)).re) +
          ((gA (ξz 2 : ℂ)).re - (gA (flatProj phi0Base6 z 2 : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξz 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 3 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξz 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 4 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξz 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * flatProj phi0Base6 z 5 : ℝ) : ℂ)).re)))
      have hKE1_le : K_E1 ≤ K_E := le_max_left _ _
      have hsum_eq : 36 * B.Cquad * M ^ 2 * ε ^ 2 + 4 * M * K_η * ε ^ 2 = K_E1 * ε ^ 2 := by dsimp only [K_E1]; ring
      calc _ ≤ 36 * B.Cquad * M ^ 2 * ε ^ 2 + 4 * M * K_η * ε ^ 2 := by linarith only [htri, hq', hlin_diff]
        _ = K_E1 * ε ^ 2 := hsum_eq
        _ ≤ K_E * ε ^ 2 := mul_le_mul_of_nonneg_right hKE1_le (sq_nonneg ε)
  · -- Part (B): Uniform Lipschitz stability in `gA` (with `gB` fixed)
    intro gA₁ gA₂ gB hgA₁ hgA₂ hgB ε hε Δg hΔg hdiff
    have hε_pos : 0 < ε := hε.1
    have hI1 := hIof gA₁ gB hgA₁ hgB ε hε; have hI2 := hIof gA₂ gB hgA₂ hgB ε hε
    have hξ1 := hξof gA₁ gB hgA₁ hgB ε hε; have hξ2 := hξof gA₂ gB hgA₂ hgB ε hε
    have hA1 := hAll gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε); have hA2 := hAll gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε)
    have hL12 := hLip gA₁ gB gA₂ gB hgA₁ hgB hgA₂ hgB ε (hεM_le_ε0 hε) Δg hΔg hdiff (fun z _ => by simp [hΔg])
    have hS_diff_box : ∀ ξ ∈ complexBox 6 RboxHex (3 / 8), ∀ m : Fin 6,
        ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) ξ m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m‖ ≤ K_Sdiff * ε * Δg := by
      have hS2_box : ∀ ξ ∈ complexBox 6 RboxHex (3 / 8), ∀ m : Fin 6,
          ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m‖ ≤ M_S2 := by
        have hKax_nn : 0 ≤ 6048 * A6Const * C0 * phi0HInfty.weightedNorm := by have := phi0HInfty.weightedNorm_nonneg; positivity
        let φ2 := φOf gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε)
        let φax : Fin 6 → HInftyAlpha := ![φ2.1, φ2.1, φ2.1, φ2.2, φ2.2, φ2.2]
        have hax : ∀ m : Fin 6, ∀ z ∈ stripHalf, Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m = φax m z := fun m z hz => by
          fin_cases m <;> dsimp [φax, φ2]
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2.1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2.2.1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2.2.2
        have hcl : ∀ m : Fin 6, weightedDiffNorm (φax m) phi0HInfty ≤ (6048 * A6Const * C0 * phi0HInfty.weightedNorm) * ε := fun m => by
          fin_cases m <;> dsimp [φax, φ2]
          · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
        have hbd := ts_box_diff_id_bound (d := 6) (R := RboxHex + 1 / 4) (by omega) hC0_pos.le hε.1.le (by linarith) hKax_nn
          hA2.2.2.2.2.2.2.2.1 φax hax hcl (by norm_num; linarith only [hsmall_box_of hε])
        intro ξ hξ m
        have hξbig : ξ ∈ complexBox 6 (RboxHex + 1 / 4) (3 / 8) := fun j => ⟨by linarith [(hξ j).1], (hξ j).2⟩
        have h1 : ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m‖ ≤ C_S * ε :=
          (hbd ξ hξbig m).trans (le_of_eq (by dsimp only [C_S]; norm_num))
        have h2 : ‖ξ m‖ ≤ RboxHex + 3 / 8 := (Complex.norm_le_abs_re_add_abs_im (ξ m)).trans (add_le_add (hξ m).1 (hξ m).2)
        have h3 : ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m‖ ≤ ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m‖ + ‖ξ m‖ := by
          simpa [sub_add_cancel] using norm_add_le (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m) (ξ m)
        have h1' : ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m‖ ≤ C_S * εM :=
          h1.trans (mul_le_mul_of_nonneg_left hε.2 hCS_nn)
        dsimp only [M_S2]; linarith only [h1', h2, h3]
      have hax_diff : ∀ m : Fin 6, ∀ z : ℂ, |z.re| ≤ RboxHex → |z.im| ≤ 3 / 8 →
          ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m‖ ≤
            Real.exp (alphaWeight * RboxHex) * K_lip * ε * Δg := by
        intro m z hre him
        have hz : z ∈ stripHalf := lt_of_le_of_lt him (by norm_num)
        have hwd : Real.exp (-alphaWeight * |z.re|) *
            ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m‖ ≤
            K_lip * ε * Δg := by
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).1, (hA2.2.2.2.2.2.2.2.2.1 z hz).1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_left _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.1, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_left _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.2.1, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_left _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.2.2.1, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2.1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_right _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.2.2.2.1, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2.2.1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_right _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.2.2.2.2, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2.2.2]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_right _ _).trans hL12.2)
        have hexp : Real.exp (alphaWeight * |z.re|) ≤ Real.exp (alphaWeight * RboxHex) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre (by unfold alphaWeight; norm_num))
        calc _ = Real.exp (alphaWeight * |z.re|) * (Real.exp (-alphaWeight * |z.re|) *
              ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m‖) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (alphaWeight * RboxHex) * (K_lip * ε * Δg) :=
              mul_le_mul hexp hwd (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
          _ = Real.exp (alphaWeight * RboxHex) * K_lip * ε * Δg := by ring
      have hpb := ts_box_perturbation_bound (d := 6) (R := RboxHex) (by omega) hC0_pos.le hε.1.le hR_pos.le
        (by positivity : 0 ≤ Real.exp (alphaWeight * RboxHex) * K_lip * ε * Δg)
        (by positivity : 0 ≤ K_lip * ε * Δg) (by positivity : 0 ≤ K_lip * ε * Δg) hMS2_nn
        hA1.2.2.2.2.2.2.2.1 hA2.2.2.2.2.2.2.2.1 hax_diff hS2_box
        (fun i j hij ξ hξ => (hL12.1 i j hij ξ hξ).1)
        (fun i j hij ξ hξ => (hL12.1 i j hij ξ hξ).2)
        (by
          have h1 := hsmall_box_of hε
          have hnn : 0 ≤ C0 * ε := mul_nonneg hC0_pos.le hε.1.le
          norm_num
          linarith only [h1, hnn])
      intro ξ hξ m
      refine (hpb ξ hξ m).trans ?_
      dsimp only [K_Sdiff]
      have hprod : 0 ≤ 5 * (RboxHex + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg := by positivity
      have hε_le : (5 * (RboxHex + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg) * ε ≤
          (5 * (RboxHex + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg) * εM :=
        mul_le_mul_of_nonneg_left hε.2 hprod
      have h61 : ((6 : ℕ) : ℝ) - 1 = 5 := by norm_num
      rw [h61]; linarith only [hε_le]
    have hξ_diff : ∀ z : ℂ, ‖ξof gA₁ gB hgA₁ hgB ε hε z - ξof gA₂ gB hgA₂ hgB ε hε z‖ ≤ K_ξ * ε * Δg := by
      have hres_d : ∀ z : ℂ, |z.re| + |z.im| ≤ (Iof gA₁ gB hgA₁ hgB ε hε).R_box - 1 →
          ∀ η : Fin 6 → ℝ, (∀ j, |η j| ≤ (Iof gA₁ gB hgA₁ hgB ε hε).R_box) →
          ∀ i : Fin 6, |hodoRes (Iof gA₁ gB hgA₁ hgB ε hε) z η i - hodoRes (Iof gA₂ gB hgA₂ hgB ε hε) z η i| ≤ K_res * ε * Δg := by
        intro z hz η hη i
        rw [hI1.2.2.2.2.2.2.2.1] at hz hη
        unfold hodoRes
        rw [hI1.2.2.2.1, hI2.2.2.2.1, hI1.2.2.2.2.1, hI2.2.2.2.2.1]; dsimp only
        have hηc : (fun j => (η j : ℂ)) ∈ stripD 6 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
        have hEv1 := eval6_mem_closed B gA₁ gB hgA₁ hgB hε.1.le (hεM_le_δ1 hε) hηc
        have hEv2 := eval6_mem_closed B gA₂ gB hgA₂ hgB hε.1.le (hεM_le_δ1 hε) hηc
        have hEv_d : ‖eval6 gA₁ gB ε (fun j => (η j : ℂ)) - eval6 gA₂ gB ε (fun j => (η j : ℂ))‖ ≤ ε * Δg := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.1.le hΔg)]; intro j
          by_cases hj : (j : ℕ) < 3
          · simp only [Pi.sub_apply, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h),
              show (1 + (ε : ℂ) * gA₁ (η j)) - (1 + (ε : ℂ) * gA₂ (η j)) = (ε : ℂ) * (gA₁ (η j) - gA₂ (η j)) by ring,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            exact mul_le_mul_of_nonneg_left (hdiff _ (by show |((η j : ℂ)).im| < 1; simp)) hε.1.le
          · simp only [Pi.sub_apply, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj), sub_self, norm_zero]
            exact mul_nonneg hε.1.le hΔg
        have hφ_d : |(B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤
            B.Kφ * (ε * Δg) :=
          (Complex.abs_re_le_norm (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ))) - B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ))))).trans
            ((B.φ_lip i _ hEv1 _ hEv2).trans (mul_le_mul_of_nonneg_left hEv_d B.hKφ_nonneg))
        have hS_d : |(Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re -
            (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re| ≤ K_Sdiff * ε * Δg := by
          have hbox : (fun j => (η j : ℂ)) ∈ complexBox 6 RboxHex (3 / 8) := fun j => by
            simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]; exact ⟨hη j, by norm_num⟩
          exact (Complex.abs_re_le_norm (Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i -
            Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i)).trans (hS_diff_box _ hbox i)
        have hcos_d : |Real.cos (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
            Real.cos (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤ B.Kφ * (ε * Δg) := by
          have hc : |Real.cos (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
              Real.cos (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤
              |(B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
               (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
          exact hc.trans hφ_d
        have hsin_d : |Real.sin (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
            Real.sin (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤ B.Kφ * (ε * Δg) := by
          have hs : |Real.sin (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
              Real.sin (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤
              |(B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
               (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _
          exact hs.trans hφ_d
        have hsp : (z.re * Real.cos (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re +
            z.im * Real.sin (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re -
            (Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) -
            (z.re * Real.cos (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re +
            z.im * Real.sin (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re -
            (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) =
            (z.re * (Real.cos (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re) +
             z.im * (Real.sin (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re)) -
            ((Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re -
             (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) := by ring
        rw [hsp]
        have ht1 := abs_sub
          (z.re * (Real.cos (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re) +
           z.im * (Real.sin (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re))
          ((Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re - (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re)
        have ht2 := abs_add_le
          (z.re * (Real.cos (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re))
          (z.im * (Real.sin (B.φNF i (eval6 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval6 gA₂ gB ε (fun j => (η j : ℂ)))).re))
        rw [abs_mul, abs_mul] at ht2
        have ha := mul_le_mul_of_nonneg_left hcos_d (abs_nonneg z.re)
        have hb := mul_le_mul_of_nonneg_left hsin_d (abs_nonneg z.im)
        have hce : 0 ≤ B.Kφ * (ε * Δg) := by have := B.hKφ_nonneg; positivity
        have hzle : |z.re| + |z.im| ≤ RboxHex := by linarith
        have hmul_z := mul_le_mul_of_nonneg_right hzle hce
        dsimp only [K_res]; linarith only [ht1, ht2, ha, hb, hS_d, hmul_z]
      have hlip_ξ := real_hodograph_lipschitz (Iof gA₁ gB hgA₁ hgB ε hε) (Iof gA₂ gB hgA₂ hgB ε hε)
        (hI1.2.2.1.trans hI2.2.2.1.symm) (hI1.2.2.2.2.2.1.trans hI2.2.2.2.2.2.1.symm)
        (hI1.2.2.2.2.2.2.1.trans hI2.2.2.2.2.2.2.1.symm) (hI1.2.2.2.2.2.2.2.1.trans hI2.2.2.2.2.2.2.2.1.symm)
        hξ1.2.1 hξ1.2.2.1 hξ1.2.2.2.2.1 hξ1.2.2.2.2.2.1
        hξ2.2.1 hξ2.2.2.1 hξ2.2.2.2.2.1 hξ2.2.2.2.2.2.1
        (by positivity : 0 ≤ K_res * ε * Δg) hres_d
      intro z; exact (hlip_ξ z).trans (le_of_eq (by dsimp only [K_ξ]; ring))
    have hR_diff : ∀ z : ℂ,
        ‖eval6 gA₁ gB ε (fun j => (ξof gA₁ gB hgA₁ hgB ε hε z j : ℂ)) -
         eval6 gA₂ gB ε (fun j => (ξof gA₂ gB hgA₂ hgB ε hε z j : ℂ))‖ ≤
          (1 + 4 * M * K_ξ * εM) * ε * Δg := by
      intro z
      let ξ1z := ξof gA₁ gB hgA₁ hgB ε hε z; let ξ2z := ξof gA₂ gB hgA₂ hgB ε hε z
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      have hxj : |ξ1z j - ξ2z j| ≤ K_ξ * ε * Δg := by
        have h1 : |ξ1z j - ξ2z j| ≤ ‖ξ1z - ξ2z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) j
        exact h1.trans (hξ_diff z)
      by_cases hj : (j : ℕ) < 3
      · have h1 : (eval6 gA₁ gB ε (fun m => (ξ1z m : ℂ)) - eval6 gA₂ gB ε (fun m => (ξ2z m : ℂ))) j =
            (ε : ℂ) * ((gA₁ (ξ1z j : ℂ) - gA₂ (ξ1z j : ℂ)) + (gA₂ (ξ1z j : ℂ) - gA₂ (ξ2z j : ℂ))) := by
          simp only [Pi.sub_apply, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h)]; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        have ha : ‖gA₁ (ξ1z j : ℂ) - gA₂ (ξ1z j : ℂ)‖ ≤ Δg := hdiff _ (by show |((ξ1z j : ℂ)).im| < 1; simp)
        have hb : ‖gA₂ (ξ1z j : ℂ) - gA₂ (ξ2z j : ℂ)‖ ≤ 4 * M * (K_ξ * ε * Δg) := by
          have hre_eq : gA₂ (ξ1z j : ℂ) - gA₂ (ξ2z j : ℂ) = (((gA₂ (ξ1z j : ℂ)).re - (gA₂ (ξ2z j : ℂ)).re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [gA₂.real_on_real]
          rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
          have hl := admissible_real_lip gA₂ hM.le (s := 1) one_pos hgA₂ (ξ1z j) (ξ2z j)
          simp only [one_mul, mul_one] at hl
          have hnn : 0 ≤ M * (K_ξ * ε * Δg) := mul_nonneg hM.le (mul_nonneg (mul_nonneg hKξ_nn hε.1.le) hΔg)
          calc _ ≤ 2 * M * |ξ1z j - ξ2z j| := hl
            _ ≤ 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
            _ ≤ 4 * M * (K_ξ * ε * Δg) := by linarith only [hnn]
        have htri := (norm_add_le _ _).trans (add_le_add ha hb)
        have hstep : 4 * M * (K_ξ * ε * Δg) ≤ 4 * M * (K_ξ * εM * Δg) := by
          have hce : 0 ≤ 4 * M * K_ξ * Δg := by positivity
          have hle := mul_le_mul_of_nonneg_left hε.2 hce
          linarith only [hle]
        calc ε * _ ≤ ε * (Δg + 4 * M * (K_ξ * ε * Δg)) := mul_le_mul_of_nonneg_left htri hε.1.le
          _ ≤ ε * (Δg + 4 * M * (K_ξ * εM * Δg)) := mul_le_mul_of_nonneg_left (by linarith only [hstep]) hε.1.le
          _ = (1 + 4 * M * K_ξ * εM) * ε * Δg := by ring
      · have h1 : (eval6 gA₁ gB ε (fun m => (ξ1z m : ℂ)) - eval6 gA₂ gB ε (fun m => (ξ2z m : ℂ))) j =
            (ε : ℂ) * (gB ((Real.sqrt 3 * ξ1z j : ℝ) : ℂ) - gB ((Real.sqrt 3 * ξ2z j : ℝ) : ℂ)) := by
          simp only [Pi.sub_apply, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_mul]; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        have hb : ‖gB ((Real.sqrt 3 * ξ1z j : ℝ) : ℂ) - gB ((Real.sqrt 3 * ξ2z j : ℝ) : ℂ)‖ ≤ 4 * M * (K_ξ * ε * Δg) := by
          have hre_eq : gB ((Real.sqrt 3 * ξ1z j : ℝ) : ℂ) - gB ((Real.sqrt 3 * ξ2z j : ℝ) : ℂ) =
              (((gB ((Real.sqrt 3 * ξ1z j : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z j : ℝ) : ℂ)).re : ℝ) : ℂ) := by
            apply Complex.ext
            · simp
            · simp only [Complex.sub_im, Complex.ofReal_im]
              rw [gB.real_on_real, gB.real_on_real]; ring
          rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
          have hl := admissible_real_lip gB hM.le (s := Real.sqrt 3) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξ1z j) (ξ2z j)
          calc _ ≤ 2 * Real.sqrt 3 * M * |ξ1z j - ξ2z j| := hl
            _ ≤ 2 * 2 * M * |ξ1z j - ξ2z j| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
            _ ≤ 2 * 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
            _ = 4 * M * (K_ξ * ε * Δg) := by ring
        have hstep : 4 * M * (K_ξ * ε * Δg) ≤ 4 * M * (K_ξ * εM * Δg) := by
          have hce : 0 ≤ 4 * M * K_ξ * Δg := by positivity
          have hle := mul_le_mul_of_nonneg_left hε.2 hce
          linarith only [hle]
        calc ε * _ ≤ ε * (4 * M * (K_ξ * ε * Δg)) := mul_le_mul_of_nonneg_left hb hε.1.le
          _ ≤ ε * (Δg + 4 * M * (K_ξ * εM * Δg)) := mul_le_mul_of_nonneg_left (by linarith only [hstep, hΔg]) hε.1.le
          _ = (1 + 4 * M * K_ξ * εM) * ε * Δg := by ring
    constructor
    · intro z
      have hR1 := eval6_mem_closed B gA₁ gB hgA₁ hgB hε.1.le (hεM_le_δ1 hε) (fun j => by show |((ξof gA₁ gB hgA₁ hgB ε hε z j : ℂ)).im| < 1 / 2; simp)
      have hR2 := eval6_mem_closed B gA₂ gB hgA₂ hgB hε.1.le (hεM_le_δ1 hε) (fun j => by show |((ξof gA₂ gB hgA₂ hgB ε hε z j : ℂ)).im| < 1 / 2; simp)
      have h1 := (Complex.abs_re_le_norm (B.ΛNF (eval6 gA₁ gB ε (fun j => (ξof gA₁ gB hgA₁ hgB ε hε z j : ℂ))) -
        B.ΛNF (eval6 gA₂ gB ε (fun j => (ξof gA₂ gB hgA₂ hgB ε hε z j : ℂ))))).trans
        ((B.Λ_lip _ hR1 _ hR2).trans (mul_le_mul_of_nonneg_left (hR_diff z) B.hKΛ_nonneg))
      have hKE2_le : K_E2 ≤ K_E := (le_max_left _ _).trans (le_max_right _ _)
      have h1' : |Λof gA₁ gB hgA₁ hgB ε hε z - Λof gA₂ gB hgA₂ hgB ε hε z| ≤ K_E2 * ε * Δg := by
        simpa [Λof, K_E2, mul_assoc] using h1
      calc _ ≤ K_E2 * (ε * Δg) := by linarith only [h1']
        _ ≤ K_E * (ε * Δg) := mul_le_mul_of_nonneg_right hKE2_le (mul_nonneg hε.1.le hΔg)
        _ = K_E * ε * Δg := by ring
    · intro z
      let ξ1z := ξof gA₁ gB hgA₁ hgB ε hε z; let ξ2z := ξof gA₂ gB hgA₂ hgB ε hε z
      let R1 := eval6 gA₁ gB ε (fun j => (ξ1z j : ℂ))
      let R2 := eval6 gA₂ gB ε (fun j => (ξ2z j : ℂ))
      have hR1_me : R1 ∈ closedComplexPolydisk (fun _ => 1) (M * ε) := fun j => by
        by_cases hj : (j : ℕ) < 3
        · simp only [R1, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgA₁ _ (by show |((ξ1z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        · simp only [R1, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 3 : ℂ) * (ξ1z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have hR2_me : R2 ∈ closedComplexPolydisk (fun _ => 1) (M * ε) := fun j => by
        by_cases hj : (j : ℕ) < 3
        · simp only [R2, eval6, ite_eq_left_iff.mpr (fun h => absurd hj h), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgA₂ _ (by show |((ξ2z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        · simp only [R2, eval6, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 3 : ℂ) * (ξ2z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have hQ := (Complex.abs_re_le_norm _).trans
        ((hQ_lip (mul_nonneg hM.le hε.1.le) (by linarith [hεM_le_δ1 hε]) R1 hR1_me R2 hR2_me).trans
          (mul_le_mul_of_nonneg_left (hR_diff z) (by positivity)))
      have hQ_re : ((B.ΛNF R1 - (B.ΛNF (fun _ => 1) + ∑ j : Fin 6, (1 / 18 : ℂ) * (R1 j - 1))) -
          (B.ΛNF R2 - (B.ΛNF (fun _ => 1) + ∑ j : Fin 6, (1 / 18 : ℂ) * (R2 j - 1)))).re =
          (Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re + (gA₁ (ξ1z 2 : ℂ)).re +
            (gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re))) -
          (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re + (gA₂ (ξ2z 2 : ℂ)).re +
            (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re))) := by
        have h118 : (1 / 18 : ℂ) = ((1 / 18 : ℝ) : ℂ) := by norm_num
        rw [B.base_vals.2.2.2.2.2, Fin.sum_univ_six, Fin.sum_univ_six, h118]
        dsimp only [Λof, R1, R2, ξ1z, ξ2z, eval6]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl,
          Nat.reduceLT, ↓reduceIte, add_sub_cancel_left, Complex.ofReal_mul]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, zero_mul, sub_zero]
        ring
      rw [hQ_re] at hQ
      have hφ0_1 : (Iof gA₁ gB hgA₁ hgB ε hε).φ0 = phi0Base6 := hI1.2.2.1
      have hη0_1 : (Iof gA₁ gB hgA₁ hgB ε hε).η0 = K_η * ε := hI1.2.2.2.2.2.2.2.2
      have hA_term : ∀ i : Fin 6,
          |((gA₁ (ξ1z i : ℂ)).re - (gA₁ (flatProj phi0Base6 z i : ℂ)).re) -
           ((gA₂ (ξ2z i : ℂ)).re - (gA₂ (flatProj phi0Base6 z i : ℂ)).re)| ≤
          (4 * K_η + 2 * M * K_ξ) * ε * Δg := fun i => by
        have hsp : ((gA₁ (ξ1z i : ℂ)).re - (gA₁ (flatProj phi0Base6 z i : ℂ)).re) -
            ((gA₂ (ξ2z i : ℂ)).re - (gA₂ (flatProj phi0Base6 z i : ℂ)).re) =
            (((gA₁ (ξ1z i : ℂ)).re - (gA₂ (ξ1z i : ℂ)).re) -
             ((gA₁ (flatProj phi0Base6 z i : ℂ)).re - (gA₂ (flatProj phi0Base6 z i : ℂ)).re)) +
            ((gA₂ (ξ1z i : ℂ)).re - (gA₂ (ξ2z i : ℂ)).re) := by ring
        rw [hsp]
        have ha : |((gA₁ (ξ1z i : ℂ)).re - (gA₂ (ξ1z i : ℂ)).re) -
            ((gA₁ (flatProj phi0Base6 z i : ℂ)).re - (gA₂ (flatProj phi0Base6 z i : ℂ)).re)| ≤ 4 * K_η * ε * Δg := by
          have hl := admissible_real_diff_lip gA₁ gA₂ hΔg (s := 1) one_pos hdiff (ξ1z i) (flatProj phi0Base6 z i)
          simp only [one_mul, mul_one] at hl
          have hcl : |ξ1z i - flatProj phi0Base6 z i| ≤ 2 * (K_η * ε) := by
            have h : |ξ1z i - flatProj (Iof gA₁ gB hgA₁ hgB ε hε).φ0 z i| ≤ 2 * (Iof gA₁ gB hgA₁ hgB ε hε).η0 := hξ1.2.1 z i
            rwa [hφ0_1, hη0_1] at h
          calc _ ≤ 2 * Δg * |ξ1z i - flatProj phi0Base6 z i| := hl
            _ ≤ 2 * Δg * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left hcl (by positivity)
            _ = 4 * K_η * ε * Δg := by ring
        have hb : |(gA₂ (ξ1z i : ℂ)).re - (gA₂ (ξ2z i : ℂ)).re| ≤ 2 * M * K_ξ * ε * Δg := by
          have hl := admissible_real_lip gA₂ hM.le (s := 1) one_pos hgA₂ (ξ1z i) (ξ2z i)
          simp only [one_mul, mul_one] at hl
          have hxj : |ξ1z i - ξ2z i| ≤ K_ξ * ε * Δg := by
            have h1 : |ξ1z i - ξ2z i| ≤ ‖ξ1z - ξ2z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) i
            exact h1.trans (hξ_diff z)
          calc _ ≤ 2 * M * |ξ1z i - ξ2z i| := hl
            _ ≤ 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
            _ = 2 * M * K_ξ * ε * Δg := by ring
        exact (abs_add_le _ _).trans (by linarith)
      have hB_term : ∀ i : Fin 6,
          |(gB ((Real.sqrt 3 * ξ1z i : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z i : ℝ) : ℂ)).re| ≤
          4 * M * K_ξ * ε * Δg := fun i => by
        have hl := admissible_real_lip gB hM.le (s := Real.sqrt 3) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξ1z i) (ξ2z i)
        have hxj : |ξ1z i - ξ2z i| ≤ K_ξ * ε * Δg := by
          have h1 : |ξ1z i - ξ2z i| ≤ ‖ξ1z - ξ2z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) i
          exact h1.trans (hξ_diff z)
        calc _ ≤ 2 * Real.sqrt 3 * M * |ξ1z i - ξ2z i| := hl
          _ ≤ 2 * 2 * M * |ξ1z i - ξ2z i| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
          _ ≤ 2 * 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
          _ = 4 * M * K_ξ * ε * Δg := by ring
      dsimp only
      have htot_eq : (Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₁ (z.re : ℂ)).re +
            (gA₁ ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (gA₁ ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
            (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re))) -
          (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₂ (z.re : ℂ)).re +
            (gA₂ ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (gA₂ ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
            (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re))) =
          ((Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re + (gA₁ (ξ1z 2 : ℂ)).re +
            (gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re))) -
           (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re + (gA₂ (ξ2z 2 : ℂ)).re +
            (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re)))) +
          (1 / 18 : ℝ) * ε * ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) -
              ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
            (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) -
              ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re)) +
            (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) -
              ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re)) +
            ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re)) := by
        rw [(hflat6 z).1, (hflat6 z).2.1, (hflat6 z).2.2.1]; ring
      rw [htot_eq]
      have htri := abs_add_le
        ((Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re + (gA₁ (ξ1z 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re))) -
         (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re + (gA₂ (ξ2z 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re))))
        ((1 / 18 : ℝ) * ε * ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
          (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re)) +
          (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) -
            ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re)) +
          ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re)))
      have hlin_b : |(1 / 18 : ℝ) * ε * ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
          (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re)) +
          (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) -
            ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re)) +
          ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re))| ≤
          (K_η + M * K_ξ) * ε ^ 2 * Δg := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 18 : ℝ) * ε)]
        have ht1 := abs_add_le
          (((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) - ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re))
          (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) - ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re))
        have ht2 := abs_add_le
          ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) - ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
           (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) - ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re)))
          (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) - ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re))
        have ht3 := abs_add_le
          (((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) - ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
           (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) - ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re))) +
           (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) - ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re)))
          ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re)
        have ht4 := abs_add_le
          ((((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) - ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
           (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) - ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re))) +
           (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) - ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re))) +
           ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re))
          ((gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re)
        have ht5 := abs_add_le
          (((((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) - ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
           (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) - ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re))) +
           (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) - ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re))) +
           ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re)) +
           ((gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re))
          ((gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re)
        have hsum6 : |(((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 0 : ℂ)).re) - ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 0 : ℂ)).re)) +
            (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 1 : ℂ)).re) - ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 1 : ℂ)).re)) +
            (((gA₁ (ξ1z 2 : ℂ)).re - (gA₁ (flatProj phi0Base6 z 2 : ℂ)).re) - ((gA₂ (ξ2z 2 : ℂ)).re - (gA₂ (flatProj phi0Base6 z 2 : ℂ)).re)) +
            ((gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re - (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re)| ≤
            (12 * K_η + 18 * M * K_ξ) * ε * Δg := by
          have ha0 := hA_term 0; have ha1 := hA_term 1; have ha2 := hA_term 2
          have hb3 := hB_term 3; have hb4 := hB_term 4; have hb5 := hB_term 5
          linarith only [ht1, ht2, ht3, ht4, ht5, ha0, ha1, ha2, hb3, hb4, hb5]
        have hnn_k : 0 ≤ K_η * ε ^ 2 * Δg := mul_nonneg (mul_nonneg hKη_pos.le (sq_nonneg ε)) hΔg
        calc (1 / 18 : ℝ) * ε * _ ≤ (1 / 18 : ℝ) * ε * ((12 * K_η + 18 * M * K_ξ) * ε * Δg) :=
              mul_le_mul_of_nonneg_left hsum6 (by positivity)
          _ ≤ (K_η + M * K_ξ) * ε ^ 2 * Δg := by linarith only [hnn_k]
      have hKE3_le : K_E3 ≤ K_E := (le_max_right _ _).trans (le_max_right _ _)
      have hQ' : |(Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re + (gA₁ (ξ1z 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * ξ1z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ1z 5 : ℝ) : ℂ)).re))) -
          (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 18 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re + (gA₂ (ξ2z 2 : ℂ)).re +
          (gB ((Real.sqrt 3 * ξ2z 3 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 4 : ℝ) : ℂ)).re + (gB ((Real.sqrt 3 * ξ2z 5 : ℝ) : ℂ)).re)))| ≤
          K_Q * M * (1 + 4 * M * K_ξ * εM) * ε ^ 2 * Δg := hQ.trans (le_of_eq (by ring))
      have hpos_d : 0 ≤ ε ^ 2 * Δg := mul_nonneg (sq_nonneg ε) hΔg
      have hcoef : K_Q * M * (1 + 4 * M * K_ξ * εM) + (K_η + M * K_ξ) ≤ K_E3 := by
        have h1 : 0 ≤ K_η := hKη_pos.le
        have h2 : 0 ≤ M * K_ξ := mul_nonneg hM.le hKξ_nn
        dsimp only [K_E3]; linarith only [h1, h2]
      calc _ ≤ (K_Q * M * (1 + 4 * M * K_ξ * εM) + (K_η + M * K_ξ)) * (ε ^ 2 * Δg) := by
            linarith only [htri, hQ', hlin_b]
        _ ≤ K_E3 * (ε ^ 2 * Δg) := mul_le_mul_of_nonneg_right hcoef hpos_d
        _ ≤ K_E * (ε ^ 2 * Δg) := mul_le_mul_of_nonneg_right hKE3_le hpos_d
        _ = K_E * ε ^ 2 * Δg := by ring

/-- Exact Fourier coefficients of the sextic first-order linear term at
`1, ω, ω², i√3, 1+ω, ω-2` and at `r ≥ 1`. -/
private lemma sextic_lin_fourier (gA gB : AdmissibleProfile) (ε : ℝ) :
    let lin : ℂ → ℝ := fun z =>
      1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
        (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
        (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
    let gA1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos x
    let gB1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gB (x : ℂ)).re * Real.cos x
    (torusFourierCoeffR GammaHex lin (1 : ℂ) = (((1 / 18 : ℝ) * ε * gA1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin omegaHex = (((1 / 18 : ℝ) * ε * gA1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin (omegaHex ^ 2) = (((1 / 18 : ℝ) * ε * gA1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin (⟨0, Real.sqrt 3⟩ : ℂ) = (((1 / 18 : ℝ) * ε * gB1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin (1 + omegaHex) = (((1 / 18 : ℝ) * ε * gB1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin (omegaHex - 2) = (((1 / 18 : ℝ) * ε * gB1 : ℝ) : ℂ)) ∧
    (∀ r : ℕ, 1 ≤ r →
      torusFourierCoeffR GammaHex lin (r : ℂ) =
        (((1 / 18 : ℝ) * ε * ((1 / (2 * Real.pi)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos ((r : ℝ) * x)) : ℝ) : ℂ)) := by
  dsimp only
  let lin : ℂ → ℝ := fun z =>
    1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
      (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
      (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
  let hA : ℝ → ℂ := fun x => ((gA (x : ℂ)).re : ℂ)
  let hB : ℝ → ℂ := fun x => ((gB (x : ℂ)).re : ℂ)
  have hhA_cont : Continuous hA :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
      (gA.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt))
  have hhB_cont : Continuous hB :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
      (gB.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt))
  have hhA_per : ∀ x : ℝ, hA (x + 2 * Real.pi) = hA x := fun x => by
    dsimp only [hA]; congr 2; simpa [Complex.ofReal_add, Complex.ofReal_mul] using gA.periodic (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hhB_per : ∀ x : ℝ, hB (x + 2 * Real.pi) = hB x := fun x => by
    dsimp only [hB]; congr 2; simpa [Complex.ofReal_add, Complex.ofReal_mul] using gB.periodic (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hhA_even : ∀ x : ℝ, hA (-x) = hA x := fun x => by
    dsimp only [hA]; congr 2; simpa [Complex.ofReal_neg] using gA.even (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hhB_even : ∀ x : ℝ, hB (-x) = hB x := fun x => by
    dsimp only [hB]; congr 2; simpa [Complex.ofReal_neg] using gB.even (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hlin_eq : (fun z => (lin z : ℂ)) =
      fun z => (1 : ℂ) + ((1 / 18 : ℝ) * ε : ℂ) *
        (hA (rInner (1 : ℂ) z) + hA (rInner (omegaHex ^ 2) z) + hA (rInner omegaHex z) +
         hB (rInner (⟨0, Real.sqrt 3⟩ : ℂ) z) + hB (rInner (1 + omegaHex) z) + hB (rInner (omegaHex - 2) z)) := by
    funext z
    have hom2 : omegaHex ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
      rw [pow_two]; apply Complex.ext
      · simp only [omegaHex, Complex.mul_re]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp only [omegaHex, Complex.mul_im]; ring
    have h0 : rInner (1 : ℂ) z = z.re := by simp [rInner, Lattice2D.rInner]
    have h1 : rInner (omegaHex ^ 2) z = -(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im := by simp [rInner, Lattice2D.rInner, hom2]
    have h2 : rInner omegaHex z = -(-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im) := by simp [rInner, Lattice2D.rInner, omegaHex]; ring
    have h3 : rInner (⟨0, Real.sqrt 3⟩ : ℂ) z = Real.sqrt 3 * z.im := by simp [rInner, Lattice2D.rInner]
    have h4 : rInner (1 + omegaHex) z = -(-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im) := by simp [rInner, Lattice2D.rInner, omegaHex]; ring
    have h5 : rInner (omegaHex - 2) z = -((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im) := by simp [rInner, Lattice2D.rInner, omegaHex]; ring
    rw [h0, h1, h2, h3, h4, h5, hhA_even, hhB_even, hhB_even]; simp only [lin, hA, hB]; push_cast; ring
  have hrb := rInner_gammaHex_basis
  have hcoeff : ∀ (k : ℂ) (b1 b2 : ℤ),
      rInner k GammaHex.e1 = (b1 : ℝ) * (2 * Real.pi) →
      rInner k GammaHex.e2 = (b2 : ℝ) * (2 * Real.pi) →
      (b1 ≠ 0 ∨ b2 ≠ 0) →
      torusFourierCoeffR GammaHex lin k =
        ((1 / 18 : ℝ) * ε : ℂ) *
          (torusFourierCoeff GammaHex (fun z => hA (rInner (1 : ℂ) z)) k +
           torusFourierCoeff GammaHex (fun z => hA (rInner (omegaHex ^ 2) z)) k +
           torusFourierCoeff GammaHex (fun z => hA (rInner omegaHex z)) k +
           torusFourierCoeff GammaHex (fun z => hB (rInner (⟨0, Real.sqrt 3⟩ : ℂ) z)) k +
           torusFourierCoeff GammaHex (fun z => hB (rInner (1 + omegaHex) z)) k +
           torusFourierCoeff GammaHex (fun z => hB (rInner (omegaHex - 2) z)) k) := by
    intro k b1 b2 hb1 hb2 hbnz
    unfold torusFourierCoeffR; rw [hlin_eq]
    have hcA : ∀ v : ℂ, Continuous (fun z => hA (rInner v z)) := fun v =>
      hhA_cont.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    have hcB : ∀ v : ℂ, Continuous (fun z => hB (rInner v z)) := fun v =>
      hhB_cont.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    rw [torusFourierCoeff_add GammaHex (f := fun _ => (1 : ℂ))
      (g := fun z => ((1 / 18 : ℝ) * ε : ℂ) *
        (hA (rInner (1 : ℂ) z) + hA (rInner (omegaHex ^ 2) z) + hA (rInner omegaHex z) +
         hB (rInner (⟨0, Real.sqrt 3⟩ : ℂ) z) + hB (rInner (1 + omegaHex) z) + hB (rInner (omegaHex - 2) z)))
      continuous_const (continuous_const.mul
      ((((((hcA 1).add (hcA (omegaHex ^ 2))).add (hcA omegaHex)).add (hcB ⟨0, Real.sqrt 3⟩)).add (hcB (1 + omegaHex))).add (hcB (omegaHex - 2)))) k]
    have hconst0 : torusFourierCoeff GammaHex (fun _ => (1 : ℂ)) k = 0 := by
      rcases hbnz with hb1nz | hb2nz
      · exact (torusFourierCoeff_plane_wave GammaHex (h := fun _ => (1 : ℂ)) continuous_const (fun _ => rfl)
          (omegaHex ^ 2) k 0 (-1) b1 b2 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hb1 hb2).1 (by omega)
      · exact (torusFourierCoeff_plane_wave GammaHex (h := fun _ => (1 : ℂ)) continuous_const (fun _ => rfl)
          omegaHex k 1 0 b1 b2 hrb.2.2.1 hrb.2.2.2.1 hb1 hb2).1 (by omega)
    rw [hconst0, zero_add, torusFourierCoeff_const_mul,
      torusFourierCoeff_add GammaHex (f := fun z => hA (rInner (1 : ℂ) z) + hA (rInner (omegaHex ^ 2) z) + hA (rInner omegaHex z) +
        hB (rInner (⟨0, Real.sqrt 3⟩ : ℂ) z) + hB (rInner (1 + omegaHex) z)) (g := fun z => hB (rInner (omegaHex - 2) z))
        (((((hcA 1).add (hcA (omegaHex ^ 2))).add (hcA omegaHex)).add (hcB ⟨0, Real.sqrt 3⟩)).add (hcB (1 + omegaHex))) (hcB (omegaHex - 2)) k,
      torusFourierCoeff_add GammaHex (f := fun z => hA (rInner (1 : ℂ) z) + hA (rInner (omegaHex ^ 2) z) + hA (rInner omegaHex z) +
        hB (rInner (⟨0, Real.sqrt 3⟩ : ℂ) z)) (g := fun z => hB (rInner (1 + omegaHex) z))
        ((((hcA 1).add (hcA (omegaHex ^ 2))).add (hcA omegaHex)).add (hcB ⟨0, Real.sqrt 3⟩)) (hcB (1 + omegaHex)) k,
      torusFourierCoeff_add GammaHex (f := fun z => hA (rInner (1 : ℂ) z) + hA (rInner (omegaHex ^ 2) z) + hA (rInner omegaHex z))
        (g := fun z => hB (rInner (⟨0, Real.sqrt 3⟩ : ℂ) z))
        (((hcA 1).add (hcA (omegaHex ^ 2))).add (hcA omegaHex)) (hcB ⟨0, Real.sqrt 3⟩) k,
      torusFourierCoeff_add GammaHex (f := fun z => hA (rInner (1 : ℂ) z) + hA (rInner (omegaHex ^ 2) z))
        (g := fun z => hA (rInner omegaHex z))
        ((hcA 1).add (hcA (omegaHex ^ 2))) (hcA omegaHex) k,
      torusFourierCoeff_add GammaHex (f := fun z => hA (rInner (1 : ℂ) z)) (g := fun z => hA (rInner (omegaHex ^ 2) z))
        (hcA 1) (hcA (omegaHex ^ 2)) k]
  have hmodeA : ∀ (r : ℤ),
      (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * hA x =
        (((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos ((r : ℝ) * x) : ℝ) : ℂ) := fun r => by
    have hc : Continuous (fun x : ℝ => (gA (x : ℂ)).re) :=
      Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
        (gA.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)
    exact fourier_even_eq_cos_integral hc (fun x => Complex.ofReal_injective (hhA_even x)) (fun x => Complex.ofReal_injective (hhA_per x)) r
  have hmodeB : ∀ (r : ℤ),
      (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * hB x =
        (((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gB (x : ℂ)).re * Real.cos ((r : ℝ) * x) : ℝ) : ℂ) := fun r => by
    have hc : Continuous (fun x : ℝ => (gB (x : ℂ)).re) :=
      Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
        (gB.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)
    exact fourier_even_eq_cos_integral hc (fun x => Complex.ofReal_injective (hhB_even x)) (fun x => Complex.ofReal_injective (hhB_per x)) r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff 1 1 1 hrb.1 hrb.2.1 (Or.inl one_ne_zero)]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 1 1 1 1 1 hrb.1 hrb.2.1 hrb.1 hrb.2.1).2 1 (by ring) (by ring) (Or.inl rfl)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) 1 0 (-1) 1 1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex 1 1 0 1 1 hrb.2.2.1 hrb.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ 1 1 (-1) 1 1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) 1 2 1 1 1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) 1 (-1) (-2) 1 1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hrb.1 hrb.2.1).1 (by norm_num)
    rw [p1, p2, p3, p4, p5, p6]; simp only [add_zero]
    rw [hmodeA 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff omegaHex 1 0 hrb.2.2.1 hrb.2.2.2.1 (Or.inl one_ne_zero)]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 omegaHex 1 1 1 0 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) omegaHex 0 (-1) 1 0 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex omegaHex 1 0 1 0 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).2 1 (by ring) (by ring) (Or.inl rfl)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ omegaHex 1 (-1) 1 0 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) omegaHex 2 1 1 0 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) omegaHex (-1) (-2) 1 0 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    rw [p1, p2, p3, p4, p5, p6]; simp only [zero_add, add_zero]
    rw [hmodeA 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff (omegaHex ^ 2) 0 (-1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 (Or.inr (by norm_num))]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 (omegaHex ^ 2) 1 1 0 (-1) hrb.1 hrb.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) (omegaHex ^ 2) 0 (-1) 0 (-1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).2 1 (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr rfl)))
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex (omegaHex ^ 2) 1 0 0 (-1) hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ (omegaHex ^ 2) 1 (-1) 0 (-1) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) (omegaHex ^ 2) 2 1 0 (-1) hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) (omegaHex ^ 2) (-1) (-2) 0 (-1) hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    rw [p1, p2, p3, p4, p5, p6]; simp only [zero_add, add_zero]
    rw [hmodeA 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff ⟨0, Real.sqrt 3⟩ 1 (-1) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 (Or.inl one_ne_zero)]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 ⟨0, Real.sqrt 3⟩ 1 1 1 (-1) hrb.1 hrb.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) ⟨0, Real.sqrt 3⟩ 0 (-1) 1 (-1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex ⟨0, Real.sqrt 3⟩ 1 0 1 (-1) hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ ⟨0, Real.sqrt 3⟩ 1 (-1) 1 (-1) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1).2 1 (by norm_num) (by norm_num) (Or.inl rfl)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) ⟨0, Real.sqrt 3⟩ 2 1 1 (-1) hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) ⟨0, Real.sqrt 3⟩ (-1) (-2) 1 (-1) hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1).1 (by norm_num)
    rw [p1, p2, p3, p4, p5, p6]; simp only [zero_add, add_zero]
    rw [hmodeB 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff (1 + omegaHex) 2 1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 (Or.inr one_ne_zero)]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 (1 + omegaHex) 1 1 2 1 hrb.1 hrb.2.1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) (1 + omegaHex) 0 (-1) 2 1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex (1 + omegaHex) 1 0 2 1 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ (1 + omegaHex) 1 (-1) 2 1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1).1 (by norm_num)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) (1 + omegaHex) 2 1 2 1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1).2 1 (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl rfl)))
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) (1 + omegaHex) (-1) (-2) 2 1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1).1 (by norm_num)
    rw [p1, p2, p3, p4, p5, p6]; simp only [zero_add, add_zero]
    rw [hmodeB 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff (omegaHex - 2) (-1) (-2) hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 (Or.inl (by norm_num))]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 (omegaHex - 2) 1 1 (-1) (-2) hrb.1 hrb.2.1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2).1 (by norm_num)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) (omegaHex - 2) 0 (-1) (-1) (-2) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2).1 (by norm_num)
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex (omegaHex - 2) 1 0 (-1) (-2) hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2).1 (by norm_num)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ (omegaHex - 2) 1 (-1) (-1) (-2) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2).1 (by norm_num)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) (omegaHex - 2) 2 1 (-1) (-2) hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2).1 (by norm_num)
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) (omegaHex - 2) (-1) (-2) (-1) (-2) hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2).2 1 (by norm_num) (by norm_num) (Or.inr (Or.inl rfl))
    rw [p1, p2, p3, p4, p5, p6]; simp only [zero_add]
    rw [hmodeB 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · intro r hr
    have hb1 : rInner (r : ℂ) GammaHex.e1 = ((r : ℤ) : ℝ) * (2 * Real.pi) := by simp [rInner, Lattice2D.rInner, GammaHex]
    have hb2 : rInner (r : ℂ) GammaHex.e2 = ((r : ℤ) : ℝ) * (2 * Real.pi) := by simp [rInner, Lattice2D.rInner, GammaHex]
    rw [hcoeff (r : ℂ) (r : ℤ) (r : ℤ) hb1 hb2 (Or.inl (by omega))]
    have p1 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per 1 (r : ℂ) 1 1 (r : ℤ) (r : ℤ) hrb.1 hrb.2.1 hb1 hb2).2 (r : ℤ) (by ring) (by ring) (Or.inl rfl)
    have p2 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per (omegaHex ^ 2) (r : ℂ) 0 (-1) (r : ℤ) (r : ℤ) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hb1 hb2).1 (by omega)
    have p3 := (torusFourierCoeff_plane_wave GammaHex hhA_cont hhA_per omegaHex (r : ℂ) 1 0 (r : ℤ) (r : ℤ) hrb.2.2.1 hrb.2.2.2.1 hb1 hb2).1 (by omega)
    have p4 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per ⟨0, Real.sqrt 3⟩ (r : ℂ) 1 (-1) (r : ℤ) (r : ℤ) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hb1 hb2).1 (by omega)
    have p5 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (1 + omegaHex) (r : ℂ) 2 1 (r : ℤ) (r : ℤ) hrb.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.1 hb1 hb2).1 (by omega)
    have p6 := (torusFourierCoeff_plane_wave GammaHex hhB_cont hhB_per (omegaHex - 2) (r : ℂ) (-1) (-2) (r : ℤ) (r : ℤ) hrb.2.2.2.2.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.2.2.2.2 hb1 hb2).1 (by omega)
    rw [p1, p2, p3, p4, p5, p6]; simp only [add_zero]
    rw [hmodeA (r : ℤ)]; simp only [Int.cast_natCast]; push_cast; ring

/-- Theorem 1.3 (proved): Real-analytic minimal-degree-6 Morse--Bott disproof on `𝕋²_hex`. -/
theorem theorem_1_3_sextic_disproof_proved :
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
  obtain ⟨B⟩ := exists_psi6BaseData
  have hfc_lo : ∀ {K_E : ℝ} (_hKE : 0 ≤ K_E) (gA gB : AdmissibleProfile) {ε : ℝ} (_hε : 0 < ε)
      (Λ : ConformalFactor GammaHex),
      (∀ z, |Λ z - (1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
        (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
        (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re))| ≤ K_E * ε ^ 2) →
      ∀ (k : ℂ) (val : ℝ),
        torusFourierCoeffR GammaHex (fun z => 1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
          (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
          (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)) k = (val : ℂ) →
        |val| - K_E * ε ^ 2 ≤ ‖torusFourierCoeffR GammaHex Λ k‖ := by
    intro K_E hKE gA gB ε hε Λ hlin k val hk
    let lin : ℂ → ℝ := fun z => 1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
      (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
      (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
    have hlin_cont : Continuous (fun z => (lin z : ℂ)) := by
      have hcA : Continuous (fun x : ℝ => (gA (x : ℂ)).re) :=
        Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
          (gA.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
            Complex.continuous_ofReal.continuousAt)
      have hcB : Continuous (fun x : ℝ => (gB (x : ℂ)).re) :=
        Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
          (gB.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
            Complex.continuous_ofReal.continuousAt)
      exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        ((((((hcA.comp Complex.continuous_re).add
          (hcA.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))).add
          (hcA.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)))).add
          (hcB.comp (continuous_const.mul Complex.continuous_im))).add
          (hcB.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)))).add
          (hcB.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im))))))
    have hdiff_c : torusFourierCoeffR GammaHex Λ k - torusFourierCoeffR GammaHex lin k =
        torusFourierCoeff GammaHex (fun z => (Λ z : ℂ) - (lin z : ℂ)) k := by
      unfold torusFourierCoeffR
      have h1 := torusFourierCoeff_add GammaHex (f := fun z => (Λ z : ℂ)) (g := fun z => -(lin z : ℂ))
        (Complex.continuous_ofReal.comp Λ.continuous) hlin_cont.neg k
      have h2 := torusFourierCoeff_const_mul GammaHex (-1 : ℂ) (fun z => (lin z : ℂ)) k
      simp only [neg_mul, one_mul] at h2
      have h3 : (fun z => (Λ z : ℂ) + -(lin z : ℂ)) = fun z => (Λ z : ℂ) - (lin z : ℂ) := by funext z; ring
      rw [← h3, h1, h2]; ring
    have hbd := torusFourierCoeff_norm_le GammaHex (f := fun z => (Λ z : ℂ) - (lin z : ℂ))
      (by positivity : 0 ≤ K_E * ε ^ 2)
      (fun z => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hlin z) k
    rw [← hdiff_c] at hbd
    have htri := norm_sub_norm_le (torusFourierCoeffR GammaHex lin k) (torusFourierCoeffR GammaHex Λ k)
    rw [norm_sub_rev] at htri
    dsimp only [lin] at htri hbd
    rw [hk] at hbd
    rw [hk, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  constructor
  · -- Part 1: arbitrary `gA, gB : AdmissibleProfile`
    intro gA gB
    obtain ⟨MA, hMA⟩ := gA.bounded; obtain ⟨MB, hMB⟩ := gB.bounded
    let M : ℝ := max (max MA MB) 1
    have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M := fun z hz => (hMA z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M := fun z hz => (hMB z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨εM, C_Λ, K_E, hεM, hCΛ, hKE, Λof, cFof, ξof, θof, hA, _⟩ := sextic_uniform_construction B hM
    let gA1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos x
    let gB1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gB (x : ℂ)).re * Real.cos x
    let cstar : ℝ := (1 / 36 : ℝ) * min |gA1| |gB1|
    have hcstar_pos : 0 < cstar := mul_pos (by norm_num) (lt_min (abs_pos.mpr gA.first_fourier_ne_zero) (abs_pos.mpr gB.first_fourier_ne_zero))
    obtain ⟨ε61, hε61, hT61⟩ := theorem_6_1_minimal_deg6_exclusion_proved (C_Λ + 1) cstar (by linarith) hcstar_pos
    let εstar : ℝ := min εM (min ε61 (cstar / (K_E + 1)))
    refine ⟨εstar, lt_min hεM (lt_min hε61 (by positivity)), fun ε hε => ?_⟩
    have hεM' : ε ∈ Set.Ioc 0 εM := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hε61' : ε ∈ Set.Ioc 0 ε61 := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hKE_le : K_E * ε ≤ cstar := by
      have h1 : ε ≤ cstar / (K_E + 1) := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity : 0 < K_E + 1)).mp h1; nlinarith [hε.1]
    have hAg := hA gA gB hgA hgB ε hεM'
    let Λ := Λof gA gB hgA hgB ε hεM'
    have hlf := sextic_lin_fourier gA gB ε
    have hΛ_c2 : ContDiff ℝ 2 Λ.toFun := contDiff_iff_contDiffAt.mpr fun z => (hAg.1 z (Set.mem_univ _)).contDiffAt
    have hΛ_b : ∀ z, |Λ z - 1| ≤ (C_Λ + 1) * ε := fun z => (hAg.2.2.2.1 z).trans (by nlinarith [hε.1])
    have hΛ_g : ∀ z, Real.sqrt (partialX Λ z ^ 2 + partialY Λ z ^ 2) ≤ (C_Λ + 1) * ε := fun z =>
      (hAg.2.2.2.2.1 z).trans (by nlinarith [hε.1])
    have hk_lo : ∀ (k : ℂ) (val : ℝ),
        torusFourierCoeffR GammaHex (fun z => 1 + (1 / 18 : ℝ) * ε * ((gA (z.re : ℂ)).re +
          (gA ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gA ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gB ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
          (gB ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (gB (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)) k = (val : ℂ) →
        2 * cstar * ε ≤ |val| → cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k‖ := fun k val hk hval => by
      have h := hfc_lo hKE gA gB hε.1 Λ hAg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k val hk
      nlinarith [hKE_le, hε.1]
    have h2cA : 2 * cstar * ε ≤ |(1 / 18 : ℝ) * ε * gA1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 18), abs_of_pos hε.1]
      have : min |gA1| |gB1| ≤ |gA1| := min_le_left _ _
      dsimp only [cstar]; nlinarith [hε.1]
    have h2cB : 2 * cstar * ε ≤ |(1 / 18 : ℝ) * ε * gB1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 18), abs_of_pos hε.1]
      have : min |gA1| |gB1| ≤ |gB1| := min_le_right _ _
      dsimp only [cstar]; nlinarith [hε.1]
    have h61 := hT61 ε hε61' Λ hΛ_c2 Λ.periodic Λ.pos hΛ_b hΛ_g
      (hk_lo 1 _ hlf.1 h2cA) (hk_lo omegaHex _ hlf.2.1 h2cA) (hk_lo (omegaHex ^ 2) _ hlf.2.2.1 h2cA)
      (hk_lo ⟨0, Real.sqrt 3⟩ _ hlf.2.2.2.1 h2cB) (hk_lo (1 + omegaHex) _ hlf.2.2.2.2.1 h2cB)
      (hk_lo (omegaHex - 2) _ hlf.2.2.2.2.2.1 h2cB)
    exact ⟨Λ, cFof gA gB hgA hgB ε hεM',
      ⟨hAg.1, hAg.2.1, hAg.2.2.2.2.2.1,
       ⟨ξof gA gB hgA hgB ε hεM', θof gA gB hgA hgB ε hεM',
        hAg.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.2.1,
        hAg.2.2.2.2.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.2.2.2.1⟩,
       hAg.2.2.2.2.2.2.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       h61.1, h61.2.1, h61.2.2⟩⟩
  · -- Part 2: `BMB N` Morse--Bott family (`gA = profileGc N c`, `gB = cosAdmissible`)
    intro N hN
    let M : ℝ := (N : ℝ) * Real.cosh (N : ℝ)
    have hM : 0 < M := mul_pos (Nat.cast_pos.mpr (by omega)) (Real.cosh_pos _)
    have hcos_le_M : ∀ z ∈ stripOne, ‖cosAdmissible z‖ ≤ M := fun z hz => by
      have h1 := cosAdmissible_props.1 z hz
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hch : Real.cosh 1 ≤ Real.cosh (N : ℝ) :=
        cosh_le_cosh_of_abs_le (by rw [abs_of_pos zero_lt_one]; exact hN1)
      have hmul : Real.cosh (N : ℝ) ≤ (N : ℝ) * Real.cosh (N : ℝ) := le_mul_of_one_le_left (Real.cosh_pos _).le hN1
      exact h1.trans (hch.trans hmul)
    obtain ⟨εM, C_Λ, K_E, hεM, hCΛ, hKE, Λof, cFof, ξof, θof, hA, hB⟩ := sextic_uniform_construction B hM
    let cstar : ℝ := 1 / 288
    obtain ⟨ε61, hε61, hT61⟩ := theorem_6_1_minimal_deg6_exclusion_proved (C_Λ + 1) cstar (by linarith) (by norm_num)
    let K_tot : ℝ := K_E * max 1 M
    have hKtot_nn : 0 ≤ K_tot := by positivity
    let εN : ℝ := min εM (min ε61 (min (cstar / (K_E + 1)) ((1 / 36 : ℝ) / (64 * (N : ℝ) ^ 3 * (K_tot + 1)))))
    have hεN_pos : 0 < εN := lt_min hεM (lt_min hε61 (lt_min (by positivity) (by positivity)))
    refine ⟨εN, hεN_pos, fun ε hε => ?_⟩
    have hεM' : ε ∈ Set.Ioc 0 εM := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hε61' : ε ∈ Set.Ioc 0 ε61 := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    let gOf : BMB N → AdmissibleProfile := fun c => profileGcAdmissible hN c.1 c.2
    have hgM_of : ∀ c : BMB N, ∀ z ∈ stripOne, ‖(gOf c) z‖ ≤ M := fun c z hz =>
      (profileGc_uniform_and_lip hN).1 c.1 c.2 z hz
    let Λfam : BMB N → ConformalFactor GammaHex := fun c => Λof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM'
    let Ffam : BMB N → Fin 7 → ℂ → ℝ := fun c => cFof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM'
    refine ⟨Λfam, Ffam, ?_, ?_, ?_⟩
    · -- Counterexample + Morse--Bott 24 circles for every `c ∈ BMB N`
      intro c
      have hAc := hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM'
      have hmb_c := sec4_3_BMB_profile_critical_points_proved N hN c.1 c.2
      have hKE_le : K_E * ε ≤ cstar := by
        have h1 : ε ≤ cstar / (K_E + 1) := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have h2 := (le_div_iff₀ (by positivity : 0 < K_E + 1)).mp h1; nlinarith [hε.1]
      have hlf := sextic_lin_fourier (gOf c) cosAdmissible ε
      have hΛ_c2 : ContDiff ℝ 2 (Λfam c).toFun := contDiff_iff_contDiffAt.mpr fun z => (hAc.1 z (Set.mem_univ _)).contDiffAt
      have hΛ_b : ∀ z, |(Λfam c) z - 1| ≤ (C_Λ + 1) * ε := fun z => (hAc.2.2.2.1 z).trans (by nlinarith [hε.1])
      have hΛ_g : ∀ z, Real.sqrt (partialX (Λfam c) z ^ 2 + partialY (Λfam c) z ^ 2) ≤ (C_Λ + 1) * ε := fun z =>
        (hAc.2.2.2.2.1 z).trans (by nlinarith [hε.1])
      have hgA1_lo : (1 / 8 : ℝ) ≤ |(1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ((gOf c) (x : ℂ)).re * Real.cos x| := by
        have hm0 := fourier_profileGc_mode c.1 ⟨0, by omega⟩
        simp only [Nat.zero_add, Nat.cast_one, one_mul] at hm0
        have hc0 : (1 / 4 : ℝ) ≤ c.1 ⟨0, by omega⟩ := (c.2.1 (by omega)).1
        have heq : (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ((gOf c) (x : ℂ)).re * Real.cos x = (1 / 2 : ℝ) * c.1 ⟨0, by omega⟩ := by
          dsimp only [gOf, profileGcAdmissible]; linarith [hm0]
        rw [heq, abs_of_pos (by linarith)]; linarith
      have hgB1_lo : (1 / 8 : ℝ) ≤ |(1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (cosAdmissible (x : ℂ)).re * Real.cos x| := by
        rw [cosAdmissible_props.2.1]; norm_num
      have hk_lo : ∀ (k : ℂ) (val : ℝ),
          torusFourierCoeffR GammaHex (fun z => 1 + (1 / 18 : ℝ) * ε * (((gOf c) (z.re : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (cosAdmissible ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
            (cosAdmissible ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (cosAdmissible (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)) k = (val : ℂ) →
          2 * cstar * ε ≤ |val| → cstar * ε ≤ ‖torusFourierCoeffR GammaHex (Λfam c) k‖ := fun k val hk hval => by
        have h := hfc_lo hKE (gOf c) cosAdmissible hε.1 (Λfam c) hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k val hk
        nlinarith [hKE_le, hε.1]
      have h2cA : 2 * cstar * ε ≤ |(1 / 18 : ℝ) * ε * ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ((gOf c) (x : ℂ)).re * Real.cos x)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 18), abs_of_pos hε.1]
        dsimp only [cstar]; nlinarith [hgA1_lo, hε.1]
      have h2cB : 2 * cstar * ε ≤ |(1 / 18 : ℝ) * ε * ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (cosAdmissible (x : ℂ)).re * Real.cos x)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 18), abs_of_pos hε.1]
        dsimp only [cstar]; nlinarith [hgB1_lo, hε.1]
      have h61 := hT61 ε hε61' (Λfam c) hΛ_c2 (Λfam c).periodic (Λfam c).pos hΛ_b hΛ_g
        (hk_lo 1 _ hlf.1 h2cA) (hk_lo omegaHex _ hlf.2.1 h2cA) (hk_lo (omegaHex ^ 2) _ hlf.2.2.1 h2cA)
        (hk_lo ⟨0, Real.sqrt 3⟩ _ hlf.2.2.2.1 h2cB) (hk_lo (1 + omegaHex) _ hlf.2.2.2.2.1 h2cB)
        (hk_lo (omegaHex - 2) _ hlf.2.2.2.2.2.1 h2cB)
      refine ⟨⟨hAc.1, hAc.2.1, hAc.2.2.2.2.2.1,
        ⟨ξof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM',
         θof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM',
         hAc.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.2.1,
         hAc.2.2.2.2.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        hAc.2.2.2.2.2.2.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h61.1, h61.2.1, h61.2.2⟩,
        hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (fun u => ⟨hmb_c.1 u, fun h => by have hpos := hmb_c.2 u h; intro hz; dsimp only [gOf, profileGcAdmissible] at hz; rw [hz, abs_zero] at hpos; linarith⟩)
          cosAdmissible_props.2.2⟩
    · -- Continuity in `GHSpace`
      have hε_pos : 0 < ε := hε.1
      refine continuous_toGHSpace_of_uniform_lip GammaHex Λfam (K := K_E * ε * M) (by positivity)
        (fun c => (hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').2.2.1) (fun c₁ c₂ z => ?_)
      have hdiff := (profileGc_uniform_and_lip hN).2 c₁.1 c₂.1
      have hlip := (hB (gOf c₁) (gOf c₂) cosAdmissible (hgM_of c₁) (hgM_of c₂) hcos_le_M ε hεM' (M * ‖c₁.1 - c₂.1‖) (by positivity) hdiff).1 z
      simpa [Λfam, mul_assoc] using hlip
    · -- Pairwise `C¹` Riemannian non-isometry via `bmb_isometry_separation`
      refine bmb_isometry_separation hN GammaHex (Or.inl rfl) (α := 1 / 36) (K_E := K_tot)
        (by norm_num) hKtot_nn hε.1 ?_ Λfam
        (fun c => contDiff_iff_contDiffAt.mpr fun z => ((hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').1 z (Set.mem_univ _)).contDiffAt)
        (fun c => autGamma_of_isD6Invariant (hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').2.1)
        (fun m => (sec2_1_lattice_duality_hex_sq_proved.1 _).mpr ⟨((m : ℕ) + 1 : ℕ), 0, by apply Complex.ext <;> simp⟩)
        ?_ ?_
      · have h1 : ε ≤ (1 / 36 : ℝ) / (64 * (N : ℝ) ^ 3 * (K_tot + 1)) :=
          hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 := (le_div_iff₀ (by positivity : 0 < 64 * (N : ℝ) ^ 3 * (K_tot + 1))).mp h1
        rw [lt_div_iff₀ (by positivity : 0 < 32 * (N : ℝ) ^ 3)]
        nlinarith [hε.1, hKtot_nn]
      · intro c m
        let lin_c : ℂ → ℝ := fun z =>
          1 + (1 / 18 : ℝ) * ε * (((gOf c) (z.re : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (cosAdmissible ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
            (cosAdmissible ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (cosAdmissible (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
        have hlin_m := (sextic_lin_fourier (gOf c) cosAdmissible ε).2.2.2.2.2.2 ((m : ℕ) + 1) (by omega)
        dsimp only [gOf, profileGcAdmissible] at hlin_m
        rw [fourier_profileGc_mode c.1 m] at hlin_m
        have hlin_m' : torusFourierCoeffR GammaHex lin_c (((m : ℕ) + 1 : ℕ) : ℂ) = (((1 / 36 : ℝ) * ε * c.1 m : ℝ) : ℂ) := by
          dsimp only [lin_c, gOf, profileGcAdmissible]
          rw [hlin_m]; push_cast; ring
        refine ⟨torusFourierCoeffR GammaHex (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) - (((1 / 36 : ℝ) * ε * c.1 m : ℝ) : ℂ), by ring, ?_⟩
        rw [← hlin_m']
        have hlin_cont : Continuous (fun z => (lin_c z : ℂ)) := by
          have hcA : Continuous (fun x : ℝ => ((gOf c) (x : ℂ)).re) :=
            Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
              ((gOf c).holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
                Complex.continuous_ofReal.continuousAt)
          have hcB : Continuous (fun x : ℝ => (cosAdmissible (x : ℂ)).re) :=
            Complex.continuous_re.comp (Complex.continuous_cos.comp Complex.continuous_ofReal)
          exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            ((((((hcA.comp Complex.continuous_re).add
              (hcA.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))).add
              (hcA.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)))).add
              (hcB.comp (continuous_const.mul Complex.continuous_im))).add
              (hcB.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)))).add
              (hcB.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im))))))
        have hdiff_c : torusFourierCoeffR GammaHex (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeffR GammaHex lin_c (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaHex (fun z => ((Λfam c) z : ℂ) - (lin_c z : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) := by
          unfold torusFourierCoeffR
          have h1 := torusFourierCoeff_add GammaHex (f := fun z => ((Λfam c) z : ℂ)) (g := fun z => -(lin_c z : ℂ))
            (Complex.continuous_ofReal.comp (Λfam c).continuous) hlin_cont.neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaHex (-1 : ℂ) (fun z => (lin_c z : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => ((Λfam c) z : ℂ) + -(lin_c z : ℂ)) = fun z => ((Λfam c) z : ℂ) - (lin_c z : ℂ) := by funext z; ring
          rw [← h3, h1, h2]; ring
        rw [hdiff_c]
        have hbd := torusFourierCoeff_norm_le GammaHex (f := fun z => ((Λfam c) z : ℂ) - (lin_c z : ℂ))
          (by positivity : 0 ≤ K_E * ε ^ 2)
          (fun z => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z)
          (((m : ℕ) + 1 : ℕ) : ℂ)
        exact hbd.trans (by
          have h1 : K_E ≤ K_tot := by dsimp only [K_tot]; exact le_mul_of_one_le_right hKE (le_max_left 1 M)
          nlinarith [sq_nonneg ε])
      · intro c₁ c₂ m
        let lin_of (c : BMB N) : ℂ → ℝ := fun z =>
          1 + (1 / 18 : ℝ) * ε * (((gOf c) (z.re : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (cosAdmissible ((Real.sqrt 3 * z.im : ℝ) : ℂ)).re +
            (cosAdmissible ((-(3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            (cosAdmissible (((3 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
        have hlm : ∀ c : BMB N, torusFourierCoeffR GammaHex (lin_of c) (((m : ℕ) + 1 : ℕ) : ℂ) =
            (((1 / 36 : ℝ) * ε * c.1 m : ℝ) : ℂ) := fun c => by
          have h := (sextic_lin_fourier (gOf c) cosAdmissible ε).2.2.2.2.2.2 ((m : ℕ) + 1) (by omega)
          dsimp only [gOf, profileGcAdmissible] at h
          rw [fourier_profileGc_mode c.1 m] at h
          dsimp only [lin_of, gOf, profileGcAdmissible]
          rw [h]; push_cast; ring
        rw [← hlm c₁, ← hlm c₂]
        have hlin_c : ∀ c : BMB N, Continuous (fun z => (lin_of c z : ℂ)) := fun c => by
          have hcA : Continuous (fun x : ℝ => ((gOf c) (x : ℂ)).re) :=
            Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
              ((gOf c).holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
                Complex.continuous_ofReal.continuousAt)
          have hcB : Continuous (fun x : ℝ => (cosAdmissible (x : ℂ)).re) :=
            Complex.continuous_re.comp (Complex.continuous_cos.comp Complex.continuous_ofReal)
          exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            ((((((hcA.comp Complex.continuous_re).add
              (hcA.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))).add
              (hcA.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)))).add
              (hcB.comp (continuous_const.mul Complex.continuous_im))).add
              (hcB.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)))).add
              (hcB.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im))))))
        have hE_eq : ∀ c : BMB N, torusFourierCoeffR GammaHex (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeffR GammaHex (lin_of c) (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaHex (fun z => (((Λfam c) z - lin_of c z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) := fun c => by
          unfold torusFourierCoeffR
          have h1 := torusFourierCoeff_add GammaHex (f := fun z => ((Λfam c) z : ℂ)) (g := fun z => -(lin_of c z : ℂ))
            (Complex.continuous_ofReal.comp (Λfam c).continuous) (hlin_c c).neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaHex (-1 : ℂ) (fun z => (lin_of c z : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => ((Λfam c) z : ℂ) + -(lin_of c z : ℂ)) = fun z => (((Λfam c) z - lin_of c z : ℝ) : ℂ) := by
            funext z; push_cast; ring
          rw [← h3, h1, h2]; ring
        rw [hE_eq c₁, hE_eq c₂]
        have hsub_c : torusFourierCoeff GammaHex (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeff GammaHex (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaHex (fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) := by
          have hc1 : Continuous (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ)) := by
            have heq : (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ)) = fun z => ((Λfam c₁) z : ℂ) - (lin_of c₁ z : ℂ) := by
              funext z; push_cast; rfl
            rw [heq]; exact (Complex.continuous_ofReal.comp (Λfam c₁).continuous).sub (hlin_c c₁)
          have hc2 : Continuous (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) := by
            have heq : (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) = fun z => ((Λfam c₂) z : ℂ) - (lin_of c₂ z : ℂ) := by
              funext z; push_cast; rfl
            rw [heq]; exact (Complex.continuous_ofReal.comp (Λfam c₂).continuous).sub (hlin_c c₂)
          have h1 := torusFourierCoeff_add GammaHex (f := fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ))
            (g := fun z => -(((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) hc1 hc2.neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaHex (-1 : ℂ) (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ) + -(((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) =
              fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ) := by funext z; push_cast; ring
          rw [← h3, h1, h2]; ring
        rw [hsub_c]
        have hdiff := (profileGc_uniform_and_lip hN).2 c₁.1 c₂.1
        have hlip2 := (hB (gOf c₁) (gOf c₂) cosAdmissible (hgM_of c₁) (hgM_of c₂) hcos_le_M ε hεM' (M * ‖c₁.1 - c₂.1‖) (by positivity) hdiff).2
        have hbd := torusFourierCoeff_norm_le GammaHex (f := fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ))
          (by positivity : 0 ≤ K_E * ε ^ 2 * (M * ‖c₁.1 - c₂.1‖))
          (fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlip2 z) (((m : ℕ) + 1 : ℕ) : ℂ)
        exact hbd.trans (by
          have h1 : K_E * M ≤ K_tot := by dsimp only [K_tot]; exact mul_le_mul_of_nonneg_left (le_max_right 1 M) hKE
          have hpos : 0 ≤ ε ^ 2 * ‖c₁.1 - c₂.1‖ := mul_nonneg (sq_nonneg ε) (norm_nonneg _)
          nlinarith [h1, hpos])

/-- Theorem 1.3 (proved): Gromov--Hausdorff topological embedding of `B_N^{MB}` into `GHSpace`,
given Myers--Steenrod (1939) Theorem 1 on `𝕋²_hex`. -/
theorem theorem_1_3_sextic_gh_embedding_proved
    (hMS : MyersSteenrodTorus GammaHex) (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 7 → ℂ → ℝ),
        (∀ c : BMB N,
          IsSexticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 6 (Ffam c)) E 24)) ∧
        Topology.IsEmbedding (fun c : BMB N => toGHSpaceConformal GammaHex (Λfam c)) := by
  obtain ⟨εN, hεN, hfam⟩ := theorem_1_3_sextic_disproof_proved.2 N hN
  refine ⟨εN, hεN, fun ε hε => ?_⟩
  obtain ⟨Λfam, Ffam, hce, hcont, hnoniso⟩ := hfam ε hε
  have hcomp : IsCompact (BMB N) := (nonvacuity_BMB_proved N hN).2
  have : CompactSpace (BMB N) := isCompact_iff_compactSpace.mp hcomp
  have hemb := isClosedEmbedding_toGHSpaceConformal_of_MyersSteenrod GammaHex hMS Λfam
    (fun c => contDiff_iff_contDiffAt.mpr fun z => ((hce c).1.1 z (Set.mem_univ _)).contDiffAt)
    hcont hnoniso
  exact ⟨Λfam, Ffam, hce, hemb.isEmbedding⟩

end BKFTorus.Proofs
