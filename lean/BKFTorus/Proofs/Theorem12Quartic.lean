module

/-
BKFTorus/Proofs/Theorem12Quartic.lean — Theorem 1.2: Real-analytic minimal-degree-4
Morse--Bott disproof on 𝕋²_sq and Gromov--Hausdorff topological embedding of B_N^{MB}.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.MainTheoremsCommon
public import BKFTorus.Proofs.QuasiperiodicityN4

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate ContDiff
open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 4. Quartic (`n = 4` on `𝕋²_sq`) counterexample, Morse--Bott 16 circles, and Theorem 1.2 -/

/-- Algebraic identities for the quartic (`n = 4`) homogeneous polynomial
`cF = ![w0 - u + 1, 2*v, 2*w0 - 6, 2*v, w0 + u + 1]`. -/
private lemma quartic_evalHomogMom_eq (w0 u v : ℂ → ℝ) :
    let cF : Fin 5 → ℂ → ℝ :=
      ![fun z => w0 z - u z + 1, fun z => 2 * v z, fun z => 2 * w0 z - 6,
        fun z => 2 * v z, fun z => w0 z + u z + 1]
    let Q : Fin 3 → ℂ → ℝ := ![fun z => w0 z - u z, fun z => 2 * v z, fun z => w0 z + u z]
    (∀ q, evalHomogMom 4 cF q = riemannFn 4 ![1, 0, -6, 0, 1] Q q) ∧
    (∀ q, evalHomogMom 4 cF q = ((1 : ℂ) * q.2 ^ 4).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 2 Q q) ∧
    (∀ z t, evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      w0 z + u z * Real.cos (2 * t) + v z * Real.sin (2 * t) + Real.cos (4 * t)) := by
  dsimp only
  let cF : Fin 5 → ℂ → ℝ :=
    ![fun z => w0 z - u z + 1, fun z => 2 * v z, fun z => 2 * w0 z - 6,
      fun z => 2 * v z, fun z => w0 z + u z + 1]
  let Q : Fin 3 → ℂ → ℝ := ![fun z => w0 z - u z, fun z => 2 * v z, fun z => w0 z + u z]
  have h1 : ∀ q, evalHomogMom 4 cF q = riemannFn 4 ![1, 0, -6, 0, 1] Q q := fun ⟨z, p⟩ => by
    unfold riemannFn evalHomogMom
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cF, Q,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, Nat.reduceSub, pow_zero, mul_one, one_mul, zero_mul, add_zero]
    ring
  have h2 : ∀ q, evalHomogMom 4 cF q = ((1 : ℂ) * q.2 ^ 4).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 2 Q q := fun ⟨z, p⟩ => by
    rw [h1 (z, p)]
    unfold riemannFn evalHomogMom
    have hp4 : ((1 : ℂ) * p ^ 4).re = p.re ^ 4 - 6 * p.re ^ 2 * p.im ^ 2 + p.im ^ 4 := by
      rw [one_mul, show p ^ 4 = (p * p) * (p * p) by ring]
      simp only [Complex.mul_re, Complex.mul_im]; ring
    rw [hp4]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Q,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, Nat.reduceSub, pow_zero, mul_one, one_mul, zero_mul, add_zero]
    ring
  have h3 : ∀ z t, evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      w0 z + u z * Real.cos (2 * t) + v z * Real.sin (2 * t) + Real.cos (4 * t) := fun z t => by
    rw [h2]
    have hpow4 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 4 = ⟨Real.cos (4 * t), Real.sin (4 * t)⟩ := by
      have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I]; apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
      rw [hu, ← Complex.exp_nat_mul,
        show (4 : ℕ) * ((t : ℂ) * Complex.I) = ((4 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
    rw [hpow4]
    have hc2 := Real.cos_sq_add_sin_sq t
    have hcos2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
    have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
    simp only [evalHomogMom, Fin.sum_univ_succ, Fin.sum_univ_zero, Q,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, pow_zero, mul_one, one_mul, add_zero, hc2]
    rw [hcos2, hsin2]
    linear_combination w0 z * hc2
  exact ⟨h1, h2, h3⟩

/-- Build `HodographInput 4 GammaSq` from `quasiperiodicity_n4_uniform` on `[-RboxSq, RboxSq]^4`. -/
private lemma quartic_mkHodographInput (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (S : (Fin 4 → ℂ) → (Fin 4 → ℂ))
    (hφ_close : max (weightedDiffNorm φA phi0HInfty) (weightedDiffNorm φB phi0HInfty) ≤
      34560 * C0OfN4 B M * ε * phi0HInfty.weightedNorm)
    (hS_sol : IsTSSolution (mkSys4 B hM.le gA gB hgA hgB hε0.le hεM) S)
    (hS_ax : ∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                              S (Pi.single 2 z) 2 = φB z ∧ S (Pi.single 3 z) 3 = φB z)
    (hS_qp : ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      S ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
        S ξ i = (2 * Real.pi : ℂ) * Complex.cos (B.φNF i (eval4 gA gB ε ξ)) ∧
      S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
        S ξ i = (2 * Real.pi : ℂ) * Complex.sin (B.φNF i (eval4 gA gB ε ξ)))
    (hS_conj : ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i)
    (hsmall_box : 3 * (3 : ℝ) * (RboxSq + 1 / 4 + 3 / 8) * C0OfN4 B M * ε ≤ 1 / 2)
    {C_S K_η : ℝ}
    (hCS_eq : C_S = 2 * (Real.exp (alphaWeight * (RboxSq + 1 / 4)) *
      (34560 * C0OfN4 B M * phi0HInfty.weightedNorm) +
      3 * (3 : ℝ) * (RboxSq + 1 / 4 + 3 / 8) ^ 2 * C0OfN4 B M))
    (hKη_ge : 2 * max (B.Kφ * M * (2 * RboxSq + 2)) C_S ≤ K_η)
    (hη_lt : K_η * ε < Real.pi / 16)
    (hφd_sm : B.Mφ_der * (6 * M) * ε ≤ 1 / (8 * (4 : ℝ) * (RboxSq + 1)))
    (hSd_sm : 8 * C_S * ε ≤ 1 / (4 * (4 : ℝ))) :
    ∃ I : HodographInput 4 GammaSq,
      I.C0 = C0OfN4 B M ∧ I.ε = ε ∧ I.φ0 = phi0Base4 ∧
      I.φang = (fun i ξ => B.φNF i (eval4 gA gB ε ξ)) ∧ I.S = S ∧
      I.τ1 = ![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi] ∧
      I.τ2 = ![2 * Real.pi, 0, -(Real.sqrt 2 * Real.pi), Real.sqrt 2 * Real.pi] ∧
      I.R_box = RboxSq ∧ I.η0 = K_η * ε := by
  have hC0_pos : 0 < C0OfN4 B M := C0OfN4_pos B hM.le
  have hR_pos : 0 < RboxSq := by unfold RboxSq; linarith [norm_nonneg GammaSq.e1, norm_nonneg GammaSq.e2]
  have hCS_nn : 0 ≤ C_S := by rw [hCS_eq]; have := phi0HInfty.weightedNorm_nonneg; positivity
  have hKη_nn : 0 ≤ K_η := le_trans (mul_nonneg (by norm_num) (le_trans hCS_nn (le_max_right _ _))) hKη_ge
  have hEv_maps : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval4_mem_closed B gA gB hgA hgB hε0.le hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hS_box : ∀ ξ ∈ complexBox 4 (RboxSq + 1 / 4) (3 / 8), ∀ m : Fin 4, ‖S ξ m - ξ m‖ ≤ C_S * ε := by
    rw [hCS_eq]
    have hKax_nn : 0 ≤ 34560 * C0OfN4 B M * phi0HInfty.weightedNorm := by
      have := phi0HInfty.weightedNorm_nonneg; positivity
    let φax : Fin 4 → HInftyAlpha := ![φA, φA, φB, φB]
    have hax : ∀ m : Fin 4, ∀ z ∈ stripHalf, S (Pi.single m z) m = φax m z := fun m z hz => by
      fin_cases m <;> dsimp [φax]
      · exact (hS_ax z hz).1
      · exact (hS_ax z hz).2.1
      · exact (hS_ax z hz).2.2.1
      · exact (hS_ax z hz).2.2.2
    have hcl : ∀ m : Fin 4, weightedDiffNorm (φax m) phi0HInfty ≤
        (34560 * C0OfN4 B M * phi0HInfty.weightedNorm) * ε := fun m => by
      fin_cases m <;> dsimp [φax]
      · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
    have hbd := ts_box_diff_id_bound (d := 4) (R := RboxSq + 1 / 4) (by omega) hC0_pos.le hε0.le (by linarith) hKax_nn
      hS_sol φax hax hcl (by norm_num; linarith only [hsmall_box])
    intro ξ hξ m
    exact (hbd ξ hξ m).trans (le_of_eq (by norm_num))
  have hS_der : ∀ i j : Fin 4, ∀ ξ : Fin 4 → ℝ, (∀ m, |ξ m| ≤ RboxSq) →
      ‖fderiv ℂ (fun η => S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤ 1 / (4 * (4 : ℝ)) := by
    intro i j ξ hξ
    have hF_holo : DifferentiableOn ℂ (fun η : Fin 4 → ℂ => S η i - η i) (stripD 4) :=
      (hS_sol.1 i).sub (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).differentiable.differentiableOn
    have hbox_mem : (fun m => (ξ m : ℂ)) ∈ complexBox 4 ((RboxSq + 1 / 4) - 1 / 4) (1 / 4) := fun m => by
      simp only [add_sub_cancel_right, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨hξ m, by norm_num⟩
    have h1 := holo_box_deriv_bound hF_holo (R := RboxSq + 1 / 4) (M_F := C_S * ε) (by linarith)
      (mul_nonneg hCS_nn hε0.le) (fun η hη => hS_box η hη i) _ hbox_mem j
    exact h1.trans (by linarith only [hSd_sm])
  have hscA := admissible_scaled_bounds gA hM.le hgA (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hscB := admissible_scaled_bounds gB hM.le hgB (s := Real.sqrt 2) (r := 1 / 4)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    (by have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith)
  have hφ_der : ∀ i j : Fin 4, ∀ ξ : Fin 4 → ℝ, (∀ m, |ξ m| ≤ RboxSq) →
      ‖fderiv ℂ (fun η => B.φNF i (eval4 gA gB ε η)) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤
        1 / (8 * (4 : ℝ) * (RboxSq + 1)) := by
    intro i j ξ _
    have hξc : (fun m => (ξ m : ℂ)) ∈ stripD 4 := fun m => by show |((ξ m : ℂ)).im| < 1 / 2; simp
    have hfd := fderiv_comp_eval4 (B.φ_holo i) gA gB ε hξc (hEv_open _ hξc) j
    have hcd_le : ‖eval4CoordDeriv gA gB ε j (ξ j : ℂ)‖ ≤ 6 * M * ε := by
      by_cases hj : (j : ℕ) < 2
      · simp only [eval4CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε0.le]
        have h2 := hscA.2.2.2 (ξ j : ℂ) (hξc j); simp only [Complex.ofReal_one, one_mul] at h2
        have h2' : ‖deriv gA (ξ j : ℂ)‖ ≤ 6 * M := by linarith
        calc ε * ‖deriv gA (ξ j : ℂ)‖ ≤ ε * (6 * M) := mul_le_mul_of_nonneg_left h2' hε0.le
          _ = 6 * M * ε := by ring
      · simp only [eval4CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε0.le]
        have h2 := hscB.2.2.2 (ξ j : ℂ) (hξc j)
        have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h2' : ‖deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ j : ℂ)‖ ≤ 6 * M := by nlinarith
        calc ε * ‖deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ j : ℂ)‖ ≤ ε * (6 * M) :=
              mul_le_mul_of_nonneg_left h2' hε0.le
          _ = 6 * M * ε := by ring
    rw [hfd, norm_mul]
    exact (mul_le_mul (B.φ_der_bound i j _ (hEv_maps _ hξc)) hcd_le (norm_nonneg _) B.hMφ_der_nonneg).trans
      (by linarith only [hφd_sm])
  have hφ_real : ∀ i, ∀ ξ : Fin 4 → ℝ, (B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ)))).im = 0 := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    let R : Fin 4 → ℝ := fun j => if (j : ℕ) < 2 then 1 + ε * (gA (ξ j)).re else 1 + ε * (gB (Real.sqrt 2 * ξ j)).re
    have hRc : eval4 gA gB ε (fun j => (ξ j : ℂ)) = fun j => (R j : ℂ) := by
      ext j; by_cases hj : (j : ℕ) < 2
      · have hgx : gA (ξ j : ℂ) = ((gA (ξ j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (ξ j)])
        dsimp only [eval4, R]
        rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
      · have hgx : gB ((Real.sqrt 2 * ξ j : ℝ) : ℂ) = ((gB ((Real.sqrt 2 * ξ j : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 2 * ξ j))
        dsimp only [eval4, R]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
          show (Real.sqrt 2 : ℂ) * (ξ j : ℂ) = ((Real.sqrt 2 * ξ j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
    have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
      have h := hEv_maps _ hξc j; rw [hRc] at h
      have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
      linarith [B.hδ1_pos]
    rw [hRc]; exact ((B.real_eqs R hRbd).2.2.2.2.2.1 i).2
  have hS_real : ∀ i, ∀ ξ : Fin 4 → ℝ, (S (fun j => (ξ j : ℂ)) i).im = 0 := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    have hc := hS_conj (fun j => (ξ j : ℂ)) hξc i
    have hv : (fun k => starRingEnd ℂ ((ξ k : ℂ))) = fun k => (ξ k : ℂ) := by ext k; simp
    rw [hv] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him; linarith
  have hφ_base : ∀ i : Fin 4, B.φNF i (fun _ => 1) = (phi0Base4 i : ℂ) := by
    have h2cl : (fun _ : Fin 4 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun _ => by simp [B.hδ1_pos.le]
    have hfe := B.φ_eq_θ (fun _ => 1) h2cl
    intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [phi0Base4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · rw [hfe.1, B.θ_base.1]; push_cast; ring
    · rw [hfe.2.1, B.θ_base.2.1]; push_cast; ring
    · rw [hfe.2.2.1, B.θ_base.2.2.1]; push_cast; ring
    · rw [hfe.2.2.2, B.θ_base.2.2.2]; push_cast; ring
  have hφ_close_r : ∀ i, ∀ ξ : Fin 4 → ℝ, |(B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ)))).re - phi0Base4 i| ≤
      K_η * ε / (2 * RboxSq + 2) := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    have h1 : ‖B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ))) - (phi0Base4 i : ℂ)‖ ≤ B.Kφ * (M * ε) := by
      rw [← hφ_base i]
      have hlip := B.φ_lip i _ (hEv_maps _ hξc) (fun _ => 1) (fun _ => by simp [B.hδ1_pos.le])
      have hdist : ‖eval4 gA gB ε (fun j => (ξ j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε0.le)]; intro j
        by_cases hj : (j : ℕ) < 2
        · simp only [Pi.sub_apply, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
          exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξ j : ℂ)).im| < 1; simp)) hε0.le).trans_eq (mul_comm _ _)
        · simp only [Pi.sub_apply, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 2 : ℂ) * (ξ j : ℂ)).im| < 1; simp)) hε0.le).trans_eq (mul_comm _ _)
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist B.hKφ_nonneg)
    have hre : |(B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ)))).re - phi0Base4 i| ≤
        ‖B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ))) - (phi0Base4 i : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ))) - (phi0Base4 i : ℂ))
    have hK : B.Kφ * M * (2 * RboxSq + 2) ≤ K_η / 2 := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_left (B.Kφ * M * (2 * RboxSq + 2)) C_S) (by norm_num)) hKη_ge
      linarith
    have hden : 0 < 2 * RboxSq + 2 := by linarith
    have hdiv : B.Kφ * (M * ε) ≤ K_η * ε / (2 * RboxSq + 2) := by rw [le_div_iff₀ hden]; nlinarith [hε0, hK]
    exact (hre.trans h1).trans hdiv
  have hS_close_r : ∀ i, ∀ ξ : Fin 4 → ℝ, (∀ j, |ξ j| ≤ RboxSq) →
      |(S (fun j => (ξ j : ℂ)) i).re - ξ i| ≤ K_η * ε / 2 := by
    intro i ξ hξ
    have hbox : (fun j => (ξ j : ℂ)) ∈ complexBox 4 (RboxSq + 1 / 4) (3 / 8) := fun j => by
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hξ j], by norm_num⟩
    have h1 := (Complex.abs_re_le_norm (S (fun j => (ξ j : ℂ)) i - (ξ i : ℂ))).trans (hS_box _ hbox i)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    have hK : C_S ≤ K_η / 2 := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_right (B.Kφ * M * (2 * RboxSq + 2)) C_S) (by norm_num)) hKη_ge
      linarith
    exact h1.trans (by nlinarith [hε0, hK])
  have hs2_sq : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨{
    hd := by omega
    C0 := C0OfN4 B M
    ε := ε
    hC0 := hC0_pos.le
    hε := hε0.le
    sys := mkSys4 B hM.le gA gB hgA hgB hε0.le hεM
    φ0 := phi0Base4
    φang := fun i ξ => B.φNF i (eval4 gA gB ε ξ)
    S := S
    τ1 := ![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi]
    τ2 := ![2 * Real.pi, 0, -(Real.sqrt 2 * Real.pi), Real.sqrt 2 * Real.pi]
    R_box := RboxSq
    η0 := K_η * ε
    hη0_nn := mul_nonneg hKη_nn hε0.le
    hη0_lt := hη_lt
    hR_box := le_rfl
    φ_holo := fun i => (B.φ_holo i).comp (eval4_diff_on gA gB ε) hEv_open
    φ_real := hφ_real
    sin_ne := fun i j hij ξ hξ hz => by
      have hlo := B.sin_lower i j hij (eval4 gA gB ε ξ) (hEv_maps ξ hξ)
      rw [hz, norm_zero] at hlo; linarith
    Γ_eq := fun _ _ _ _ _ => rfl
    c_eq := fun _ _ _ _ _ => rfl
    S_sol := hS_sol
    S_real := hS_real
    τ1_flat := fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [phi0Base4, GammaSq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
    τ2_flat := fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [phi0Base4, GammaSq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
    φ_per1 := fun i ξ => by
      congr 1; ext j; dsimp only [eval4]; fin_cases j <;> dsimp
      · simp
      · congr 2; push_cast; exact gA.periodic (ξ 1 : ℂ) (by show |((ξ 1 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 2 : ℂ) * ((ξ 2 + Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ 2 : ℂ) + 2 * Real.pi by push_cast; linear_combination (Real.pi : ℂ) * hs2_sq]
        exact gB.periodic _ (by show |((Real.sqrt 2 : ℂ) * (ξ 2 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 2 : ℂ) * ((ξ 3 + Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ 3 : ℂ) + 2 * Real.pi by push_cast; linear_combination (Real.pi : ℂ) * hs2_sq]
        exact gB.periodic _ (by show |((Real.sqrt 2 : ℂ) * (ξ 3 : ℂ)).im| < 1; simp)
    φ_per2 := fun i ξ => by
      congr 1; ext j; dsimp only [eval4]; fin_cases j <;> dsimp
      · congr 2; push_cast; exact gA.periodic (ξ 0 : ℂ) (by show |((ξ 0 : ℂ)).im| < 1; simp)
      · simp
      · congr 2
        have h := gB.periodic ((Real.sqrt 2 : ℂ) * (ξ 2 : ℂ) - 2 * Real.pi)
          (by show |((Real.sqrt 2 : ℂ) * (ξ 2 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h
        rw [show (Real.sqrt 2 : ℂ) * ((ξ 2 + -(Real.sqrt 2 * Real.pi) : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ 2 : ℂ) - 2 * Real.pi by push_cast; linear_combination -(Real.pi : ℂ) * hs2_sq]
        exact h.symm
      · congr 2
        rw [show (Real.sqrt 2 : ℂ) * ((ξ 3 + Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ 3 : ℂ) + 2 * Real.pi by push_cast; linear_combination (Real.pi : ℂ) * hs2_sq]
        exact gB.periodic _ (by show |((Real.sqrt 2 : ℂ) * (ξ 3 : ℂ)).im| < 1; simp)
    S_qp1 := fun i ξ => by
      have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
      have hq := (hS_qp _ hξc i).1
      have hv : (![(ξ 0 : ℂ), (ξ 1 : ℂ) + 2 * Real.pi, (ξ 2 : ℂ) + Real.sqrt 2 * Real.pi,
          (ξ 3 : ℂ) + Real.sqrt 2 * Real.pi] : Fin 4 → ℂ) =
          fun j => ((ξ j + (![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi] : Fin 4 → ℝ) j : ℝ) : ℂ) := by
        ext j; fin_cases j <;> simp
      rw [hv] at hq
      have hφc : B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ))) = ((B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hφ_real i ξ])
      have hre := congrArg Complex.re hq
      rw [hφc] at hre
      simpa [GammaSq, Complex.cos_ofReal_re] using hre
    S_qp2 := fun i ξ => by
      have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
      have hq := (hS_qp _ hξc i).2
      have hv : (![(ξ 0 : ℂ) + 2 * Real.pi, (ξ 1 : ℂ), (ξ 2 : ℂ) - Real.sqrt 2 * Real.pi,
          (ξ 3 : ℂ) + Real.sqrt 2 * Real.pi] : Fin 4 → ℂ) =
          fun j => ((ξ j + (![2 * Real.pi, 0, -(Real.sqrt 2 * Real.pi), Real.sqrt 2 * Real.pi] : Fin 4 → ℝ) j : ℝ) : ℂ) := by
        ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hv] at hq
      have hφc : B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ))) = ((B.φNF i (eval4 gA gB ε (fun j => (ξ j : ℂ)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hφ_real i ξ])
      have hre := congrArg Complex.re hq
      rw [hφc] at hre
      simpa [GammaSq, Complex.sin_ofReal_re] using hre
    φ_close := hφ_close_r
    S_close := hS_close_r
    φ_der_small := hφ_der
    S_der_small := hS_der
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- Given a recovered `n = 4` hodograph map `ξ` from `real_hodograph_recovery`, build
`(Λ, cF, θ)` and prove `D_4`-invariance, `IsFirstIntegral`, `FunctionallyIndependentOnEnergy`,
and `IsMorseBottCriticalCircles ... 16` (for Morse--Bott profiles). -/
private lemma quartic_from_hodograph (B : Psi4BaseData) {M : ℝ} (_hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε * M ≤ B.δ1)
    (I : HodographInput 4 GammaSq)
    (hI_φ0 : I.φ0 = phi0Base4)
    (hI_φang : I.φang = fun i ξ => B.φNF i (eval4 gA gB ε ξ))
    (hI_τ1 : I.τ1 = ![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi])
    (hI_τ2 : I.τ2 = ![2 * Real.pi, 0, -(Real.sqrt 2 * Real.pi), Real.sqrt 2 * Real.pi])
    (hS_sym : ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      (sSy4 i : ℂ) * I.S (fun k => (sSy4 (permSy4.symm k) : ℂ) * ξ (permSy4.symm k)) (permSy4 i) = I.S ξ i ∧
      (sSxy4 i : ℂ) * I.S (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)) (permSxy4 i) = I.S ξ i)
    (ξ : ℂ → Fin 4 → ℝ)
    (hξ_an : AnalyticOnNhd ℝ ξ Set.univ)
    (hξ_close : ∀ z i, |ξ z i - flatProj I.φ0 z i| ≤ 2 * I.η0)
    (hξ_res : ∀ z i, hodoRes I z (ξ z) i = 0)
    (hξ_uniq : ∀ z, ∀ η ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4),
      (∀ i, hodoRes I z η i = 0) → η = ξ z)
    (hξ_eq1 : ∀ z, ξ (z + GammaSq.e1) = fun i => ξ z i + I.τ1 i)
    (hξ_eq2 : ∀ z, ξ (z + GammaSq.e2) = fun i => ξ z i + I.τ2 i)
    (hξ_RIn : ∀ z i, Real.sin (I.φang i (fun j => (ξ z j : ℂ))).re * partialX (fun w => ξ w i) z -
      Real.cos (I.φang i (fun j => (ξ z j : ℂ))).re * partialY (fun w => ξ w i) z = 0)
    (hξ_diag : ∀ z i (v : ℂ), ∃ d_i : ℝ, |d_i + 1| ≤ 1 / 2 ∧
      (v.re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
        v.im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) +
        d_i * fderiv ℝ (fun w => ξ w i) z v = 0)
    (huv_small : ∀ z : ℂ,
      ‖B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))‖ + ‖B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))‖ < 1 / 2)
    (hφ_lt_16 : ∀ i (z : ℂ),
      ‖B.φNF i (eval4 gA gB ε (fun j => (ξ z j : ℂ))) - (phi0Base4 i : ℂ)‖ < Real.pi / 16) :
    let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let w0fun : ℂ → ℝ := fun z => (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let ufun : ℂ → ℝ := fun z => (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let vfun : ℂ → ℝ := fun z => (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
    let cF : Fin 5 → ℂ → ℝ :=
      ![fun z => w0fun z - ufun z + 1, fun z => 2 * vfun z, fun z => 2 * w0fun z - 6,
        fun z => 2 * vfun z, fun z => w0fun z + ufun z + 1]
    let θ : Fin 4 → ℂ → ℝ := fun i z => (B.θNF i (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
    AnalyticOnNhd ℝ Λfun Set.univ ∧
    (∀ z, 1 / 2 < Λfun z) ∧
    IsLatticePeriodic GammaSq Λfun ∧
    IsD4Invariant Λfun ∧
    (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaSq (cF j)) ∧
    (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaSq (θ i)) ∧
    (∀ z i,
      let g4z : ℝ → ℝ := fun t => evalHomogMom 4 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if (i = 0 ∨ i = 1) then 1 else -1
      let target : ℝ := if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re
      deriv g4z (θ i z) = 0 ∧ sgn * g4z (θ i z) = target) ∧
    IsFirstIntegral Λfun (evalHomogMom 4 cF) ∧
    (∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 4 cF) E) ∧
    ((∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
     (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
      ∀ E > 0, IsMorseBottCriticalCircles GammaSq Λfun (evalHomogMom 4 cF) E 16) := by
  dsimp only
  let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let w0fun : ℂ → ℝ := fun z => (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let ufun : ℂ → ℝ := fun z => (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let vfun : ℂ → ℝ := fun z => (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
  let cF : Fin 5 → ℂ → ℝ :=
    ![fun z => w0fun z - ufun z + 1, fun z => 2 * vfun z, fun z => 2 * w0fun z - 6,
      fun z => 2 * vfun z, fun z => w0fun z + ufun z + 1]
  let θ : Fin 4 → ℂ → ℝ := fun i z => (B.θNF i (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
  have hEv_maps : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval4_mem_closed B gA gB hgA hgB hε0.le hεM hζ
  have hEv_open : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ζ hζ)
  have hreal_an : ∀ (H : (Fin 4 → ℂ) → ℂ),
      DifferentiableOn ℂ H (complexPolydisk (fun _ => 1) B.δ0) →
      (∀ R : Fin 4 → ℝ, (∀ j, |R j - 1| ≤ 2 * B.δ1) → (H (fun j => (R j : ℂ))).im = 0) →
      AnalyticOnNhd ℝ (fun z : ℂ => (H (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re) Set.univ := by
    intro H hH hH_real
    have hcomp : DifferentiableOn ℂ (fun ζ => H (eval4 gA gB ε ζ)) (stripD 4) :=
      hH.comp (eval4_diff_on gA gB ε) hEv_open
    have hreal : ∀ η : Fin 4 → ℝ, (H (eval4 gA gB ε (fun j => (η j : ℂ)))).im = 0 := fun η => by
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 4 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      let R : Fin 4 → ℝ := fun j => if (j : ℕ) < 2 then 1 + ε * (gA (η j)).re else 1 + ε * (gB (Real.sqrt 2 * η j)).re
      have hRc : eval4 gA gB ε (fun j => (η j : ℂ)) = fun j => (R j : ℂ) := by
        ext j; by_cases hj : (j : ℕ) < 2
        · have hgx : gA (η j : ℂ) = ((gA (η j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (η j)])
          dsimp only [eval4, R]; rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
        · have hgx : gB ((Real.sqrt 2 * η j : ℝ) : ℂ) = ((gB ((Real.sqrt 2 * η j : ℝ) : ℂ)).re : ℂ) :=
            Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 2 * η j))
          dsimp only [eval4, R]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
            show (Real.sqrt 2 : ℂ) * (η j : ℂ) = ((Real.sqrt 2 * η j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
      have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
        have h := hEv_maps _ hηc j; rw [hRc] at h
        have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
        linarith [B.hδ1_pos]
      rw [hRc]; exact hH_real R hRbd
    have han_R := (analyticOnNhd_re_of_holo_stripD hcomp hreal).1
    intro z _; exact (han_R (ξ z) (Set.mem_univ _)).comp (hξ_an z (Set.mem_univ _))
  -- Periodicity of `z ↦ eval4 gA gB ε (ξ z)` under `GammaSq`
  have hs2_sq : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hEv_per : IsLatticePeriodic GammaSq (fun z => eval4 gA gB ε (fun j => (ξ z j : ℂ))) := by
    have hstep1 : ∀ z, eval4 gA gB ε (fun j => (ξ (z + GammaSq.e1) j : ℂ)) = eval4 gA gB ε (fun j => (ξ z j : ℂ)) := fun z => by
      rw [hξ_eq1, hI_τ1]; ext j; dsimp only [eval4]; fin_cases j <;> dsimp
      · simp
      · congr 2; push_cast; exact gA.periodic (ξ z 1 : ℂ) (by show |((ξ z 1 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 2 : ℂ) * ((ξ z 2 + Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ) + 2 * Real.pi by push_cast; linear_combination (Real.pi : ℂ) * hs2_sq]
        exact gB.periodic _ (by show |((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ)).im| < 1; simp)
      · congr 2
        rw [show (Real.sqrt 2 : ℂ) * ((ξ z 3 + Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ z 3 : ℂ) + 2 * Real.pi by push_cast; linear_combination (Real.pi : ℂ) * hs2_sq]
        exact gB.periodic _ (by show |((Real.sqrt 2 : ℂ) * (ξ z 3 : ℂ)).im| < 1; simp)
    have hstep2 : ∀ z, eval4 gA gB ε (fun j => (ξ (z + GammaSq.e2) j : ℂ)) = eval4 gA gB ε (fun j => (ξ z j : ℂ)) := fun z => by
      rw [hξ_eq2, hI_τ2]; ext j; dsimp only [eval4]; fin_cases j <;> dsimp
      · congr 2; push_cast; exact gA.periodic (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      · simp
      · congr 2
        have h := gB.periodic ((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ) - 2 * Real.pi)
          (by show |((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h
        rw [show (Real.sqrt 2 : ℂ) * ((ξ z 2 + -(Real.sqrt 2 * Real.pi) : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ) - 2 * Real.pi by push_cast; linear_combination -(Real.pi : ℂ) * hs2_sq]
        exact h.symm
      · congr 2
        rw [show (Real.sqrt 2 : ℂ) * ((ξ z 3 + Real.sqrt 2 * Real.pi : ℝ) : ℂ) =
            (Real.sqrt 2 : ℂ) * (ξ z 3 : ℂ) + 2 * Real.pi by push_cast; linear_combination (Real.pi : ℂ) * hs2_sq]
        exact gB.periodic _ (by show |((Real.sqrt 2 : ℂ) * (ξ z 3 : ℂ)).im| < 1; simp)
    have h1 : ∀ (k : ℤ) (z : ℂ), eval4 gA gB ε (fun j => (ξ (z + (k : ℝ) • GammaSq.e1) j : ℂ)) = eval4 gA gB ε (fun j => (ξ z j : ℂ)) := by
      intro k; induction k using Int.induction_on with
      | zero => intro z; simp
      | succ m ih =>
        intro z; have ihm := ih z; rw [Int.cast_natCast] at ihm
        rw [show z + (((m : ℤ) + 1 : ℤ) : ℝ) • GammaSq.e1 = (z + (m : ℝ) • GammaSq.e1) + GammaSq.e1 by
          push_cast; rw [add_smul, one_smul, add_assoc], hstep1, ihm]
      | pred m ih =>
        intro z; have h := hstep1 (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaSq.e1)
        rw [show (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaSq.e1) + GammaSq.e1 = z + ((-(m : ℤ) : ℤ) : ℝ) • GammaSq.e1 by
          push_cast; rw [sub_smul, one_smul]; abel] at h
        rw [← h]; exact ih z
    have h2 : ∀ (k : ℤ) (z : ℂ), eval4 gA gB ε (fun j => (ξ (z + (k : ℝ) • GammaSq.e2) j : ℂ)) = eval4 gA gB ε (fun j => (ξ z j : ℂ)) := by
      intro k; induction k using Int.induction_on with
      | zero => intro z; simp
      | succ m ih =>
        intro z; have ihm := ih z; rw [Int.cast_natCast] at ihm
        rw [show z + (((m : ℤ) + 1 : ℤ) : ℝ) • GammaSq.e2 = (z + (m : ℝ) • GammaSq.e2) + GammaSq.e2 by
          push_cast; rw [add_smul, one_smul, add_assoc], hstep2, ihm]
      | pred m ih =>
        intro z; have h := hstep2 (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaSq.e2)
        rw [show (z + ((-(m : ℤ) - 1 : ℤ) : ℝ) • GammaSq.e2) + GammaSq.e2 = z + ((-(m : ℤ) : ℤ) : ℝ) • GammaSq.e2 by
          push_cast; rw [sub_smul, one_smul]; abel] at h
        rw [← h]; exact ih z
    intro z m n; exact (h2 n (z + (m : ℝ) • GammaSq.e1)).trans (h1 m z)
  have hΛ_an : AnalyticOnNhd ℝ Λfun Set.univ := hreal_an B.ΛNF B.Λ_holo (fun R hR => (B.real_eqs R hR).2.2.2.1)
  have hw0_an : AnalyticOnNhd ℝ w0fun Set.univ := hreal_an B.w0NF B.w0_holo (fun R hR => (B.real_eqs R hR).1)
  have hu_an : AnalyticOnNhd ℝ ufun Set.univ := hreal_an B.uNF B.u_holo (fun R hR => (B.real_eqs R hR).2.1)
  have hv_an : AnalyticOnNhd ℝ vfun Set.univ := hreal_an B.vNF B.v_holo (fun R hR => (B.real_eqs R hR).2.2.1)
  have hθ_an : ∀ i, AnalyticOnNhd ℝ (θ i) Set.univ := fun i =>
    hreal_an (B.θNF i) (B.θ_holo i) (fun R hR => ((B.real_eqs R hR).2.2.2.2.2.1 i).1)
  have hΛ_per : IsLatticePeriodic GammaSq Λfun := fun z m n => congrArg (fun R => (B.ΛNF R).re) (hEv_per z m n)
  have hw0_per : IsLatticePeriodic GammaSq w0fun := fun z m n => congrArg (fun R => (B.w0NF R).re) (hEv_per z m n)
  have hu_per : IsLatticePeriodic GammaSq ufun := fun z m n => congrArg (fun R => (B.uNF R).re) (hEv_per z m n)
  have hv_per : IsLatticePeriodic GammaSq vfun := fun z m n => congrArg (fun R => (B.vNF R).re) (hEv_per z m n)
  have hθ_per : ∀ i, IsLatticePeriodic GammaSq (θ i) := fun i z m n => congrArg (fun R => (B.θNF i R).re) (hEv_per z m n)
  have hcF_ok : ∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaSq (cF j) := fun j => by
    fin_cases j <;> dsimp [cF]
    · exact ⟨fun z _ => ((hw0_an z (Set.mem_univ _)).sub (hu_an z (Set.mem_univ _))).add analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n, hu_per z m n]⟩
    · exact ⟨fun z _ => analyticAt_const.mul (hv_an z (Set.mem_univ _)), fun z m n => by dsimp only; rw [hv_per z m n]⟩
    · exact ⟨fun z _ => (analyticAt_const.mul (hw0_an z (Set.mem_univ _))).sub analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n]⟩
    · exact ⟨fun z _ => analyticAt_const.mul (hv_an z (Set.mem_univ _)), fun z m n => by dsimp only; rw [hv_per z m n]⟩
    · exact ⟨fun z _ => ((hw0_an z (Set.mem_univ _)).add (hu_an z (Set.mem_univ _))).add analyticAt_const,
        fun z m n => by dsimp only; rw [hw0_per z m n, hu_per z m n]⟩
  have hRz : ∀ z : ℂ,
      let R : Fin 4 → ℝ := fun j => if (j : ℕ) < 2 then 1 + ε * (gA (ξ z j)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z j)).re
      eval4 gA gB ε (fun j => (ξ z j : ℂ)) = (fun j => (R j : ℂ)) ∧ (∀ j, |R j - 1| ≤ 2 * B.δ1) := by
    intro z
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    let R : Fin 4 → ℝ := fun j => if (j : ℕ) < 2 then 1 + ε * (gA (ξ z j)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z j)).re
    have hRc : eval4 gA gB ε (fun j => (ξ z j : ℂ)) = fun j => (R j : ℂ) := by
      ext j; by_cases hj : (j : ℕ) < 2
      · have hgx : gA (ξ z j : ℂ) = ((gA (ξ z j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (ξ z j)])
        dsimp only [eval4, R]; rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]; push_cast; rfl
      · have hgx : gB ((Real.sqrt 2 * ξ z j : ℝ) : ℂ) = ((gB ((Real.sqrt 2 * ξ z j : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 2 * ξ z j))
        dsimp only [eval4, R]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
          show (Real.sqrt 2 : ℂ) * (ξ z j : ℂ) = ((Real.sqrt 2 * ξ z j : ℝ) : ℂ) by push_cast; rfl, hgx]; push_cast; rfl
    refine ⟨hRc, fun j => ?_⟩
    have h := hEv_maps _ hξc j; rw [hRc] at h
    have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
    linarith [B.hδ1_pos]
  have hΛ_gt : ∀ z, 1 / 2 < Λfun z := fun z => by
    dsimp only [Λfun]; rw [(hRz z).1]; exact (B.real_eqs _ (hRz z).2).2.2.2.2.1
  have hΛ_pos : ∀ z, 0 < Λfun z := fun z => lt_trans (by norm_num) (hΛ_gt z)
  -- `D_4`-invariance of `Λfun` (`reflY` and `reflXY`) via hodograph uniqueness!
  have hD4 : IsD4Invariant Λfun := by
    have hSy_ξ : ∀ z, ξ (reflY z) = ![-ξ z 0, ξ z 1, ξ z 3, ξ z 2] := by
      intro z
      let η : Fin 4 → ℝ := ![-ξ z 0, ξ z 1, ξ z 3, ξ z 2]
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 4 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      let R := eval4 gA gB ε (fun j => (ξ z j : ℂ))
      have hEv_Sy : eval4 gA gB ε (fun j => (η j : ℂ)) = ![R 0, R 1, R 3, R 2] := by
        ext j; fin_cases j <;> dsimp [eval4, η, R]
        · congr 2; simpa using gA.even (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      have h2cl_R : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
      have h2cl_Sy : eval4 gA gB ε (fun j => (η j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun j => (hEv_maps _ hηc j).trans (by linarith [B.hδ1_pos])
      have hφ_Sy : ∀ i : Fin 4,
          (I.φang i (fun j => (η j : ℂ))).re =
            -(I.φang (permSy4 i) (fun j => (ξ z j : ℂ))).re + (if i = 0 then Real.pi else 0) := by
        have hD := B.D4_sym R (hEv_maps _ hξc)
        have hfeR := B.φ_eq_θ R h2cl_R
        have hfeη := B.φ_eq_θ (eval4 gA gB ε (fun j => (η j : ℂ))) h2cl_Sy
        intro i; rw [hI_φang]; dsimp only; rw [hEv_Sy] at hfeη ⊢
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · have h1 := congrArg Complex.re hfeη.1; have h2 := congrArg Complex.re hfeR.1
          have h3 := congrArg Complex.re hD.2.2.1
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h1 h2 h3
          simp only [permSy4, ↓reduceIte, Equiv.coe_fn_mk, Matrix.cons_val_zero]; linarith
        · have h1 := congrArg Complex.re hfeη.2.1; have h2 := congrArg Complex.re hfeR.2.1
          have h3 := congrArg Complex.re hD.2.2.2.1
          simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSy4]; norm_num; linarith
        · have h1 := congrArg Complex.re hfeη.2.2.1; have h2 := congrArg Complex.re hfeR.2.2.2
          have h3 := congrArg Complex.re hD.2.2.2.2.1
          simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSy4]; norm_num; linarith
        · have h1 := congrArg Complex.re hfeη.2.2.2; have h2 := congrArg Complex.re hfeR.2.2.1
          have h3 := congrArg Complex.re hD.2.2.2.2.2.1
          simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSy4]; norm_num; linarith
      have hη_res : ∀ i, hodoRes I (reflY z) η i = 0 := by
        intro i; unfold hodoRes
        let j : Fin 4 := permSy4 i
        have hS_eq : (I.S (fun k => (η k : ℂ)) i).re = sSy4 j * (I.S (fun k => (ξ z k : ℂ)) j).re := by
          have hs := (hS_sym (fun k => (ξ z k : ℂ)) hξc j).1
          have hv : (fun k => (sSy4 (permSy4.symm k) : ℂ) * (ξ z (permSy4.symm k) : ℂ)) = fun k => (η k : ℂ) := by
            ext k; fin_cases k <;> simp [sSy4, permSy4, η]
          have hji : permSy4 j = i := by fin_cases i <;> rfl
          rw [hv, hji] at hs
          have hre := congrArg Complex.re hs
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
          have hsq : ∀ k : Fin 4, sSy4 k * sSy4 k = 1 := fun k => by fin_cases k <;> norm_num [sSy4]
          linear_combination sSy4 j * hre - (I.S (fun k => (η k : ℂ)) i).re * hsq j
        rw [hS_eq, hφ_Sy i]
        have hre : (reflY z).re = z.re := by simp [reflY]
        have him : (reflY z).im = -z.im := by simp [reflY]
        rw [hre, him]
        have hr0 := hξ_res z j; unfold hodoRes at hr0
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          dsimp [j, permSy4, sSy4] at hr0 ⊢
        · rw [show -(I.φang 0 (fun j => (ξ z j : ℂ))).re + Real.pi = Real.pi - (I.φang 0 (fun j => (ξ z j : ℂ))).re by ring,
            Real.cos_pi_sub, Real.sin_pi_sub]; linarith
        · simp [Real.cos_neg, Real.sin_neg]; linarith
        · simp [Real.cos_neg, Real.sin_neg]; linarith
        · simp [Real.cos_neg, Real.sin_neg]; linarith
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (reflY z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        have hfl : flatProj I.φ0 (reflY z) i = sSy4 (permSy4 i) * flatProj I.φ0 z (permSy4 i) := by
          rw [hI_φ0]; unfold flatProj phi0Base4
          have hre : (reflY z).re = z.re := by simp [reflY]
          have him : (reflY z).im = -z.im := by simp [reflY]
          fin_cases i <;> simp [hre, him, permSy4, sSy4, Real.cos_neg, Real.sin_neg,
            Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
        have hηi : η i = sSy4 (permSy4 i) * ξ z (permSy4 i) := by fin_cases i <;> simp [η, permSy4, sSy4]
        rw [hfl, hηi, ← mul_sub, abs_mul, show |sSy4 (permSy4 i)| = 1 by fin_cases i <;> norm_num [permSy4, sSy4], one_mul]
        linarith [hξ_close z (permSy4 i), I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (reflY z) η hη_ball hη_res).symm
    have hSxy_ξ : ∀ z, ξ (reflXY z) = ![ξ z 1, ξ z 0, -ξ z 2, ξ z 3] := by
      intro z
      let η : Fin 4 → ℝ := ![ξ z 1, ξ z 0, -ξ z 2, ξ z 3]
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 4 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      let R := eval4 gA gB ε (fun j => (ξ z j : ℂ))
      have hEv_Sxy : eval4 gA gB ε (fun j => (η j : ℂ)) = ![R 1, R 0, R 2, R 3] := by
        ext j; fin_cases j <;> dsimp [eval4, η, R]
        · congr 2; rw [show (Real.sqrt 2 : ℂ) * ((-ξ z 2 : ℝ) : ℂ) = -((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ)).im| < 1; simp)
      have h2cl_R : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
      have h2cl_Sxy : eval4 gA gB ε (fun j => (η j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun j => (hEv_maps _ hηc j).trans (by linarith [B.hδ1_pos])
      have hφ_Sxy : ∀ i : Fin 4,
          (I.φang i (fun j => (η j : ℂ))).re =
            (if i = 2 then -(Real.pi / 2) else Real.pi / 2) - (I.φang (permSxy4 i) (fun j => (ξ z j : ℂ))).re := by
        have hD := B.D4_sym R (hEv_maps _ hξc)
        have hfeR := B.φ_eq_θ R h2cl_R
        have hfeη := B.φ_eq_θ (eval4 gA gB ε (fun j => (η j : ℂ))) h2cl_Sxy
        intro i; rw [hI_φang]; dsimp only; rw [hEv_Sxy] at hfeη ⊢
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · have h1 := congrArg Complex.re hfeη.1; have h2 := congrArg Complex.re hfeR.2.1
          have h3 := congrArg Complex.re hD.2.2.2.2.2.2.1
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSxy4]; norm_num; linarith
        · have h1 := congrArg Complex.re hfeη.2.1; have h2 := congrArg Complex.re hfeR.1
          have h3 := congrArg Complex.re hD.2.2.2.2.2.2.2.1
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSxy4]; norm_num; linarith
        · have h1 := congrArg Complex.re hfeη.2.2.1; have h2 := congrArg Complex.re hfeR.2.2.1
          have h3 := congrArg Complex.re hD.2.2.2.2.2.2.2.2.1
          simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSxy4]; linarith
        · have h1 := congrArg Complex.re hfeη.2.2.2; have h2 := congrArg Complex.re hfeR.2.2.2
          have h3 := congrArg Complex.re hD.2.2.2.2.2.2.2.2.2
          simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 h3
          dsimp [permSxy4]; norm_num; linarith
      have hη_res : ∀ i, hodoRes I (reflXY z) η i = 0 := by
        intro i; unfold hodoRes
        let j : Fin 4 := permSxy4 i
        have hS_eq : (I.S (fun k => (η k : ℂ)) i).re = sSxy4 j * (I.S (fun k => (ξ z k : ℂ)) j).re := by
          have hs := (hS_sym (fun k => (ξ z k : ℂ)) hξc j).2
          have hv : (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * (ξ z (permSxy4.symm k) : ℂ)) = fun k => (η k : ℂ) := by
            ext k; fin_cases k <;> simp [sSxy4, permSxy4, η]
          have hji : permSxy4 j = i := by fin_cases i <;> rfl
          rw [hv, hji] at hs
          have hre := congrArg Complex.re hs
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
          have hsq : ∀ k : Fin 4, sSxy4 k * sSxy4 k = 1 := fun k => by fin_cases k <;> norm_num [sSxy4]
          linear_combination sSxy4 j * hre - (I.S (fun k => (η k : ℂ)) i).re * hsq j
        rw [hS_eq, hφ_Sxy i]
        have hre : (reflXY z).re = z.im := by simp [reflXY]
        have him : (reflXY z).im = z.re := by simp [reflXY]
        rw [hre, him]
        have hr0 := hξ_res z j; unfold hodoRes at hr0
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          dsimp [j, permSxy4, sSxy4] at hr0 ⊢
        · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; linarith
        · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; linarith
        · rw [show -(Real.pi / 2) - (I.φang 2 (fun j => (ξ z j : ℂ))).re = -((I.φang 2 (fun j => (ξ z j : ℂ))).re + Real.pi / 2) by ring,
            Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith
        · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; linarith
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (reflXY z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        have hfl : flatProj I.φ0 (reflXY z) i = sSxy4 (permSxy4 i) * flatProj I.φ0 z (permSxy4 i) := by
          rw [hI_φ0]; unfold flatProj phi0Base4
          have hre : (reflXY z).re = z.im := by simp [reflXY]
          have him : (reflXY z).im = z.re := by simp [reflXY]
          fin_cases i <;> simp [hre, him, permSxy4, sSxy4, Real.cos_neg, Real.sin_neg,
            Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
        have hηi : η i = sSxy4 (permSxy4 i) * ξ z (permSxy4 i) := by fin_cases i <;> simp [η, permSxy4, sSxy4]
        rw [hfl, hηi, ← mul_sub, abs_mul, show |sSxy4 (permSxy4 i)| = 1 by fin_cases i <;> norm_num [permSxy4, sSxy4], one_mul]
        linarith [hξ_close z (permSxy4 i), I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (reflXY z) η hη_ball hη_res).symm
    refine ⟨fun z => ?_, fun z => ?_⟩
    · dsimp only [Λfun]; rw [hSy_ξ z]
      have hEv_Sy : eval4 gA gB ε (fun j => ((![-ξ z 0, ξ z 1, ξ z 3, ξ z 2] : Fin 4 → ℝ) j : ℂ)) =
          ![eval4 gA gB ε (fun j => (ξ z j : ℂ)) 0, eval4 gA gB ε (fun j => (ξ z j : ℂ)) 1,
            eval4 gA gB ε (fun j => (ξ z j : ℂ)) 3, eval4 gA gB ε (fun j => (ξ z j : ℂ)) 2] := by
        ext j; fin_cases j <;> dsimp [eval4]
        · congr 2; simpa using gA.even (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      rw [hEv_Sy, (B.D4_sym _ (hEv_maps _ (fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp))).1]
    · dsimp only [Λfun]; rw [hSxy_ξ z]
      have hEv_Sxy : eval4 gA gB ε (fun j => ((![ξ z 1, ξ z 0, -ξ z 2, ξ z 3] : Fin 4 → ℝ) j : ℂ)) =
          ![eval4 gA gB ε (fun j => (ξ z j : ℂ)) 1, eval4 gA gB ε (fun j => (ξ z j : ℂ)) 0,
            eval4 gA gB ε (fun j => (ξ z j : ℂ)) 2, eval4 gA gB ε (fun j => (ξ z j : ℂ)) 3] := by
        ext j; fin_cases j <;> dsimp [eval4]
        · congr 2; rw [show (Real.sqrt 2 : ℂ) * ((-ξ z 2 : ℝ) : ℂ) = -((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ)) by push_cast; ring]
          exact gB.even _ (by show |((Real.sqrt 2 : ℂ) * (ξ z 2 : ℂ)).im| < 1; simp)
      rw [hEv_Sxy, (B.D4_sym _ (hEv_maps _ (fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp))).2.1]
  -- Critical-angle and Riemann-invariant identities at every `z`
  have hgn_eq : ∀ z t, evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      (g4Profile (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
                 (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
                 (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re := by
    intro z t
    rw [(quartic_evalHomogMom_eq w0fun ufun vfun).2.2 z t]
    have hre := B.real_eqs _ (hRz z).2
    have hw_c : B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ))) = (w0fun z : ℂ) :=
      Complex.ext rfl (by dsimp only [w0fun]; rw [(hRz z).1]; exact hre.1)
    have hu_c : B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))) = (ufun z : ℂ) :=
      Complex.ext rfl (by dsimp only [ufun]; rw [(hRz z).1]; exact hre.2.1)
    have hv_c : B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))) = (vfun z : ℂ) :=
      Complex.ext rfl (by dsimp only [vfun]; rw [(hRz z).1]; exact hre.2.2.1)
    rw [hw_c, hu_c, hv_c]; unfold g4Profile
    have hc2 : (Complex.cos (2 * (t : ℂ))).re = Real.cos (2 * t) := by
      rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.cos_ofReal_re]
    have hs2 : (Complex.sin (2 * (t : ℂ))).re = Real.sin (2 * t) := by
      rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.sin_ofReal_re]
    have hc4 : (Complex.cos (4 * (t : ℂ))).re = Real.cos (4 * t) := by
      rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring, Complex.cos_ofReal_re]
    simp [hc2, hs2, hc4]
  have hcrit_unit : ∀ z i,
      deriv (fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0 ∧
      deriv (deriv (fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0 ∧
      (if (i = 0 ∨ i = 1) then (1 : ℝ) else -1) * (Real.sqrt (Λfun z)) ^ 4 *
        evalHomogMom 4 cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) =
        (if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re) := by
    intro z i
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have h2cl : eval4 gA gB ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
    have hre := B.real_eqs _ (hRz z).2
    have hθ_c : B.θNF i (eval4 gA gB ε (fun j => (ξ z j : ℂ))) = (θ i z : ℂ) :=
      Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.1 i).1)
    have hcrit_c := B.crit _ h2cl i
    rw [hθ_c] at hcrit_c
    have hcrit_r : deriv (fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0 := by
      rw [show (fun t : ℝ => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩)) =
          fun t : ℝ => (g4Profile (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re from funext (hgn_eq z)]
      have hdiff_c : DifferentiableAt ℂ (g4Profile (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))) (θ i z : ℂ) := by
        unfold g4Profile
        exact (((differentiableAt_const _).add ((differentiableAt_const _).mul
          (Complex.differentiableAt_cos.comp _ ((differentiableAt_const _).mul differentiableAt_id)))).add
          ((differentiableAt_const _).mul
            (Complex.differentiableAt_sin.comp _ ((differentiableAt_const _).mul differentiableAt_id)))).add
          (Complex.differentiableAt_cos.comp _ ((differentiableAt_const _).mul differentiableAt_id))
      have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ i z)
        ((hdiff_c.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (θ i z) Complex.ofRealCLM.hasDerivAt)
      have hcd : deriv (fun t : ℝ => (g4Profile (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
          (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re) (θ i z) =
          (deriv (g4Profile (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))
            (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ))))) (θ i z : ℂ)).re := by
        simpa [Function.comp_def, smul_eq_mul] using hc.deriv
      rw [hcd, hcrit_c, Complex.zero_re]
    have hnondeg_r : deriv (deriv (fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0 := by
      let R : Fin 4 → ℝ := fun j => if (j : ℕ) < 2 then 1 + ε * (gA (ξ z j)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z j)).re
      have hR_open : R ∈ realPolydisk (fun _ => 1) (2 * B.δ1) := fun j => by
        have h := hEv_maps _ hξc j; rw [(hRz z).1] at h
        have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
        linarith [B.hδ1_pos]
      have hnd := B.g4_second_deriv_ne i R hR_open
      dsimp only at hnd
      have hfn : tsarevNormalG 4 1 ⟨(B.uNF (fun j => (R j : ℂ))).re, -(B.vNF (fun j => (R j : ℂ))).re⟩
          ![(B.w0NF (fun j => (R j : ℂ))).re] =
          fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) := by
        funext t
        rw [(quartic_evalHomogMom_eq w0fun ufun vfun).2.2 z t]
        have hw_eq : (B.w0NF (fun j => (R j : ℂ))).re = w0fun z := by dsimp only [w0fun]; rw [(hRz z).1]
        have hu_eq : (B.uNF (fun j => (R j : ℂ))).re = ufun z := by dsimp only [ufun]; rw [(hRz z).1]
        have hv_eq : (B.vNF (fun j => (R j : ℂ))).re = vfun z := by dsimp only [vfun]; rw [(hRz z).1]
        rw [hw_eq, hu_eq, hv_eq]
        unfold tsarevNormalG tsarevNormalF evalHomogMom
        have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I]; apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        have hp2 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 2 = ⟨Real.cos (2 * t), Real.sin (2 * t)⟩ := by
          rw [hu, ← Complex.exp_nat_mul, show (2 : ℕ) * ((t : ℂ) * Complex.I) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        have hp4 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 4 = ⟨Real.cos (4 * t), Real.sin (4 * t)⟩ := by
          rw [hu, ← Complex.exp_nat_mul, show (4 : ℕ) * ((t : ℂ) * Complex.I) = ((4 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        simp only [hp2, hp4, show 4 ≤ 4 by decide, ↓reduceIte, Fin.sum_univ_succ,
          Matrix.cons_val_zero, Fin.val_zero, Nat.sub_zero, Real.cos_sq_add_sin_sq, one_mul, one_pow,
          pow_zero, mul_one, Complex.mul_re]
        ring
      rw [hfn] at hnd
      have hθ_eq : (B.θNF i (fun j => (R j : ℂ))).re = θ i z := by dsimp only [θ]; rw [(hRz z).1]
      rwa [hθ_eq] at hnd
    have hval_r : (if (i = 0 ∨ i = 1) then (1 : ℝ) else -1) * (Real.sqrt (Λfun z)) ^ 4 *
        evalHomogMom 4 cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) =
        (if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re) := by
      have hpow : (Real.sqrt (Λfun z)) ^ 4 = (Λfun z) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (hΛ_pos z).le]
      rw [hpow, hgn_eq z (θ i z), ← hθ_c]
      dsimp only [Λfun]; rw [(hRz z).1]
      fin_cases i
      · simpa using hre.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2.2.2
    exact ⟨hcrit_r, hnondeg_r, hval_r⟩
  -- Profile binding at `E = 1 / 2`
  have hbind : ∀ z i,
      let g4z : ℝ → ℝ := fun t => evalHomogMom 4 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if (i = 0 ∨ i = 1) then 1 else -1
      let target : ℝ := if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re
      deriv g4z (θ i z) = 0 ∧ sgn * g4z (θ i z) = target := by
    intro z i
    have hfact : ∀ t : ℝ, evalHomogMom 4 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        (Real.sqrt (Λfun z)) ^ 4 * evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) := fun t => by
      have hexp : Complex.exp ((t : ℂ) * Complex.I) = ⟨Real.cos t, Real.sin t⟩ := by
        rw [Complex.exp_mul_I]; apply Complex.ext <;>
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      rw [hexp]
      simp only [evalHomogMom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_pow]
      have hpow : (Real.sqrt (Λfun z)) ^ (4 - (j : ℕ)) * (Real.sqrt (Λfun z)) ^ (j : ℕ) = (Real.sqrt (Λfun z)) ^ 4 := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
      linear_combination cF j z * Real.cos t ^ (j : ℕ) * Real.sin t ^ (4 - (j : ℕ)) * hpow
    refine ⟨?_, ?_⟩
    · rw [show (fun t : ℝ => evalHomogMom 4 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          fun t : ℝ => (Real.sqrt (Λfun z)) ^ 4 * evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext hfact,
        deriv_const_mul_field, (hcrit_unit z i).1, mul_zero]
    · dsimp only; rw [hfact (θ i z), ← mul_assoc]; exact (hcrit_unit z i).2.2
  -- First integral `{H, F} = 0` via `lemma_2_1_riemann_invariant_equiv_proved` + `(RIn)`
  have hfirstInt : IsFirstIntegral Λfun (evalHomogMom 4 cF) := by
    let Q : Fin 3 → ℂ → ℝ := ![fun z => w0fun z - ufun z, fun z => 2 * vfun z, fun z => w0fun z + ufun z]
    have hΛ_c1 : ContDiff ℝ 1 Λfun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    have hQ_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (Q j) := fun j => by
      fin_cases j <;> dsimp [Q]
      · exact contDiff_iff_contDiffAt.mpr fun z => ((hw0_an z (Set.mem_univ _)).sub (hu_an z (Set.mem_univ _))).contDiffAt
      · exact contDiff_iff_contDiffAt.mpr fun z => (analyticAt_const.mul (hv_an z (Set.mem_univ _))).contDiffAt
      · exact contDiff_iff_contDiffAt.mpr fun z => ((hw0_an z (Set.mem_univ _)).add (hu_an z (Set.mem_univ _))).contDiffAt
    have hQ_per : ∀ j : Fin 3, IsLatticePeriodic GammaSq (Q j) := fun j => by
      fin_cases j <;> dsimp [Q]
      · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu_per z m n]
      · exact fun z m n => by dsimp only; rw [hv_per z m n]
      · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu_per z m n]
    have hgn_riem : ∀ z t, riemannGn 4 ![1, 0, -6, 0, 1] Q z t = evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) := fun z t => by
      have h := (quartic_evalHomogMom_eq w0fun ufun vfun).1 (z, ⟨Real.cos t, Real.sin t⟩)
      rw [h]; unfold riemannFn riemannGn; simp [Q, Real.cos_sq_add_sin_sq]
    have hθ_dist : ∀ i j : Fin 4, i ≠ j → ∀ z, Real.sin (θ j z - θ i z) ≠ 0 := by
      intro i j hij z hz
      have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 4 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
      have h2open : eval4 gA gB ε (fun m => (ξ z m : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun m => (hEv_maps _ hξc m).trans_lt (by linarith [B.hδ1_pos])
      have hne := B.sin_θ_ne i j hij _ h2open
      have hre := B.real_eqs _ (hRz z).2
      have hi_c : B.θNF i (eval4 gA gB ε (fun m => (ξ z m : ℂ))) = (θ i z : ℂ) :=
        Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.1 i).1)
      have hj_c : B.θNF j (eval4 gA gB ε (fun m => (ξ z m : ℂ))) = (θ j z : ℂ) :=
        Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.1 j).1)
      rw [hi_c, hj_c, ← Complex.ofReal_sub, ← Complex.ofReal_sin, hz, Complex.ofReal_zero] at hne
      exact hne rfl
    have hL21 := (lemma_2_1_riemann_invariant_equiv_proved (by omega : 2 ≤ 4) GammaSq Λfun hΛ_c1 hΛ_per hΛ_pos
      ![1, 0, -6, 0, 1] Q hQ_c1 hQ_per θ
      (fun i => continuous_iff_continuousAt.mpr fun z => (hθ_an i z (Set.mem_univ _)).continuousAt)
      (fun i z m k => ⟨0, by simpa [Complex.real_smul] using hθ_per i z m k⟩)
      (fun i z => by
        rw [show riemannGn 4 ![1, 0, -6, 0, 1] Q z =
          fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext (hgn_riem z)]
        exact (hcrit_unit z i).1)
      (fun i z => by
        rw [show riemannGn 4 ![1, 0, -6, 0, 1] Q z =
          fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext (hgn_riem z)]
        exact (hcrit_unit z i).2.1)
      hθ_dist).2.2
    intro z p
    rw [show evalHomogMom 4 cF = riemannFn 4 ![1, 0, -6, 0, 1] Q from funext (quartic_evalHomogMom_eq w0fun ufun vfun).1]
    refine (hL21 z).mpr (fun i => ?_) p
    let sgn : ℝ := if (i = 0 ∨ i = 1) then 1 else -1
    let g_i : ℝ → ℝ := fun t => if (i = 0 ∨ i = 1) then sgn * (1 + ε * (gA (t : ℂ)).re)
      else sgn * (1 + ε * (gB ((Real.sqrt 2 * t : ℝ) : ℂ)).re)
    have hri_eq : (fun w => Λfun w ^ (((4 : ℕ) : ℝ) / 2) * riemannGn 4 ![1, 0, -6, 0, 1] Q w (θ i w)) =
        fun w => g_i (ξ w i) := by
      funext w; rw [hgn_riem w (θ i w)]
      have hpow : (Real.sqrt (Λfun w)) ^ 4 = (Λfun w) ^ (((4 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hΛ_pos w).le]; norm_num
      have hv := (hcrit_unit w i).2.2; rw [hpow] at hv
      have hsq : sgn * sgn = 1 := by fin_cases i <;> simp [sgn]
      have hm := congrArg (fun x => sgn * x) hv
      dsimp only [sgn, g_i] at hm hsq ⊢
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul] at hm
      by_cases hi : i = 0 ∨ i = 1
      · simp only [hi, ↓reduceIte] at hm ⊢; exact hm
      · simp only [hi, ↓reduceIte, Complex.ofReal_mul] at hm ⊢; exact hm
    dsimp only; rw [hri_eq]
    have hξi_at : DifferentiableAt ℝ (fun w => ξ w i) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _ |>.comp (hξ_an z (Set.mem_univ _))).differentiableAt
    have hg_at : DifferentiableAt ℝ g_i (ξ z i) := by
      by_cases hi : i = 0 ∨ i = 1
      · have heq : g_i = fun t : ℝ => sgn * (1 + ε * (gA (t : ℂ)).re) := funext fun t => by simp [g_i, hi]
        rw [heq]
        have h1 : DifferentiableAt ℂ gA (ξ z i : ℂ) := gA.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((ξ z i : ℂ)).im| < 1; simp))
        exact (differentiableAt_const sgn).mul ((differentiableAt_const 1).add ((differentiableAt_const ε).mul
          (Complex.reCLM.differentiableAt.comp (ξ z i) ((h1.restrictScalars ℝ).comp (ξ z i) Complex.ofRealCLM.differentiableAt))))
      · have heq : g_i = fun t : ℝ => sgn * (1 + ε * (gB ((Real.sqrt 2 * t : ℝ) : ℂ)).re) := funext fun t => by simp [g_i, hi]
        rw [heq]
        have h1 : DifferentiableAt ℂ gB ((Real.sqrt 2 * ξ z i : ℝ) : ℂ) :=
          gB.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |(((Real.sqrt 2 * ξ z i : ℝ) : ℂ)).im| < 1; simp))
        have hmul : DifferentiableAt ℝ (fun t : ℝ => ((Real.sqrt 2 * t : ℝ) : ℂ)) (ξ z i) :=
          Complex.ofRealCLM.differentiableAt.comp (ξ z i) ((differentiableAt_const (Real.sqrt 2)).mul differentiableAt_id)
        exact (differentiableAt_const sgn).mul ((differentiableAt_const 1).add ((differentiableAt_const ε).mul
          (Complex.reCLM.differentiableAt.comp (ξ z i) ((h1.restrictScalars ℝ).comp (ξ z i) hmul))))
    have hcx : partialX (fun w => g_i (ξ w i)) z = deriv g_i (ξ z i) * partialX (fun w => ξ w i) z := by
      have hc := (hg_at.hasDerivAt.comp_hasFDerivAt z hξi_at.hasFDerivAt).fderiv
      simpa [Function.comp_def, partialX, smul_eq_mul, mul_comm] using congrArg (fun L => L 1) hc
    have hcy : partialY (fun w => g_i (ξ w i)) z = deriv g_i (ξ z i) * partialY (fun w => ξ w i) z := by
      have hc := (hg_at.hasDerivAt.comp_hasFDerivAt z hξi_at.hasFDerivAt).fderiv
      simpa [Function.comp_def, partialY, smul_eq_mul, mul_comm] using congrArg (fun L => L Complex.I) hc
    rw [hcx, hcy]
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have h2cl : eval4 gA gB ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
    have hfe := B.φ_eq_θ _ h2cl
    have hRIn := hξ_RIn z i; rw [hI_φang] at hRIn
    have htr : Real.cos (θ i z) * partialX (fun w => ξ w i) z + Real.sin (θ i z) * partialY (fun w => ξ w i) z = 0 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · have h0 : (B.φNF 0 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re = θ 0 z + Real.pi / 2 := by
          have := congrArg Complex.re hfe.1; simpa [θ] using this
        have hθ0 : θ 0 z = (B.φNF 0 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 := by linarith
        rw [hθ0, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
      · have h1 : (B.φNF 1 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re = θ 1 z - Real.pi / 2 := by
          have := congrArg Complex.re hfe.2.1; simpa [θ] using this
        have hθ1 : θ 1 z = (B.φNF 1 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re + Real.pi / 2 := by linarith
        rw [hθ1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith only [hRIn]
      · have h2 : (B.φNF 2 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re = θ 2 z - Real.pi / 2 := by
          have := congrArg Complex.re hfe.2.2.1; simpa [θ] using this
        have hθ2 : θ 2 z = (B.φNF 2 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re + Real.pi / 2 := by linarith
        rw [hθ2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith only [hRIn]
      · have h3 : (B.φNF 3 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re = θ 3 z - Real.pi / 2 := by
          have := congrArg Complex.re hfe.2.2.2; simpa [θ] using this
        have hθ3 : θ 3 z = (B.φNF 3 (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re + Real.pi / 2 := by linarith
        rw [hθ3, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith only [hRIn]
    linear_combination deriv g_i (ξ z i) * htr
  -- Functional independence on every positive energy surface
  have hfuncInd : ∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 4 cF) E := fun E hE => by
    let Q : Fin 3 → ℂ → ℝ := ![fun z => w0fun z - ufun z, fun z => 2 * vfun z, fun z => w0fun z + ufun z]
    have hΛ_c1 : ContDiff ℝ 1 Λfun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    have hQ_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (Q j) := fun j => by
      fin_cases j <;> dsimp [Q]
      · exact contDiff_iff_contDiffAt.mpr fun z => ((hw0_an z (Set.mem_univ _)).sub (hu_an z (Set.mem_univ _))).contDiffAt
      · exact contDiff_iff_contDiffAt.mpr fun z => (analyticAt_const.mul (hv_an z (Set.mem_univ _))).contDiffAt
      · exact contDiff_iff_contDiffAt.mpr fun z => ((hw0_an z (Set.mem_univ _)).add (hu_an z (Set.mem_univ _))).contDiffAt
    have hQ_per : ∀ j : Fin 3, IsLatticePeriodic GammaSq (Q j) := fun j => by
      fin_cases j <;> dsimp [Q]
      · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu_per z m n]
      · exact fun z m n => by dsimp only; rw [hv_per z m n]
      · exact fun z m n => by dsimp only; rw [hw0_per z m n, hu_per z m n]
    rw [show evalHomogMom 4 cF = fun q => ((1 : ℂ) * q.2 ^ 4).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 2 Q q from
      funext (quartic_evalHomogMom_eq w0fun ufun vfun).2.1]
    exact theorem_2_3_part4_functional_independence_proved (by omega : 3 ≤ 4) GammaSq Λfun
      hΛ_c1 hΛ_per hΛ_pos 1 one_ne_zero Q hQ_c1 hQ_per E hE
  -- Morse--Bott 16 critical circles
  have hMB : (∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
      (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
      ∀ E > 0, IsMorseBottCriticalCircles GammaSq Λfun (evalHomogMom 4 cF) E 16 := by
    intro hgA_crit hgB_crit E hE
    let v_per : Fin 4 → ℂ := ![GammaSq.e1, GammaSq.e2, GammaSq.e1 + GammaSq.e2, GammaSq.e1 - GammaSq.e2]
    let v_trans : Fin 4 → ℂ := ![GammaSq.e2, GammaSq.e1, GammaSq.e1, GammaSq.e1]
    have hM_in : MorseBottInput 4 GammaSq Λfun cF E := {
      hn := by omega
      hE := hE
      hΛ_an := hΛ_an
      hΛ_pos := hΛ_pos
      hΛ_per := hΛ_per
      hcF_an := fun j => (hcF_ok j).1
      hcF_per := fun j => (hcF_ok j).2
      ξ := ξ
      hξ_an := fun i z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _).comp (hξ_an z (Set.mem_univ _))
      θ := θ
      hθ_an := hθ_an
      hθ_per := hθ_per
      s_scale := ![1, 1, Real.sqrt 2, Real.sqrt 2]
      hs_pos := fun i => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> positivity
      sgn := ![1, 1, -1, -1]
      hsgn := fun i => by fin_cases i <;> simp
      g_prof := fun i u => if (i : ℕ) < 2 then (gA (u : ℂ)).re else (gB (u : ℂ)).re
      hg_an := fun i u _ => by
        by_cases hi : (i : ℕ) < 2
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
        let gz : ℝ → ℝ := fun t => evalHomogMom 4 cF (z, ⟨Real.cos t, Real.sin t⟩)
        have hgz_eq : gz = fun t => w0fun z + ufun z * Real.cos (2 * t) + vfun z * Real.sin (2 * t) + Real.cos (4 * t) :=
          funext ((quartic_evalHomogMom_eq w0fun ufun vfun).2.2 z)
        have hgz_c2 : ContDiff ℝ 2 gz := by
          rw [hgz_eq]
          exact ((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
            (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
            (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
        have hgz_d1 : ∀ t, deriv gz t = -2 * ufun z * Real.sin (2 * t) + 2 * vfun z * Real.cos (2 * t) - 4 * Real.sin (4 * t) := fun t => by
          rw [hgz_eq]
          have ha2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          have ha4 : HasDerivAt (fun s => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have h1 : HasDerivAt (fun s => w0fun z + ufun z * Real.cos (2 * s) + vfun z * Real.sin (2 * s) + Real.cos (4 * s))
              (0 + ufun z * (-Real.sin (2 * t) * 2) + vfun z * (Real.cos (2 * t) * 2) + (-Real.sin (4 * t) * 4)) t :=
            (((hasDerivAt_const t (w0fun z)).add (((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul (ufun z))).add
              (((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul (vfun z))).add ((Real.hasDerivAt_cos (4 * t)).comp t ha4)
          rw [h1.deriv]; ring
        have hgz_d2 : ∀ t, deriv (deriv gz) t = -4 * ufun z * Real.cos (2 * t) - 4 * vfun z * Real.sin (2 * t) - 16 * Real.cos (4 * t) := fun t => by
          rw [show deriv gz = fun s => -2 * ufun z * Real.sin (2 * s) + 2 * vfun z * Real.cos (2 * s) - 4 * Real.sin (4 * s) from funext hgz_d1]
          have ha2 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          have ha4 : HasDerivAt (fun s => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have h1 : HasDerivAt (fun s => -2 * ufun z * Real.sin (2 * s) + 2 * vfun z * Real.cos (2 * s) - 4 * Real.sin (4 * s))
              (-2 * ufun z * (Real.cos (2 * t) * 2) + 2 * vfun z * (-Real.sin (2 * t) * 2) - 4 * (Real.cos (4 * t) * 4)) t :=
            ((((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul (-2 * ufun z)).add
              (((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul (2 * vfun z))).sub
              (((Real.hasDerivAt_sin (4 * t)).comp t ha4).const_mul (4 : ℝ))
          rw [h1.deriv]; ring
        have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
        have huv_b : |ufun z| + |vfun z| < 1 / 2 := by
          have h1 := huv_small z
          have ha : |ufun z| ≤ ‖B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          have hb : |vfun z| ≤ ‖B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          linarith
        let hθ0 : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi / 4, 3 * Real.pi / 4]
        refine trig_crit_exhaust_of_small_pert (n := 4) (by omega) 0 hgz_c2
          (fun t => by
            rw [hgz_d1 t]; simp only [sub_zero]
            have heq : -2 * ufun z * Real.sin (2 * t) + 2 * vfun z * Real.cos (2 * t) - 4 * Real.sin (4 * t) -
                -((4 : ℕ) : ℝ) * Real.sin (((4 : ℕ) : ℝ) * t) =
                -2 * ufun z * Real.sin (2 * t) + 2 * vfun z * Real.cos (2 * t) := by push_cast; ring
            rw [heq]
            have h1 := abs_add_le (-2 * ufun z * Real.sin (2 * t)) (2 * vfun z * Real.cos (2 * t))
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
            have ha := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * t)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ufun z)))
            have hb := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * t)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (vfun z)))
            push_cast; linarith)
          (fun t => by
            rw [hgz_d2 t]; simp only [sub_zero]
            have heq : -4 * ufun z * Real.cos (2 * t) - 4 * vfun z * Real.sin (2 * t) - 16 * Real.cos (4 * t) -
                -(((4 : ℕ) : ℝ) ^ 2) * Real.cos (((4 : ℕ) : ℝ) * t) =
                -4 * ufun z * Real.cos (2 * t) - 4 * vfun z * Real.sin (2 * t) := by push_cast; ring
            rw [heq]
            have h1 := abs_sub (-4 * ufun z * Real.cos (2 * t)) (4 * vfun z * Real.sin (2 * t))
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
            have ha := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * t)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg (ufun z)))
            have hb := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * t)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg (vfun z)))
            push_cast; linarith)
          (fun i => θ i z) hθ0
          (fun i => by
            fin_cases i <;> dsimp [hθ0]
            · exact ⟨0, by simp⟩
            · exact ⟨2, by push_cast; ring⟩
            · exact ⟨1, by push_cast; ring⟩
            · exact ⟨3, by push_cast; ring⟩)
          (fun k => by
            have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
            rcases hmod with h0 | h1 | h2 | h3
            · refine ⟨0, k / 4, ?_⟩
              have hk : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 4 * (k / 4))
              dsimp [hθ0]; rw [hk]; push_cast; ring
            · refine ⟨2, k / 4, ?_⟩
              have hk : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : k = 4 * (k / 4) + 1)
              dsimp [hθ0]; rw [hk]; push_cast; ring
            · refine ⟨1, k / 4, ?_⟩
              have hk : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + 2 := by exact_mod_cast (by omega : k = 4 * (k / 4) + 2)
              dsimp [hθ0]; rw [hk]; push_cast; ring
            · refine ⟨3, k / 4, ?_⟩
              have hk : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + 3 := by exact_mod_cast (by omega : k = 4 * (k / 4) + 3)
              dsimp [hθ0]; rw [hk]; push_cast; ring)
          (fun i => by
            have h2cl : eval4 gA gB ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
              fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
            have hfe := B.φ_eq_θ _ h2cl
            have hcl := (Complex.abs_re_le_norm _).trans_lt (hφ_lt_16 i z)
            have hre_diff : |θ i z - hθ0 i| = |(B.φNF i (eval4 gA gB ε (fun j => (ξ z j : ℂ))) - (phi0Base4 i : ℂ)).re| := by
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
              · have h := congrArg Complex.re hfe.1; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base4, Matrix.cons_val_zero] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.1; simp only [Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base4, Matrix.cons_val_one, Matrix.cons_val_zero] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2.1; simp only [Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base4, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2.2; simp only [Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base4, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at *; congr 1; linarith
            rw [hre_diff]; push_cast; linarith)
          (fun i => (hcrit_unit z i).1)
          (fun t m => by
            rw [hgz_d1 (t + (m : ℝ) * Real.pi), hgz_d1 t,
              show 2 * (t + (m : ℝ) * Real.pi) = 2 * t + ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
              show 4 * (t + (m : ℝ) * Real.pi) = 4 * t + ((4 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
              Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
            have h2m : (-1 : ℝ) ^ (2 * m) = 1 := by rw [zpow_mul]; norm_num
            have h4m : (-1 : ℝ) ^ (4 * m) = 1 := by rw [zpow_mul]; norm_num
            rw [h2m, h4m]; simp)
      hθ_sep := fun z i j hij k h => by
        have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 4 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
        have h2open : eval4 gA gB ε (fun m => (ξ z m : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * B.δ1) :=
          fun m => (hEv_maps _ hξc m).trans_lt (by linarith [B.hδ1_pos])
        have hne := B.sin_θ_ne j i hij.symm _ h2open
        have hre := B.real_eqs _ (hRz z).2
        have hi_c : B.θNF i (eval4 gA gB ε (fun m => (ξ z m : ℂ))) = (θ i z : ℂ) :=
          Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.1 i).1)
        have hj_c : B.θNF j (eval4 gA gB ε (fun m => (ξ z m : ℂ))) = (θ j z : ℂ) :=
          Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.2.1 j).1)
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
        · exact ⟨⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩⟩
        · exact ⟨⟨0, 1, by simp⟩, ⟨1, 0, by simp⟩⟩
        · exact ⟨⟨1, 1, by simp⟩, ⟨1, 0, by simp⟩⟩
        · exact ⟨⟨1, -1, by simp [sub_eq_add_neg]⟩, ⟨1, 0, by simp⟩⟩
      hv_basis_iff := fun i γ => by
        constructor
        · rintro ⟨m, k, rfl⟩; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> dsimp [v_per, v_trans]
          · exact ⟨m, k, rfl⟩
          · exact ⟨k, m, by abel⟩
          · exact ⟨k, m - k, by push_cast; ring⟩
          · exact ⟨-k, m + k, by push_cast; ring⟩
        · rintro ⟨p, q, rfl⟩; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> dsimp [v_per, v_trans]
          · exact ⟨p, q, rfl⟩
          · exact ⟨q, p, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨p + q, p, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨p + q, -p, by simp only [Complex.real_smul]; push_cast; ring⟩
      hv_linind := fun i a b h => by
        have hΓ_li : ∀ x y : ℝ, x • GammaSq.e1 + y • GammaSq.e2 = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
          have hre : x * (2 * Real.pi) = 0 := by simpa [GammaSq, Complex.real_smul] using congrArg Complex.re hxy
          have him : y * (2 * Real.pi) = 0 := by simpa [GammaSq, Complex.real_smul] using congrArg Complex.im hxy
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          exact ⟨(mul_eq_zero.mp hre).resolve_right hpi, (mul_eq_zero.mp him).resolve_right hpi⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> dsimp [v_per, v_trans] at h
        · exact hΓ_li a b (by simp only [Complex.real_smul]; exact h)
        · have h1 := hΓ_li b a (by simp only [Complex.real_smul]; linear_combination h); exact ⟨h1.2, h1.1⟩
        · have h1 := hΓ_li (a + b) a (by simp only [Complex.real_smul]; push_cast; linear_combination h)
          exact ⟨h1.2, by linarith [h1.1, h1.2]⟩
        · have h1 := hΓ_li (a + b) (-a) (by simp only [Complex.real_smul]; push_cast; linear_combination h)
          exact ⟨by linarith [h1.2], by linarith [h1.1, h1.2]⟩
      hv_per_eq := fun i z => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [v_per, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        · have h1 := congrFun (hξ_eq1 z) 0; rw [hI_τ1] at h1; simpa using h1
        · have h2 := congrFun (hξ_eq2 z) 1; rw [hI_τ2] at h2; simpa using h2
        · have h1 := congrFun (hξ_eq1 (z + GammaSq.e2)) 2
          have h2 := congrFun (hξ_eq2 z) 2
          rw [hI_τ1] at h1; rw [hI_τ2] at h2
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 h2
          rw [show z + (GammaSq.e1 + GammaSq.e2) = (z + GammaSq.e2) + GammaSq.e1 by abel, h1, h2]; ring
        · have h1 := congrFun (hξ_eq1 (z - GammaSq.e2)) 3
          have h2 := congrFun (hξ_eq2 (z - GammaSq.e2)) 3
          rw [sub_add_cancel] at h2
          rw [hI_τ1] at h1; rw [hI_τ2] at h2
          simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h1 h2
          rw [show z + (GammaSq.e1 - GammaSq.e2) = (z - GammaSq.e2) + GammaSq.e1 by abel, h1, h2]
      hv_trans_eq := fun i z => by
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [v_trans, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        · have h2 := congrFun (hξ_eq2 z) 0; rw [hI_τ2] at h2; simpa using h2
        · have h1 := congrFun (hξ_eq1 z) 1; rw [hI_τ1] at h1; simpa using h1
        · have h1 := congrFun (hξ_eq1 z) 2; rw [hI_τ1] at h1
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
          rw [h1]; linear_combination Real.pi * hs2
        · have h1 := congrFun (hξ_eq1 z) 3; rw [hI_τ1] at h1
          simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h1
          rw [h1]; linear_combination Real.pi * hs2
      hv_trans_pos := fun i z => by
        have hfd : fderiv ℝ (fun w => (![(1 : ℝ), 1, Real.sqrt 2, Real.sqrt 2] : Fin 4 → ℝ) i * ξ w i) z (v_trans i) =
            (![(1 : ℝ), 1, Real.sqrt 2, Real.sqrt 2] : Fin 4 → ℝ) i * fderiv ℝ (fun w => ξ w i) z (v_trans i) := by
          have hd : DifferentiableAt ℝ (fun w => ξ w i) z :=
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _).comp (hξ_an z (Set.mem_univ _))).differentiableAt
          have h1 := hd.hasFDerivAt.const_mul ((![(1 : ℝ), 1, Real.sqrt 2, Real.sqrt 2] : Fin 4 → ℝ) i)
          rw [h1.fderiv]; simp [smul_eq_mul]
        rw [hfd]
        have hs_pos : 0 < (![(1 : ℝ), 1, Real.sqrt 2, Real.sqrt 2] : Fin 4 → ℝ) i := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> positivity
        refine mul_pos hs_pos ?_
        obtain ⟨d_i, hd_bd, hd_eq⟩ := hξ_diag z i (v_trans i)
        have hdot0 : Real.sqrt 2 * Real.pi ≤ (v_trans i).re * Real.cos (phi0Base4 i) + (v_trans i).im * Real.sin (phi0Base4 i) := by
          have hs2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp only [v_trans, phi0Base4, GammaSq, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
              Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
              Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
          · linarith
          · linarith
        have hφ_c : |(I.φang i (fun m => (ξ z m : ℂ))).re - phi0Base4 i| < Real.pi / 16 := by
          rw [hI_φang]; dsimp only
          exact (Complex.abs_re_le_norm _).trans_lt (hφ_lt_16 i z)
        have hre_le : |(v_trans i).re| ≤ 2 * Real.pi := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [v_trans, GammaSq, abs_of_pos Real.pi_pos, Real.pi_pos.le]
        have him_le : |(v_trans i).im| ≤ 2 * Real.pi := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [v_trans, GammaSq, abs_of_pos Real.pi_pos, Real.pi_pos.le]
        have hcos_d : |Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base4 i)| ≤ Real.pi / 16 :=
          le_trans (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _) hφ_c.le
        have hsin_d : |Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base4 i)| ≤ Real.pi / 16 :=
          le_trans (by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _) hφ_c.le
        have hdiff_dot : |((v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
            (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) -
            ((v_trans i).re * Real.cos (phi0Base4 i) + (v_trans i).im * Real.sin (phi0Base4 i))| ≤
            4 * Real.pi * (Real.pi / 16) := by
          rw [show ((v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
              (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) -
              ((v_trans i).re * Real.cos (phi0Base4 i) + (v_trans i).im * Real.sin (phi0Base4 i)) =
              (v_trans i).re * (Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base4 i)) +
              (v_trans i).im * (Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base4 i)) by ring]
          have h1 := abs_add_le ((v_trans i).re * (Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base4 i)))
            ((v_trans i).im * (Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base4 i)))
          rw [abs_mul, abs_mul] at h1
          have ha := mul_le_mul hre_le hcos_d (abs_nonneg _) (by positivity)
          have hb := mul_le_mul him_le hsin_d (abs_nonneg _) (by positivity)
          linarith
        have hdot_pos : 0 < (v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
            (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re := by
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          nlinarith [(abs_le.mp hdiff_dot).1, hdot0, Real.pi_pos]
        have hd_neg : d_i ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hd_bd).2]
        nlinarith only [hd_eq, hdot_pos, hd_neg]
    }
    exact morse_bott_4n_critical_circles hM_in
  exact ⟨hΛ_an, hΛ_gt, hΛ_per, hD4, hcF_ok, fun i => ⟨hθ_an i, hθ_per i⟩, hbind, hfirstInt, hfuncInd, hMB⟩

set_option maxHeartbeats 1600000 in
/-- Uniform-in-`M` quartic (`n = 4`) counterexample & Lipschitz stability engine. -/
theorem quartic_uniform_construction (B : Psi4BaseData) {M : ℝ} (hM : 0 < M) :
    ∃ (εM C_Λ K_E : ℝ) (_ : 0 < εM) (_ : 0 ≤ C_Λ) (_ : 0 ≤ K_E)
      (Λof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, ConformalFactor GammaSq)
      (cFof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, Fin 5 → ℂ → ℝ)
      (ξof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, ℂ → Fin 4 → ℝ)
      (θof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 εM, Fin 4 → ℂ → ℝ),
      (∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
          (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
        let Λ := Λof gA gB hgA hgB ε hε
        let cF := cFof gA gB hgA hgB ε hε
        let ξ := ξof gA gB hgA hgB ε hε
        let θ := θof gA gB hgA hgB ε hε
        let F := evalHomogMom 4 cF
        AnalyticOnNhd ℝ Λ Set.univ ∧
        IsD4Invariant Λ.toFun ∧
        (∀ z, 1 / 2 ≤ Λ z) ∧
        (∀ z, |Λ z - 1| ≤ C_Λ * ε) ∧
        (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaSq (cF j)) ∧
        (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) ∧
        (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaSq (θ i)) ∧
        (∀ z, ξ (z + GammaSq.e1) =
          ![ξ z 0, ξ z 1 + 2 * Real.pi, ξ z 2 + Real.sqrt 2 * Real.pi, ξ z 3 + Real.sqrt 2 * Real.pi]) ∧
        (∀ z, ξ (z + GammaSq.e2) =
          ![ξ z 0 + 2 * Real.pi, ξ z 1, ξ z 2 - Real.sqrt 2 * Real.pi, ξ z 3 + Real.sqrt 2 * Real.pi]) ∧
        (∀ z, |ξ z 0 - z.im| < Real.pi / 2 ∧
              |ξ z 1 - z.re| < Real.pi / 2 ∧
              |ξ z 2 - ((z.re - z.im) / Real.sqrt 2)| < Real.pi / 2 ∧
              |ξ z 3 - ((z.re + z.im) / Real.sqrt 2)| < Real.pi / 2) ∧
        (∀ z i,
          let g4z : ℝ → ℝ := fun t => F (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          let sgn : ℝ := if (i = 0 ∨ i = 1) then 1 else -1
          let target : ℝ := if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re
          deriv g4z (θ i z) = 0 ∧ sgn * g4z (θ i z) = target) ∧
        IsFirstIntegral Λ F ∧
        (∀ E > 0, FunctionallyIndependentOnEnergy Λ F E) ∧
        (∀ z, |Λ z - (1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
          (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re))| ≤ K_E * ε ^ 2) ∧
        ((∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                   (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                    deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
         (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                   (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                    deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
          ∀ E > 0, IsMorseBottCriticalCircles GammaSq Λ F E 16)) ∧
      (∀ (gA₁ gA₂ gB : AdmissibleProfile)
         (hgA₁ : ∀ z ∈ stripOne, ‖gA₁ z‖ ≤ M) (hgA₂ : ∀ z ∈ stripOne, ‖gA₂ z‖ ≤ M)
         (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
         (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM) (Δg : ℝ), 0 ≤ Δg →
         (∀ z ∈ stripOne, ‖gA₁ z - gA₂ z‖ ≤ Δg) →
         (∀ z, |Λof gA₁ gB hgA₁ hgB ε hε z - Λof gA₂ gB hgA₂ hgB ε hε z| ≤ K_E * ε * Δg) ∧
         (∀ z,
           let lin (gA : AdmissibleProfile) : ℝ :=
             1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
               (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)
           |(Λof gA₁ gB hgA₁ hgB ε hε z - lin gA₁) - (Λof gA₂ gB hgA₂ hgB ε hε z - lin gA₂)| ≤ K_E * ε ^ 2 * Δg)) := by
  let C0 : ℝ := C0OfN4 B M
  have hC0_pos : 0 < C0 := C0OfN4_pos B hM.le
  have hR_pos : 0 < RboxSq := by unfold RboxSq; linarith [norm_nonneg GammaSq.e1, norm_nonneg GammaSq.e2]
  obtain ⟨hε0_pos, _, _, K_lip, hKlip_nn, _, φOf, Sof, hAll, hLip⟩ := quasiperiodicity_n4_uniform B M hM
  let ε0 : ℝ := min (B.δ1 / M) (1 / (34560 * C0))
  obtain ⟨_, Ku, _, _, _, hKu_nn, _, _, _, hu_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.u_holo
  obtain ⟨_, Kv, _, _, _, hKv_nn, _, _, _, hv_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.v_holo
  have hΛ_der1 : ∀ j : Fin 4, fderiv ℂ B.ΛNF (fun _ => 1) (Pi.single j 1) = (1 / 8 : ℂ) :=
    fderiv_eq_of_quad_approx B.hδ1_pos B.hδ1_lt B.hCquad_nonneg B.Λ_holo (fun _ => (1 / 8 : ℂ)) (fun R hR => by
      have h := B.Λ_quad R hR; rw [Finset.mul_sum] at h; exact h)
  obtain ⟨K_Q, hKQ_nn, hQ_lip⟩ := holo_order2_remainder_lipschitz B.hδ1_pos B.hδ1_lt B.Λ_holo (fun _ => (1 / 8 : ℂ)) hΛ_der1
  let C_S : ℝ := 2 * (Real.exp (alphaWeight * (RboxSq + 1 / 4)) * (34560 * C0 * phi0HInfty.weightedNorm) +
    3 * (3 : ℝ) * (RboxSq + 1 / 4 + 3 / 8) ^ 2 * C0)
  have hCS_nn : 0 ≤ C_S := by have := phi0HInfty.weightedNorm_nonneg; positivity
  let K_η : ℝ := 2 * max (B.Kφ * M * (2 * RboxSq + 2)) C_S + 1
  have hKη_pos : 0 < K_η := by have : 0 ≤ max (B.Kφ * M * (2 * RboxSq + 2)) C_S := le_trans hCS_nn (le_max_right _ _); linarith
  let ε1 : ℝ := min ε0 (1 / (18 * (RboxSq + 1 / 4 + 3 / 8) * C0))
  let ε2 : ℝ := min (Real.pi / (32 * K_η)) (1 / (192 * (RboxSq + 1) * (B.Mφ_der * M + 1)))
  let ε3 : ℝ := min (1 / (128 * (C_S + 1))) (min (1 / (4 * ((Ku + Kv) * M + 1))) (Real.pi / (32 * (B.Kφ * M + 1))))
  let εM : ℝ := min ε1 (min ε2 ε3)
  have hεM_pos : 0 < εM := by
    have h1 : 0 < ε1 := lt_min hε0_pos (by positivity)
    have h2 : 0 < ε2 := lt_min (div_pos Real.pi_pos (by positivity)) (by have := B.hMφ_der_nonneg; positivity)
    have h3 : 0 < ε3 := lt_min (by positivity) (lt_min (by positivity) (div_pos Real.pi_pos (by have := B.hKφ_nonneg; positivity)))
    exact lt_min h1 (lt_min h2 h3)
  have hεM_le_ε0 : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → ε ∈ Set.Ioc 0 ε0 := fun hε =>
    ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεM_le_δ1 : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → ε * M ≤ B.δ1 := fun hε =>
    (le_div_iff₀ hM).mp ((hεM_le_ε0 hε).2.trans (min_le_left _ _))
  have hsmall_box_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 3 * (3 : ℝ) * (RboxSq + 1 / 4 + 3 / 8) * C0 * ε ≤ 1 / 2 := fun {ε} hε => by
    have h1 : ε ≤ 1 / (18 * (RboxSq + 1 / 4 + 3 / 8) * C0) := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 18 * (RboxSq + 1 / 4 + 3 / 8) * C0)).mp h1; linarith only [h2]
  have hη_lt_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → K_η * ε < Real.pi / 16 := fun {ε} hε => by
    have h1 : ε ≤ Real.pi / (32 * K_η) := hε.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 32 * K_η)).mp h1; nlinarith [Real.pi_pos]
  have hφd_sm_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → B.Mφ_der * (6 * M) * ε ≤ 1 / (8 * (4 : ℝ) * (RboxSq + 1)) := fun {ε} hε => by
    have h1 : ε ≤ 1 / (192 * (RboxSq + 1) * (B.Mφ_der * M + 1)) :=
      hε.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hden : 0 < 192 * (RboxSq + 1) * (B.Mφ_der * M + 1) := by have := B.hMφ_der_nonneg; positivity
    have h2 := (le_div_iff₀ hden).mp h1
    rw [le_div_iff₀ (by positivity : 0 < 8 * (4 : ℝ) * (RboxSq + 1))]
    nlinarith [hε.1, hR_pos, B.hMφ_der_nonneg, hM]
  have hSd_sm_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 8 * C_S * ε ≤ 1 / (4 * (4 : ℝ)) := fun {ε} hε => by
    have h1 : ε ≤ 1 / (128 * (C_S + 1)) := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 128 * (C_S + 1))).mp h1; nlinarith [hε.1, hCS_nn]
  have hI_ex : ∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
      (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
      ∃ I : HodographInput 4 GammaSq,
        I.C0 = C0 ∧ I.ε = ε ∧ I.φ0 = phi0Base4 ∧
        I.φang = (fun i ξ => B.φNF i (eval4 gA gB ε ξ)) ∧ I.S = Sof gA gB hgA hgB ε (hεM_le_ε0 hε) ∧
        I.τ1 = ![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi] ∧
        I.τ2 = ![2 * Real.pi, 0, -(Real.sqrt 2 * Real.pi), Real.sqrt 2 * Real.pi] ∧
        I.R_box = RboxSq ∧ I.η0 = K_η * ε := fun gA gB hgA hgB ε hε => by
    have hA := hAll gA gB hgA hgB ε (hεM_le_ε0 hε)
    exact quartic_mkHodographInput B hM gA gB hgA hgB hε.1 (hεM_le_δ1 hε)
      (φOf gA gB hgA hgB ε (hεM_le_ε0 hε)).1 (φOf gA gB hgA hgB ε (hεM_le_ε0 hε)).2
      (Sof gA gB hgA hgB ε (hεM_le_ε0 hε))
      hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.1
      (fun ξ hξ i => (hA.2.2.2.2.2.2.2.2.2.2 ξ hξ i).1)
      (hsmall_box_of hε) rfl (by dsimp only [K_η, C_S, C0]; linarith) (hη_lt_of hε) (hφd_sm_of hε) (hSd_sm_of hε)
  let Iof := fun gA gB hgA hgB ε hε => Classical.choose (hI_ex gA gB hgA hgB ε hε)
  have hIof := fun gA gB hgA hgB ε hε => Classical.choose_spec (hI_ex gA gB hgA hgB ε hε)
  let ξof := fun gA gB hgA hgB ε hε => Classical.choose (real_hodograph_recovery (Iof gA gB hgA hgB ε hε))
  have hξof := fun gA gB hgA hgB ε hε => Classical.choose_spec (real_hodograph_recovery (Iof gA gB hgA hgB ε hε))
  have hφ_base : ∀ i : Fin 4, B.φNF i (fun _ => 1) = (phi0Base4 i : ℂ) := by
    have h2cl : (fun _ : Fin 4 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun _ => by simp [B.hδ1_pos.le]
    have hfe := B.φ_eq_θ (fun _ => 1) h2cl
    intro i; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [phi0Base4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · rw [hfe.1, B.θ_base.1]; push_cast; ring
    · rw [hfe.2.1, B.θ_base.2.1]; push_cast; ring
    · rw [hfe.2.2.1, B.θ_base.2.2.1]; push_cast; ring
    · rw [hfe.2.2.2, B.θ_base.2.2.2]; push_cast; ring
  have hfrom : ∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
      (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
      let ξ := ξof gA gB hgA hgB ε hε
      let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let w0fun : ℂ → ℝ := fun z => (B.w0NF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let ufun : ℂ → ℝ := fun z => (B.uNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let vfun : ℂ → ℝ := fun z => (B.vNF (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
      let cF : Fin 5 → ℂ → ℝ :=
        ![fun z => w0fun z - ufun z + 1, fun z => 2 * vfun z, fun z => 2 * w0fun z - 6,
          fun z => 2 * vfun z, fun z => w0fun z + ufun z + 1]
      let θ : Fin 4 → ℂ → ℝ := fun i z => (B.θNF i (eval4 gA gB ε (fun j => (ξ z j : ℂ)))).re
      AnalyticOnNhd ℝ Λfun Set.univ ∧ (∀ z, 1 / 2 < Λfun z) ∧ IsLatticePeriodic GammaSq Λfun ∧
      IsD4Invariant Λfun ∧
      (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaSq (cF j)) ∧
      (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaSq (θ i)) ∧
      (∀ z i,
        let g4z : ℝ → ℝ := fun t => evalHomogMom 4 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        let sgn : ℝ := if (i = 0 ∨ i = 1) then 1 else -1
        let target : ℝ := if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re
        deriv g4z (θ i z) = 0 ∧ sgn * g4z (θ i z) = target) ∧
      IsFirstIntegral Λfun (evalHomogMom 4 cF) ∧
      (∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 4 cF) E) ∧
      ((∀ u : ℝ, (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                 (deriv (fun t : ℝ => (gA (t : ℂ)).re) u = 0 →
                  deriv (deriv (fun t : ℝ => (gA (t : ℂ)).re)) u ≠ 0)) →
       (∀ u : ℝ, (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                 (deriv (fun t : ℝ => (gB (t : ℂ)).re) u = 0 →
                  deriv (deriv (fun t : ℝ => (gB (t : ℂ)).re)) u ≠ 0)) →
        ∀ E > 0, IsMorseBottCriticalCircles GammaSq Λfun (evalHomogMom 4 cF) E 16) := by
    intro gA gB hgA hgB ε hε
    have hA := hAll gA gB hgA hgB ε (hεM_le_ε0 hε)
    have hI := hIof gA gB hgA hgB ε hε
    have hξ := hξof gA gB hgA hgB ε hε
    have hR1_of : ∀ z : ℂ, ‖eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
      intro z; rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε.1.le)]; intro j
      by_cases hj : (j : ℕ) < 2
      · simp only [Pi.sub_apply, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h),
          add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      · simp only [Pi.sub_apply, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj),
          add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 2 : ℂ) * (ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
    have h1_mem : (fun _ : Fin 4 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun _ => by simp [B.hδ1_pos.le]
    have huv_sm : ∀ z : ℂ, ‖B.uNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ +
        ‖B.vNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ < 1 / 2 := by
      intro z
      have hξc : (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1 / 2; simp
      have hR := eval4_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) hξc
      have hu : ‖B.uNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ ≤ Ku * (M * ε) := by
        simpa [B.base_vals.2.1] using (hu_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) hKu_nn)
      have hv : ‖B.vNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))‖ ≤ Kv * (M * ε) := by
        simpa [B.base_vals.2.2.1] using (hv_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) hKv_nn)
      have h3 : ε ≤ 1 / (4 * ((Ku + Kv) * M + 1)) :=
        hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h4 := (le_div_iff₀ (by positivity : 0 < 4 * ((Ku + Kv) * M + 1))).mp h3
      nlinarith [hε.1]
    have hφ_16 : ∀ i (z : ℂ), ‖B.φNF i (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ))) - (phi0Base4 i : ℂ)‖ < Real.pi / 16 := by
      intro i z
      have hξc : (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) ∈ stripD 4 := fun j => by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1 / 2; simp
      have hR := eval4_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) hξc
      have h1 : ‖B.φNF i (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ))) - (phi0Base4 i : ℂ)‖ ≤ B.Kφ * (M * ε) := by
        rw [← hφ_base i]; exact (B.φ_lip i _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left (hR1_of z) B.hKφ_nonneg)
      have h3 : ε ≤ Real.pi / (32 * (B.Kφ * M + 1)) :=
        hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have h4 := (le_div_iff₀ (by have := B.hKφ_nonneg; positivity : 0 < 32 * (B.Kφ * M + 1))).mp h3
      nlinarith [hε.1, Real.pi_pos]
    exact quartic_from_hodograph B hM gA gB hgA hgB hε.1 (hεM_le_δ1 hε) (Iof gA gB hgA hgB ε hε)
      hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.2.1 hI.2.2.2.2.2.2.1
      (fun ζ hζ i => by rw [hI.2.2.2.2.1]; exact ⟨(hA.2.2.2.2.2.2.2.2.2.2 ζ hζ i).2.2.1, (hA.2.2.2.2.2.2.2.2.2.2 ζ hζ i).2.2.2⟩)
      (ξof gA gB hgA hgB ε hε) hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2.1 hξ.2.2.2.2.1 hξ.2.2.2.2.2.1
      hξ.2.2.2.2.2.2.1 hξ.2.2.2.2.2.2.2.2.2 huv_sm hφ_16
  let Λof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 εM, ConformalFactor GammaSq :=
    fun gA gB hgA hgB ε hε =>
      { toFun := fun z => (B.ΛNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
        continuous := continuous_iff_continuousAt.mpr fun z => ((hfrom gA gB hgA hgB ε hε).1 z (Set.mem_univ _)).continuousAt
        periodic := (hfrom gA gB hgA hgB ε hε).2.2.1
        pos := fun z => lt_trans (by norm_num) ((hfrom gA gB hgA hgB ε hε).2.1 z) }
  let cFof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 εM, Fin 5 → ℂ → ℝ :=
    fun gA gB hgA hgB ε hε =>
      let w0fun := fun z => (B.w0NF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      let ufun := fun z => (B.uNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      let vfun := fun z => (B.vNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
      ![fun z => w0fun z - ufun z + 1, fun z => 2 * vfun z, fun z => 2 * w0fun z - 6,
        fun z => 2 * vfun z, fun z => w0fun z + ufun z + 1]
  let θof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 εM, Fin 4 → ℂ → ℝ :=
    fun gA gB hgA hgB ε hε i z => (B.θNF i (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)))).re
  -- Explicit uniform constants
  let C_Λ : ℝ := B.KΛ * M
  let M_S2 : ℝ := C_S * εM + (RboxSq + 3 / 8)
  let K_Sdiff : ℝ := 2 * (Real.exp (alphaWeight * RboxSq) * K_lip +
    (3 : ℝ) * (RboxSq + 3 / 8) * (3 * K_lip + C0 * εM * K_lip) * M_S2)
  let K_res : ℝ := RboxSq * B.Kφ + K_Sdiff
  let K_ξ : ℝ := 2 * K_res
  let K_E1 : ℝ := 16 * B.Cquad * M ^ 2 + 4 * M * K_η
  let K_E2 : ℝ := B.KΛ * (1 + 4 * M * K_ξ * εM)
  let K_E3 : ℝ := K_Q * M * (1 + 4 * M * K_ξ * εM) + 4 * K_η + 2 * M * K_ξ
  let K_E : ℝ := max K_E1 (max K_E2 K_E3)
  have hCΛ_nn : 0 ≤ C_Λ := mul_nonneg B.hKΛ_nonneg hM.le
  have hMS2_nn : 0 ≤ M_S2 := by positivity
  have hKSdiff_nn : 0 ≤ K_Sdiff := by positivity
  have hKres_nn : 0 ≤ K_res := by have := B.hKφ_nonneg; positivity
  have hKξ_nn : 0 ≤ K_ξ := by positivity
  have hKE1_nn : 0 ≤ K_E1 := by have := B.hCquad_nonneg; positivity
  have hKE_nn : 0 ≤ K_E := le_trans hKE1_nn (le_max_left _ _)
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hflat4 : ∀ z : ℂ,
      flatProj phi0Base4 z 0 = z.im ∧
      flatProj phi0Base4 z 1 = z.re ∧
      flatProj phi0Base4 z 2 = (z.re - z.im) / Real.sqrt 2 ∧
      flatProj phi0Base4 z 3 = (z.re + z.im) / Real.sqrt 2 := by
    intro z
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold flatProj phi0Base4
    · simp
    · simp
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      field_simp [hs2_ne]; ring_nf; rw [hs2_sq]; ring
    · simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      field_simp [hs2_ne]; ring_nf; rw [hs2_sq]; ring
  refine ⟨εM, C_Λ, K_E, hεM_pos, hCΛ_nn, hKE_nn, Λof, cFof, ξof, θof, ?_, ?_⟩
  · -- Part (A): Per-profile properties
    intro gA gB hgA hgB ε hε
    have hf := hfrom gA gB hgA hgB ε hε
    have hI := hIof gA gB hgA hgB ε hε
    have hξ := hξof gA gB hgA hgB ε hε
    have hξc : ∀ z, (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) ∈ stripD 4 := fun z j => by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1 / 2; simp
    refine ⟨hf.1, hf.2.2.2.1, fun z => (hf.2.1 z).le, ?_, hf.2.2.2.2.1,
      fun i z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt _).comp (hξ.1 z (Set.mem_univ _)),
      hf.2.2.2.2.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, ?_, hf.2.2.2.2.2.2.2.2.2⟩
    · intro z
      have hR := eval4_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) (hξc z)
      have h1_mem : (fun _ : Fin 4 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun _ => by simp [B.hδ1_pos.le]
      have hdist : ‖eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε.1.le)]; intro j
        by_cases hj : (j : ℕ) < 2
        · simp only [Pi.sub_apply, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        · simp only [Pi.sub_apply, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj),
            add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 2 : ℂ) * (ξof gA gB hgA hgB ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have h1 := (Complex.abs_re_le_norm (B.ΛNF (eval4 gA gB ε (fun j => (ξof gA gB hgA hgB ε hε z j : ℂ))) - 1)).trans
        (by simpa [B.base_vals.2.2.2] using (B.Λ_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left hdist B.hKΛ_nonneg))
      simpa [Λof, C_Λ, mul_assoc] using h1
    · intro z
      have hτ1 : (Iof gA gB hgA hgB ε hε).τ1 = ![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi] := hI.2.2.2.2.2.1
      ext i
      have h1 : ξof gA gB hgA hgB ε hε (z + GammaSq.e1) i = ξof gA gB hgA hgB ε hε z i + (Iof gA gB hgA hgB ε hε).τ1 i :=
        congrFun (hξ.2.2.2.2.1 z) i
      rw [h1, hτ1]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
    · intro z
      have hτ2 : (Iof gA gB hgA hgB ε hε).τ2 = ![2 * Real.pi, 0, -(Real.sqrt 2 * Real.pi), Real.sqrt 2 * Real.pi] := hI.2.2.2.2.2.2.1
      ext i
      have h1 : ξof gA gB hgA hgB ε hε (z + GammaSq.e2) i = ξof gA gB hgA hgB ε hε z i + (Iof gA gB hgA hgB ε hε).τ2 i :=
        congrFun (hξ.2.2.2.2.2.1 z) i
      rw [h1, hτ2]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [sub_eq_add_neg]
    · intro z
      have hφ0 : (Iof gA gB hgA hgB ε hε).φ0 = phi0Base4 := hI.2.2.1
      have hη0 : (Iof gA gB hgA hgB ε hε).η0 = K_η * ε := hI.2.2.2.2.2.2.2.2
      have hcl : ∀ i : Fin 4, |ξof gA gB hgA hgB ε hε z i - flatProj phi0Base4 z i| ≤ 2 * (K_η * ε) := fun i => by
        have h : |ξof gA gB hgA hgB ε hε z i - flatProj (Iof gA gB hgA hgB ε hε).φ0 z i| ≤ 2 * (Iof gA gB hgA hgB ε hε).η0 := hξ.2.1 z i
        rwa [hφ0, hη0] at h
      have hlt := hη_lt_of hε
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← (hflat4 z).1]; linarith [hcl 0, Real.pi_pos]
      · rw [← (hflat4 z).2.1]; linarith [hcl 1, Real.pi_pos]
      · rw [← (hflat4 z).2.2.1]; linarith [hcl 2, Real.pi_pos]
      · rw [← (hflat4 z).2.2.2]; linarith [hcl 3, Real.pi_pos]
    · -- `O(ε²)` first-order expansion of `Λ`
      intro z
      have hR := eval4_mem_closed B gA gB hgA hgB hε.1.le (hεM_le_δ1 hε) (hξc z)
      have hq := (Complex.abs_re_le_norm _).trans (B.Λ_quad _ hR)
      let ξz := ξof gA gB hgA hgB ε hε z
      have hq_re : (B.ΛNF (eval4 gA gB ε (fun j => (ξz j : ℂ))) -
          (1 + (1 / 8 : ℂ) * ∑ j : Fin 4, (eval4 gA gB ε (fun j => (ξz j : ℂ)) j - 1))).re =
          Λof gA gB hgA hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re +
            (gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re)) := by
        have h18 : (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) := by norm_num
        rw [Fin.sum_univ_four, h18]
        dsimp only [Λof, ξz, eval4]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
          Nat.reduceLT, ↓reduceIte, add_sub_cancel_left, Complex.ofReal_mul]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, zero_mul, sub_zero]
        ring
      have hsum_R : ∑ j : Fin 4, ‖eval4 gA gB ε (fun m => (ξz m : ℂ)) j - 1‖ ≤ 4 * M * ε := by
        have h1 : ∀ j : Fin 4, ‖eval4 gA gB ε (fun m => (ξz m : ℂ)) j - 1‖ ≤ M * ε := fun j => by
          by_cases hj : (j : ℕ) < 2
          · simp only [eval4, ite_eq_left_iff.mpr (fun h => absurd hj h), add_sub_cancel_left,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            exact (mul_le_mul_of_nonneg_left (hgA _ (by show |((ξz j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
          · simp only [eval4, ite_eq_right_iff.mpr (fun h => absurd h hj), add_sub_cancel_left,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 2 : ℂ) * (ξz j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        rw [Fin.sum_univ_four]; linarith [h1 0, h1 1, h1 2, h1 3]
      rw [hq_re] at hq
      have hq' : |Λof gA gB hgA hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re +
          (gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re))| ≤
          16 * B.Cquad * M ^ 2 * ε ^ 2 := by
        have hsq : (∑ j : Fin 4, ‖eval4 gA gB ε (fun m => (ξz m : ℂ)) j - 1‖) ^ 2 ≤ (4 * M * ε) ^ 2 := by
          gcongr
        calc _ ≤ B.Cquad * (4 * M * ε) ^ 2 := hq.trans (mul_le_mul_of_nonneg_left hsq B.hCquad_nonneg)
          _ = 16 * B.Cquad * M ^ 2 * ε ^ 2 := by ring
      have hφ0 : (Iof gA gB hgA hgB ε hε).φ0 = phi0Base4 := hI.2.2.1
      have hη0 : (Iof gA gB hgA hgB ε hε).η0 = K_η * ε := hI.2.2.2.2.2.2.2.2
      have hcl_i : ∀ i : Fin 4, |ξz i - flatProj phi0Base4 z i| ≤ 2 * (K_η * ε) := fun i => by
        have h : |ξz i - flatProj (Iof gA gB hgA hgB ε hε).φ0 z i| ≤ 2 * (Iof gA gB hgA hgB ε hε).η0 := hξ.2.1 z i
        rwa [hφ0, hη0] at h
      have hε_pos : 0 < ε := hε.1
      have hd0 : |(gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re| ≤ 8 * M * K_η * ε := by
        rw [← (hflat4 z).1]
        have h1 := admissible_real_lip gA hM.le (s := 1) one_pos hgA (ξz 0) (flatProj phi0Base4 z 0)
        simp only [one_mul, mul_one] at h1
        calc _ ≤ 2 * M * |ξz 0 - flatProj phi0Base4 z 0| := h1
          _ ≤ 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left (hcl_i 0) (by positivity)
          _ ≤ 8 * M * K_η * ε := by
            have hnn : 0 ≤ M * K_η * ε := mul_nonneg (mul_nonneg hM.le hKη_pos.le) hε_pos.le
            linarith only [hnn]
      have hd1 : |(gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re| ≤ 8 * M * K_η * ε := by
        rw [← (hflat4 z).2.1]
        have h1 := admissible_real_lip gA hM.le (s := 1) one_pos hgA (ξz 1) (flatProj phi0Base4 z 1)
        simp only [one_mul, mul_one] at h1
        calc _ ≤ 2 * M * |ξz 1 - flatProj phi0Base4 z 1| := h1
          _ ≤ 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left (hcl_i 1) (by positivity)
          _ ≤ 8 * M * K_η * ε := by
            have hnn : 0 ≤ M * K_η * ε := mul_nonneg (mul_nonneg hM.le hKη_pos.le) hε_pos.le
            linarith only [hnn]
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hd2 : |(gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re| ≤ 8 * M * K_η * ε := by
        have heq : z.re - z.im = Real.sqrt 2 * flatProj phi0Base4 z 2 := by rw [(hflat4 z).2.2.1]; field_simp [hs2_ne]
        rw [heq]
        have h1 := admissible_real_lip gB hM.le (s := Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξz 2) (flatProj phi0Base4 z 2)
        calc _ ≤ 2 * Real.sqrt 2 * M * |ξz 2 - flatProj phi0Base4 z 2| := h1
          _ ≤ 2 * 2 * M * |ξz 2 - flatProj phi0Base4 z 2| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
          _ ≤ 2 * 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left (hcl_i 2) (by positivity)
          _ = 8 * M * K_η * ε := by ring
      have hd3 : |(gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re - (gB ((z.re + z.im : ℝ) : ℂ)).re| ≤ 8 * M * K_η * ε := by
        have heq : z.re + z.im = Real.sqrt 2 * flatProj phi0Base4 z 3 := by rw [(hflat4 z).2.2.2]; field_simp [hs2_ne]
        rw [heq]
        have h1 := admissible_real_lip gB hM.le (s := Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξz 3) (flatProj phi0Base4 z 3)
        calc _ ≤ 2 * Real.sqrt 2 * M * |ξz 3 - flatProj phi0Base4 z 3| := h1
          _ ≤ 2 * 2 * M * |ξz 3 - flatProj phi0Base4 z 3| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
          _ ≤ 2 * 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left (hcl_i 3) (by positivity)
          _ = 8 * M * K_η * ε := by ring
      have hlin_diff : |(1 / 8 : ℝ) * ε * (((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) +
          ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re) +
          ((gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re - (gB ((z.re + z.im : ℝ) : ℂ)).re))| ≤ 4 * M * K_η * ε ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 8 : ℝ) * ε)]
        have ht1 := abs_add_le ((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re)
        have ht2 := abs_add_le (((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re))
          ((gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re)
        have ht3 := abs_add_le ((((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re)) +
          ((gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re))
          ((gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re - (gB ((z.re + z.im : ℝ) : ℂ)).re)
        have hsum4 : |((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) + ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re) +
            ((gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re - (gB ((z.re + z.im : ℝ) : ℂ)).re)| ≤ 4 * (8 * M * K_η * ε) := by
          linarith only [ht1, ht2, ht3, hd0, hd1, hd2, hd3]
        calc (1 / 8 : ℝ) * ε * _ ≤ (1 / 8 : ℝ) * ε * (4 * (8 * M * K_η * ε)) :=
              mul_le_mul_of_nonneg_left hsum4 (by positivity)
          _ = 4 * M * K_η * ε ^ 2 := by ring
      have heq : Λof gA gB hgA hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
          (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)) =
          (Λof gA gB hgA hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re +
            (gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re))) +
          (1 / 8 : ℝ) * ε * (((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) +
            ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re) +
            ((gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re - (gB ((z.re + z.im : ℝ) : ℂ)).re)) := by ring
      rw [heq]
      have htri := abs_add_le
        (Λof gA gB hgA hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA (ξz 0 : ℂ)).re + (gA (ξz 1 : ℂ)).re +
          (gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re)))
        ((1 / 8 : ℝ) * ε * (((gA (ξz 0 : ℂ)).re - (gA (z.im : ℂ)).re) +
          ((gA (ξz 1 : ℂ)).re - (gA (z.re : ℂ)).re) +
          ((gB ((Real.sqrt 2 * ξz 2 : ℝ) : ℂ)).re - (gB ((z.re - z.im : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 2 * ξz 3 : ℝ) : ℂ)).re - (gB ((z.re + z.im : ℝ) : ℂ)).re)))
      have hKE1_le : K_E1 ≤ K_E := le_max_left _ _
      have hsum_le : 16 * B.Cquad * M ^ 2 * ε ^ 2 + 4 * M * K_η * ε ^ 2 = K_E1 * ε ^ 2 := by dsimp only [K_E1]; ring
      calc _ ≤ 16 * B.Cquad * M ^ 2 * ε ^ 2 + 4 * M * K_η * ε ^ 2 := by linarith only [htri, hq', hlin_diff]
        _ = K_E1 * ε ^ 2 := hsum_le
        _ ≤ K_E * ε ^ 2 := mul_le_mul_of_nonneg_right hKE1_le (sq_nonneg ε)
  · -- Part (B): Uniform Lipschitz stability in `gA` (with `gB` fixed)
    intro gA₁ gA₂ gB hgA₁ hgA₂ hgB ε hε Δg hΔg hdiff
    have hε_pos : 0 < ε := hε.1
    have hI1 := hIof gA₁ gB hgA₁ hgB ε hε; have hI2 := hIof gA₂ gB hgA₂ hgB ε hε
    have hξ1 := hξof gA₁ gB hgA₁ hgB ε hε; have hξ2 := hξof gA₂ gB hgA₂ hgB ε hε
    have hA1 := hAll gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε); have hA2 := hAll gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε)
    have hL12 := hLip gA₁ gB gA₂ gB hgA₁ hgB hgA₂ hgB Δg hΔg hdiff (fun z _ => by simp [hΔg]) ε (hεM_le_ε0 hε)
    -- Step B1: `‖S₁ ξ m - S₂ ξ m‖ ≤ K_Sdiff * ε * Δg`
    have hS_diff_box : ∀ ξ ∈ complexBox 4 RboxSq (3 / 8), ∀ m : Fin 4,
        ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) ξ m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m‖ ≤ K_Sdiff * ε * Δg := by
      have hS2_box : ∀ ξ ∈ complexBox 4 RboxSq (3 / 8), ∀ m : Fin 4,
          ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m‖ ≤ M_S2 := by
        have hKax_nn : 0 ≤ 34560 * C0 * phi0HInfty.weightedNorm := by have := phi0HInfty.weightedNorm_nonneg; positivity
        let φ2 := φOf gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε)
        let φax : Fin 4 → HInftyAlpha := ![φ2.1, φ2.1, φ2.2, φ2.2]
        have hax : ∀ m : Fin 4, ∀ z ∈ stripHalf, Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m = φax m z := fun m z hz => by
          fin_cases m <;> dsimp [φax, φ2]
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.1
          · exact (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2
        have hcl : ∀ m : Fin 4, weightedDiffNorm (φax m) phi0HInfty ≤ (34560 * C0 * phi0HInfty.weightedNorm) * ε := fun m => by
          fin_cases m <;> dsimp [φax, φ2]
          · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_left _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
          · exact (le_max_right _ _).trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.2.1)
        have hbd := ts_box_diff_id_bound (d := 4) (R := RboxSq + 1 / 4) (by omega) hC0_pos.le hε.1.le (by linarith) hKax_nn
          hA2.2.2.2.2.2.2.2.1 φax hax hcl (by norm_num; linarith only [hsmall_box_of hε])
        intro ξ hξ m
        have hξbig : ξ ∈ complexBox 4 (RboxSq + 1 / 4) (3 / 8) := fun j => ⟨by linarith [(hξ j).1], (hξ j).2⟩
        have h1 : ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m‖ ≤ C_S * ε :=
          (hbd ξ hξbig m).trans (le_of_eq (by dsimp only [C_S]; norm_num))
        have h2 : ‖ξ m‖ ≤ RboxSq + 3 / 8 := (Complex.norm_le_abs_re_add_abs_im (ξ m)).trans (add_le_add (hξ m).1 (hξ m).2)
        have h3 : ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m‖ ≤ ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m‖ + ‖ξ m‖ := by
          simpa [sub_add_cancel] using norm_add_le (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m) (ξ m)
        have h1' : ‖Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) ξ m - ξ m‖ ≤ C_S * εM :=
          h1.trans (mul_le_mul_of_nonneg_left hε.2 hCS_nn)
        dsimp only [M_S2]; linarith only [h1', h2, h3]
      have hax_diff : ∀ m : Fin 4, ∀ z : ℂ, |z.re| ≤ RboxSq → |z.im| ≤ 3 / 8 →
          ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m‖ ≤
            Real.exp (alphaWeight * RboxSq) * K_lip * ε * Δg := by
        intro m z hre him
        have hz : z ∈ stripHalf := lt_of_le_of_lt him (by norm_num)
        have hwd : Real.exp (-alphaWeight * |z.re|) *
            ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m‖ ≤
            K_lip * ε * Δg := by
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).1, (hA2.2.2.2.2.2.2.2.2.1 z hz).1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_left _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.1, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_left _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.2.1, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.1]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_right _ _).trans hL12.2)
          · rw [(hA1.2.2.2.2.2.2.2.2.1 z hz).2.2.2, (hA2.2.2.2.2.2.2.2.2.1 z hz).2.2.2]
            exact (exp_mul_norm_sub_le_weightedDiffNorm _ _ hz).trans ((le_max_right _ _).trans hL12.2)
        have hexp : Real.exp (alphaWeight * |z.re|) ≤ Real.exp (alphaWeight * RboxSq) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre (by unfold alphaWeight; norm_num))
        calc _ = Real.exp (alphaWeight * |z.re|) * (Real.exp (-alphaWeight * |z.re|) *
              ‖Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (Pi.single m z) m‖) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (alphaWeight * RboxSq) * (K_lip * ε * Δg) :=
              mul_le_mul hexp hwd (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
          _ = Real.exp (alphaWeight * RboxSq) * K_lip * ε * Δg := by ring
      have hpb := ts_box_perturbation_bound (d := 4) (R := RboxSq) (by omega) hC0_pos.le hε.1.le hR_pos.le
        (by positivity : 0 ≤ Real.exp (alphaWeight * RboxSq) * K_lip * ε * Δg)
        (by positivity : 0 ≤ K_lip * ε * Δg) (by positivity : 0 ≤ K_lip * ε * Δg) hMS2_nn
        hA1.2.2.2.2.2.2.2.1 hA2.2.2.2.2.2.2.2.1 hax_diff hS2_box
        (fun i j hij ξ hξ => (hL12.1 i j hij ξ hξ).1)
        (fun i j hij ξ hξ => (hL12.1 i j hij ξ hξ).2)
        (by have := hsmall_box_of hε; norm_num; nlinarith [hC0_pos, hε.1])
      intro ξ hξ m
      refine (hpb ξ hξ m).trans ?_
      dsimp only [K_Sdiff]
      have hprod : 0 ≤ 3 * (RboxSq + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg := by positivity
      have hε_le : (3 * (RboxSq + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg) * ε ≤
          (3 * (RboxSq + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg) * εM :=
        mul_le_mul_of_nonneg_left hε.2 hprod
      have h41 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
      rw [h41]; linarith only [hε_le]
    -- Step B2: `‖ξ₁ z - ξ₂ z‖ ≤ K_ξ * ε * Δg`
    have hξ_diff : ∀ z : ℂ, ‖ξof gA₁ gB hgA₁ hgB ε hε z - ξof gA₂ gB hgA₂ hgB ε hε z‖ ≤ K_ξ * ε * Δg := by
      have hres_d : ∀ z : ℂ, |z.re| + |z.im| ≤ (Iof gA₁ gB hgA₁ hgB ε hε).R_box - 1 →
          ∀ η : Fin 4 → ℝ, (∀ j, |η j| ≤ (Iof gA₁ gB hgA₁ hgB ε hε).R_box) →
          ∀ i : Fin 4, |hodoRes (Iof gA₁ gB hgA₁ hgB ε hε) z η i - hodoRes (Iof gA₂ gB hgA₂ hgB ε hε) z η i| ≤ K_res * ε * Δg := by
        intro z hz η hη i
        rw [hI1.2.2.2.2.2.2.2.1] at hz hη
        unfold hodoRes
        rw [hI1.2.2.2.1, hI2.2.2.2.1, hI1.2.2.2.2.1, hI2.2.2.2.2.1]; dsimp only
        have hηc : (fun j => (η j : ℂ)) ∈ stripD 4 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
        have hEv1 := eval4_mem_closed B gA₁ gB hgA₁ hgB hε.1.le (hεM_le_δ1 hε) hηc
        have hEv2 := eval4_mem_closed B gA₂ gB hgA₂ hgB hε.1.le (hεM_le_δ1 hε) hηc
        have hEv_d : ‖eval4 gA₁ gB ε (fun j => (η j : ℂ)) - eval4 gA₂ gB ε (fun j => (η j : ℂ))‖ ≤ ε * Δg := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.1.le hΔg)]; intro j
          by_cases hj : (j : ℕ) < 2
          · simp only [Pi.sub_apply, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h),
              show (1 + (ε : ℂ) * gA₁ (η j)) - (1 + (ε : ℂ) * gA₂ (η j)) = (ε : ℂ) * (gA₁ (η j) - gA₂ (η j)) by ring,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
            exact mul_le_mul_of_nonneg_left (hdiff _ (by show |((η j : ℂ)).im| < 1; simp)) hε.1.le
          · simp only [Pi.sub_apply, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj), sub_self, norm_zero]
            exact mul_nonneg hε.1.le hΔg
        have hφ_d : |(B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤
            B.Kφ * (ε * Δg) :=
          (Complex.abs_re_le_norm (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ))) - B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ))))).trans
            ((B.φ_lip i _ hEv1 _ hEv2).trans (mul_le_mul_of_nonneg_left hEv_d B.hKφ_nonneg))
        have hS_d : |(Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re -
            (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re| ≤ K_Sdiff * ε * Δg := by
          have hbox : (fun j => (η j : ℂ)) ∈ complexBox 4 RboxSq (3 / 8) := fun j => by
            simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]; exact ⟨hη j, by norm_num⟩
          exact (Complex.abs_re_le_norm (Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i -
            Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i)).trans (hS_diff_box _ hbox i)
        have hcos_d : |Real.cos (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
            Real.cos (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤ B.Kφ * (ε * Δg) := by
          have hc : |Real.cos (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
              Real.cos (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤
              |(B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
               (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
          exact hc.trans hφ_d
        have hsin_d : |Real.sin (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
            Real.sin (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤ B.Kφ * (ε * Δg) := by
          have hs : |Real.sin (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
              Real.sin (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| ≤
              |(B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
               (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _
          exact hs.trans hφ_d
        have hsp : (z.re * Real.cos (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re +
            z.im * Real.sin (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re -
            (Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) -
            (z.re * Real.cos (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re +
            z.im * Real.sin (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re -
            (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) =
            (z.re * (Real.cos (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re) +
             z.im * (Real.sin (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re)) -
            ((Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re -
             (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) := by ring
        rw [hsp]
        have ht1 := abs_sub
          (z.re * (Real.cos (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re) +
           z.im * (Real.sin (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re))
          ((Sof gA₁ gB hgA₁ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re - (Sof gA₂ gB hgA₂ hgB ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re)
        have ht2 := abs_add_le
          (z.re * (Real.cos (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re))
          (z.im * (Real.sin (B.φNF i (eval4 gA₁ gB ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval4 gA₂ gB ε (fun j => (η j : ℂ)))).re))
        rw [abs_mul, abs_mul] at ht2
        have ha := mul_le_mul_of_nonneg_left hcos_d (abs_nonneg z.re)
        have hb := mul_le_mul_of_nonneg_left hsin_d (abs_nonneg z.im)
        have hce : 0 ≤ B.Kφ * (ε * Δg) := by have := B.hKφ_nonneg; positivity
        have hzle : |z.re| + |z.im| ≤ RboxSq := by linarith
        dsimp only [K_res]; nlinarith [ht1, ht2, ha, hb, hS_d, hzle, hce]
      have hlip_ξ := real_hodograph_lipschitz (Iof gA₁ gB hgA₁ hgB ε hε) (Iof gA₂ gB hgA₂ hgB ε hε)
        (hI1.2.2.1.trans hI2.2.2.1.symm) (hI1.2.2.2.2.2.1.trans hI2.2.2.2.2.2.1.symm)
        (hI1.2.2.2.2.2.2.1.trans hI2.2.2.2.2.2.2.1.symm) (hI1.2.2.2.2.2.2.2.1.trans hI2.2.2.2.2.2.2.2.1.symm)
        hξ1.2.1 hξ1.2.2.1 hξ1.2.2.2.2.1 hξ1.2.2.2.2.2.1
        hξ2.2.1 hξ2.2.2.1 hξ2.2.2.2.2.1 hξ2.2.2.2.2.2.1
        (by positivity : 0 ≤ K_res * ε * Δg) hres_d
      intro z; exact (hlip_ξ z).trans (le_of_eq (by dsimp only [K_ξ]; ring))
    -- Step B3: `‖R₁(z) - R₂(z)‖ ≤ (1 + 4 M K_ξ εM) * ε * Δg`
    have hR_diff : ∀ z : ℂ,
        ‖eval4 gA₁ gB ε (fun j => (ξof gA₁ gB hgA₁ hgB ε hε z j : ℂ)) -
         eval4 gA₂ gB ε (fun j => (ξof gA₂ gB hgA₂ hgB ε hε z j : ℂ))‖ ≤
          (1 + 4 * M * K_ξ * εM) * ε * Δg := by
      intro z
      let ξ1z := ξof gA₁ gB hgA₁ hgB ε hε z; let ξ2z := ξof gA₂ gB hgA₂ hgB ε hε z
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      have hxj : |ξ1z j - ξ2z j| ≤ K_ξ * ε * Δg := by
        have h1 : |ξ1z j - ξ2z j| ≤ ‖ξ1z - ξ2z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) j
        exact h1.trans (hξ_diff z)
      by_cases hj : (j : ℕ) < 2
      · have h1 : (eval4 gA₁ gB ε (fun m => (ξ1z m : ℂ)) - eval4 gA₂ gB ε (fun m => (ξ2z m : ℂ))) j =
            (ε : ℂ) * ((gA₁ (ξ1z j : ℂ) - gA₂ (ξ1z j : ℂ)) + (gA₂ (ξ1z j : ℂ) - gA₂ (ξ2z j : ℂ))) := by
          simp only [Pi.sub_apply, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h)]; ring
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
      · have h1 : (eval4 gA₁ gB ε (fun m => (ξ1z m : ℂ)) - eval4 gA₂ gB ε (fun m => (ξ2z m : ℂ))) j =
            (ε : ℂ) * (gB ((Real.sqrt 2 * ξ1z j : ℝ) : ℂ) - gB ((Real.sqrt 2 * ξ2z j : ℝ) : ℂ)) := by
          simp only [Pi.sub_apply, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_mul]; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        have hb : ‖gB ((Real.sqrt 2 * ξ1z j : ℝ) : ℂ) - gB ((Real.sqrt 2 * ξ2z j : ℝ) : ℂ)‖ ≤ 4 * M * (K_ξ * ε * Δg) := by
          have hre_eq : gB ((Real.sqrt 2 * ξ1z j : ℝ) : ℂ) - gB ((Real.sqrt 2 * ξ2z j : ℝ) : ℂ) =
              (((gB ((Real.sqrt 2 * ξ1z j : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z j : ℝ) : ℂ)).re : ℝ) : ℂ) := by
            apply Complex.ext
            · simp
            · simp only [Complex.sub_im, Complex.ofReal_im]
              rw [gB.real_on_real, gB.real_on_real]; ring
          rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
          have hl := admissible_real_lip gB hM.le (s := Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξ1z j) (ξ2z j)
          calc _ ≤ 2 * Real.sqrt 2 * M * |ξ1z j - ξ2z j| := hl
            _ ≤ 2 * 2 * M * |ξ1z j - ξ2z j| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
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
      have hR1 := eval4_mem_closed B gA₁ gB hgA₁ hgB hε.1.le (hεM_le_δ1 hε) (fun j => by show |((ξof gA₁ gB hgA₁ hgB ε hε z j : ℂ)).im| < 1 / 2; simp)
      have hR2 := eval4_mem_closed B gA₂ gB hgA₂ hgB hε.1.le (hεM_le_δ1 hε) (fun j => by show |((ξof gA₂ gB hgA₂ hgB ε hε z j : ℂ)).im| < 1 / 2; simp)
      have h1 := (Complex.abs_re_le_norm (B.ΛNF (eval4 gA₁ gB ε (fun j => (ξof gA₁ gB hgA₁ hgB ε hε z j : ℂ))) -
        B.ΛNF (eval4 gA₂ gB ε (fun j => (ξof gA₂ gB hgA₂ hgB ε hε z j : ℂ))))).trans
        ((B.Λ_lip _ hR1 _ hR2).trans (mul_le_mul_of_nonneg_left (hR_diff z) B.hKΛ_nonneg))
      have hKE2_le : K_E2 ≤ K_E := (le_max_left _ _).trans (le_max_right _ _)
      have h1' : |Λof gA₁ gB hgA₁ hgB ε hε z - Λof gA₂ gB hgA₂ hgB ε hε z| ≤ K_E2 * ε * Δg := by
        simpa [Λof, K_E2, mul_assoc] using h1
      calc _ ≤ K_E2 * (ε * Δg) := by linarith only [h1']
        _ ≤ K_E * (ε * Δg) := mul_le_mul_of_nonneg_right hKE2_le (mul_nonneg hε.1.le hΔg)
        _ = K_E * ε * Δg := by ring
    · intro z
      let ξ1z := ξof gA₁ gB hgA₁ hgB ε hε z; let ξ2z := ξof gA₂ gB hgA₂ hgB ε hε z
      let R1 := eval4 gA₁ gB ε (fun j => (ξ1z j : ℂ))
      let R2 := eval4 gA₂ gB ε (fun j => (ξ2z j : ℂ))
      have hR1_me : R1 ∈ closedComplexPolydisk (fun _ => 1) (M * ε) := fun j => by
        by_cases hj : (j : ℕ) < 2
        · simp only [R1, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgA₁ _ (by show |((ξ1z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        · simp only [R1, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 2 : ℂ) * (ξ1z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have hR2_me : R2 ∈ closedComplexPolydisk (fun _ => 1) (M * ε) := fun j => by
        by_cases hj : (j : ℕ) < 2
        · simp only [R2, eval4, ite_eq_left_iff.mpr (fun h => absurd hj h), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgA₂ _ (by show |((ξ2z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        · simp only [R2, eval4, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_one, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgB _ (by show |((Real.sqrt 2 : ℂ) * (ξ2z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have hQ := (Complex.abs_re_le_norm _).trans
        ((hQ_lip (mul_nonneg hM.le hε.1.le) (by linarith [hεM_le_δ1 hε]) R1 hR1_me R2 hR2_me).trans
          (mul_le_mul_of_nonneg_left (hR_diff z) (by positivity)))
      have hQ_re : ((B.ΛNF R1 - (B.ΛNF (fun _ => 1) + ∑ j : Fin 4, (1 / 8 : ℂ) * (R1 j - 1))) -
          (B.ΛNF R2 - (B.ΛNF (fun _ => 1) + ∑ j : Fin 4, (1 / 8 : ℂ) * (R2 j - 1)))).re =
          (Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re +
            (gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re))) -
          (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re +
            (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re))) := by
        have h18 : (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) := by norm_num
        rw [B.base_vals.2.2.2, Fin.sum_univ_four, Fin.sum_univ_four, h18]
        dsimp only [Λof, R1, R2, ξ1z, ξ2z, eval4]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
          Nat.reduceLT, ↓reduceIte, add_sub_cancel_left, Complex.ofReal_mul]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, zero_mul, sub_zero]
        ring
      rw [hQ_re] at hQ
      have hφ0_1 : (Iof gA₁ gB hgA₁ hgB ε hε).φ0 = phi0Base4 := hI1.2.2.1
      have hη0_1 : (Iof gA₁ gB hgA₁ hgB ε hε).η0 = K_η * ε := hI1.2.2.2.2.2.2.2.2
      have hA_term : ∀ i : Fin 4,
          |((gA₁ (ξ1z i : ℂ)).re - (gA₁ (flatProj phi0Base4 z i : ℂ)).re) -
           ((gA₂ (ξ2z i : ℂ)).re - (gA₂ (flatProj phi0Base4 z i : ℂ)).re)| ≤
          (4 * K_η + 2 * M * K_ξ) * ε * Δg := fun i => by
        have hsp : ((gA₁ (ξ1z i : ℂ)).re - (gA₁ (flatProj phi0Base4 z i : ℂ)).re) -
            ((gA₂ (ξ2z i : ℂ)).re - (gA₂ (flatProj phi0Base4 z i : ℂ)).re) =
            (((gA₁ (ξ1z i : ℂ)).re - (gA₂ (ξ1z i : ℂ)).re) -
             ((gA₁ (flatProj phi0Base4 z i : ℂ)).re - (gA₂ (flatProj phi0Base4 z i : ℂ)).re)) +
            ((gA₂ (ξ1z i : ℂ)).re - (gA₂ (ξ2z i : ℂ)).re) := by ring
        rw [hsp]
        have ha : |((gA₁ (ξ1z i : ℂ)).re - (gA₂ (ξ1z i : ℂ)).re) -
            ((gA₁ (flatProj phi0Base4 z i : ℂ)).re - (gA₂ (flatProj phi0Base4 z i : ℂ)).re)| ≤ 4 * K_η * ε * Δg := by
          have hl := admissible_real_diff_lip gA₁ gA₂ hΔg (s := 1) one_pos hdiff (ξ1z i) (flatProj phi0Base4 z i)
          simp only [one_mul, mul_one] at hl
          have hcl : |ξ1z i - flatProj phi0Base4 z i| ≤ 2 * (K_η * ε) := by
            have h : |ξ1z i - flatProj (Iof gA₁ gB hgA₁ hgB ε hε).φ0 z i| ≤ 2 * (Iof gA₁ gB hgA₁ hgB ε hε).η0 := hξ1.2.1 z i
            rwa [hφ0_1, hη0_1] at h
          calc _ ≤ 2 * Δg * |ξ1z i - flatProj phi0Base4 z i| := hl
            _ ≤ 2 * Δg * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left hcl (by positivity)
            _ = 4 * K_η * ε * Δg := by ring
        have hb : |(gA₂ (ξ1z i : ℂ)).re - (gA₂ (ξ2z i : ℂ)).re| ≤ 2 * M * K_ξ * ε * Δg := by
          have hl := admissible_real_lip gA₂ hM.le (s := 1) one_pos hgA₂ (ξ1z i) (ξ2z i)
          simp only [one_mul, mul_one] at hl
          have hxj : |ξ1z i - ξ2z i| ≤ K_ξ * ε * Δg :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) i) (hξ_diff z)
          calc _ ≤ 2 * M * |ξ1z i - ξ2z i| := hl
            _ ≤ 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
            _ = 2 * M * K_ξ * ε * Δg := by ring
        exact (abs_add_le _ _).trans (by linarith)
      have hB_term : ∀ i : Fin 4,
          |(gB ((Real.sqrt 2 * ξ1z i : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z i : ℝ) : ℂ)).re| ≤
          4 * M * K_ξ * ε * Δg := fun i => by
        have hl := admissible_real_lip gB hM.le (s := Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) hgB (ξ1z i) (ξ2z i)
        have hxj : |ξ1z i - ξ2z i| ≤ K_ξ * ε * Δg :=
          le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) i) (hξ_diff z)
        calc _ ≤ 2 * Real.sqrt 2 * M * |ξ1z i - ξ2z i| := hl
          _ ≤ 2 * 2 * M * |ξ1z i - ξ2z i| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_lt2.le (by norm_num)) hM.le) (abs_nonneg _)
          _ ≤ 2 * 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
          _ = 4 * M * K_ξ * ε * Δg := by ring
      dsimp only
      have htot_eq : (Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₁ (z.im : ℂ)).re + (gA₁ (z.re : ℂ)).re +
            (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re))) -
          (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₂ (z.im : ℂ)).re + (gA₂ (z.re : ℂ)).re +
            (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re))) =
          ((Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re +
            (gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re))) -
           (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re +
            (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re)))) +
          (1 / 8 : ℝ) * ε * ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
              ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re)) +
            (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
              ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re)) +
            ((gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re)) := by
        rw [(hflat4 z).1, (hflat4 z).2.1]; ring
      rw [htot_eq]
      have htri := abs_add_le
        ((Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re +
          (gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re))) -
         (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re +
          (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re))))
        ((1 / 8 : ℝ) * ε * ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re)) +
          (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re)) +
          ((gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re)))
      have hlin_b : |(1 / 8 : ℝ) * ε * ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re)) +
          (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re)) +
          ((gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re) +
          ((gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re))| ≤
          (K_η + (3 / 2 : ℝ) * M * K_ξ) * ε ^ 2 * Δg := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 8 : ℝ) * ε)]
        have ht1 := abs_add_le
          (((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re))
          (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re))
        have ht2 := abs_add_le
          ((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re)) +
           (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re)))
          ((gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re)
        have ht3 := abs_add_le
          (((((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
            ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re)) +
           (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
            ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re))) +
          ((gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re))
          ((gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re)
        have hsum4 : |(((gA₁ (ξ1z 0 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 0 : ℂ)).re) -
              ((gA₂ (ξ2z 0 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 0 : ℂ)).re)) +
            (((gA₁ (ξ1z 1 : ℂ)).re - (gA₁ (flatProj phi0Base4 z 1 : ℂ)).re) -
              ((gA₂ (ξ2z 1 : ℂ)).re - (gA₂ (flatProj phi0Base4 z 1 : ℂ)).re)) +
            ((gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re) +
            ((gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re - (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re)| ≤
            (8 * K_η + 12 * M * K_ξ) * ε * Δg := by
          have ha0 := hA_term 0; have ha1 := hA_term 1; have hb2 := hB_term 2; have hb3 := hB_term 3
          linarith only [ht1, ht2, ht3, ha0, ha1, hb2, hb3]
        calc (1 / 8 : ℝ) * ε * _ ≤ (1 / 8 : ℝ) * ε * ((8 * K_η + 12 * M * K_ξ) * ε * Δg) :=
              mul_le_mul_of_nonneg_left hsum4 (by positivity)
          _ = (K_η + (3 / 2 : ℝ) * M * K_ξ) * ε ^ 2 * Δg := by ring
      have hKE3_le : K_E3 ≤ K_E := (le_max_right _ _).trans (le_max_right _ _)
      have hQ' : |(Λof gA₁ gB hgA₁ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₁ (ξ1z 0 : ℂ)).re + (gA₁ (ξ1z 1 : ℂ)).re +
          (gB ((Real.sqrt 2 * ξ1z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ1z 3 : ℝ) : ℂ)).re))) -
          (Λof gA₂ gB hgA₂ hgB ε hε z - (1 + (1 / 8 : ℝ) * ε * ((gA₂ (ξ2z 0 : ℂ)).re + (gA₂ (ξ2z 1 : ℂ)).re +
          (gB ((Real.sqrt 2 * ξ2z 2 : ℝ) : ℂ)).re + (gB ((Real.sqrt 2 * ξ2z 3 : ℝ) : ℂ)).re)))| ≤
          K_Q * M * (1 + 4 * M * K_ξ * εM) * ε ^ 2 * Δg := hQ.trans (le_of_eq (by ring))
      have hpos_d : 0 ≤ ε ^ 2 * Δg := mul_nonneg (sq_nonneg ε) hΔg
      have hcoef : K_Q * M * (1 + 4 * M * K_ξ * εM) + (K_η + (3 / 2 : ℝ) * M * K_ξ) ≤ K_E3 := by
        have h1 : 0 ≤ K_η := hKη_pos.le
        have h2 : 0 ≤ M * K_ξ := mul_nonneg hM.le hKξ_nn
        dsimp only [K_E3]; linarith only [h1, h2]
      calc _ ≤ (K_Q * M * (1 + 4 * M * K_ξ * εM) + (K_η + (3 / 2 : ℝ) * M * K_ξ)) * (ε ^ 2 * Δg) := by
            linarith only [htri, hQ', hlin_b]
        _ ≤ K_E3 * (ε ^ 2 * Δg) := mul_le_mul_of_nonneg_right hcoef hpos_d
        _ ≤ K_E * (ε ^ 2 * Δg) := mul_le_mul_of_nonneg_right hKE3_le hpos_d
        _ = K_E * ε ^ 2 * Δg := by ring

/-- Exact Fourier coefficients of the quartic first-order linear term
`lin(z) = 1 + (1/8) ε [gA(y) + gA(x) + gB(x - y) + gB(x + y)]` at `1, i, 1+i, 1-i` and at `r ≥ 1`. -/
private lemma quartic_lin_fourier (gA gB : AdmissibleProfile) (ε : ℝ) :
    let lin : ℂ → ℝ := fun z =>
      1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
        (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)
    let gA1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos x
    let gB1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gB (x : ℂ)).re * Real.cos x
    (torusFourierCoeffR GammaSq lin (1 : ℂ) = (((1 / 8 : ℝ) * ε * gA1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaSq lin Complex.I = (((1 / 8 : ℝ) * ε * gA1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaSq lin (1 + Complex.I) = (((1 / 8 : ℝ) * ε * gB1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaSq lin (1 - Complex.I) = (((1 / 8 : ℝ) * ε * gB1 : ℝ) : ℂ)) ∧
    (∀ r : ℕ, 1 ≤ r →
      torusFourierCoeffR GammaSq lin (r : ℂ) =
        (((1 / 8 : ℝ) * ε * ((1 / (2 * Real.pi)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos ((r : ℝ) * x)) : ℝ) : ℂ)) := by
  dsimp only
  let lin : ℂ → ℝ := fun z =>
    1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
      (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)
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
    dsimp only [hA]; congr 2
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using gA.periodic (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hhB_per : ∀ x : ℝ, hB (x + 2 * Real.pi) = hB x := fun x => by
    dsimp only [hB]; congr 2
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using gB.periodic (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hhA_even : ∀ x : ℝ, hA (-x) = hA x := fun x => by
    dsimp only [hA]; congr 2; simpa [Complex.ofReal_neg] using gA.even (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hhB_even : ∀ x : ℝ, hB (-x) = hB x := fun x => by
    dsimp only [hB]; congr 2; simpa [Complex.ofReal_neg] using gB.even (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hlin_eq : (fun z => (lin z : ℂ)) =
      fun z => (1 : ℂ) + ((1 / 8 : ℝ) * ε : ℂ) *
        (hA (rInner Complex.I z) + hA (rInner (1 : ℂ) z) +
         hB (rInner (1 - Complex.I) z) + hB (rInner (1 + Complex.I) z)) := by
    funext z
    have h0 : rInner Complex.I z = z.im := by simp [rInner, Lattice2D.rInner]
    have h1 : rInner (1 : ℂ) z = z.re := by simp [rInner, Lattice2D.rInner]
    have h2 : rInner (1 - Complex.I) z = z.re - z.im := by simp [rInner, Lattice2D.rInner]; ring
    have h3 : rInner (1 + Complex.I) z = z.re + z.im := by simp [rInner, Lattice2D.rInner]
    rw [h0, h1, h2, h3]; simp only [lin, hA, hB]; push_cast; ring
  have hrb := rInner_gammaSq_basis
  have hcoeff : ∀ (k : ℂ) (b1 b2 : ℤ),
      rInner k GammaSq.e1 = (b1 : ℝ) * (2 * Real.pi) →
      rInner k GammaSq.e2 = (b2 : ℝ) * (2 * Real.pi) →
      (b1 ≠ 0 ∨ b2 ≠ 0) →
      torusFourierCoeffR GammaSq lin k =
        ((1 / 8 : ℝ) * ε : ℂ) *
          (torusFourierCoeff GammaSq (fun z => hA (rInner Complex.I z)) k +
           torusFourierCoeff GammaSq (fun z => hA (rInner (1 : ℂ) z)) k +
           torusFourierCoeff GammaSq (fun z => hB (rInner (1 - Complex.I) z)) k +
           torusFourierCoeff GammaSq (fun z => hB (rInner (1 + Complex.I) z)) k) := by
    intro k b1 b2 hb1 hb2 hbnz
    unfold torusFourierCoeffR; rw [hlin_eq]
    have hcA : ∀ v : ℂ, Continuous (fun z => hA (rInner v z)) := fun v =>
      hhA_cont.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    have hcB : ∀ v : ℂ, Continuous (fun z => hB (rInner v z)) := fun v =>
      hhB_cont.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    have hadd0 := torusFourierCoeff_add GammaSq
      (f := fun _ => (1 : ℂ))
      (g := fun z => ((1 / 8 : ℝ) * ε : ℂ) * (hA (rInner Complex.I z) + hA (rInner (1 : ℂ) z) + hB (rInner (1 - Complex.I) z) + hB (rInner (1 + Complex.I) z)))
      continuous_const (continuous_const.mul ((((hcA Complex.I).add (hcA 1)).add (hcB (1 - Complex.I))).add (hcB (1 + Complex.I)))) k
    rw [hadd0]
    have hconst0 : torusFourierCoeff GammaSq (fun _ => (1 : ℂ)) k = 0 := by
      rcases hbnz with hb1nz | hb2nz
      · exact (torusFourierCoeff_plane_wave GammaSq (h := fun _ => (1 : ℂ)) continuous_const (fun _ => rfl)
          Complex.I k 0 1 b1 b2 hrb.2.2.1 hrb.2.2.2.1 hb1 hb2).1 (by omega)
      · exact (torusFourierCoeff_plane_wave GammaSq (h := fun _ => (1 : ℂ)) continuous_const (fun _ => rfl)
          (1 : ℂ) k 1 0 b1 b2 hrb.1 hrb.2.1 hb1 hb2).1 (by omega)
    have hadd1 := torusFourierCoeff_add GammaSq
      (f := fun z => hA (rInner Complex.I z) + hA (rInner (1 : ℂ) z) + hB (rInner (1 - Complex.I) z))
      (g := fun z => hB (rInner (1 + Complex.I) z))
      (((hcA Complex.I).add (hcA 1)).add (hcB (1 - Complex.I))) (hcB (1 + Complex.I)) k
    have hadd2 := torusFourierCoeff_add GammaSq
      (f := fun z => hA (rInner Complex.I z) + hA (rInner (1 : ℂ) z))
      (g := fun z => hB (rInner (1 - Complex.I) z))
      ((hcA Complex.I).add (hcA 1)) (hcB (1 - Complex.I)) k
    have hadd3 := torusFourierCoeff_add GammaSq
      (f := fun z => hA (rInner Complex.I z))
      (g := fun z => hA (rInner (1 : ℂ) z))
      (hcA Complex.I) (hcA 1) k
    rw [hconst0, zero_add, torusFourierCoeff_const_mul, hadd1, hadd2, hadd3]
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff 1 1 0 hrb.1 hrb.2.1 (Or.inl one_ne_zero)]
    have hp1 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per Complex.I 1 0 1 1 0 hrb.2.2.1 hrb.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    have hp2 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per 1 1 1 0 1 0 hrb.1 hrb.2.1 hrb.1 hrb.2.1).2 1 rfl rfl (Or.inl rfl)
    have hp3 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 - Complex.I) 1 1 (-1) 1 0 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2 hrb.1 hrb.2.1).1 (by norm_num)
    have hp4 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 + Complex.I) 1 1 1 1 0 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    rw [hp1, hp2, hp3, hp4]; simp only [zero_add, add_zero]
    rw [hmodeA 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff Complex.I 0 1 hrb.2.2.1 hrb.2.2.2.1 (Or.inr one_ne_zero)]
    have hp1 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per Complex.I Complex.I 0 1 0 1 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).2 1 rfl rfl (Or.inr (Or.inr (Or.inl rfl)))
    have hp2 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per 1 Complex.I 1 0 0 1 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have hp3 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 - Complex.I) Complex.I 1 (-1) 0 1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have hp4 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 + Complex.I) Complex.I 1 1 0 1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    rw [hp1, hp2, hp3, hp4]; simp only [add_zero]
    rw [hmodeA 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff (1 + Complex.I) 1 1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 (Or.inl one_ne_zero)]
    have hp1 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per Complex.I (1 + Complex.I) 0 1 1 1 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have hp2 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per 1 (1 + Complex.I) 1 0 1 1 hrb.1 hrb.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have hp3 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 - Complex.I) (1 + Complex.I) 1 (-1) 1 1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have hp4 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 + Complex.I) (1 + Complex.I) 1 1 1 1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).2 1 rfl rfl (Or.inl rfl)
    rw [hp1, hp2, hp3, hp4]; simp only [zero_add]
    rw [hmodeB 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff (1 - Complex.I) 1 (-1) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2 (Or.inl one_ne_zero)]
    have hp1 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per Complex.I (1 - Complex.I) 0 1 1 (-1) hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2).1 (by norm_num)
    have hp2 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per 1 (1 - Complex.I) 1 0 1 (-1) hrb.1 hrb.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2).1 (by norm_num)
    have hp3 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 - Complex.I) (1 - Complex.I) 1 (-1) 1 (-1) hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2).2 1 (by norm_num) (by norm_num) (Or.inl rfl)
    have hp4 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 + Complex.I) (1 - Complex.I) 1 1 1 (-1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2).1 (by norm_num)
    rw [hp1, hp2, hp3, hp4]; simp only [zero_add, add_zero]
    rw [hmodeB 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · intro r hr
    have hb1 : rInner (r : ℂ) GammaSq.e1 = ((r : ℤ) : ℝ) * (2 * Real.pi) := by simp [rInner, Lattice2D.rInner, GammaSq]
    have hb2 : rInner (r : ℂ) GammaSq.e2 = (0 : ℤ) * (2 * Real.pi) := by simp [rInner, Lattice2D.rInner, GammaSq]
    rw [hcoeff (r : ℂ) (r : ℤ) 0 hb1 hb2 (Or.inl (by omega))]
    have hp1 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per Complex.I (r : ℂ) 0 1 (r : ℤ) 0 hrb.2.2.1 hrb.2.2.2.1 hb1 hb2).1 (by omega)
    have hp2 := (torusFourierCoeff_plane_wave GammaSq hhA_cont hhA_per 1 (r : ℂ) 1 0 (r : ℤ) 0 hrb.1 hrb.2.1 hb1 hb2).2 (r : ℤ) (by ring) (by ring) (Or.inl rfl)
    have hp3 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 - Complex.I) (r : ℂ) 1 (-1) (r : ℤ) 0 hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2 hb1 hb2).1 (by omega)
    have hp4 := (torusFourierCoeff_plane_wave GammaSq hhB_cont hhB_per (1 + Complex.I) (r : ℂ) 1 1 (r : ℤ) 0 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hb1 hb2).1 (by omega)
    rw [hp1, hp2, hp3, hp4]; simp only [zero_add, add_zero]
    rw [hmodeA (r : ℤ)]; simp only [Int.cast_natCast]; push_cast; ring

/-- Theorem 1.2 (proved): Real-analytic minimal-degree-4 Morse--Bott disproof on `𝕋²_sq`. -/
theorem theorem_1_2_quartic_disproof_proved :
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
  obtain ⟨B⟩ := exists_psi4BaseData
  -- Helper: deduce Fourier lower bounds from `|Λ - lin| ≤ K_E * ε²`
  have hfc_lo : ∀ {K_E : ℝ} (_hKE : 0 ≤ K_E) (gA gB : AdmissibleProfile) {ε : ℝ} (hε : 0 < ε)
      (Λ : ConformalFactor GammaSq),
      (∀ z, |Λ z - (1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
        (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re))| ≤ K_E * ε ^ 2) →
      ∀ (k : ℂ) (val : ℝ),
        torusFourierCoeffR GammaSq (fun z => 1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
          (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)) k = (val : ℂ) →
        |val| - K_E * ε ^ 2 ≤ ‖torusFourierCoeffR GammaSq Λ k‖ := by
    intro K_E hKE gA gB ε hε Λ hlin k val hk
    let lin : ℂ → ℝ := fun z =>
      1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
        (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)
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
        ((((hcA.comp Complex.continuous_im).add (hcA.comp Complex.continuous_re)).add
          (hcB.comp (Complex.continuous_re.sub Complex.continuous_im))).add
          (hcB.comp (Complex.continuous_re.add Complex.continuous_im)))))
    have hdiff_c : torusFourierCoeffR GammaSq Λ k - torusFourierCoeffR GammaSq lin k =
        torusFourierCoeff GammaSq (fun z => (Λ z : ℂ) - (lin z : ℂ)) k := by
      unfold torusFourierCoeffR
      have h1 := torusFourierCoeff_add GammaSq (f := fun z => (Λ z : ℂ)) (g := fun z => -(lin z : ℂ))
        (Complex.continuous_ofReal.comp Λ.continuous) hlin_cont.neg k
      have h2 := torusFourierCoeff_const_mul GammaSq (-1 : ℂ) (fun z => (lin z : ℂ)) k
      simp only [neg_mul, one_mul] at h2
      have h3 : (fun z => (Λ z : ℂ) + -(lin z : ℂ)) = fun z => (Λ z : ℂ) - (lin z : ℂ) := by funext z; ring
      rw [← h3, h1, h2]; ring
    have hbd := torusFourierCoeff_norm_le GammaSq (f := fun z => (Λ z : ℂ) - (lin z : ℂ))
      (by positivity : 0 ≤ K_E * ε ^ 2)
      (fun z => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hlin z) k
    rw [← hdiff_c] at hbd
    have htri := norm_sub_norm_le (torusFourierCoeffR GammaSq lin k) (torusFourierCoeffR GammaSq Λ k)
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
    obtain ⟨εM, C_Λ, K_E, hεM, hCΛ, hKE, Λof, cFof, ξof, θof, hA, _⟩ := quartic_uniform_construction B hM
    let gA1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gA (x : ℂ)).re * Real.cos x
    let gB1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (gB (x : ℂ)).re * Real.cos x
    let cstar : ℝ := (1 / 16 : ℝ) * min |gA1| |gB1|
    have hcstar_pos : 0 < cstar := mul_pos (by norm_num) (lt_min (abs_pos.mpr gA.first_fourier_ne_zero) (abs_pos.mpr gB.first_fourier_ne_zero))
    obtain ⟨ε51, hε51, hT51⟩ := theorem_5_1_minimal_deg4_exclusion_proved (C_Λ + 1) cstar (by linarith) hcstar_pos
    let εstar : ℝ := min εM (min ε51 (cstar / (K_E + 1)))
    refine ⟨εstar, lt_min hεM (lt_min hε51 (by positivity)), fun ε hε => ?_⟩
    have hεM' : ε ∈ Set.Ioc 0 εM := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hε51' : ε ∈ Set.Ioc 0 ε51 := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hKE_le : K_E * ε ≤ cstar := by
      have h1 : ε ≤ cstar / (K_E + 1) := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity : 0 < K_E + 1)).mp h1; nlinarith [hε.1]
    have hAg := hA gA gB hgA hgB ε hεM'
    let Λ := Λof gA gB hgA hgB ε hεM'
    have hlf := quartic_lin_fourier gA gB ε
    have hΛ_c2 : ContDiff ℝ 2 Λ.toFun := contDiff_iff_contDiffAt.mpr fun z => (hAg.1 z (Set.mem_univ _)).contDiffAt
    have hΛ_b : ∀ z, |Λ z - 1| ≤ (C_Λ + 1) * ε := fun z => (hAg.2.2.2.1 z).trans (by nlinarith [hε.1])
    have hk_lo : ∀ (k : ℂ) (val : ℝ),
        torusFourierCoeffR GammaSq (fun z => 1 + (1 / 8 : ℝ) * ε * ((gA (z.im : ℂ)).re + (gA (z.re : ℂ)).re +
          (gB ((z.re - z.im : ℝ) : ℂ)).re + (gB ((z.re + z.im : ℝ) : ℂ)).re)) k = (val : ℂ) →
        2 * cstar * ε ≤ |val| → cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ k‖ := fun k val hk hval => by
      have h := hfc_lo hKE gA gB hε.1 Λ hAg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k val hk
      nlinarith [hKE_le, hε.1]
    have h2cA : 2 * cstar * ε ≤ |(1 / 8 : ℝ) * ε * gA1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hε.1]
      have : min |gA1| |gB1| ≤ |gA1| := min_le_left _ _
      dsimp only [cstar]; nlinarith [hε.1]
    have h2cB : 2 * cstar * ε ≤ |(1 / 8 : ℝ) * ε * gB1| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hε.1]
      have : min |gA1| |gB1| ≤ |gB1| := min_le_right _ _
      dsimp only [cstar]; nlinarith [hε.1]
    have h51 := hT51 ε hε51' Λ hΛ_c2 Λ.periodic Λ.pos hΛ_b
      (hk_lo 1 _ hlf.1 h2cA) (hk_lo Complex.I _ hlf.2.1 h2cA)
      (hk_lo (1 + Complex.I) _ hlf.2.2.1 h2cB) (hk_lo (1 - Complex.I) _ hlf.2.2.2.1 h2cB)
    exact ⟨Λ, cFof gA gB hgA hgB ε hεM',
      ⟨hAg.1, hAg.2.1, hAg.2.2.2.2.1,
       ⟨ξof gA gB hgA hgB ε hεM', θof gA gB hgA hgB ε hεM',
        hAg.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.1,
        hAg.2.2.2.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.2.2.1⟩,
       hAg.2.2.2.2.2.2.2.2.2.2.2.1, hAg.2.2.2.2.2.2.2.2.2.2.2.2.1,
       h51.1, h51.2.1, h51.2.2⟩⟩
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
    obtain ⟨εM, C_Λ, K_E, hεM, hCΛ, hKE, Λof, cFof, ξof, θof, hA, hB⟩ := quartic_uniform_construction B hM
    let cstar : ℝ := 1 / 128
    obtain ⟨ε51, hε51, hT51⟩ := theorem_5_1_minimal_deg4_exclusion_proved (C_Λ + 1) cstar (by linarith) (by norm_num)
    let K_tot : ℝ := K_E * max 1 M
    have hKtot_nn : 0 ≤ K_tot := by positivity
    let εN : ℝ := min εM (min ε51 (min (cstar / (K_E + 1)) ((1 / 16 : ℝ) / (64 * (N : ℝ) ^ 3 * (K_tot + 1)))))
    have hεN_pos : 0 < εN := lt_min hεM (lt_min hε51 (lt_min (by positivity) (by positivity)))
    refine ⟨εN, hεN_pos, fun ε hε => ?_⟩
    have hεM' : ε ∈ Set.Ioc 0 εM := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hε51' : ε ∈ Set.Ioc 0 ε51 := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    let gOf : BMB N → AdmissibleProfile := fun c => profileGcAdmissible hN c.1 c.2
    have hgM_of : ∀ c : BMB N, ∀ z ∈ stripOne, ‖(gOf c) z‖ ≤ M := fun c z hz =>
      (profileGc_uniform_and_lip hN).1 c.1 c.2 z hz
    let Λfam : BMB N → ConformalFactor GammaSq := fun c => Λof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM'
    let Ffam : BMB N → Fin 5 → ℂ → ℝ := fun c => cFof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM'
    refine ⟨Λfam, Ffam, ?_, ?_, ?_⟩
    · -- Counterexample + Morse--Bott 16 circles for every `c ∈ BMB N`
      intro c
      have hAc := hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM'
      have hmb_c := sec4_3_BMB_profile_critical_points_proved N hN c.1 c.2
      have hKE_le : K_E * ε ≤ cstar := by
        have h1 : ε ≤ cstar / (K_E + 1) := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have h2 := (le_div_iff₀ (by positivity : 0 < K_E + 1)).mp h1; nlinarith [hε.1]
      have hlf := quartic_lin_fourier (gOf c) cosAdmissible ε
      have hΛ_c2 : ContDiff ℝ 2 (Λfam c).toFun := contDiff_iff_contDiffAt.mpr fun z => (hAc.1 z (Set.mem_univ _)).contDiffAt
      have hΛ_b : ∀ z, |(Λfam c) z - 1| ≤ (C_Λ + 1) * ε := fun z => (hAc.2.2.2.1 z).trans (by nlinarith [hε.1])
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
          torusFourierCoeffR GammaSq (fun z => 1 + (1 / 8 : ℝ) * ε * (((gOf c) (z.im : ℂ)).re + ((gOf c) (z.re : ℂ)).re +
            (cosAdmissible ((z.re - z.im : ℝ) : ℂ)).re + (cosAdmissible ((z.re + z.im : ℝ) : ℂ)).re)) k = (val : ℂ) →
          2 * cstar * ε ≤ |val| → cstar * ε ≤ ‖torusFourierCoeffR GammaSq (Λfam c) k‖ := fun k val hk hval => by
        have h := hfc_lo hKE (gOf c) cosAdmissible hε.1 (Λfam c) hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k val hk
        nlinarith [hKE_le, hε.1]
      have h2cA : 2 * cstar * ε ≤ |(1 / 8 : ℝ) * ε * ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ((gOf c) (x : ℂ)).re * Real.cos x)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hε.1]
        dsimp only [cstar]; nlinarith [hgA1_lo, hε.1]
      have h2cB : 2 * cstar * ε ≤ |(1 / 8 : ℝ) * ε * ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (cosAdmissible (x : ℂ)).re * Real.cos x)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hε.1]
        dsimp only [cstar]; nlinarith [hgB1_lo, hε.1]
      have h51 := hT51 ε hε51' (Λfam c) hΛ_c2 (Λfam c).periodic (Λfam c).pos hΛ_b
        (hk_lo 1 _ hlf.1 h2cA) (hk_lo Complex.I _ hlf.2.1 h2cA)
        (hk_lo (1 + Complex.I) _ hlf.2.2.1 h2cB) (hk_lo (1 - Complex.I) _ hlf.2.2.2.1 h2cB)
      refine ⟨⟨hAc.1, hAc.2.1, hAc.2.2.2.2.1,
        ⟨ξof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM',
         θof (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM',
         hAc.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.1,
         hAc.2.2.2.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.2.2.1⟩,
        hAc.2.2.2.2.2.2.2.2.2.2.2.1, hAc.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h51.1, h51.2.1, h51.2.2⟩,
        hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          (fun u => ⟨hmb_c.1 u, fun h => by have hpos := hmb_c.2 u h; intro hz; dsimp only [gOf, profileGcAdmissible] at hz; rw [hz, abs_zero] at hpos; linarith⟩)
          cosAdmissible_props.2.2⟩
    · -- Continuity in `GHSpace`
      have hε_pos : 0 < ε := hε.1
      refine continuous_toGHSpace_of_uniform_lip GammaSq Λfam (K := K_E * ε * M) (by positivity)
        (fun c => (hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').2.2.1) (fun c₁ c₂ z => ?_)
      have hdiff := (profileGc_uniform_and_lip hN).2 c₁.1 c₂.1
      have hlip := (hB (gOf c₁) (gOf c₂) cosAdmissible (hgM_of c₁) (hgM_of c₂) hcos_le_M ε hεM' (M * ‖c₁.1 - c₂.1‖) (by positivity) hdiff).1 z
      simpa [Λfam, mul_assoc] using hlip
    · -- Pairwise `C¹` Riemannian non-isometry via `bmb_isometry_separation`
      refine bmb_isometry_separation hN GammaSq (Or.inr rfl) (α := 1 / 16) (K_E := K_tot)
        (by norm_num) hKtot_nn hε.1 ?_ Λfam
        (fun c => contDiff_iff_contDiffAt.mpr fun z => ((hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').1 z (Set.mem_univ _)).contDiffAt)
        (fun c => autGamma_of_isD4Invariant (hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').2.1)
        (fun m => (sec2_1_lattice_duality_hex_sq_proved.2.1 _).mpr ⟨((m : ℕ) + 1 : ℕ), 0, by apply Complex.ext <;> simp⟩)
        ?_ ?_
      · have h1 : ε ≤ (1 / 16 : ℝ) / (64 * (N : ℝ) ^ 3 * (K_tot + 1)) :=
          hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 := (le_div_iff₀ (by positivity : 0 < 64 * (N : ℝ) ^ 3 * (K_tot + 1))).mp h1
        rw [lt_div_iff₀ (by positivity : 0 < 32 * (N : ℝ) ^ 3)]
        nlinarith [hε.1, hKtot_nn]
      · intro c m
        let lin_c : ℂ → ℝ := fun z =>
          1 + (1 / 8 : ℝ) * ε * (((gOf c) (z.im : ℂ)).re + ((gOf c) (z.re : ℂ)).re +
            (cosAdmissible ((z.re - z.im : ℝ) : ℂ)).re + (cosAdmissible ((z.re + z.im : ℝ) : ℂ)).re)
        have hlin_m := (quartic_lin_fourier (gOf c) cosAdmissible ε).2.2.2.2 ((m : ℕ) + 1) (by omega)
        dsimp only [gOf, profileGcAdmissible] at hlin_m
        rw [fourier_profileGc_mode c.1 m] at hlin_m
        have hlin_m' : torusFourierCoeffR GammaSq lin_c (((m : ℕ) + 1 : ℕ) : ℂ) = (((1 / 16 : ℝ) * ε * c.1 m : ℝ) : ℂ) := by
          dsimp only [lin_c, gOf, profileGcAdmissible]
          rw [hlin_m]; push_cast; ring
        refine ⟨torusFourierCoeffR GammaSq (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) - (((1 / 16 : ℝ) * ε * c.1 m : ℝ) : ℂ), by ring, ?_⟩
        rw [← hlin_m']
        have hlin_cont : Continuous (fun z => (lin_c z : ℂ)) := by
          have hcA : Continuous (fun x : ℝ => ((gOf c) (x : ℂ)).re) :=
            Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
              ((gOf c).holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
                Complex.continuous_ofReal.continuousAt)
          have hcB : Continuous (fun x : ℝ => (cosAdmissible (x : ℂ)).re) :=
            Complex.continuous_re.comp (Complex.continuous_cos.comp Complex.continuous_ofReal)
          exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            ((((hcA.comp Complex.continuous_im).add (hcA.comp Complex.continuous_re)).add
              (hcB.comp (Complex.continuous_re.sub Complex.continuous_im))).add
              (hcB.comp (Complex.continuous_re.add Complex.continuous_im)))))
        have hdiff_c : torusFourierCoeffR GammaSq (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeffR GammaSq lin_c (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaSq (fun z => ((Λfam c) z : ℂ) - (lin_c z : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) := by
          unfold torusFourierCoeffR
          have h1 := torusFourierCoeff_add GammaSq (f := fun z => ((Λfam c) z : ℂ)) (g := fun z => -(lin_c z : ℂ))
            (Complex.continuous_ofReal.comp (Λfam c).continuous) hlin_cont.neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaSq (-1 : ℂ) (fun z => (lin_c z : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => ((Λfam c) z : ℂ) + -(lin_c z : ℂ)) = fun z => ((Λfam c) z : ℂ) - (lin_c z : ℂ) := by funext z; ring
          rw [← h3, h1, h2]; ring
        rw [hdiff_c]
        have hbd := torusFourierCoeff_norm_le GammaSq (f := fun z => ((Λfam c) z : ℂ) - (lin_c z : ℂ))
          (by positivity : 0 ≤ K_E * ε ^ 2)
          (fun z => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hA (gOf c) cosAdmissible (hgM_of c) hcos_le_M ε hεM').2.2.2.2.2.2.2.2.2.2.2.2.2.1 z)
          (((m : ℕ) + 1 : ℕ) : ℂ)
        exact hbd.trans (by
          have h1 : K_E ≤ K_tot := by dsimp only [K_tot]; exact le_mul_of_one_le_right hKE (le_max_left 1 M)
          nlinarith [sq_nonneg ε])
      · intro c₁ c₂ m
        let lin_of (c : BMB N) : ℂ → ℝ := fun z =>
          1 + (1 / 8 : ℝ) * ε * (((gOf c) (z.im : ℂ)).re + ((gOf c) (z.re : ℂ)).re +
            (cosAdmissible ((z.re - z.im : ℝ) : ℂ)).re + (cosAdmissible ((z.re + z.im : ℝ) : ℂ)).re)
        have hlm : ∀ c : BMB N, torusFourierCoeffR GammaSq (lin_of c) (((m : ℕ) + 1 : ℕ) : ℂ) =
            (((1 / 16 : ℝ) * ε * c.1 m : ℝ) : ℂ) := fun c => by
          have h := (quartic_lin_fourier (gOf c) cosAdmissible ε).2.2.2.2 ((m : ℕ) + 1) (by omega)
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
            ((((hcA.comp Complex.continuous_im).add (hcA.comp Complex.continuous_re)).add
              (hcB.comp (Complex.continuous_re.sub Complex.continuous_im))).add
              (hcB.comp (Complex.continuous_re.add Complex.continuous_im)))))
        have hE_eq : ∀ c : BMB N, torusFourierCoeffR GammaSq (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeffR GammaSq (lin_of c) (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaSq (fun z => (((Λfam c) z - lin_of c z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) := fun c => by
          unfold torusFourierCoeffR
          have h1 := torusFourierCoeff_add GammaSq (f := fun z => ((Λfam c) z : ℂ)) (g := fun z => -(lin_of c z : ℂ))
            (Complex.continuous_ofReal.comp (Λfam c).continuous) (hlin_c c).neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaSq (-1 : ℂ) (fun z => (lin_of c z : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => ((Λfam c) z : ℂ) + -(lin_of c z : ℂ)) = fun z => (((Λfam c) z - lin_of c z : ℝ) : ℂ) := by
            funext z; push_cast; ring
          rw [← h3, h1, h2]; ring
        rw [hE_eq c₁, hE_eq c₂]
        have hsub_c : torusFourierCoeff GammaSq (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeff GammaSq (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaSq (fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ) := by
          have hc1 : Continuous (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ)) := by
            have heq : (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ)) = fun z => ((Λfam c₁) z : ℂ) - (lin_of c₁ z : ℂ) := by
              funext z; push_cast; rfl
            rw [heq]; exact (Complex.continuous_ofReal.comp (Λfam c₁).continuous).sub (hlin_c c₁)
          have hc2 : Continuous (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) := by
            have heq : (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) = fun z => ((Λfam c₂) z : ℂ) - (lin_of c₂ z : ℂ) := by
              funext z; push_cast; rfl
            rw [heq]; exact (Complex.continuous_ofReal.comp (Λfam c₂).continuous).sub (hlin_c c₂)
          have h1 := torusFourierCoeff_add GammaSq
            (f := fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ))
            (g := fun z => -(((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ))
            hc1 hc2.neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaSq (-1 : ℂ) (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ) + -(((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) =
              fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ) := by funext z; push_cast; ring
          rw [← h3, h1, h2]; ring
        rw [hsub_c]
        have hdiff := (profileGc_uniform_and_lip hN).2 c₁.1 c₂.1
        have hlip2 := (hB (gOf c₁) (gOf c₂) cosAdmissible (hgM_of c₁) (hgM_of c₂) hcos_le_M ε hεM' (M * ‖c₁.1 - c₂.1‖) (by positivity) hdiff).2
        have hbd := torusFourierCoeff_norm_le GammaSq
          (f := fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ))
          (by positivity : 0 ≤ K_E * ε ^ 2 * (M * ‖c₁.1 - c₂.1‖))
          (fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlip2 z) (((m : ℕ) + 1 : ℕ) : ℂ)
        exact hbd.trans (by
          have h1 : K_E * M ≤ K_tot := by dsimp only [K_tot]; exact mul_le_mul_of_nonneg_left (le_max_right 1 M) hKE
          have hpos : 0 ≤ ε ^ 2 * ‖c₁.1 - c₂.1‖ := mul_nonneg (sq_nonneg ε) (norm_nonneg _)
          calc K_E * ε ^ 2 * (M * ‖c₁.1 - c₂.1‖) = (K_E * M) * (ε ^ 2 * ‖c₁.1 - c₂.1‖) := by ring
            _ ≤ K_tot * (ε ^ 2 * ‖c₁.1 - c₂.1‖) := mul_le_mul_of_nonneg_right h1 hpos
            _ = K_tot * ε ^ 2 * ‖c₁.1 - c₂.1‖ := by ring)

/-- Theorem 1.2 (proved): Gromov--Hausdorff topological embedding of `B_N^{MB}` into `GHSpace`,
given Myers--Steenrod (1939) Theorem 1 on `𝕋²_sq`. -/
theorem theorem_1_2_quartic_gh_embedding_proved
    (hMS : MyersSteenrodTorus GammaSq) (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaSq) (Ffam : BMB N → Fin 5 → ℂ → ℝ),
        (∀ c : BMB N,
          IsQuarticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaSq (Λfam c) (evalHomogMom 4 (Ffam c)) E 16)) ∧
        Topology.IsEmbedding (fun c : BMB N => toGHSpaceConformal GammaSq (Λfam c)) := by
  obtain ⟨εN, hεN, hfam⟩ := theorem_1_2_quartic_disproof_proved.2 N hN
  refine ⟨εN, hεN, fun ε hε => ?_⟩
  obtain ⟨Λfam, Ffam, hce, hcont, hnoniso⟩ := hfam ε hε
  have hcomp : IsCompact (BMB N) := (nonvacuity_BMB_proved N hN).2
  have : CompactSpace (BMB N) := isCompact_iff_compactSpace.mp hcomp
  have hemb := isClosedEmbedding_toGHSpaceConformal_of_MyersSteenrod GammaSq hMS Λfam
    (fun c => contDiff_iff_contDiffAt.mpr fun z => ((hce c).1.1 z (Set.mem_univ _)).contDiffAt)
    hcont hnoniso
  exact ⟨Λfam, Ffam, hce, hemb.isEmbedding⟩

end BKFTorus.Proofs
