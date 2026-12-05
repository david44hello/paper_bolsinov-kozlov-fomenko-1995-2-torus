module

/-
BKFTorus/Proofs/Theorem11Cubic.lean — Theorem 1.1: Real-analytic minimal-degree-3
Morse--Bott disproof on 𝕋²_hex and Gromov--Hausdorff topological embedding of B_N^{MB}.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.MainTheoremsCommon
public import BKFTorus.Proofs.QuasiperiodicityN3

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate ContDiff
open Set Filter Topology Metric MeasureTheory BKFTorus

/-- Build `HodographInput 3 GammaHex` from `quasiperiodicity_n3_uniform` on `[-RboxHex, RboxHex]^3`. -/
private lemma cubic_mkHodographInput (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε * M ≤ B.δ1)
    (_h4608 : 4608 * C0OfN3 B M * ε ≤ 1)
    (φstar : HInftyAlpha) (S : (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (hφ_close : weightedDiffNorm φstar phi0HInfty ≤ 4608 * C0OfN3 B M * ε * phi0HInfty.weightedNorm)
    (hS_sol : IsTSSolution (mkSys3 B hM.le g hgM hε0.le hεM) S)
    (hS_ax : ∀ m : Fin 3, ∀ z ∈ stripHalf, S (Pi.single m z) m = φstar z)
    (hS_qp : ∀ ξ ∈ stripD 3, ∀ i : Fin 3,
      let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (B.φNF i (eval3 g ε ξ)) +
                (GammaHex.e1.im : ℂ) * Complex.sin (B.φNF i (eval3 g ε ξ))
      let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (B.φNF i (eval3 g ε ξ)) +
                (GammaHex.e2.im : ℂ) * Complex.sin (B.φNF i (eval3 g ε ξ))
      S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - 2 * Real.pi] i - S ξ i = U1 ∧
      S ![ξ 0 + 2 * Real.pi, ξ 1 - 2 * Real.pi, ξ 2] i - S ξ i = U2)
    (hS_conj : ∀ ξ ∈ stripD 3, ∀ i : Fin 3,
      starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i)
    (hsmall_box : 3 * (2 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) * C0OfN3 B M * ε ≤ 1 / 2)
    {C_S K_η : ℝ}
    (hCS_eq : C_S = 2 * (Real.exp (alphaWeight * (RboxHex + 1 / 4)) *
      (4608 * C0OfN3 B M * phi0HInfty.weightedNorm) +
      3 * (2 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) ^ 2 * C0OfN3 B M))
    (hKη_ge : 2 * max (B.Kφ * M * (2 * RboxHex + 2)) C_S ≤ K_η)
    (hη_lt : K_η * ε < Real.pi / 16)
    (hφd_sm : B.Mφ_der * (4 * M) * ε ≤ 1 / (8 * (3 : ℝ) * (RboxHex + 1)))
    (hSd_sm : 8 * C_S * ε ≤ 1 / (4 * (3 : ℝ))) :
    ∃ I : HodographInput 3 GammaHex,
      I.C0 = C0OfN3 B M ∧ I.ε = ε ∧ I.φ0 = phi0Base3 ∧
      I.φang = (fun i ξ => B.φNF i (eval3 g ε ξ)) ∧ I.S = S ∧
      I.τ1 = ![2 * Real.pi, 0, -(2 * Real.pi)] ∧
      I.τ2 = ![2 * Real.pi, -(2 * Real.pi), 0] ∧
      I.R_box = RboxHex ∧ I.η0 = K_η * ε := by
  have hC0_pos : 0 < C0OfN3 B M := C0OfN3_pos B hM.le
  have hR_pos : 0 < RboxHex := by unfold RboxHex; linarith [norm_nonneg GammaHex.e1, norm_nonneg GammaHex.e2]
  have hCS_nn : 0 ≤ C_S := by rw [hCS_eq]; have := phi0HInfty.weightedNorm_nonneg; positivity
  have hKη_nn : 0 ≤ K_η := le_trans (mul_nonneg (by norm_num) (le_trans hCS_nn (le_max_right _ _))) hKη_ge
  have hEv_maps : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval3_mem_closed B g hgM hε0.le hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hS_box : ∀ ξ ∈ complexBox 3 (RboxHex + 1 / 4) (3 / 8), ∀ m : Fin 3, ‖S ξ m - ξ m‖ ≤ C_S * ε := by
    rw [hCS_eq]
    have hKax_nn : 0 ≤ 4608 * C0OfN3 B M * phi0HInfty.weightedNorm := by
      have := phi0HInfty.weightedNorm_nonneg; positivity
    have hbd := ts_box_diff_id_bound (d := 3) (R := RboxHex + 1 / 4) (by omega) hC0_pos.le hε0.le (by linarith) hKax_nn
      hS_sol (fun _ => φstar) hS_ax
      (fun _ => by simpa [mul_assoc, mul_comm, mul_left_comm] using hφ_close)
      (by norm_num; linarith only [hsmall_box])
    intro ξ hξ m
    exact (hbd ξ hξ m).trans (le_of_eq (by norm_num))
  have hS_der : ∀ i j : Fin 3, ∀ ξ : Fin 3 → ℝ, (∀ m, |ξ m| ≤ RboxHex) →
      ‖fderiv ℂ (fun η => S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤ 1 / (4 * (3 : ℝ)) := by
    intro i j ξ hξ
    have hF_holo : DifferentiableOn ℂ (fun η : Fin 3 → ℂ => S η i - η i) (stripD 3) :=
      (hS_sol.1 i).sub (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).differentiable.differentiableOn
    have hbox_mem : (fun m => (ξ m : ℂ)) ∈ complexBox 3 ((RboxHex + 1 / 4) - 1 / 4) (1 / 4) := fun m => by
      simp only [add_sub_cancel_right, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨hξ m, by norm_num⟩
    have h1 := holo_box_deriv_bound hF_holo (R := RboxHex + 1 / 4) (M_F := C_S * ε) (by linarith)
      (mul_nonneg hCS_nn hε0.le) (fun η hη => hS_box η hη i) _ hbox_mem j
    exact h1.trans (by linarith only [hSd_sm])
  have hsc := admissible_scaled_bounds g hM.le hgM (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hφ_der : ∀ i j : Fin 3, ∀ ξ : Fin 3 → ℝ, (∀ m, |ξ m| ≤ RboxHex) →
      ‖fderiv ℂ (fun η => B.φNF i (eval3 g ε η)) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤
        1 / (8 * (3 : ℝ) * (RboxHex + 1)) := by
    intro i j ξ _
    have hξc : (fun m => (ξ m : ℂ)) ∈ stripD 3 := fun m => by show |((ξ m : ℂ)).im| < 1 / 2; simp
    have hfd := fderiv_comp_eval3 (B.φ_holo i) g ε hξc (hEv_open _ hξc) j
    rw [hfd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have h1 := B.φ_der_bound i j _ (hEv_maps _ hξc)
    have h2 := hsc.2.2.2 (ξ j : ℂ) (hξc j)
    simp only [Complex.ofReal_one, one_mul] at h2
    have h2' : ‖deriv g (ξ j : ℂ)‖ ≤ 4 * M := by linarith only [h2]
    have hmul : ‖fderiv ℂ (B.φNF i) (eval3 g ε fun m => ↑(ξ m)) (Pi.single j 1)‖ * (ε * ‖deriv g ↑(ξ j)‖) ≤
        B.Mφ_der * (4 * M) * ε := by
      have ha : ε * ‖deriv g (ξ j : ℂ)‖ ≤ 4 * M * ε := by
        calc ε * ‖deriv g (ξ j : ℂ)‖ ≤ ε * (4 * M) := mul_le_mul_of_nonneg_left h2' hε0.le
          _ = 4 * M * ε := by ring
      calc _ ≤ B.Mφ_der * (4 * M * ε) := mul_le_mul h1 ha (by positivity) B.hMφ_der_nonneg
        _ = B.Mφ_der * (4 * M) * ε := by ring
    exact hmul.trans hφd_sm
  have hφ_real : ∀ i, ∀ ξ : Fin 3 → ℝ, (B.φNF i (eval3 g ε (fun j => (ξ j : ℂ)))).im = 0 := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    let R : Fin 3 → ℝ := fun j => 1 + ε * (g (ξ j)).re
    have hRc : eval3 g ε (fun j => (ξ j : ℂ)) = fun j => (R j : ℂ) := by
      ext j; dsimp only [eval3, R]
      have hgx : g (ξ j : ℂ) = ((g (ξ j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [g.real_on_real (ξ j)])
      rw [hgx]; push_cast; rfl
    have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
      have h := hEv_maps _ hξc j; rw [hRc] at h
      have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
      linarith [B.hδ1_pos]
    rw [hRc]; exact ((B.real_eqs R hRbd).2.2.2.2.1 i).2
  have hS_real : ∀ i, ∀ ξ : Fin 3 → ℝ, (S (fun j => (ξ j : ℂ)) i).im = 0 := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    have hc := hS_conj (fun j => (ξ j : ℂ)) hξc i
    have hv : (fun k => starRingEnd ℂ ((ξ k : ℂ))) = fun k => (ξ k : ℂ) := by ext k; simp
    rw [hv] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him; linarith
  have hφ_base : ∀ i : Fin 3, B.φNF i (fun _ => 1) = (phi0Base3 i : ℂ) := by
    have h2cl : (fun _ : Fin 3 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun _ => by simp [B.hδ1_pos.le]
    have hfe := B.φ_eq_θ (fun _ => 1) h2cl
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp only [phi0Base3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · rw [hfe.1, B.θ_base.1]; push_cast; ring
    · rw [hfe.2.1, B.θ_base.2.1]; push_cast; ring
    · rw [hfe.2.2, B.θ_base.2.2]; push_cast; ring
  have hφ_close_r : ∀ i, ∀ ξ : Fin 3 → ℝ, |(B.φNF i (eval3 g ε (fun j => (ξ j : ℂ)))).re - phi0Base3 i| ≤
      K_η * ε / (2 * RboxHex + 2) := by
    intro i ξ
    have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    have h1 : ‖B.φNF i (eval3 g ε (fun j => (ξ j : ℂ))) - (phi0Base3 i : ℂ)‖ ≤ B.Kφ * (M * ε) := by
      rw [← hφ_base i]
      have hlip := B.φ_lip i _ (hEv_maps _ hξc) (fun _ => 1) (fun _ => by simp [B.hδ1_pos.le])
      have hdist : ‖eval3 g ε (fun j => (ξ j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε0.le)]; intro j
        simp only [Pi.sub_apply, eval3, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
        exact (mul_le_mul_of_nonneg_left (hgM _ (by show |((ξ j : ℂ)).im| < 1; simp)) hε0.le).trans_eq (mul_comm _ _)
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist B.hKφ_nonneg)
    have hre : |(B.φNF i (eval3 g ε (fun j => (ξ j : ℂ)))).re - phi0Base3 i| ≤
        ‖B.φNF i (eval3 g ε (fun j => (ξ j : ℂ))) - (phi0Base3 i : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (B.φNF i (eval3 g ε (fun j => (ξ j : ℂ))) - (phi0Base3 i : ℂ))
    have hK : B.Kφ * M * (2 * RboxHex + 2) ≤ K_η / 2 := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_left (B.Kφ * M * (2 * RboxHex + 2)) C_S) (by norm_num)) hKη_ge
      linarith
    have hden : 0 < 2 * RboxHex + 2 := by linarith
    have hdiv : B.Kφ * (M * ε) ≤ K_η * ε / (2 * RboxHex + 2) := by
      rw [le_div_iff₀ hden]; nlinarith [hε0, hK]
    exact (hre.trans h1).trans hdiv
  have hS_close_r : ∀ i, ∀ ξ : Fin 3 → ℝ, (∀ j, |ξ j| ≤ RboxHex) →
      |(S (fun j => (ξ j : ℂ)) i).re - ξ i| ≤ K_η * ε / 2 := by
    intro i ξ hξ
    have hbox : (fun j => (ξ j : ℂ)) ∈ complexBox 3 (RboxHex + 1 / 4) (3 / 8) := fun j => by
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hξ j], by norm_num⟩
    have h1 := (Complex.abs_re_le_norm (S (fun j => (ξ j : ℂ)) i - (ξ i : ℂ))).trans (hS_box _ hbox i)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    have hK : C_S ≤ K_η / 2 := by
      have := le_trans (mul_le_mul_of_nonneg_left (le_max_right (B.Kφ * M * (2 * RboxHex + 2)) C_S) (by norm_num)) hKη_ge
      linarith
    exact h1.trans (by nlinarith [hε0, hK])
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨{
    hd := by omega
    C0 := C0OfN3 B M
    ε := ε
    hC0 := hC0_pos.le
    hε := hε0.le
    sys := mkSys3 B hM.le g hgM hε0.le hεM
    φ0 := phi0Base3
    φang := fun i ξ => B.φNF i (eval3 g ε ξ)
    S := S
    τ1 := ![2 * Real.pi, 0, -(2 * Real.pi)]
    τ2 := ![2 * Real.pi, -(2 * Real.pi), 0]
    R_box := RboxHex
    η0 := K_η * ε
    hη0_nn := mul_nonneg hKη_nn hε0.le
    hη0_lt := hη_lt
    hR_box := le_rfl
    φ_holo := fun i => (B.φ_holo i).comp (eval3_diff_on g ε) hEv_open
    φ_real := hφ_real
    sin_ne := fun i j hij ξ hξ hz => by
      have hlo := B.sin_lower i j hij (eval3 g ε ξ) (hEv_maps ξ hξ)
      rw [hz, norm_zero] at hlo; linarith
    Γ_eq := fun _ _ _ _ _ => rfl
    c_eq := fun _ _ _ _ _ => rfl
    S_sol := hS_sol
    S_real := hS_real
    τ1_flat := fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp only [phi0Base3, GammaHex, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Real.sin_zero]
      · ring
      · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
      · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
    τ2_flat := fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp only [phi0Base3, GammaHex, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Real.sin_zero]
      · ring
      · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
      · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
    φ_per1 := fun i ξ => by
      congr 1; ext j; dsimp only [eval3]; congr 2
      fin_cases j <;> dsimp
      · push_cast; exact g.periodic (ξ 0 : ℂ) (by show |((ξ 0 : ℂ)).im| < 1; simp)
      · simp
      · have h := g.periodic ((ξ 2 : ℂ) - 2 * Real.pi) (by show |((ξ 2 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
    φ_per2 := fun i ξ => by
      congr 1; ext j; dsimp only [eval3]; congr 2
      fin_cases j <;> dsimp
      · push_cast; exact g.periodic (ξ 0 : ℂ) (by show |((ξ 0 : ℂ)).im| < 1; simp)
      · have h := g.periodic ((ξ 1 : ℂ) - 2 * Real.pi) (by show |((ξ 1 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
      · simp
    S_qp1 := fun i ξ => by
      have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
      have hq := (hS_qp _ hξc i).1
      have hv : (![(ξ 0 : ℂ) + 2 * Real.pi, (ξ 1 : ℂ), (ξ 2 : ℂ) - 2 * Real.pi] : Fin 3 → ℂ) =
          fun j => ((ξ j + (![2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℝ) j : ℝ) : ℂ) := by
        ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hv] at hq
      have hφc : B.φNF i (eval3 g ε (fun j => (ξ j : ℂ))) = ((B.φNF i (eval3 g ε (fun j => (ξ j : ℂ)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hφ_real i ξ])
      have hre := congrArg Complex.re hq
      rw [hφc] at hre
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using hre
    S_qp2 := fun i ξ => by
      have hξc : (fun j => (ξ j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
      have hq := (hS_qp _ hξc i).2
      have hv : (![(ξ 0 : ℂ) + 2 * Real.pi, (ξ 1 : ℂ) - 2 * Real.pi, (ξ 2 : ℂ)] : Fin 3 → ℂ) =
          fun j => ((ξ j + (![2 * Real.pi, -(2 * Real.pi), 0] : Fin 3 → ℝ) j : ℝ) : ℂ) := by
        ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hv] at hq
      have hφc : B.φNF i (eval3 g ε (fun j => (ξ j : ℂ))) = ((B.φNF i (eval3 g ε (fun j => (ξ j : ℂ)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hφ_real i ξ])
      have hre := congrArg Complex.re hq
      rw [hφc] at hre
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using hre
    φ_close := hφ_close_r
    S_close := hS_close_r
    φ_der_small := hφ_der
    S_der_small := hS_der
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Given a recovered `n = 3` hodograph map `ξ` from `real_hodograph_recovery`, build
`(Λ, cF, θ)` and prove `D_6`-invariance, `IsFirstIntegral`, `FunctionallyIndependentOnEnergy`,
and `IsMorseBottCriticalCircles ... 12` (for Morse--Bott profiles). -/
private lemma cubic_from_hodograph (B : Psi3BaseData) {M : ℝ} (_hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε * M ≤ B.δ1)
    (I : HodographInput 3 GammaHex)
    (hI_φ0 : I.φ0 = phi0Base3)
    (hI_φang : I.φang = fun i ξ => B.φNF i (eval3 g ε ξ))
    (hI_τ1 : I.τ1 = ![2 * Real.pi, 0, -(2 * Real.pi)])
    (hI_τ2 : I.τ2 = ![2 * Real.pi, -(2 * Real.pi), 0])
    (hS_sym : ∀ ξ ∈ stripD 3, ∀ i : Fin 3,
      I.S (fun k => -ξ k) i = -I.S ξ i ∧
      I.S ![ξ 2, ξ 0, ξ 1] (if i = 0 then 1 else if i = 1 then 2 else 0) = I.S ξ i ∧
      I.S ![ξ 0, ξ 2, ξ 1] (if i = 0 then 0 else if i = 1 then 2 else 1) = I.S ξ i)
    (ξ : ℂ → Fin 3 → ℝ)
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
      ‖B.uNF (eval3 g ε (fun j => (ξ z j : ℂ)))‖ + ‖B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))‖ < 1 / 2)
    (hφ_lt_12 : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
      ‖B.φNF i R - (phi0Base3 i : ℂ)‖ < Real.pi / 12) :
    let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
    let ufun : ℂ → ℝ := fun z => (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
    let vfun : ℂ → ℝ := fun z => (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
    let cF : Fin 4 → ℂ → ℝ := ![fun z => ufun z + 1, vfun, fun z => ufun z - 3, vfun]
    let θ : Fin 3 → ℂ → ℝ := fun i z => (B.θNF i (eval3 g ε (fun j => (ξ z j : ℂ)))).re
    AnalyticOnNhd ℝ Λfun Set.univ ∧
    (∀ z, 1 / 2 < Λfun z) ∧
    IsLatticePeriodic GammaHex Λfun ∧
    IsD6Invariant Λfun ∧
    (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
    (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaHex (θ i)) ∧
    (∀ z i,
      let g3z : ℝ → ℝ := fun t => evalHomogMom 3 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if i = 0 then 1 else -1
      deriv g3z (θ i z) = 0 ∧ sgn * g3z (θ i z) = 1 + ε * (g (ξ z i)).re) ∧
    IsFirstIntegral Λfun (evalHomogMom 3 cF) ∧
    (∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 3 cF) E) ∧
    ((∀ u : ℝ, (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (g (t : ℂ)).re)) u ≠ 0)) →
      ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λfun (evalHomogMom 3 cF) E 12) := by
  dsimp only
  let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
  let ufun : ℂ → ℝ := fun z => (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
  let vfun : ℂ → ℝ := fun z => (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
  let cF : Fin 4 → ℂ → ℝ := ![fun z => ufun z + 1, vfun, fun z => ufun z - 3, vfun]
  let θ : Fin 3 → ℂ → ℝ := fun i z => (B.θNF i (eval3 g ε (fun j => (ξ z j : ℂ)))).re
  have hEv_maps : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval3_mem_closed B g hgM hε0.le hεM hζ
  have hEv_open : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ζ hζ)
  -- Helper: real-analyticity & periodicity of `z ↦ (H (eval3 g ε (ξ z))).re` for holomorphic `H`
  have hreal_an : ∀ (H : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ H (complexPolydisk (fun _ => 1) B.δ0) →
      (∀ R : Fin 3 → ℝ, (∀ j, |R j - 1| ≤ 2 * B.δ1) → (H (fun j => (R j : ℂ))).im = 0) →
      AnalyticOnNhd ℝ (fun z : ℂ => (H (eval3 g ε (fun j => (ξ z j : ℂ)))).re) Set.univ := by
    intro H hH hH_real
    have hcomp : DifferentiableOn ℂ (fun ζ => H (eval3 g ε ζ)) (stripD 3) :=
      hH.comp (eval3_diff_on g ε) hEv_open
    have hreal : ∀ η : Fin 3 → ℝ, (H (eval3 g ε (fun j => (η j : ℂ)))).im = 0 := fun η => by
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 3 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      let R : Fin 3 → ℝ := fun j => 1 + ε * (g (η j)).re
      have hRc : eval3 g ε (fun j => (η j : ℂ)) = fun j => (R j : ℂ) := by
        ext j; dsimp only [eval3, R]
        have hgx : g (η j : ℂ) = ((g (η j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [g.real_on_real (η j)])
        rw [hgx]; push_cast; rfl
      have hRbd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := fun j => by
        have h := hEv_maps _ hηc j; rw [hRc] at h
        have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
        linarith [B.hδ1_pos]
      rw [hRc]; exact hH_real R hRbd
    have han_R := (analyticOnNhd_re_of_holo_stripD hcomp hreal).1
    intro z _
    exact (han_R (ξ z) (Set.mem_univ _)).comp (hξ_an z (Set.mem_univ _))
  -- Periodicity of `z ↦ eval3 g ε (fun j => (ξ z j : ℂ))` under `GammaHex`
  have hEv_per : IsLatticePeriodic GammaHex (fun z => eval3 g ε (fun j => (ξ z j : ℂ))) := by
    have hstep1 : ∀ z, eval3 g ε (fun j => (ξ (z + GammaHex.e1) j : ℂ)) = eval3 g ε (fun j => (ξ z j : ℂ)) := fun z => by
      rw [hξ_eq1, hI_τ1]; ext j; dsimp only [eval3]; congr 2; fin_cases j <;> dsimp
      · push_cast; exact g.periodic (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      · simp
      · have h := g.periodic ((ξ z 2 : ℂ) - 2 * Real.pi) (by show |((ξ z 2 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
    have hstep2 : ∀ z, eval3 g ε (fun j => (ξ (z + GammaHex.e2) j : ℂ)) = eval3 g ε (fun j => (ξ z j : ℂ)) := fun z => by
      rw [hξ_eq2, hI_τ2]; ext j; dsimp only [eval3]; congr 2; fin_cases j <;> dsimp
      · push_cast; exact g.periodic (ξ z 0 : ℂ) (by show |((ξ z 0 : ℂ)).im| < 1; simp)
      · have h := g.periodic ((ξ z 1 : ℂ) - 2 * Real.pi) (by show |((ξ z 1 : ℂ) - 2 * Real.pi).im| < 1; simp)
        rw [sub_add_cancel] at h; push_cast; simpa [sub_eq_add_neg] using h.symm
      · simp
    have h1 : ∀ (k : ℤ) (z : ℂ), eval3 g ε (fun j => (ξ (z + (k : ℝ) • GammaHex.e1) j : ℂ)) = eval3 g ε (fun j => (ξ z j : ℂ)) := by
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
    have h2 : ∀ (k : ℤ) (z : ℂ), eval3 g ε (fun j => (ξ (z + (k : ℝ) • GammaHex.e2) j : ℂ)) = eval3 g ε (fun j => (ξ z j : ℂ)) := by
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
  have hΛ_an : AnalyticOnNhd ℝ Λfun Set.univ := hreal_an B.ΛNF B.Λ_holo (fun R hR => (B.real_eqs R hR).2.2.1)
  have hu_an : AnalyticOnNhd ℝ ufun Set.univ := hreal_an B.uNF B.u_holo (fun R hR => (B.real_eqs R hR).1)
  have hv_an : AnalyticOnNhd ℝ vfun Set.univ := hreal_an B.vNF B.v_holo (fun R hR => (B.real_eqs R hR).2.1)
  have hθ_an : ∀ i, AnalyticOnNhd ℝ (θ i) Set.univ := fun i =>
    hreal_an (B.θNF i) (B.θ_holo i) (fun R hR => ((B.real_eqs R hR).2.2.2.2.1 i).1)
  have hΛ_per : IsLatticePeriodic GammaHex Λfun := fun z m n => congrArg (fun R => (B.ΛNF R).re) (hEv_per z m n)
  have hu_per : IsLatticePeriodic GammaHex ufun := fun z m n => congrArg (fun R => (B.uNF R).re) (hEv_per z m n)
  have hv_per : IsLatticePeriodic GammaHex vfun := fun z m n => congrArg (fun R => (B.vNF R).re) (hEv_per z m n)
  have hθ_per : ∀ i, IsLatticePeriodic GammaHex (θ i) := fun i z m n => congrArg (fun R => (B.θNF i R).re) (hEv_per z m n)
  have hcF_ok : ∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j) := fun j => by
    fin_cases j <;> dsimp [cF]
    · exact ⟨fun z _ => (hu_an z (Set.mem_univ _)).add analyticAt_const, fun z m n => by dsimp only; rw [hu_per z m n]⟩
    · exact ⟨hv_an, hv_per⟩
    · exact ⟨fun z _ => (hu_an z (Set.mem_univ _)).sub analyticAt_const, fun z m n => by dsimp only; rw [hu_per z m n]⟩
    · exact ⟨hv_an, hv_per⟩
  -- Real evaluation helper at `z`
  have hRz : ∀ z : ℂ,
      let R : Fin 3 → ℝ := fun j => 1 + ε * (g (ξ z j)).re
      eval3 g ε (fun j => (ξ z j : ℂ)) = (fun j => (R j : ℂ)) ∧ (∀ j, |R j - 1| ≤ 2 * B.δ1) := by
    intro z
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have hRc : eval3 g ε (fun j => (ξ z j : ℂ)) = fun j => ((1 + ε * (g (ξ z j)).re : ℝ) : ℂ) := by
      ext j; dsimp only [eval3]
      have hgx : g (ξ z j : ℂ) = ((g (ξ z j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [g.real_on_real (ξ z j)])
      rw [hgx]; push_cast; rfl
    refine ⟨hRc, fun j => ?_⟩
    have h := hEv_maps _ hξc j; rw [hRc] at h
    have h1 : |(1 + ε * (g (ξ z j)).re) - 1| ≤ B.δ1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
    linarith [B.hδ1_pos]
  have hΛ_gt : ∀ z, 1 / 2 < Λfun z := fun z => by
    dsimp only [Λfun]; rw [(hRz z).1]; exact (B.real_eqs _ (hRz z).2).2.2.2.1
  have hΛ_pos : ∀ z, 0 < Λfun z := fun z => lt_trans (by norm_num) (hΛ_gt z)
  -- `D_6`-invariance of `Λfun` via hodograph uniqueness (`rot120`, `reflY`, `-z`)
  have hD6 : IsD6Invariant Λfun := by
    have hneg_ξ : ∀ z, ξ (-z) = fun i => -ξ z i := by
      intro z
      let η : Fin 3 → ℝ := fun i => -ξ z i
      have hEv_neg : eval3 g ε (fun j => (η j : ℂ)) = eval3 g ε (fun j => (ξ z j : ℂ)) := by
        ext j; dsimp only [eval3, η]; congr 2
        simpa using g.even (ξ z j : ℂ) (by show |((ξ z j : ℂ)).im| < 1; simp)
      have hη_res : ∀ i, hodoRes I (-z) η i = 0 := fun i => by
        unfold hodoRes
        have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
        have hS := (hS_sym _ hξc i).1
        have hSre : (I.S (fun j => (η j : ℂ)) i).re = -(I.S (fun j => (ξ z j : ℂ)) i).re := by
          have hv : (fun j => (η j : ℂ)) = fun j => -((ξ z j : ℂ)) := by ext j; simp [η]
          rw [hv, hS]; simp
        have hφ : I.φang i (fun j => (η j : ℂ)) = I.φang i (fun j => (ξ z j : ℂ)) := by
          rw [hI_φang]; dsimp only; rw [hEv_neg]
        rw [hφ, hSre, Complex.neg_re, Complex.neg_im]
        have hr0 := hξ_res z i; unfold hodoRes at hr0; linarith
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (-z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        have hf : flatProj I.φ0 (-z) i = -flatProj I.φ0 z i := by unfold flatProj; simp; ring
        rw [hf, show η i - -flatProj I.φ0 z i = -(ξ z i - flatProj I.φ0 z i) by dsimp only [η]; ring, abs_neg]
        linarith [hξ_close z i, I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (-z) η hη_ball hη_res).symm
    have hΛ_neg : ∀ z, Λfun (-z) = Λfun z := fun z => by
      dsimp only [Λfun]; rw [hneg_ξ z]
      congr 2; ext j; dsimp only [eval3]; congr 2
      simpa using g.even (ξ z j : ℂ) (by show |((ξ z j : ℂ)).im| < 1; simp)
    have hrot_ξ : ∀ z, ξ (rot120 z) = ![ξ z 2, ξ z 0, ξ z 1] := by
      intro z
      let η : Fin 3 → ℝ := ![ξ z 2, ξ z 0, ξ z 1]
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 3 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      have hEv_rot : eval3 g ε (fun j => (η j : ℂ)) =
          ![eval3 g ε (fun j => (ξ z j : ℂ)) 2, eval3 g ε (fun j => (ξ z j : ℂ)) 0,
            eval3 g ε (fun j => (ξ z j : ℂ)) 1] := by ext j; fin_cases j <;> rfl
      have hφ_rot : ∀ i : Fin 3,
          (I.φang i (fun j => (η j : ℂ))).re =
            (I.φang (if i = 0 then 2 else if i = 1 then 0 else 1) (fun j => (ξ z j : ℂ))).re + 2 * Real.pi / 3 -
            (if i = 0 then 2 * Real.pi else 0) := by
        have hD := B.φ_D6 (eval3 g ε (fun j => (ξ z j : ℂ))) (hEv_maps _ hξc)
        have hDη := B.φ_D6 (eval3 g ε (fun j => (η j : ℂ))) (hEv_maps _ hηc)
        intro i; rw [hI_φang]; dsimp only
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · have h := hD.2.2; rw [← hEv_rot] at h
          have hr := congrArg Complex.re h; simp only [Complex.add_re, Complex.ofReal_re] at hr; simp only [↓reduceIte]; linarith
        · have h := hDη.2.1
          have hv : (![eval3 g ε (fun j => (η j : ℂ)) 1, eval3 g ε (fun j => (η j : ℂ)) 2,
              eval3 g ε (fun j => (η j : ℂ)) 0] : Fin 3 → ℂ) = eval3 g ε (fun j => (ξ z j : ℂ)) := by
            ext k; fin_cases k <;> rfl
          rw [hv] at h
          have hr := congrArg Complex.re h; simp only [Complex.add_re, Complex.ofReal_re] at hr; norm_num; linarith
        · have h1 := hDη.2.2
          have h2 := hD.2.1
          have hv : (![eval3 g ε (fun j => (η j : ℂ)) 2, eval3 g ε (fun j => (η j : ℂ)) 0,
              eval3 g ε (fun j => (η j : ℂ)) 1] : Fin 3 → ℂ) =
              ![eval3 g ε (fun j => (ξ z j : ℂ)) 1, eval3 g ε (fun j => (ξ z j : ℂ)) 2,
                eval3 g ε (fun j => (ξ z j : ℂ)) 0] := by ext k; fin_cases k <;> rfl
          rw [hv] at h1
          have hr1 := congrArg Complex.re h1; have hr2 := congrArg Complex.re h2
          simp only [Complex.add_re, Complex.ofReal_re] at hr1 hr2; norm_num; linarith
      have hrot_trig : ∀ (w : ℂ) (α : ℝ),
          (rot120 w).re * Real.cos (α + 2 * Real.pi / 3) + (rot120 w).im * Real.sin (α + 2 * Real.pi / 3) =
            w.re * Real.cos α + w.im * Real.sin α := by
        intro w α
        have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        rw [Real.cos_add, Real.sin_add, hc, hs]
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        simp only [rot120, Complex.mul_re, Complex.mul_im]
        ring_nf; rw [hs3]; ring
      have hη_res : ∀ i, hodoRes I (rot120 z) η i = 0 := by
        intro i; unfold hodoRes
        let j : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1
        have hS_eq : I.S (fun k => (η k : ℂ)) i = I.S (fun k => (ξ z k : ℂ)) j := by
          have h := (hS_sym (fun k => (ξ z k : ℂ)) hξc j).2.1
          have hv : (![(ξ z 2 : ℂ), (ξ z 0 : ℂ), (ξ z 1 : ℂ)] : Fin 3 → ℂ) = fun k => (η k : ℂ) := by
            ext k; fin_cases k <;> rfl
          have hij : (if j = 0 then (1 : Fin 3) else if j = 1 then 2 else 0) = i := by fin_cases i <;> rfl
          rw [hv, hij] at h; exact h
        rw [hS_eq, hφ_rot i]
        have hcs : Real.cos ((I.φang j (fun k => (ξ z k : ℂ))).re + 2 * Real.pi / 3 - (if i = 0 then 2 * Real.pi else 0)) =
            Real.cos ((I.φang j (fun k => (ξ z k : ℂ))).re + 2 * Real.pi / 3) ∧
            Real.sin ((I.φang j (fun k => (ξ z k : ℂ))).re + 2 * Real.pi / 3 - (if i = 0 then 2 * Real.pi else 0)) =
            Real.sin ((I.φang j (fun k => (ξ z k : ℂ))).re + 2 * Real.pi / 3) := by
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte, Real.cos_sub_two_pi, Real.sin_sub_two_pi, and_self]
          · simp only [hi, ↓reduceIte, sub_zero, and_self]
        rw [hcs.1, hcs.2, hrot_trig]
        exact hξ_res z j
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (rot120 z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        let j : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1
        have hfl : flatProj I.φ0 (rot120 z) i = flatProj I.φ0 z j := by
          rw [hI_φ0]; unfold flatProj
          have hφj : phi0Base3 i = phi0Base3 j + 2 * Real.pi / 3 - (if i = 0 then 2 * Real.pi else 0) := by
            fin_cases i <;> simp [j, phi0Base3] <;> ring
          rw [hφj]
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; exact hrot_trig z (phi0Base3 j)
          · simp only [hi, ↓reduceIte, sub_zero]; exact hrot_trig z (phi0Base3 j)
        have hηi : η i = ξ z j := by fin_cases i <;> rfl
        rw [hfl, hηi]
        linarith [hξ_close z j, I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (rot120 z) η hη_ball hη_res).symm
    have hSy_ξ : ∀ z, ξ (reflY z) = ![ξ z 0, ξ z 2, ξ z 1] := by
      intro z
      let η : Fin 3 → ℝ := ![ξ z 0, ξ z 2, ξ z 1]
      have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
      have hηc : (fun j => (η j : ℂ)) ∈ stripD 3 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
      have hEv_Sy : eval3 g ε (fun j => (η j : ℂ)) =
          ![eval3 g ε (fun j => (ξ z j : ℂ)) 0, eval3 g ε (fun j => (ξ z j : ℂ)) 2,
            eval3 g ε (fun j => (ξ z j : ℂ)) 1] := by ext j; fin_cases j <;> rfl
      have hφ_Sy : ∀ i : Fin 3,
          (I.φang i (fun j => (η j : ℂ))).re =
            -(I.φang (if i = 0 then 0 else if i = 1 then 2 else 1) (fun j => (ξ z j : ℂ))).re +
            (if i = 0 then 0 else 2 * Real.pi) := by
        let R := eval3 g ε (fun j => (ξ z j : ℂ))
        let Rη := eval3 g ε (fun j => (η j : ℂ))
        have hD := B.φ_D6 R (hEv_maps _ hξc)
        have hDη := B.φ_D6 Rη (hEv_maps _ hηc)
        intro i; rw [hI_φang]; dsimp only
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · have h := hD.1; rw [← hEv_Sy] at h
          have hr := congrArg Complex.re h; simp only [Complex.neg_re] at hr; simp only [↓reduceIte]; linarith
        · have h1 := hDη.2.1
          have h2 := hD.2.2
          have h3 := B.φ_D6 ![R 2, R 0, R 1] (fun k => by fin_cases k <;> dsimp; exact hEv_maps _ hξc 2; exact hEv_maps _ hξc 0; exact hEv_maps _ hξc 1)
          have hv : (![Rη 1, Rη 2, Rη 0] : Fin 3 → ℂ) = ![R 2, R 1, R 0] := by ext k; fin_cases k <;> rfl
          have hv2 : (![R 2, R 1, R 0] : Fin 3 → ℂ) = ![(![R 2, R 0, R 1] : Fin 3 → ℂ) 0, (![R 2, R 0, R 1] : Fin 3 → ℂ) 2, (![R 2, R 0, R 1] : Fin 3 → ℂ) 1] := by ext k; fin_cases k <;> rfl
          rw [hv, hv2, h3.1] at h1
          have hr1 := congrArg Complex.re h1; have hr2 := congrArg Complex.re h2
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hr1 hr2; norm_num; linarith
        · have h1 := hDη.2.2
          have h2 := hD.2.1
          have h3 := B.φ_D6 ![R 1, R 2, R 0] (fun k => by fin_cases k <;> dsimp; exact hEv_maps _ hξc 1; exact hEv_maps _ hξc 2; exact hEv_maps _ hξc 0)
          have hv : (![Rη 2, Rη 0, Rη 1] : Fin 3 → ℂ) = ![R 1, R 0, R 2] := by ext k; fin_cases k <;> rfl
          have hv2 : (![R 1, R 0, R 2] : Fin 3 → ℂ) = ![(![R 1, R 2, R 0] : Fin 3 → ℂ) 0, (![R 1, R 2, R 0] : Fin 3 → ℂ) 2, (![R 1, R 2, R 0] : Fin 3 → ℂ) 1] := by ext k; fin_cases k <;> rfl
          rw [hv, hv2, h3.1] at h1
          have hr1 := congrArg Complex.re h1; have hr2 := congrArg Complex.re h2
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hr1 hr2; norm_num; linarith
      have hη_res : ∀ i, hodoRes I (reflY z) η i = 0 := by
        intro i; unfold hodoRes
        let j : Fin 3 := if i = 0 then 0 else if i = 1 then 2 else 1
        have hS_eq : I.S (fun k => (η k : ℂ)) i = I.S (fun k => (ξ z k : ℂ)) j := by
          have h := (hS_sym (fun k => (ξ z k : ℂ)) hξc j).2.2
          have hv : (![(ξ z 0 : ℂ), (ξ z 2 : ℂ), (ξ z 1 : ℂ)] : Fin 3 → ℂ) = fun k => (η k : ℂ) := by
            ext k; fin_cases k <;> rfl
          have hij : (if j = 0 then (0 : Fin 3) else if j = 1 then 2 else 1) = i := by fin_cases i <;> rfl
          rw [hv, hij] at h; exact h
        rw [hS_eq, hφ_Sy i]
        have hcs : Real.cos (-(I.φang j (fun k => (ξ z k : ℂ))).re + (if i = 0 then 0 else 2 * Real.pi)) =
            Real.cos (I.φang j (fun k => (ξ z k : ℂ))).re ∧
            Real.sin (-(I.φang j (fun k => (ξ z k : ℂ))).re + (if i = 0 then 0 else 2 * Real.pi)) =
            -Real.sin (I.φang j (fun k => (ξ z k : ℂ))).re := by
          by_cases hi : i = 0
          · simp [hi, Real.cos_neg, Real.sin_neg]
          · simp [hi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]
        rw [hcs.1, hcs.2]
        have hre : (reflY z).re = z.re := by simp [reflY]
        have him : (reflY z).im = -z.im := by simp [reflY]
        rw [hre, him]; have hr0 := hξ_res z j; unfold hodoRes at hr0; linarith
      have hη_ball : η ∈ Metric.closedBall (flatProj I.φ0 (reflY z)) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
        let j : Fin 3 := if i = 0 then 0 else if i = 1 then 2 else 1
        have hfl : flatProj I.φ0 (reflY z) i = flatProj I.φ0 z j := by
          rw [hI_φ0]; unfold flatProj
          have hre : (reflY z).re = z.re := by simp [reflY]
          have him : (reflY z).im = -z.im := by simp [reflY]
          rw [hre, him]
          have hφj : phi0Base3 i = -phi0Base3 j + (if i = 0 then 0 else 2 * Real.pi) := by
            fin_cases i <;> simp [j, phi0Base3] <;> ring
          rw [hφj]
          by_cases hi : i = 0 <;> simp [hi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]
        have hηi : η i = ξ z j := by fin_cases i <;> rfl
        rw [hfl, hηi]
        linarith [hξ_close z j, I.hη0_lt, Real.pi_pos]
      exact (hξ_uniq (reflY z) η hη_ball hη_res).symm
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
    · dsimp only [Λfun]; rw [hrot_ξ z]
      let σ : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
      have hcomp : eval3 g ε (fun j => ((![ξ z 2, ξ z 0, ξ z 1] : Fin 3 → ℝ) j : ℂ)) =
          (eval3 g ε (fun j => (ξ z j : ℂ))) ∘ σ := by ext k; fin_cases k <;> rfl
      rw [hcomp, B.Λ_S3 σ _ (hEv_maps _ (fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp))]
    · dsimp only [Λfun]; rw [hSy_ξ z]
      let σ : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
      have hcomp : eval3 g ε (fun j => ((![ξ z 0, ξ z 2, ξ z 1] : Fin 3 → ℝ) j : ℂ)) =
          (eval3 g ε (fun j => (ξ z j : ℂ))) ∘ σ := by ext k; fin_cases k <;> rfl
      rw [hcomp, B.Λ_S3 σ _ (hEv_maps _ (fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp))]
    · have href : reflX z = -reflY z := by apply Complex.ext <;> simp [reflX, reflY]
      rw [href, hΛ_neg]
      dsimp only [Λfun]; rw [hSy_ξ z]
      let σ : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
      have hcomp : eval3 g ε (fun j => ((![ξ z 0, ξ z 2, ξ z 1] : Fin 3 → ℝ) j : ℂ)) =
          (eval3 g ε (fun j => (ξ z j : ℂ))) ∘ σ := by ext k; fin_cases k <;> rfl
      rw [hcomp, B.Λ_S3 σ _ (hEv_maps _ (fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp))]
  -- Critical-angle and Riemann-invariant identities at every `z`
  have hgn_eq : ∀ z t, evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      (g3Profile (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ))))
                 (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re := by
    intro z t
    rw [(cubic_evalHomogMom_eq ufun vfun).2.2 z t]
    have hre := B.real_eqs _ (hRz z).2
    have hu_c : B.uNF (eval3 g ε (fun j => (ξ z j : ℂ))) = (ufun z : ℂ) :=
      Complex.ext rfl (by dsimp only [ufun]; rw [(hRz z).1]; exact hre.1)
    have hv_c : B.vNF (eval3 g ε (fun j => (ξ z j : ℂ))) = (vfun z : ℂ) :=
      Complex.ext rfl (by dsimp only [vfun]; rw [(hRz z).1]; exact hre.2.1)
    rw [hu_c, hv_c]; unfold g3Profile
    have hs3 : (Complex.sin (3 * (t : ℂ))).re = Real.sin (3 * t) := by
      rw [show (3 : ℂ) * (t : ℂ) = ((3 * t : ℝ) : ℂ) by push_cast; ring, Complex.sin_ofReal_re]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, hs3]
  have hcrit_unit : ∀ z i,
      deriv (fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0 ∧
      deriv (deriv (fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0 ∧
      (if i = 0 then (1 : ℝ) else -1) * (Real.sqrt (Λfun z)) ^ 3 *
        evalHomogMom 3 cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) = 1 + ε * (g (ξ z i)).re := by
    intro z i
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have h2cl : eval3 g ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
    have hre := B.real_eqs _ (hRz z).2
    have hθ_c : B.θNF i (eval3 g ε (fun j => (ξ z j : ℂ))) = (θ i z : ℂ) :=
      Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.1 i).1)
    have hcrit_c := B.crit _ h2cl i
    rw [hθ_c] at hcrit_c
    have hcrit_r : deriv (fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0 := by
      rw [show (fun t : ℝ => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩)) =
          fun t : ℝ => (g3Profile (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ))))
            (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re from funext (hgn_eq z)]
      have hdiff_c : DifferentiableAt ℂ (g3Profile (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ))))
          (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ))))) (θ i z : ℂ) := by
        unfold g3Profile
        exact (((differentiableAt_const _).mul Complex.differentiableAt_cos).add
          ((differentiableAt_const _).mul Complex.differentiableAt_sin)).sub
          (Complex.differentiableAt_sin.comp _ ((differentiableAt_const _).mul differentiableAt_id))
      have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ i z)
        ((hdiff_c.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (θ i z) Complex.ofRealCLM.hasDerivAt)
      have hcd : deriv (fun t : ℝ => (g3Profile (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ))))
          (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))) (t : ℂ)).re) (θ i z) =
          (deriv (g3Profile (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ))))
            (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ))))) (θ i z : ℂ)).re := by
        simpa [Function.comp_def, smul_eq_mul] using hc.deriv
      rw [hcd, hcrit_c, Complex.zero_re]
    have hnondeg_r : deriv (deriv (fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0 := by
      let R : Fin 3 → ℝ := fun j => 1 + ε * (g (ξ z j)).re
      have hR_open : R ∈ realPolydisk (fun _ => 1) (2 * B.δ1) := fun j => by
        have h := hEv_maps _ hξc j; rw [(hRz z).1] at h
        have h1 : |R j - 1| ≤ B.δ1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
        linarith [B.hδ1_pos]
      have hnd := B.g3_second_deriv_ne i R hR_open
      dsimp only at hnd
      have hreR := B.real_eqs R (hRz z).2
      have hfn : tsarevNormalG 3 Complex.I ⟨(B.vNF (fun j => (R j : ℂ))).re, -(B.uNF (fun j => (R j : ℂ))).re⟩ 0 =
          fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) := by
        funext t
        rw [hgn_eq z t, (hRz z).1]
        have hu_c : B.uNF (fun j => (R j : ℂ)) = ((B.uNF (fun j => (R j : ℂ))).re : ℂ) :=
          Complex.ext rfl (by simp [hreR.1])
        have hv_c : B.vNF (fun j => (R j : ℂ)) = ((B.vNF (fun j => (R j : ℂ))).re : ℂ) :=
          Complex.ext rfl (by simp [hreR.2.1])
        rw [hu_c, hv_c]
        unfold tsarevNormalG tsarevNormalF g3Profile
        have hpow3 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 3 = ⟨Real.cos (3 * t), Real.sin (3 * t)⟩ := by
          have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I]; apply Complex.ext
            · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
            · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
          rw [hu, ← Complex.exp_nat_mul, show (3 : ℕ) * ((t : ℂ) * Complex.I) = ((3 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
          · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
        have hc2 := Real.cos_sq_add_sin_sq t
        have hs3 : (Complex.sin (3 * (t : ℂ))).re = Real.sin (3 * t) := by
          rw [show (3 : ℂ) * (t : ℂ) = ((3 * t : ℝ) : ℂ) by push_cast; ring, Complex.sin_ofReal_re]
        rw [hpow3]
        simp only [show ¬(4 ≤ 3) by omega, ↓reduceIte, add_zero, Complex.mul_re, Complex.add_re, Complex.sub_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re, hs3, zero_mul, sub_zero, one_mul, zero_sub, hc2]
        ring
      rw [hfn] at hnd
      have hθ_eq : (B.θNF i (fun j => (R j : ℂ))).re = θ i z := by dsimp only [θ]; rw [(hRz z).1]
      rwa [hθ_eq] at hnd
    have hval_r : (if i = 0 then (1 : ℝ) else -1) * (Real.sqrt (Λfun z)) ^ 3 *
        evalHomogMom 3 cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) = 1 + ε * (g (ξ z i)).re := by
      have hpow : (Real.sqrt (Λfun z)) ^ 3 = (Λfun z) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hΛ_pos z).le]; norm_num
      rw [hpow, hgn_eq z (θ i z), ← hθ_c]
      dsimp only [Λfun]; rw [(hRz z).1]
      fin_cases i
      · simpa using hre.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.1
      · simpa using hre.2.2.2.2.2.2.2
    exact ⟨hcrit_r, hnondeg_r, hval_r⟩
  -- Profile-binding at `E = 1 / 2` (`(√Λ * exp(i t))`)
  have hbind : ∀ z i,
      let g3z : ℝ → ℝ := fun t => evalHomogMom 3 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if i = 0 then 1 else -1
      deriv g3z (θ i z) = 0 ∧ sgn * g3z (θ i z) = 1 + ε * (g (ξ z i)).re := by
    intro z i
    have hfact : ∀ t : ℝ, evalHomogMom 3 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        (Real.sqrt (Λfun z)) ^ 3 * evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) := fun t => by
      have hexp : Complex.exp ((t : ℂ) * Complex.I) = ⟨Real.cos t, Real.sin t⟩ := by
        rw [Complex.exp_mul_I]; apply Complex.ext <;>
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      rw [hexp]
      simp only [evalHomogMom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_pow]
      have hpow : (Real.sqrt (Λfun z)) ^ (3 - (j : ℕ)) * (Real.sqrt (Λfun z)) ^ (j : ℕ) = (Real.sqrt (Λfun z)) ^ 3 := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
      linear_combination cF j z * Real.cos t ^ (j : ℕ) * Real.sin t ^ (3 - (j : ℕ)) * hpow
    refine ⟨?_, ?_⟩
    · rw [show (fun t : ℝ => evalHomogMom 3 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          fun t : ℝ => (Real.sqrt (Λfun z)) ^ 3 * evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext hfact,
        deriv_const_mul_field, (hcrit_unit z i).1, mul_zero]
    · dsimp only; rw [hfact (θ i z), ← mul_assoc]; exact (hcrit_unit z i).2.2
  -- First integral `{H, F} = 0` via `lemma_2_1_riemann_invariant_equiv_proved` + `(RIn)`!
  have hfirstInt : IsFirstIntegral Λfun (evalHomogMom 3 cF) := by
    have hΛ_c1 : ContDiff ℝ 1 Λfun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    have hQ_c1 : ∀ j : Fin 2, ContDiff ℝ 1 ((![ufun, vfun] : Fin 2 → ℂ → ℝ) j) := fun j => by
      fin_cases j
      · exact contDiff_iff_contDiffAt.mpr fun z => (hu_an z (Set.mem_univ _)).contDiffAt
      · exact contDiff_iff_contDiffAt.mpr fun z => (hv_an z (Set.mem_univ _)).contDiffAt
    have hQ_per : ∀ j : Fin 2, IsLatticePeriodic GammaHex ((![ufun, vfun] : Fin 2 → ℂ → ℝ) j) := fun j => by
      fin_cases j; exact hu_per; exact hv_per
    have hgn_riem : ∀ z t, riemannGn 3 ![1, 0, -3, 0] ![ufun, vfun] z t =
        evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) := fun z t => by
      have h := (cubic_evalHomogMom_eq ufun vfun).1 (z, ⟨Real.cos t, Real.sin t⟩)
      rw [h]; unfold riemannFn riemannGn; simp [Real.cos_sq_add_sin_sq]
    have hθ_dist : ∀ i j : Fin 3, i ≠ j → ∀ z, Real.sin (θ j z - θ i z) ≠ 0 := by
      intro i j hij z hz
      have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 3 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
      have h2open : eval3 g ε (fun m => (ξ z m : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun m => (hEv_maps _ hξc m).trans_lt (by linarith [B.hδ1_pos])
      have hne := B.sin_θ_ne i j hij _ h2open
      have hre := B.real_eqs _ (hRz z).2
      have hi_c : B.θNF i (eval3 g ε (fun m => (ξ z m : ℂ))) = (θ i z : ℂ) :=
        Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.1 i).1)
      have hj_c : B.θNF j (eval3 g ε (fun m => (ξ z m : ℂ))) = (θ j z : ℂ) :=
        Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.1 j).1)
      rw [hi_c, hj_c, ← Complex.ofReal_sub, ← Complex.ofReal_sin, hz, Complex.ofReal_zero] at hne
      exact hne rfl
    have hL21 := (lemma_2_1_riemann_invariant_equiv_proved (by omega : 2 ≤ 3) GammaHex Λfun hΛ_c1 hΛ_per hΛ_pos
      ![1, 0, -3, 0] ![ufun, vfun] hQ_c1 hQ_per θ
      (fun i => continuous_iff_continuousAt.mpr fun z => (hθ_an i z (Set.mem_univ _)).continuousAt)
      (fun i z m k => ⟨0, by simpa [Complex.real_smul] using hθ_per i z m k⟩)
      (fun i z => by
        rw [show riemannGn 3 ![1, 0, -3, 0] ![ufun, vfun] z =
          fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext (hgn_riem z)]
        exact (hcrit_unit z i).1)
      (fun i z => by
        rw [show riemannGn 3 ![1, 0, -3, 0] ![ufun, vfun] z =
          fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) from funext (hgn_riem z)]
        exact (hcrit_unit z i).2.1)
      hθ_dist).2.2
    intro z p
    rw [show evalHomogMom 3 cF = riemannFn 3 ![1, 0, -3, 0] ![ufun, vfun] from funext (cubic_evalHomogMom_eq ufun vfun).1]
    refine (hL21 z).mpr (fun i => ?_) p
    -- `r i z = sgn_i * (1 + ε (g (ξ z i)).re)` and `(cos θ_i, sin θ_i) = ± (sin φ_i, -cos φ_i)`!
    let sgn : ℝ := if i = 0 then 1 else -1
    have hri_eq : (fun w => Λfun w ^ (((3 : ℕ) : ℝ) / 2) * riemannGn 3 ![1, 0, -3, 0] ![ufun, vfun] w (θ i w)) =
        fun w => sgn * (1 + ε * (g (ξ w i)).re) := by
      funext w
      rw [hgn_riem w (θ i w)]
      have hpow : (Real.sqrt (Λfun w)) ^ 3 = (Λfun w) ^ (((3 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hΛ_pos w).le]; norm_num
      have hv := (hcrit_unit w i).2.2
      rw [hpow] at hv
      have hsq : sgn * sgn = 1 := by fin_cases i <;> simp [sgn]
      have hm := congrArg (fun x => sgn * x) hv
      dsimp only [sgn] at hm hsq ⊢
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul] at hm
      exact hm
    dsimp only; rw [hri_eq]
    -- Chain rule on `w ↦ sgn * (1 + ε * (g (ξ w i)).re)`
    have hξi_at : DifferentiableAt ℝ (fun w => ξ w i) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _ |>.comp (hξ_an z (Set.mem_univ _))).differentiableAt
    have hg_at : DifferentiableAt ℝ (fun t : ℝ => sgn * (1 + ε * (g (t : ℂ)).re)) (ξ z i) := by
      have h1 : DifferentiableAt ℂ g (ξ z i : ℂ) :=
        g.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((ξ z i : ℂ)).im| < 1; simp))
      have h2 := Complex.reCLM.differentiableAt.comp (ξ z i) ((h1.restrictScalars ℝ).comp (ξ z i) Complex.ofRealCLM.differentiableAt)
      exact (differentiableAt_const sgn).mul ((differentiableAt_const 1).add ((differentiableAt_const ε).mul h2))
    have hcx : partialX (fun w => sgn * (1 + ε * (g (ξ w i)).re)) z =
        deriv (fun t : ℝ => sgn * (1 + ε * (g (t : ℂ)).re)) (ξ z i) * partialX (fun w => ξ w i) z := by
      have hc := (hg_at.hasDerivAt.comp_hasFDerivAt z hξi_at.hasFDerivAt).fderiv
      have hv := congrArg (fun L => L 1) hc
      simpa [Function.comp_def, partialX, smul_eq_mul, mul_comm] using hv
    have hcy : partialY (fun w => sgn * (1 + ε * (g (ξ w i)).re)) z =
        deriv (fun t : ℝ => sgn * (1 + ε * (g (t : ℂ)).re)) (ξ z i) * partialY (fun w => ξ w i) z := by
      have hc := (hg_at.hasDerivAt.comp_hasFDerivAt z hξi_at.hasFDerivAt).fderiv
      have hv := congrArg (fun L => L Complex.I) hc
      simpa [Function.comp_def, partialY, smul_eq_mul, mul_comm] using hv
    rw [hcx, hcy]
    -- Relate `(cos (θ i z), sin (θ i z))` to `(sin (φ i), -cos (φ i))` via `B.φ_eq_θ`!
    have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
    have h2cl : eval3 g ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
    have hfe := B.φ_eq_θ _ h2cl
    have hRIn := hξ_RIn z i
    rw [hI_φang] at hRIn
    have htr : Real.cos (θ i z) * partialX (fun w => ξ w i) z + Real.sin (θ i z) * partialY (fun w => ξ w i) z = 0 := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · have h0 : (B.φNF 0 (eval3 g ε (fun j => (ξ z j : ℂ)))).re = θ 0 z - Real.pi / 2 := by
          have := congrArg Complex.re hfe.1; simpa [θ] using this
        have hθ0 : θ 0 z = (B.φNF 0 (eval3 g ε (fun j => (ξ z j : ℂ)))).re + Real.pi / 2 := by linarith
        rw [hθ0, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; linarith only [hRIn]
      · have h1 : (B.φNF 1 (eval3 g ε (fun j => (ξ z j : ℂ)))).re = θ 1 z + Real.pi / 2 := by
          have := congrArg Complex.re hfe.2.1; simpa [θ] using this
        have hθ1 : θ 1 z = (B.φNF 1 (eval3 g ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 := by linarith
        rw [hθ1, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
      · have h2 : (B.φNF 2 (eval3 g ε (fun j => (ξ z j : ℂ)))).re = θ 2 z + Real.pi / 2 := by
          have := congrArg Complex.re hfe.2.2; simpa [θ] using this
        have hθ2 : θ 2 z = (B.φNF 2 (eval3 g ε (fun j => (ξ z j : ℂ)))).re - Real.pi / 2 := by linarith
        rw [hθ2, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; linarith only [hRIn]
    linear_combination deriv (fun t : ℝ => sgn * (1 + ε * (g (t : ℂ)).re)) (ξ z i) * htr
  -- Functional independence on every positive energy surface
  have hfuncInd : ∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 3 cF) E := fun E hE => by
    have hΛ_c1 : ContDiff ℝ 1 Λfun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    have hQ_c1 : ∀ j : Fin 2, ContDiff ℝ 1 ((![ufun, vfun] : Fin 2 → ℂ → ℝ) j) := fun j => by
      fin_cases j
      · exact contDiff_iff_contDiffAt.mpr fun z => (hu_an z (Set.mem_univ _)).contDiffAt
      · exact contDiff_iff_contDiffAt.mpr fun z => (hv_an z (Set.mem_univ _)).contDiffAt
    have hQ_per : ∀ j : Fin 2, IsLatticePeriodic GammaHex ((![ufun, vfun] : Fin 2 → ℂ → ℝ) j) := fun j => by
      fin_cases j; exact hu_per; exact hv_per
    rw [show evalHomogMom 3 cF = fun q => (Complex.I * q.2 ^ 3).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 1 ![ufun, vfun] q from
      funext (cubic_evalHomogMom_eq ufun vfun).2.1]
    exact theorem_2_3_part4_functional_independence_proved (by omega : 3 ≤ 3) GammaHex Λfun
      hΛ_c1 hΛ_per hΛ_pos Complex.I Complex.I_ne_zero ![ufun, vfun] hQ_c1 hQ_per E hE
  -- Morse--Bott 12 critical circles whenever `g` has simple critical points at `ℤπ`
  have hMB : (∀ u : ℝ, (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
               (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 →
                deriv (deriv (fun t : ℝ => (g (t : ℂ)).re)) u ≠ 0)) →
      ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λfun (evalHomogMom 3 cF) E 12 := by
    intro hg_crit E hE
    let v_per : Fin 3 → ℂ := ![GammaHex.e1 - GammaHex.e2, GammaHex.e1, GammaHex.e2]
    let v_trans : Fin 3 → ℂ := ![GammaHex.e1, -GammaHex.e2, -GammaHex.e1]
    have hM_in : MorseBottInput 3 GammaHex Λfun cF E := {
      hn := le_rfl
      hE := hE
      hΛ_an := hΛ_an
      hΛ_pos := hΛ_pos
      hΛ_per := hΛ_per
      hcF_an := fun j => (hcF_ok j).1
      hcF_per := fun j => (hcF_ok j).2
      ξ := ξ
      hξ_an := fun i => fun z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp (hξ_an z (Set.mem_univ _))
      θ := θ
      hθ_an := hθ_an
      hθ_per := hθ_per
      s_scale := ![1, 1, 1]
      hs_pos := fun i => by fin_cases i <;> norm_num
      sgn := ![1, -1, -1]
      hsgn := fun i => by fin_cases i <;> simp
      g_prof := fun _ u => (g (u : ℂ)).re
      hg_an := fun _ u _ => by
        have h1 : AnalyticAt ℂ g (u : ℂ) :=
          g.holo.analyticAt (isOpen_stripOne.mem_nhds (by show |((u : ℂ)).im| < 1; simp))
        exact (Complex.reCLM.analyticAt _).comp (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt u))
      ε := ε
      hε := hε0
      hθ_crit := fun z i => (hcrit_unit z i).1
      hθ_nondeg := fun z i => (hcrit_unit z i).2.1
      hθ_exhaust := fun z => by
        let gz : ℝ → ℝ := fun t => evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩)
        have hgz_eq : gz = fun t => vfun z * Real.cos t + ufun z * Real.sin t - Real.sin (3 * t) :=
          funext ((cubic_evalHomogMom_eq ufun vfun).2.2 z)
        have hgz_c2 : ContDiff ℝ 2 gz := by
          rw [hgz_eq]
          exact ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)).sub
            (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
        have hgz_d1 : ∀ t, deriv gz t = -vfun z * Real.sin t + ufun z * Real.cos t - 3 * Real.cos (3 * t) := fun t => by
          rw [hgz_eq]
          have h1 := ((Real.hasDerivAt_cos t).const_mul (vfun z)).add ((Real.hasDerivAt_sin t).const_mul (ufun z))
          have h2 : HasDerivAt (fun s => Real.sin (3 * s)) (Real.cos (3 * t) * 3) t :=
            (Real.hasDerivAt_sin (3 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))
          have htot : HasDerivAt (fun s => vfun z * Real.cos s + ufun z * Real.sin s - Real.sin (3 * s))
              (vfun z * -Real.sin t + ufun z * Real.cos t - Real.cos (3 * t) * 3) t := h1.sub h2
          rw [htot.deriv]; ring
        have hgz_d2 : ∀ t, deriv (deriv gz) t = -vfun z * Real.cos t - ufun z * Real.sin t + 9 * Real.sin (3 * t) := fun t => by
          rw [show deriv gz = fun s => -vfun z * Real.sin s + ufun z * Real.cos s - 3 * Real.cos (3 * s) from funext hgz_d1]
          have h1 := ((Real.hasDerivAt_sin t).const_mul (-vfun z)).add ((Real.hasDerivAt_cos t).const_mul (ufun z))
          have h2 : HasDerivAt (fun s => 3 * Real.cos (3 * s)) (3 * (-Real.sin (3 * t) * 3)) t :=
            ((Real.hasDerivAt_cos (3 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))).const_mul 3
          have htot : HasDerivAt (fun s => -vfun z * Real.sin s + ufun z * Real.cos s - 3 * Real.cos (3 * s))
              (-vfun z * Real.cos t + ufun z * -Real.sin t - 3 * (-Real.sin (3 * t) * 3)) t := h1.sub h2
          rw [htot.deriv]; ring
        have hξc : (fun j => (ξ z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξ z j : ℂ)).im| < 1 / 2; simp
        have huv_b : |ufun z| + |vfun z| < 1 / 2 := by
          have h1 := huv_small z
          have ha : |ufun z| ≤ ‖B.uNF (eval3 g ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          have hb : |vfun z| ≤ ‖B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))‖ := Complex.abs_re_le_norm _
          linarith
        let hθ0 : Fin 3 → ℝ := ![Real.pi / 2, Real.pi / 6, 5 * Real.pi / 6]
        refine trig_crit_exhaust_of_small_pert (n := 3) (by omega) (-(Real.pi / 6)) hgz_c2
          (fun t => by
            rw [hgz_d1 t, show ((3 : ℕ) : ℝ) * (t - -(Real.pi / 6)) = 3 * t + Real.pi / 2 by push_cast; ring,
              Real.sin_add_pi_div_two]
            have heq : -vfun z * Real.sin t + ufun z * Real.cos t - 3 * Real.cos (3 * t) - -((3 : ℕ) : ℝ) * Real.cos (3 * t) =
                -vfun z * Real.sin t + ufun z * Real.cos t := by push_cast; ring
            rw [heq]
            have h1 := abs_add_le (-vfun z * Real.sin t) (ufun z * Real.cos t)
            rw [abs_mul, abs_neg, abs_mul] at h1
            have ha := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg (vfun z))
            have hb := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg (ufun z))
            push_cast; linarith)
          (fun t => by
            rw [hgz_d2 t, show ((3 : ℕ) : ℝ) * (t - -(Real.pi / 6)) = 3 * t + Real.pi / 2 by push_cast; ring,
              Real.cos_add_pi_div_two]
            have heq : -vfun z * Real.cos t - ufun z * Real.sin t + 9 * Real.sin (3 * t) -
                -(((3 : ℕ) : ℝ) ^ 2) * -Real.sin (3 * t) = -vfun z * Real.cos t - ufun z * Real.sin t := by push_cast; ring
            rw [heq]
            have h1 := abs_sub (-vfun z * Real.cos t) (ufun z * Real.sin t)
            rw [abs_mul, abs_neg, abs_mul] at h1
            have ha := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg (vfun z))
            have hb := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg (ufun z))
            push_cast; linarith)
          (fun i => θ i z) hθ0
          (fun i => by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
              simp only [hθ0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons]
            · exact ⟨2, by push_cast; ring⟩
            · exact ⟨1, by push_cast; ring⟩
            · exact ⟨3, by push_cast; ring⟩)
          (fun k => by
            have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
            rcases hmod with h0 | h1 | h2
            · refine ⟨2, k / 3 - 1, ?_⟩
              have hk : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 3 * (k / 3))
              simp only [hθ0, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [hk]; push_cast; ring
            · refine ⟨1, k / 3, ?_⟩
              have hk : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : k = 3 * (k / 3) + 1)
              simp only [hθ0, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hk]; push_cast; ring
            · refine ⟨0, k / 3, ?_⟩
              have hk : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) + 2 := by exact_mod_cast (by omega : k = 3 * (k / 3) + 2)
              simp only [hθ0, Matrix.cons_val_zero]; rw [hk]; push_cast; ring)
          (fun i => by
            have h2cl : eval3 g ε (fun j => (ξ z j : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
              fun j => (hEv_maps _ hξc j).trans (by linarith [B.hδ1_pos])
            have hfe := B.φ_eq_θ _ h2cl
            have hcl := (Complex.abs_re_le_norm _).trans_lt (hφ_lt_12 i _ (hEv_maps _ hξc))
            have hre_diff : |θ i z - hθ0 i| = |(B.φNF i (eval3 g ε (fun j => (ξ z j : ℂ))) - (phi0Base3 i : ℂ)).re| := by
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
              · have h := congrArg Complex.re hfe.1; simp only [Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base3, Matrix.cons_val_zero] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.1; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base3, Matrix.cons_val_one, Matrix.cons_val_zero] at *; congr 1; linarith
              · have h := congrArg Complex.re hfe.2.2; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h ⊢
                simp only [θ, hθ0, phi0Base3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at *; congr 1; linarith
            rw [hre_diff]; push_cast; linarith)
          (fun i => (hcrit_unit z i).1)
          (fun t m => by
            rw [hgz_d1 (t + (m : ℝ) * Real.pi), hgz_d1 t,
              show 3 * (t + (m : ℝ) * Real.pi) = 3 * t + ((3 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
              Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi]
            have hpow3 : (-1 : ℝ) ^ (3 * m) = (-1 : ℝ) ^ m := by
              rw [show (3 * m : ℤ) = 2 * m + m by ring, zpow_add₀ (by norm_num),
                zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
            rw [hpow3]
            have heq : -vfun z * ((-1 : ℝ) ^ m * Real.sin t) + ufun z * ((-1 : ℝ) ^ m * Real.cos t) -
                3 * ((-1 : ℝ) ^ m * Real.cos (3 * t)) =
                (-1 : ℝ) ^ m * (-vfun z * Real.sin t + ufun z * Real.cos t - 3 * Real.cos (3 * t)) := by ring
            rw [heq, mul_eq_zero]
            exact ⟨fun h => h.resolve_left (zpow_ne_zero m (by norm_num)), fun h => Or.inr h⟩)
      hθ_sep := fun z i j hij k h => by
        have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 3 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
        have h2open : eval3 g ε (fun m => (ξ z m : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * B.δ1) :=
          fun m => (hEv_maps _ hξc m).trans_lt (by linarith [B.hδ1_pos])
        have hne := B.sin_θ_ne j i hij.symm _ h2open
        have hre := B.real_eqs _ (hRz z).2
        have hi_c : B.θNF i (eval3 g ε (fun m => (ξ z m : ℂ))) = (θ i z : ℂ) :=
          Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.1 i).1)
        have hj_c : B.θNF j (eval3 g ε (fun m => (ξ z m : ℂ))) = (θ j z : ℂ) :=
          Complex.ext rfl (by dsimp only [θ]; rw [(hRz z).1]; exact (hre.2.2.2.2.1 j).1)
        rw [hi_c, hj_c, ← Complex.ofReal_sub, ← Complex.ofReal_sin, h,
          show θ j z + (k : ℝ) * Real.pi - θ j z = (k : ℝ) * Real.pi by ring,
          Real.sin_int_mul_pi, Complex.ofReal_zero] at hne
        exact hne rfl
      hR_val := fun z i => by
        have hv := (hcrit_unit z i).2.2
        fin_cases i <;> simpa using hv
      hg_crit := fun _ => hg_crit
      v_per := v_per
      v_trans := v_trans
      hv_basis_mem := fun i => by
        fin_cases i <;> dsimp [v_per, v_trans]
        · exact ⟨⟨1, -1, by simp [sub_eq_add_neg]⟩, ⟨1, 0, by simp⟩⟩
        · exact ⟨⟨1, 0, by simp⟩, ⟨0, -1, by simp⟩⟩
        · exact ⟨⟨0, 1, by simp⟩, ⟨-1, 0, by simp⟩⟩
      hv_basis_iff := fun i γ => by
        constructor
        · rintro ⟨m, k, rfl⟩; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> dsimp [v_per, v_trans]
          · exact ⟨-k, m + k, by push_cast; ring⟩
          · exact ⟨m, -k, by push_cast; ring⟩
          · exact ⟨k, -m, by push_cast; ring⟩
        · rintro ⟨p, q, rfl⟩; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> dsimp [v_per, v_trans]
          · exact ⟨p + q, -p, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨p, -q, by simp only [Complex.real_smul]; push_cast; ring⟩
          · exact ⟨-q, p, by simp only [Complex.real_smul]; push_cast; ring⟩
      hv_linind := fun i a b h => by
        have hΓ_li : ∀ x y : ℝ, x • GammaHex.e1 + y • GammaHex.e2 = 0 → x = 0 ∧ y = 0 := fun x y hxy => by
          have hre := congrArg Complex.re hxy; have him := congrArg Complex.im hxy
          simp only [GammaHex, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at hre him
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          have htb : 2 * Real.pi / Real.sqrt 3 ≠ 0 := div_ne_zero hpi (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h1 : x + y = 0 := (mul_eq_zero.mp (by linear_combination hre : (x + y) * (2 * Real.pi) = 0)).resolve_right hpi
          have h2 : x - y = 0 := (mul_eq_zero.mp (by linear_combination him : (x - y) * (2 * Real.pi / Real.sqrt 3) = 0)).resolve_right htb
          exact ⟨by linarith, by linarith⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> dsimp [v_per, v_trans] at h
        · have h1 := hΓ_li (a + b) (-a) (by simp only [Complex.real_smul]; push_cast; linear_combination h)
          exact ⟨by linarith, by linarith⟩
        · have h1 := hΓ_li a (-b) (by simp only [Complex.real_smul]; push_cast; linear_combination h)
          exact ⟨h1.1, by linarith [h1.2]⟩
        · have h1 := hΓ_li (-b) a (by simp only [Complex.real_smul]; push_cast; linear_combination h)
          exact ⟨h1.2, by linarith [h1.1]⟩
      hv_per_eq := fun i z => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          simp only [v_per, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul]
        · have h1 := hξ_eq1 (z - GammaHex.e2)
          have h2 := hξ_eq2 (z - GammaHex.e2)
          rw [sub_add_cancel] at h2
          have h10 := congrFun h1 0; have h20 := congrFun h2 0
          rw [hI_τ1] at h10; rw [hI_τ2] at h20
          have heq : z + (GammaHex.e1 - GammaHex.e2) = (z - GammaHex.e2) + GammaHex.e1 := by abel
          rw [heq, h10]; simp only [Matrix.cons_val_zero] at h20 ⊢; linarith
        · have h1 := congrFun (hξ_eq1 z) 1; rw [hI_τ1] at h1; simpa using h1
        · have h2 := congrFun (hξ_eq2 z) 2; rw [hI_τ2] at h2; simpa using h2
      hv_trans_eq := fun i z => by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          simp only [v_trans, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_mul]
        · have h1 := congrFun (hξ_eq1 z) 0; rw [hI_τ1] at h1; simpa using h1
        · have h2 := congrFun (hξ_eq2 (z - GammaHex.e2)) 1
          rw [sub_add_cancel, hI_τ2] at h2
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2
          rw [show z + -GammaHex.e2 = z - GammaHex.e2 by abel]; linarith
        · have h1 := congrFun (hξ_eq1 (z - GammaHex.e1)) 2
          rw [sub_add_cancel, hI_τ1] at h1
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
          rw [show z + -GammaHex.e1 = z - GammaHex.e1 by abel]; linarith
      hv_trans_pos := fun i z => by
        have hsc : (![(1 : ℝ), 1, 1] : Fin 3 → ℝ) i = 1 := by fin_cases i <;> rfl
        simp only [hsc, one_mul]
        obtain ⟨d_i, hd_bd, hd_eq⟩ := hξ_diag z i (v_trans i)
        have hdot0 : (v_trans i).re * Real.cos (phi0Base3 i) + (v_trans i).im * Real.sin (phi0Base3 i) = 2 * Real.pi := by
          have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
            simp only [v_trans, phi0Base3, GammaHex, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.neg_re, Complex.neg_im,
              Real.cos_zero, Real.sin_zero]
          · ring
          · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
              Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
          · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
              Real.cos_pi_div_three, Real.sin_pi_div_three]; field_simp [hs3_ne]; ring
        have hφ_c : |(I.φang i (fun m => (ξ z m : ℂ))).re - phi0Base3 i| < Real.pi / 12 := by
          rw [hI_φang]; dsimp only
          have hξc : (fun m => (ξ z m : ℂ)) ∈ stripD 3 := fun m => by show |((ξ z m : ℂ)).im| < 1 / 2; simp
          exact (Complex.abs_re_le_norm _).trans_lt (hφ_lt_12 i _ (hEv_maps _ hξc))
        have hre_le : |(v_trans i).re| ≤ 2 * Real.pi := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
            simp [v_trans, GammaHex, abs_of_pos Real.pi_pos]
        have him_le : |(v_trans i).im| ≤ 2 * Real.pi := by
          have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hdiv : 2 * Real.pi / Real.sqrt 3 ≤ 2 * Real.pi := div_le_self (by positivity) hs3_ge
          have hpos_d : 0 < 2 * Real.pi / Real.sqrt 3 := div_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num))
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
            simp [v_trans, GammaHex, abs_of_pos hpos_d, hdiv]
        have hcos_d : |Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base3 i)| ≤ Real.pi / 12 :=
          le_trans (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (I.φang i (fun m => (ξ z m : ℂ))).re (phi0Base3 i)) hφ_c.le
        have hsin_d : |Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base3 i)| ≤ Real.pi / 12 :=
          le_trans (by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (I.φang i (fun m => (ξ z m : ℂ))).re (phi0Base3 i)) hφ_c.le
        have hdiff_dot : |(v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
            (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - 2 * Real.pi| ≤ 4 * Real.pi * (Real.pi / 12) := by
          rw [← hdot0, show (v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
              (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re -
              ((v_trans i).re * Real.cos (phi0Base3 i) + (v_trans i).im * Real.sin (phi0Base3 i)) =
              (v_trans i).re * (Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base3 i)) +
              (v_trans i).im * (Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base3 i)) by ring]
          have h1 := abs_add_le ((v_trans i).re * (Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re - Real.cos (phi0Base3 i)))
            ((v_trans i).im * (Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re - Real.sin (phi0Base3 i)))
          rw [abs_mul, abs_mul] at h1
          have ha := mul_le_mul hre_le hcos_d (abs_nonneg _) (by positivity)
          have hb := mul_le_mul him_le hsin_d (abs_nonneg _) (by positivity)
          linarith
        have hdot_pos : 0 < (v_trans i).re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
            (v_trans i).im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re := by
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          nlinarith [(abs_le.mp hdiff_dot).1, Real.pi_pos]
        have hd_neg : d_i ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hd_bd).2]
        nlinarith only [hd_eq, hdot_pos, hd_neg]
    }
    exact morse_bott_4n_critical_circles hM_in
  exact ⟨hΛ_an, hΛ_gt, hΛ_per, hD6, hcF_ok, fun i => ⟨hθ_an i, hθ_per i⟩, hbind, hfirstInt, hfuncInd, hMB⟩

set_option maxHeartbeats 1600000 in
/-- Uniform-in-`M` cubic (`n = 3`) counterexample & Lipschitz stability engine. -/
theorem cubic_uniform_construction (B : Psi3BaseData) {M : ℝ} (hM : 0 < M) :
    ∃ (εM C_Λ K_E : ℝ) (_ : 0 < εM) (_ : 0 ≤ C_Λ) (_ : 0 ≤ K_E)
      (Λof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, ConformalFactor GammaHex)
      (cFof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, Fin 4 → ℂ → ℝ)
      (ξof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, ℂ → Fin 3 → ℝ)
      (θof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, Fin 3 → ℂ → ℝ),
      (∀ (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
        let Λ := Λof g hgM ε hε
        let cF := cFof g hgM ε hε
        let ξ := ξof g hgM ε hε
        let θ := θof g hgM ε hε
        let F := evalHomogMom 3 cF
        AnalyticOnNhd ℝ Λ Set.univ ∧
        IsD6Invariant Λ.toFun ∧
        (∀ z, 1 / 2 ≤ Λ z) ∧
        (∀ z, |Λ z - 1| ≤ C_Λ * ε) ∧
        (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
        (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) ∧
        (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaHex (θ i)) ∧
        (∀ z, ξ (z + GammaHex.e1) = ![ξ z 0 + 2 * Real.pi, ξ z 1, ξ z 2 - 2 * Real.pi]) ∧
        (∀ z, ξ (z + GammaHex.e2) = ![ξ z 0 + 2 * Real.pi, ξ z 1 - 2 * Real.pi, ξ z 2]) ∧
        (∀ z, |ξ z 0 - z.re| < Real.pi / 2 ∧
              |ξ z 1 - (-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
              |ξ z 2 - (-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2) ∧
        (∀ z i,
          let g3z : ℝ → ℝ := fun t => F (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          let sgn : ℝ := if i = 0 then 1 else -1
          deriv g3z (θ i z) = 0 ∧ sgn * g3z (θ i z) = 1 + ε * (g (ξ z i)).re) ∧
        IsFirstIntegral Λ F ∧
        (∀ E > 0, FunctionallyIndependentOnEnergy Λ F E) ∧
        (∀ z, |Λ z - (1 + (2 / 9 : ℝ) * ε * ((g (z.re : ℂ)).re +
          (g ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
          (g ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re))| ≤ K_E * ε ^ 2) ∧
        ((∀ u : ℝ, (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                   (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 →
                    deriv (deriv (fun t : ℝ => (g (t : ℂ)).re)) u ≠ 0)) →
          ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λ F E 12)) ∧
      (∀ (g₁ g₂ : AdmissibleProfile)
         (hg₁ : ∀ z ∈ stripOne, ‖g₁ z‖ ≤ M) (hg₂ : ∀ z ∈ stripOne, ‖g₂ z‖ ≤ M)
         (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM) (Δg : ℝ), 0 ≤ Δg →
         (∀ z ∈ stripOne, ‖g₁ z - g₂ z‖ ≤ Δg) →
         (∀ z, |Λof g₁ hg₁ ε hε z - Λof g₂ hg₂ ε hε z| ≤ K_E * ε * Δg) ∧
         (∀ z,
           let lin (g : AdmissibleProfile) : ℝ :=
             1 + (2 / 9 : ℝ) * ε * ((g (z.re : ℂ)).re +
               (g ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
               (g ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
           |(Λof g₁ hg₁ ε hε z - lin g₁) - (Λof g₂ hg₂ ε hε z - lin g₂)| ≤ K_E * ε ^ 2 * Δg)) := by
  let C0 : ℝ := C0OfN3 B M
  have hC0_pos : 0 < C0 := C0OfN3_pos B hM.le
  have hR_pos : 0 < RboxHex := by unfold RboxHex; linarith [norm_nonneg GammaHex.e1, norm_nonneg GammaHex.e2]
  obtain ⟨hε0_pos, _, _, K_lip, hKlip_nn, _, φstarOf, Sof, hAll, hLip⟩ := quasiperiodicity_n3_uniform B M hM
  let ε0 : ℝ := min (B.δ1 / M) (1 / (4608 * C0))
  obtain ⟨_, Ku, _, _, _, hKu_nn, _, _, _, hu_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.u_holo
  obtain ⟨_, Kv, _, _, _, hKv_nn, _, _, _, hv_lip, _, _⟩ := polydisk_holo_bounds_and_lipschitz B.hδ1_pos B.hδ1_lt B.v_holo
  have hΛ_der1 : ∀ j : Fin 3, fderiv ℂ B.ΛNF (fun _ => 1) (Pi.single j 1) = (2 / 9 : ℂ) :=
    fderiv_eq_of_quad_approx B.hδ1_pos B.hδ1_lt B.hCquad_nonneg B.Λ_holo (fun _ => (2 / 9 : ℂ)) (fun R hR => by
      have h := B.Λ_quad R hR; simp only [Fin.sum_univ_three]; simpa [mul_add, add_assoc] using h)
  obtain ⟨K_Q, hKQ_nn, hQ_lip⟩ := holo_order2_remainder_lipschitz B.hδ1_pos B.hδ1_lt B.Λ_holo (fun _ => (2 / 9 : ℂ)) hΛ_der1
  let C_S : ℝ := 2 * (Real.exp (alphaWeight * (RboxHex + 1 / 4)) * (4608 * C0 * phi0HInfty.weightedNorm) +
    3 * (2 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) ^ 2 * C0)
  have hCS_nn : 0 ≤ C_S := by have := phi0HInfty.weightedNorm_nonneg; positivity
  let K_η : ℝ := 2 * max (B.Kφ * M * (2 * RboxHex + 2)) C_S + 1
  have hKη_pos : 0 < K_η := by have : 0 ≤ max (B.Kφ * M * (2 * RboxHex + 2)) C_S := le_trans hCS_nn (le_max_right _ _); linarith
  let ε1 : ℝ := min ε0 (1 / (12 * (RboxHex + 1 / 4 + 3 / 8) * C0))
  let ε2 : ℝ := min (Real.pi / (32 * K_η)) (1 / (96 * (RboxHex + 1) * (B.Mφ_der * M + 1)))
  let ε3 : ℝ := min (1 / (96 * (C_S + 1))) (1 / (4 * ((Ku + Kv) * M + 1)))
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
  have h4608_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 4608 * C0 * ε ≤ 1 := fun {ε} hε => by
    have h1 : ε ≤ 1 / (4608 * C0) := (hεM_le_ε0 hε).2.trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4608 * C0)).mp h1; linarith only [h2]
  have hsmall_box_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 3 * (2 : ℝ) * (RboxHex + 1 / 4 + 3 / 8) * C0 * ε ≤ 1 / 2 := fun {ε} hε => by
    have h1 : ε ≤ 1 / (12 * (RboxHex + 1 / 4 + 3 / 8) * C0) := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 12 * (RboxHex + 1 / 4 + 3 / 8) * C0)).mp h1; linarith only [h2]
  have hη_lt_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → K_η * ε < Real.pi / 16 := fun {ε} hε => by
    have h1 : ε ≤ Real.pi / (32 * K_η) := hε.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 32 * K_η)).mp h1; nlinarith [Real.pi_pos]
  have hφd_sm_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → B.Mφ_der * (4 * M) * ε ≤ 1 / (8 * (3 : ℝ) * (RboxHex + 1)) := fun {ε} hε => by
    have h1 : ε ≤ 1 / (96 * (RboxHex + 1) * (B.Mφ_der * M + 1)) :=
      hε.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hden : 0 < 96 * (RboxHex + 1) * (B.Mφ_der * M + 1) := by have := B.hMφ_der_nonneg; positivity
    have h2 := (le_div_iff₀ hden).mp h1
    rw [le_div_iff₀ (by positivity : 0 < 8 * (3 : ℝ) * (RboxHex + 1))]
    nlinarith [hε.1, hR_pos, B.hMφ_der_nonneg, hM]
  have hSd_sm_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 εM → 8 * C_S * ε ≤ 1 / (4 * (3 : ℝ)) := fun {ε} hε => by
    have h1 : ε ≤ 1 / (96 * (C_S + 1)) := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 96 * (C_S + 1))).mp h1; nlinarith [hε.1, hCS_nn]
  have hI_ex : ∀ (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
      ∃ I : HodographInput 3 GammaHex,
        I.C0 = C0 ∧ I.ε = ε ∧ I.φ0 = phi0Base3 ∧
        I.φang = (fun i ξ => B.φNF i (eval3 g ε ξ)) ∧ I.S = Sof g hgM ε (hεM_le_ε0 hε) ∧
        I.τ1 = ![2 * Real.pi, 0, -(2 * Real.pi)] ∧ I.τ2 = ![2 * Real.pi, -(2 * Real.pi), 0] ∧
        I.R_box = RboxHex ∧ I.η0 = K_η * ε := fun g hgM ε hε => by
    have hA := hAll g hgM ε (hεM_le_ε0 hε)
    exact cubic_mkHodographInput B hM g hgM hε.1 (hεM_le_δ1 hε) (h4608_of hε)
      (φstarOf g hgM ε (hεM_le_ε0 hε)) (Sof g hgM ε (hεM_le_ε0 hε))
      hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.1
      (fun ξ hξ i => (hA.2.2.2.2.2.2.2.2.2 ξ hξ i).1)
      (hsmall_box_of hε) rfl (by dsimp only [K_η, C_S, C0]; linarith) (hη_lt_of hε) (hφd_sm_of hε) (hSd_sm_of hε)
  let Iof := fun g hgM ε hε => Classical.choose (hI_ex g hgM ε hε)
  have hIof := fun g hgM ε hε => Classical.choose_spec (hI_ex g hgM ε hε)
  let ξof := fun g hgM ε hε => Classical.choose (real_hodograph_recovery (Iof g hgM ε hε))
  have hξof := fun g hgM ε hε => Classical.choose_spec (real_hodograph_recovery (Iof g hgM ε hε))
  have hfrom : ∀ (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 εM),
      let ξ := ξof g hgM ε hε
      let Λfun : ℂ → ℝ := fun z => (B.ΛNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
      let ufun : ℂ → ℝ := fun z => (B.uNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
      let vfun : ℂ → ℝ := fun z => (B.vNF (eval3 g ε (fun j => (ξ z j : ℂ)))).re
      let cF : Fin 4 → ℂ → ℝ := ![fun z => ufun z + 1, vfun, fun z => ufun z - 3, vfun]
      let θ : Fin 3 → ℂ → ℝ := fun i z => (B.θNF i (eval3 g ε (fun j => (ξ z j : ℂ)))).re
      AnalyticOnNhd ℝ Λfun Set.univ ∧ (∀ z, 1 / 2 < Λfun z) ∧ IsLatticePeriodic GammaHex Λfun ∧
      IsD6Invariant Λfun ∧
      (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
      (∀ i, AnalyticOnNhd ℝ (θ i) Set.univ ∧ IsLatticePeriodic GammaHex (θ i)) ∧
      (∀ z i,
        let g3z : ℝ → ℝ := fun t => evalHomogMom 3 cF (z, (Real.sqrt (Λfun z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        let sgn : ℝ := if i = 0 then 1 else -1
        deriv g3z (θ i z) = 0 ∧ sgn * g3z (θ i z) = 1 + ε * (g (ξ z i)).re) ∧
      IsFirstIntegral Λfun (evalHomogMom 3 cF) ∧
      (∀ E > 0, FunctionallyIndependentOnEnergy Λfun (evalHomogMom 3 cF) E) ∧
      ((∀ u : ℝ, (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
                 (deriv (fun t : ℝ => (g (t : ℂ)).re) u = 0 →
                  deriv (deriv (fun t : ℝ => (g (t : ℂ)).re)) u ≠ 0)) →
        ∀ E > 0, IsMorseBottCriticalCircles GammaHex Λfun (evalHomogMom 3 cF) E 12) := by
    intro g hgM ε hε
    have hA := hAll g hgM ε (hεM_le_ε0 hε)
    have hI := hIof g hgM ε hε
    have hξ := hξof g hgM ε hε
    have huv_sm : ∀ z : ℂ, ‖B.uNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))‖ +
        ‖B.vNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))‖ < 1 / 2 := by
      intro z
      have hξc : (fun j => (ξof g hgM ε hε z j : ℂ)) ∈ stripD 3 := fun j => by show |((ξof g hgM ε hε z j : ℂ)).im| < 1 / 2; simp
      have hR := eval3_mem_closed B g hgM hε.1.le (hεM_le_δ1 hε) hξc
      have hR1 : ‖eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε.1.le)]; intro j
        simp only [Pi.sub_apply, eval3, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hgM _ (by show |((ξof g hgM ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have h1_mem : (fun _ : Fin 3 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun _ => by simp [B.hδ1_pos.le]
      have hu : ‖B.uNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))‖ ≤ Ku * (M * ε) := by
        simpa [B.base_vals.1] using (hu_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left hR1 hKu_nn)
      have hv : ‖B.vNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))‖ ≤ Kv * (M * ε) := by
        simpa [B.base_vals.2.1] using (hv_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left hR1 hKv_nn)
      have h3 : ε ≤ 1 / (4 * ((Ku + Kv) * M + 1)) := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h4 := (le_div_iff₀ (by positivity : 0 < 4 * ((Ku + Kv) * M + 1))).mp h3
      nlinarith [hε.1]
    exact cubic_from_hodograph B hM g hgM hε.1 (hεM_le_δ1 hε) (Iof g hgM ε hε)
      hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.2.1 hI.2.2.2.2.2.2.1
      (fun ζ hζ i => by
        rw [hI.2.2.2.2.1]
        have hs := hA.2.2.2.2.2.2.2.2.2 ζ hζ i
        refine ⟨hs.2.1, ?_, ?_⟩
        · let ζ' : Fin 3 → ℂ := ![ζ 2, ζ 0, ζ 1]
          have hζ' : ζ' ∈ stripD 3 := fun k => by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
              dsimp [ζ'] <;> [exact hζ 2; exact hζ 0; exact hζ 1]
          let j : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0
          have h := (hA.2.2.2.2.2.2.2.2.2 ζ' hζ' j).2.2.2
          have hv : (fun k => ζ' ((Equiv.symm permC3_3) k)) = ζ := by
            ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
          have hi : permC3_3 j = i := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
          rw [hv, hi] at h
          exact h.symm
        · have h := hs.2.2.1
          have hv : (fun k => ζ ((Equiv.symm permSy3) k)) = ![ζ 0, ζ 2, ζ 1] := by
            ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
              (dsimp [permSy3]; rfl)
          have hi : permSy3 i = (if i = 0 then 0 else if i = 1 then 2 else 1) := by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
              (dsimp [permSy3]; decide)
          rwa [hv, hi] at h)
      (ξof g hgM ε hε) hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2.1 hξ.2.2.2.2.1 hξ.2.2.2.2.2.1
      hξ.2.2.2.2.2.2.1 hξ.2.2.2.2.2.2.2.2.2 huv_sm (fun i R hR => B.φ_close i R hR)
  let Λof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, ConformalFactor GammaHex :=
    fun g hgM ε hε =>
      { toFun := fun z => (B.ΛNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))).re
        continuous := continuous_iff_continuousAt.mpr fun z => ((hfrom g hgM ε hε).1 z (Set.mem_univ _)).continuousAt
        periodic := (hfrom g hgM ε hε).2.2.1
        pos := fun z => lt_trans (by norm_num) ((hfrom g hgM ε hε).2.1 z) }
  let cFof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, Fin 4 → ℂ → ℝ :=
    fun g hgM ε hε =>
      let ufun := fun z => (B.uNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))).re
      let vfun := fun z => (B.vNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))).re
      ![fun z => ufun z + 1, vfun, fun z => ufun z - 3, vfun]
  let θof : ∀ (g : AdmissibleProfile), (∀ z ∈ stripOne, ‖g z‖ ≤ M) → ∀ ε ∈ Set.Ioc 0 εM, Fin 3 → ℂ → ℝ :=
    fun g hgM ε hε i z => (B.θNF i (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)))).re
  -- Compute explicit uniform constants `C_Λ`, `K_ξ`, `K_E`
  let C_Λ : ℝ := B.KΛ * M
  let M_S2 : ℝ := C_S * εM + (RboxHex + 3 / 8)
  let K_Sdiff : ℝ := 2 * (Real.exp (alphaWeight * RboxHex) * K_lip +
    (2 : ℝ) * (RboxHex + 3 / 8) * (3 * K_lip + C0 * εM * K_lip) * M_S2)
  let K_res : ℝ := RboxHex * B.Kφ + K_Sdiff
  let K_ξ : ℝ := 2 * K_res
  let K_E1 : ℝ := 9 * B.Cquad * M ^ 2 + (8 / 3 : ℝ) * M * K_η
  let K_E2 : ℝ := B.KΛ * (1 + 2 * M * K_ξ * εM)
  let K_E3 : ℝ := K_Q * M * (1 + 2 * M * K_ξ * εM) + (8 / 3 : ℝ) * K_η + (4 / 3 : ℝ) * M * K_ξ
  let K_E : ℝ := max K_E1 (max K_E2 K_E3)
  have hCΛ_nn : 0 ≤ C_Λ := mul_nonneg B.hKΛ_nonneg hM.le
  have hMS2_nn : 0 ≤ M_S2 := by positivity
  have hKSdiff_nn : 0 ≤ K_Sdiff := by positivity
  have hKres_nn : 0 ≤ K_res := by have := B.hKφ_nonneg; positivity
  have hKξ_nn : 0 ≤ K_ξ := by positivity
  have hKE1_nn : 0 ≤ K_E1 := by have := B.hCquad_nonneg; positivity
  have hKE_nn : 0 ≤ K_E := le_trans hKE1_nn (le_max_left _ _)
  -- Helper: flat projections for `phi0Base3`
  have hflat3 : ∀ z : ℂ,
      flatProj phi0Base3 z 0 = z.re ∧
      flatProj phi0Base3 z 1 = -(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im ∧
      flatProj phi0Base3 z 2 = -(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im := by
    intro z
    refine ⟨?_, ?_, ?_⟩ <;> unfold flatProj phi0Base3
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  refine ⟨εM, C_Λ, K_E, hεM_pos, hCΛ_nn, hKE_nn, Λof, cFof, ξof, θof, ?_, ?_⟩
  · -- Part (A): Per-profile properties
    intro g hgM ε hε
    have hf := hfrom g hgM ε hε
    have hI := hIof g hgM ε hε
    have hξ := hξof g hgM ε hε
    have hξc : ∀ z, (fun j => (ξof g hgM ε hε z j : ℂ)) ∈ stripD 3 := fun z j => by show |((ξof g hgM ε hε z j : ℂ)).im| < 1 / 2; simp
    refine ⟨hf.1, hf.2.2.2.1, fun z => (hf.2.1 z).le, ?_, hf.2.2.2.2.1,
      fun i z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp (hξ.1 z (Set.mem_univ _)),
      hf.2.2.2.2.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, ?_, hf.2.2.2.2.2.2.2.2.2⟩
    · -- `|Λ z - 1| ≤ C_Λ * ε`
      intro z
      have hR := eval3_mem_closed B g hgM hε.1.le (hεM_le_δ1 hε) (hξc z)
      have h1_mem : (fun _ : Fin 3 => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun _ => by simp [B.hδ1_pos.le]
      have hdist : ‖eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ)) - fun _ => 1‖ ≤ M * ε := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM.le hε.1.le)]; intro j
        simp only [Pi.sub_apply, eval3, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hgM _ (by show |((ξof g hgM ε hε z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have h1 := (Complex.abs_re_le_norm (B.ΛNF (eval3 g ε (fun j => (ξof g hgM ε hε z j : ℂ))) - 1)).trans
        (by simpa [B.base_vals.2.2] using (B.Λ_lip _ hR (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left hdist B.hKΛ_nonneg))
      simpa [Λof, C_Λ, mul_assoc] using h1
    · -- `ξ(z + e1)`
      intro z
      have hτ1 : (Iof g hgM ε hε).τ1 = ![2 * Real.pi, 0, -(2 * Real.pi)] := hI.2.2.2.2.2.1
      ext i
      have h1 : ξof g hgM ε hε (z + GammaHex.e1) i = ξof g hgM ε hε z i + (Iof g hgM ε hε).τ1 i :=
        congrFun (hξ.2.2.2.2.1 z) i
      rw [h1, hτ1]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [sub_eq_add_neg]
    · -- `ξ(z + e2)`
      intro z
      have hτ2 : (Iof g hgM ε hε).τ2 = ![2 * Real.pi, -(2 * Real.pi), 0] := hI.2.2.2.2.2.2.1
      ext i
      have h1 : ξof g hgM ε hε (z + GammaHex.e2) i = ξof g hgM ε hε z i + (Iof g hgM ε hε).τ2 i :=
        congrFun (hξ.2.2.2.2.2.1 z) i
      rw [h1, hτ2]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [sub_eq_add_neg]
    · -- `|ξ z i - flatProj z i| < π / 2`
      intro z
      have hφ0 : (Iof g hgM ε hε).φ0 = phi0Base3 := hI.2.2.1
      have hη0 : (Iof g hgM ε hε).η0 = K_η * ε := hI.2.2.2.2.2.2.2.2
      have hcl : ∀ i : Fin 3, |ξof g hgM ε hε z i - flatProj phi0Base3 z i| ≤ 2 * (K_η * ε) := fun i => by
        have h : |ξof g hgM ε hε z i - flatProj (Iof g hgM ε hε).φ0 z i| ≤ 2 * (Iof g hgM ε hε).η0 := hξ.2.1 z i
        rwa [hφ0, hη0] at h
      have hlt := hη_lt_of hε
      refine ⟨?_, ?_, ?_⟩
      · rw [← (hflat3 z).1]; linarith [hcl 0, Real.pi_pos]
      · rw [← (hflat3 z).2.1]; linarith [hcl 1, Real.pi_pos]
      · rw [← (hflat3 z).2.2]; linarith [hcl 2, Real.pi_pos]
    · -- `O(ε²)` first-order expansion of `Λ`
      intro z
      let ξz : Fin 3 → ℝ := ξof g hgM ε hε z
      let fp : Fin 3 → ℝ := flatProj phi0Base3 z
      have hR := eval3_mem_closed B g hgM hε.1.le (hεM_le_δ1 hε) (hξc z)
      have hq := (Complex.abs_re_le_norm _).trans (B.Λ_quad _ hR)
      have hq_re : (B.ΛNF (eval3 g ε (fun j => (ξz j : ℂ))) -
          (1 + (2 / 9 : ℂ) * ((eval3 g ε (fun j => (ξz j : ℂ)) 0 - 1) +
            (eval3 g ε (fun j => (ξz j : ℂ)) 1 - 1) +
            (eval3 g ε (fun j => (ξz j : ℂ)) 2 - 1)))).re =
          Λof g hgM ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g (ξz 0 : ℂ)).re +
            (g (ξz 1 : ℂ)).re + (g (ξz 2 : ℂ)).re)) := by
        simp only [Λof, ξz, eval3, add_sub_cancel_left, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        ring
      have hsum_R : ‖eval3 g ε (fun j => (ξz j : ℂ)) 0 - 1‖ +
          ‖eval3 g ε (fun j => (ξz j : ℂ)) 1 - 1‖ +
          ‖eval3 g ε (fun j => (ξz j : ℂ)) 2 - 1‖ ≤ 3 * M * ε := by
        have h1 : ∀ j : Fin 3, ‖eval3 g ε (fun m => (ξz m : ℂ)) j - 1‖ ≤ M * ε := fun j => by
          simp only [eval3, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact (mul_le_mul_of_nonneg_left (hgM _ (by show |((ξz j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
        linarith [h1 0, h1 1, h1 2]
      change |(B.ΛNF (eval3 g ε (fun j => (ξz j : ℂ))) - _).re| ≤ _ at hq
      rw [hq_re] at hq
      have hq' : |Λof g hgM ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g (ξz 0 : ℂ)).re +
          (g (ξz 1 : ℂ)).re + (g (ξz 2 : ℂ)).re))| ≤ 9 * B.Cquad * M ^ 2 * ε ^ 2 := by
        have hsq : (‖eval3 g ε (fun j => (ξz j : ℂ)) 0 - 1‖ +
            ‖eval3 g ε (fun j => (ξz j : ℂ)) 1 - 1‖ +
            ‖eval3 g ε (fun j => (ξz j : ℂ)) 2 - 1‖) ^ 2 ≤ (3 * M * ε) ^ 2 := by
          gcongr
        calc _ ≤ B.Cquad * (3 * M * ε) ^ 2 := hq.trans (mul_le_mul_of_nonneg_left hsq B.hCquad_nonneg)
          _ = 9 * B.Cquad * M ^ 2 * ε ^ 2 := by ring
      have hφ0 : (Iof g hgM ε hε).φ0 = phi0Base3 := hI.2.2.1
      have hη0 : (Iof g hgM ε hε).η0 = K_η * ε := hI.2.2.2.2.2.2.2.2
      have hlip_i : ∀ i : Fin 3, |(g (ξz i : ℂ)).re - (g (fp i : ℂ)).re| ≤
          4 * M * K_η * ε := fun i => by
        have h1 := admissible_real_lip g hM.le (s := 1) one_pos hgM (ξz i) (fp i)
        simp only [one_mul, mul_one] at h1
        have hcl : |ξz i - fp i| ≤ 2 * (K_η * ε) := by
          have h : |ξz i - flatProj (Iof g hgM ε hε).φ0 z i| ≤ 2 * (Iof g hgM ε hε).η0 := hξ.2.1 z i
          rwa [hφ0, hη0] at h
        calc |(g (ξz i : ℂ)).re - (g (fp i : ℂ)).re|
            ≤ 2 * M * |ξz i - fp i| := h1
          _ ≤ 2 * M * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left hcl (by positivity)
          _ = 4 * M * K_η * ε := by ring
      have hε_pos : 0 < ε := hε.1
      have hlin_diff : |(2 / 9 : ℝ) * ε * (((g (ξz 0 : ℂ)).re - (g (fp 0 : ℂ)).re) +
          ((g (ξz 1 : ℂ)).re - (g (fp 1 : ℂ)).re) +
          ((g (ξz 2 : ℂ)).re - (g (fp 2 : ℂ)).re))| ≤ (8 / 3 : ℝ) * M * K_η * ε ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / 9 : ℝ) * ε)]
        have ht1 := abs_add_le ((g (ξz 0 : ℂ)).re - (g (fp 0 : ℂ)).re) ((g (ξz 1 : ℂ)).re - (g (fp 1 : ℂ)).re)
        have ht2 := abs_add_le (((g (ξz 0 : ℂ)).re - (g (fp 0 : ℂ)).re) + ((g (ξz 1 : ℂ)).re - (g (fp 1 : ℂ)).re))
          ((g (ξz 2 : ℂ)).re - (g (fp 2 : ℂ)).re)
        have hsum3 : |((g (ξz 0 : ℂ)).re - (g (fp 0 : ℂ)).re) + ((g (ξz 1 : ℂ)).re - (g (fp 1 : ℂ)).re) +
            ((g (ξz 2 : ℂ)).re - (g (fp 2 : ℂ)).re)| ≤ 3 * (4 * M * K_η * ε) := by
          linarith only [ht1, ht2, hlip_i 0, hlip_i 1, hlip_i 2]
        calc (2 / 9 : ℝ) * ε * _ ≤ (2 / 9 : ℝ) * ε * (3 * (4 * M * K_η * ε)) :=
              mul_le_mul_of_nonneg_left hsum3 (by positivity)
          _ = (8 / 3 : ℝ) * M * K_η * ε ^ 2 := by ring
      rw [← (hflat3 z).2.2, ← (hflat3 z).2.1, ← (hflat3 z).1]
      change |Λof g hgM ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g (fp 0 : ℂ)).re + (g (fp 1 : ℂ)).re + (g (fp 2 : ℂ)).re))| ≤ K_E * ε ^ 2
      have htri := abs_add_le
        (Λof g hgM ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g (ξz 0 : ℂ)).re + (g (ξz 1 : ℂ)).re + (g (ξz 2 : ℂ)).re)))
        ((2 / 9 : ℝ) * ε * (((g (ξz 0 : ℂ)).re - (g (fp 0 : ℂ)).re) +
          ((g (ξz 1 : ℂ)).re - (g (fp 1 : ℂ)).re) + ((g (ξz 2 : ℂ)).re - (g (fp 2 : ℂ)).re)))
      have heq : Λof g hgM ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g (fp 0 : ℂ)).re + (g (fp 1 : ℂ)).re + (g (fp 2 : ℂ)).re)) =
          (Λof g hgM ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g (ξz 0 : ℂ)).re + (g (ξz 1 : ℂ)).re + (g (ξz 2 : ℂ)).re))) +
          (2 / 9 : ℝ) * ε * (((g (ξz 0 : ℂ)).re - (g (fp 0 : ℂ)).re) +
            ((g (ξz 1 : ℂ)).re - (g (fp 1 : ℂ)).re) + ((g (ξz 2 : ℂ)).re - (g (fp 2 : ℂ)).re)) := by ring
      rw [heq]
      have hKE1_le : K_E1 ≤ K_E := le_max_left _ _
      have hsum_le : 9 * B.Cquad * M ^ 2 * ε ^ 2 + (8 / 3 : ℝ) * M * K_η * ε ^ 2 = K_E1 * ε ^ 2 := by
        dsimp only [K_E1]; ring
      calc _ ≤ 9 * B.Cquad * M ^ 2 * ε ^ 2 + (8 / 3 : ℝ) * M * K_η * ε ^ 2 := by linarith [htri, hq', hlin_diff]
        _ = K_E1 * ε ^ 2 := hsum_le
        _ ≤ K_E * ε ^ 2 := mul_le_mul_of_nonneg_right hKE1_le (sq_nonneg ε)
  · -- Part (B): Uniform Lipschitz stability `O(ε Δg)` for `Λ` and `O(ε² Δg)` for `Λ - lin`!
    intro g₁ g₂ hg₁ hg₂ ε hε Δg hΔg hdiff
    have hε_pos : 0 < ε := hε.1
    have hI1 := hIof g₁ hg₁ ε hε; have hI2 := hIof g₂ hg₂ ε hε
    have hξ1 := hξof g₁ hg₁ ε hε; have hξ2 := hξof g₂ hg₂ ε hε
    have hA1 := hAll g₁ hg₁ ε (hεM_le_ε0 hε); have hA2 := hAll g₂ hg₂ ε (hεM_le_ε0 hε)
    have hL12 := hLip g₁ g₂ hg₁ hg₂ Δg hΔg hdiff ε (hεM_le_ε0 hε)
    -- Step B1: `‖S₁ ξ m - S₂ ξ m‖ ≤ K_Sdiff * ε * Δg` on `complexBox 3 RboxHex (3 / 8)`
    have hS_diff_box : ∀ ξ ∈ complexBox 3 RboxHex (3 / 8), ∀ m : Fin 3,
        ‖Sof g₁ hg₁ ε (hεM_le_ε0 hε) ξ m - Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m‖ ≤ K_Sdiff * ε * Δg := by
      have hS2_box : ∀ ξ ∈ complexBox 3 RboxHex (3 / 8), ∀ m : Fin 3,
          ‖Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m‖ ≤ M_S2 := by
        have hKax_nn : 0 ≤ 4608 * C0 * phi0HInfty.weightedNorm := by have := phi0HInfty.weightedNorm_nonneg; positivity
        have hbd := ts_box_diff_id_bound (d := 3) (R := RboxHex + 1 / 4) (by omega) hC0_pos.le hε.1.le (by linarith) hKax_nn
          hA2.2.2.2.2.2.2.1 (fun _ => φstarOf g₂ hg₂ ε (hεM_le_ε0 hε)) hA2.2.2.2.2.2.2.2.1
          (fun _ => by simpa [mul_assoc, mul_comm, mul_left_comm] using hA2.2.2.2.2.2.1)
          (by norm_num; linarith only [hsmall_box_of hε])
        intro ξ hξ m
        have hξbig : ξ ∈ complexBox 3 (RboxHex + 1 / 4) (3 / 8) := fun j => ⟨by linarith [(hξ j).1], (hξ j).2⟩
        have h1 : ‖Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m - ξ m‖ ≤ C_S * ε :=
          (hbd ξ hξbig m).trans (le_of_eq (by dsimp only [C_S]; norm_num))
        have h2 : ‖ξ m‖ ≤ RboxHex + 3 / 8 := (Complex.norm_le_abs_re_add_abs_im (ξ m)).trans (add_le_add (hξ m).1 (hξ m).2)
        have h3 : ‖Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m‖ ≤ ‖Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m - ξ m‖ + ‖ξ m‖ := by
          simpa [sub_add_cancel] using norm_add_le (Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m - ξ m) (ξ m)
        have h1' : ‖Sof g₂ hg₂ ε (hεM_le_ε0 hε) ξ m - ξ m‖ ≤ C_S * εM :=
          h1.trans (mul_le_mul_of_nonneg_left hε.2 hCS_nn)
        dsimp only [M_S2]; linarith only [h1', h2, h3]
      have hax_diff : ∀ m : Fin 3, ∀ z : ℂ, |z.re| ≤ RboxHex → |z.im| ≤ 3 / 8 →
          ‖Sof g₁ hg₁ ε (hεM_le_ε0 hε) (Pi.single m z) m - Sof g₂ hg₂ ε (hεM_le_ε0 hε) (Pi.single m z) m‖ ≤
            Real.exp (alphaWeight * RboxHex) * K_lip * ε * Δg := by
        intro m z hre him
        have hz : z ∈ stripHalf := lt_of_le_of_lt him (by norm_num)
        rw [hA1.2.2.2.2.2.2.2.1 m z hz, hA2.2.2.2.2.2.2.2.1 m z hz]
        have h1 := (exp_mul_norm_sub_le_weightedDiffNorm (φstarOf g₁ hg₁ ε (hεM_le_ε0 hε))
          (φstarOf g₂ hg₂ ε (hεM_le_ε0 hε)) hz).trans hL12.2
        have hexp : Real.exp (alphaWeight * |z.re|) ≤ Real.exp (alphaWeight * RboxHex) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre (by unfold alphaWeight; norm_num))
        calc _ = Real.exp (alphaWeight * |z.re|) * (Real.exp (-alphaWeight * |z.re|) *
              ‖φstarOf g₁ hg₁ ε (hεM_le_ε0 hε) z - φstarOf g₂ hg₂ ε (hεM_le_ε0 hε) z‖) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (alphaWeight * RboxHex) * (K_lip * ε * Δg) :=
              mul_le_mul hexp h1 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
          _ = Real.exp (alphaWeight * RboxHex) * K_lip * ε * Δg := by ring
      have hpb := ts_box_perturbation_bound (d := 3) (R := RboxHex) (by omega) hC0_pos.le hε.1.le hR_pos.le
        (by positivity : 0 ≤ Real.exp (alphaWeight * RboxHex) * K_lip * ε * Δg)
        (by positivity : 0 ≤ K_lip * ε * Δg) (by positivity : 0 ≤ K_lip * ε * Δg) hMS2_nn
        hA1.2.2.2.2.2.2.1 hA2.2.2.2.2.2.2.1 hax_diff hS2_box
        (fun i j hij ξ hξ => (hL12.1 i j hij ξ hξ).1)
        (fun i j hij ξ hξ => (hL12.1 i j hij ξ hξ).2)
        (by have := hsmall_box_of hε; norm_num; nlinarith [hC0_pos, hε.1])
      intro ξ hξ m
      refine (hpb ξ hξ m).trans ?_
      dsimp only [K_Sdiff]
      have hprod : 0 ≤ 2 * (RboxHex + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg := by positivity
      have hε_le : (2 * (RboxHex + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg) * ε ≤
          (2 * (RboxHex + 3 / 8) * C0 * K_lip * M_S2 * ε * Δg) * εM :=
        mul_le_mul_of_nonneg_left hε.2 hprod
      have h31 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
      rw [h31]
      linarith only [hε_le]
    -- Step B2: `‖ξ₁ z - ξ₂ z‖ ≤ K_ξ * ε * Δg` via `real_hodograph_lipschitz`!
    have hξ_diff : ∀ z : ℂ, ‖ξof g₁ hg₁ ε hε z - ξof g₂ hg₂ ε hε z‖ ≤ K_ξ * ε * Δg := by
      have hres_d : ∀ z : ℂ, |z.re| + |z.im| ≤ (Iof g₁ hg₁ ε hε).R_box - 1 →
          ∀ η : Fin 3 → ℝ, (∀ j, |η j| ≤ (Iof g₁ hg₁ ε hε).R_box) →
          ∀ i : Fin 3, |hodoRes (Iof g₁ hg₁ ε hε) z η i - hodoRes (Iof g₂ hg₂ ε hε) z η i| ≤ K_res * ε * Δg := by
        intro z hz η hη i
        rw [hI1.2.2.2.2.2.2.2.1] at hz hη
        unfold hodoRes
        rw [hI1.2.2.2.1, hI2.2.2.2.1, hI1.2.2.2.2.1, hI2.2.2.2.2.1]; dsimp only
        have hηc : (fun j => (η j : ℂ)) ∈ stripD 3 := fun j => by show |((η j : ℂ)).im| < 1 / 2; simp
        have hEv1 := eval3_mem_closed B g₁ hg₁ hε.1.le (hεM_le_δ1 hε) hηc
        have hEv2 := eval3_mem_closed B g₂ hg₂ hε.1.le (hεM_le_δ1 hε) hηc
        have hEv_d : ‖eval3 g₁ ε (fun j => (η j : ℂ)) - eval3 g₂ ε (fun j => (η j : ℂ))‖ ≤ ε * Δg := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.1.le hΔg)]; intro j
          simp only [Pi.sub_apply, eval3, show (1 + (ε : ℂ) * g₁ (η j)) - (1 + (ε : ℂ) * g₂ (η j)) = (ε : ℂ) * (g₁ (η j) - g₂ (η j)) by ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
          exact mul_le_mul_of_nonneg_left (hdiff _ (by show |((η j : ℂ)).im| < 1; simp)) hε.1.le
        have hφ_d : |(B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re| ≤
            B.Kφ * (ε * Δg) :=
          (Complex.abs_re_le_norm (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ))) - B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ))))).trans
            ((B.φ_lip i _ hEv1 _ hEv2).trans (mul_le_mul_of_nonneg_left hEv_d B.hKφ_nonneg))
        have hS_d : |(Sof g₁ hg₁ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re -
            (Sof g₂ hg₂ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re| ≤ K_Sdiff * ε * Δg := by
          have hbox : (fun j => (η j : ℂ)) ∈ complexBox 3 RboxHex (3 / 8) := fun j => by
            simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]; exact ⟨hη j, by norm_num⟩
          exact (Complex.abs_re_le_norm (Sof g₁ hg₁ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i -
            Sof g₂ hg₂ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i)).trans (hS_diff_box _ hbox i)
        have hsp : (z.re * Real.cos (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re +
            z.im * Real.sin (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re -
            (Sof g₁ hg₁ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) -
            (z.re * Real.cos (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re +
            z.im * Real.sin (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re -
            (Sof g₂ hg₂ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) =
            (z.re * (Real.cos (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re) +
             z.im * (Real.sin (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re)) -
            ((Sof g₁ hg₁ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re -
             (Sof g₂ hg₂ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re) := by ring
        rw [hsp]
        have hcos_d : |Real.cos (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re -
            Real.cos (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re| ≤ B.Kφ * (ε * Δg) :=
          le_trans (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _) hφ_d
        have hsin_d : |Real.sin (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re -
            Real.sin (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re| ≤ B.Kφ * (ε * Δg) :=
          le_trans (by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _) hφ_d
        have ht1 := abs_sub
          (z.re * (Real.cos (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re) +
           z.im * (Real.sin (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re))
          ((Sof g₁ hg₁ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re - (Sof g₂ hg₂ ε (hεM_le_ε0 hε) (fun j => (η j : ℂ)) i).re)
        have ht2 := abs_add_le
          (z.re * (Real.cos (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - Real.cos (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re))
          (z.im * (Real.sin (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re - Real.sin (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re))
        rw [abs_mul, abs_mul] at ht2
        have ha := mul_le_mul_of_nonneg_left hcos_d (abs_nonneg z.re)
        have hb := mul_le_mul_of_nonneg_left hsin_d (abs_nonneg z.im)
        have hce : 0 ≤ B.Kφ * (ε * Δg) := by have := B.hKφ_nonneg; positivity
        have hzle : |z.re| + |z.im| ≤ RboxHex := by linarith
        have hab : |z.re| * |Real.cos (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re -
              Real.cos (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re| +
            |z.im| * |Real.sin (B.φNF i (eval3 g₁ ε (fun j => (η j : ℂ)))).re -
              Real.sin (B.φNF i (eval3 g₂ ε (fun j => (η j : ℂ)))).re| ≤ RboxHex * (B.Kφ * (ε * Δg)) := by
          calc _ ≤ |z.re| * (B.Kφ * (ε * Δg)) + |z.im| * (B.Kφ * (ε * Δg)) := add_le_add ha hb
            _ = (|z.re| + |z.im|) * (B.Kφ * (ε * Δg)) := by ring
            _ ≤ RboxHex * (B.Kφ * (ε * Δg)) := mul_le_mul_of_nonneg_right hzle hce
        have hrhs : RboxHex * (B.Kφ * (ε * Δg)) + K_Sdiff * ε * Δg = K_res * ε * Δg := by
          dsimp only [K_res]; ring
        linarith only [ht1, ht2, hab, hS_d, hrhs]
      have hlip_ξ := real_hodograph_lipschitz (Iof g₁ hg₁ ε hε) (Iof g₂ hg₂ ε hε)
        (hI1.2.2.1.trans hI2.2.2.1.symm) (hI1.2.2.2.2.2.1.trans hI2.2.2.2.2.2.1.symm)
        (hI1.2.2.2.2.2.2.1.trans hI2.2.2.2.2.2.2.1.symm) (hI1.2.2.2.2.2.2.2.1.trans hI2.2.2.2.2.2.2.2.1.symm)
        hξ1.2.1 hξ1.2.2.1 hξ1.2.2.2.2.1 hξ1.2.2.2.2.2.1
        hξ2.2.1 hξ2.2.2.1 hξ2.2.2.2.2.1 hξ2.2.2.2.2.2.1
        (by positivity : 0 ≤ K_res * ε * Δg) hres_d
      intro z; exact (hlip_ξ z).trans (le_of_eq (by dsimp only [K_ξ]; ring))
    -- Step B3: `‖R₁(z) - R₂(z)‖ ≤ (1 + 2 M K_ξ εM) * ε * Δg`
    have hR_diff : ∀ z : ℂ,
        ‖eval3 g₁ ε (fun j => (ξof g₁ hg₁ ε hε z j : ℂ)) - eval3 g₂ ε (fun j => (ξof g₂ hg₂ ε hε z j : ℂ))‖ ≤
          (1 + 2 * M * K_ξ * εM) * ε * Δg := by
      intro z
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      have h1 : (eval3 g₁ ε (fun m => (ξof g₁ hg₁ ε hε z m : ℂ)) - eval3 g₂ ε (fun m => (ξof g₂ hg₂ ε hε z m : ℂ))) j =
          (ε : ℂ) * ((g₁ (ξof g₁ hg₁ ε hε z j : ℂ) - g₂ (ξof g₁ hg₁ ε hε z j : ℂ)) +
            (g₂ (ξof g₁ hg₁ ε hε z j : ℂ) - g₂ (ξof g₂ hg₂ ε hε z j : ℂ))) := by
        simp only [Pi.sub_apply, eval3]; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      have ha : ‖g₁ (ξof g₁ hg₁ ε hε z j : ℂ) - g₂ (ξof g₁ hg₁ ε hε z j : ℂ)‖ ≤ Δg :=
        hdiff _ (by show |((ξof g₁ hg₁ ε hε z j : ℂ)).im| < 1; simp)
      have hb : ‖g₂ (ξof g₁ hg₁ ε hε z j : ℂ) - g₂ (ξof g₂ hg₂ ε hε z j : ℂ)‖ ≤ 2 * M * (K_ξ * ε * Δg) := by
        have hre_eq : g₂ (ξof g₁ hg₁ ε hε z j : ℂ) - g₂ (ξof g₂ hg₂ ε hε z j : ℂ) =
            (((g₂ (ξof g₁ hg₁ ε hε z j : ℂ)).re - (g₂ (ξof g₂ hg₂ ε hε z j : ℂ)).re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [g₂.real_on_real]
        rw [hre_eq, Complex.norm_real, Real.norm_eq_abs]
        have hl := admissible_real_lip g₂ hM.le (s := 1) one_pos hg₂ (ξof g₁ hg₁ ε hε z j) (ξof g₂ hg₂ ε hε z j)
        simp only [one_mul, mul_one] at hl
        have hxj : |ξof g₁ hg₁ ε hε z j - ξof g₂ hg₂ ε hε z j| ≤ K_ξ * ε * Δg :=
          le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξof g₁ hg₁ ε hε z - ξof g₂ hg₂ ε hε z) j) (hξ_diff z)
        exact hl.trans (mul_le_mul_of_nonneg_left hxj (by positivity : (0 : ℝ) ≤ 2 * M))
      have htri := (norm_add_le _ _).trans (add_le_add ha hb)
      have hce : 0 ≤ 2 * M * K_ξ * Δg := by positivity
      have hε_le : 2 * M * (K_ξ * ε * Δg) ≤ 2 * M * (K_ξ * εM * Δg) := by
        calc 2 * M * (K_ξ * ε * Δg) = (2 * M * K_ξ * Δg) * ε := by ring
          _ ≤ (2 * M * K_ξ * Δg) * εM := mul_le_mul_of_nonneg_left hε.2 hce
          _ = 2 * M * (K_ξ * εM * Δg) := by ring
      calc ε * _ ≤ ε * (Δg + 2 * M * (K_ξ * ε * Δg)) := mul_le_mul_of_nonneg_left htri hε.1.le
        _ ≤ ε * (Δg + 2 * M * (K_ξ * εM * Δg)) := mul_le_mul_of_nonneg_left (by linarith only [hε_le]) hε.1.le
        _ = (1 + 2 * M * K_ξ * εM) * ε * Δg := by ring
    constructor
    · -- `|Λ₁ z - Λ₂ z| ≤ K_E * ε * Δg`
      intro z
      have hR1 := eval3_mem_closed B g₁ hg₁ hε.1.le (hεM_le_δ1 hε) (fun j => by show |((ξof g₁ hg₁ ε hε z j : ℂ)).im| < 1 / 2; simp)
      have hR2 := eval3_mem_closed B g₂ hg₂ hε.1.le (hεM_le_δ1 hε) (fun j => by show |((ξof g₂ hg₂ ε hε z j : ℂ)).im| < 1 / 2; simp)
      have h1 := (Complex.abs_re_le_norm (B.ΛNF (eval3 g₁ ε (fun j => (ξof g₁ hg₁ ε hε z j : ℂ))) -
        B.ΛNF (eval3 g₂ ε (fun j => (ξof g₂ hg₂ ε hε z j : ℂ))))).trans
        ((B.Λ_lip _ hR1 _ hR2).trans (mul_le_mul_of_nonneg_left (hR_diff z) B.hKΛ_nonneg))
      have hKE2_le : K_E2 ≤ K_E := (le_max_left _ _).trans (le_max_right _ _)
      have h1' : |Λof g₁ hg₁ ε hε z - Λof g₂ hg₂ ε hε z| ≤ K_E2 * ε * Δg := by
        simpa [Λof, K_E2, mul_assoc] using h1
      calc _ ≤ K_E2 * ε * Δg := h1'
        _ = K_E2 * (ε * Δg) := by ring
        _ ≤ K_E * (ε * Δg) := mul_le_mul_of_nonneg_right hKE2_le (mul_nonneg hε.1.le hΔg)
        _ = K_E * ε * Δg := by ring
    · -- `|(Λ₁ - lin₁) - (Λ₂ - lin₂)| ≤ K_E * ε² * Δg`!
      intro z
      let ξ1z : Fin 3 → ℝ := ξof g₁ hg₁ ε hε z
      let ξ2z : Fin 3 → ℝ := ξof g₂ hg₂ ε hε z
      let fp : Fin 3 → ℝ := flatProj phi0Base3 z
      let R1 := eval3 g₁ ε (fun j => (ξ1z j : ℂ))
      let R2 := eval3 g₂ ε (fun j => (ξ2z j : ℂ))
      have hR1_me : R1 ∈ closedComplexPolydisk (fun _ => 1) (M * ε) := fun j => by
        simp only [R1, eval3, Complex.ofReal_one, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hg₁ _ (by show |((ξ1z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have hR2_me : R2 ∈ closedComplexPolydisk (fun _ => 1) (M * ε) := fun j => by
        simp only [R2, eval3, Complex.ofReal_one, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (hg₂ _ (by show |((ξ2z j : ℂ)).im| < 1; simp)) hε.1.le).trans_eq (mul_comm _ _)
      have hQ := (Complex.abs_re_le_norm _).trans
        ((hQ_lip (mul_nonneg hM.le hε.1.le) (by linarith [hεM_le_δ1 hε]) R1 hR1_me R2 hR2_me).trans
          (mul_le_mul_of_nonneg_left (hR_diff z) (by positivity)))
      have hQ_re : ((B.ΛNF R1 - (B.ΛNF (fun _ => 1) + ∑ j : Fin 3, (2 / 9 : ℂ) * (R1 j - 1))) -
          (B.ΛNF R2 - (B.ΛNF (fun _ => 1) + ∑ j : Fin 3, (2 / 9 : ℂ) * (R2 j - 1)))).re =
          (Λof g₁ hg₁ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₁ (ξ1z 0 : ℂ)).re +
            (g₁ (ξ1z 1 : ℂ)).re + (g₁ (ξ1z 2 : ℂ)).re))) -
          (Λof g₂ hg₂ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₂ (ξ2z 0 : ℂ)).re +
            (g₂ (ξ2z 1 : ℂ)).re + (g₂ (ξ2z 2 : ℂ)).re))) := by
        simp only [Λof, R1, R2, ξ1z, ξ2z, eval3, B.base_vals.2.2, Fin.sum_univ_three, add_sub_cancel_left,
          Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        ring
      rw [hQ_re] at hQ
      have hφ0_1 : (Iof g₁ hg₁ ε hε).φ0 = phi0Base3 := hI1.2.2.1
      have hη0_1 : (Iof g₁ hg₁ ε hε).η0 = K_η * ε := hI1.2.2.2.2.2.2.2.2
      have hterm_i : ∀ i : Fin 3,
          |((g₁ (ξ1z i : ℂ)).re - (g₁ (fp i : ℂ)).re) -
           ((g₂ (ξ2z i : ℂ)).re - (g₂ (fp i : ℂ)).re)| ≤
          (4 * K_η + 2 * M * K_ξ) * ε * Δg := fun i => by
        have hsp : ((g₁ (ξ1z i : ℂ)).re - (g₁ (fp i : ℂ)).re) -
            ((g₂ (ξ2z i : ℂ)).re - (g₂ (fp i : ℂ)).re) =
            (((g₁ (ξ1z i : ℂ)).re - (g₂ (ξ1z i : ℂ)).re) -
             ((g₁ (fp i : ℂ)).re - (g₂ (fp i : ℂ)).re)) +
            ((g₂ (ξ1z i : ℂ)).re - (g₂ (ξ2z i : ℂ)).re) := by ring
        rw [hsp]
        have ha : |((g₁ (ξ1z i : ℂ)).re - (g₂ (ξ1z i : ℂ)).re) -
            ((g₁ (fp i : ℂ)).re - (g₂ (fp i : ℂ)).re)| ≤ 4 * K_η * ε * Δg := by
          have hl := admissible_real_diff_lip g₁ g₂ hΔg (s := 1) one_pos hdiff (ξ1z i) (fp i)
          simp only [one_mul, mul_one] at hl
          have hcl : |ξ1z i - fp i| ≤ 2 * (K_η * ε) := by
            have h : |ξ1z i - flatProj (Iof g₁ hg₁ ε hε).φ0 z i| ≤ 2 * (Iof g₁ hg₁ ε hε).η0 := hξ1.2.1 z i
            rwa [hφ0_1, hη0_1] at h
          calc _ ≤ 2 * Δg * |ξ1z i - fp i| := hl
            _ ≤ 2 * Δg * (2 * (K_η * ε)) := mul_le_mul_of_nonneg_left hcl (by positivity)
            _ = 4 * K_η * ε * Δg := by ring
        have hb : |(g₂ (ξ1z i : ℂ)).re - (g₂ (ξ2z i : ℂ)).re| ≤ 2 * M * K_ξ * ε * Δg := by
          have hl := admissible_real_lip g₂ hM.le (s := 1) one_pos hg₂ (ξ1z i) (ξ2z i)
          simp only [one_mul, mul_one] at hl
          have hxj : |ξ1z i - ξ2z i| ≤ K_ξ * ε * Δg :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξ1z - ξ2z) i) (hξ_diff z)
          calc _ ≤ 2 * M * |ξ1z i - ξ2z i| := hl
            _ ≤ 2 * M * (K_ξ * ε * Δg) := mul_le_mul_of_nonneg_left hxj (by positivity)
            _ = 2 * M * K_ξ * ε * Δg := by ring
        exact (abs_add_le _ _).trans (by linarith)
      dsimp only; rw [← (hflat3 z).2.2, ← (hflat3 z).2.1, ← (hflat3 z).1]
      change |(Λof g₁ hg₁ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₁ (fp 0 : ℂ)).re + (g₁ (fp 1 : ℂ)).re + (g₁ (fp 2 : ℂ)).re))) -
          (Λof g₂ hg₂ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₂ (fp 0 : ℂ)).re + (g₂ (fp 1 : ℂ)).re + (g₂ (fp 2 : ℂ)).re)))| ≤
          K_E * ε ^ 2 * Δg
      have htot_eq : (Λof g₁ hg₁ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₁ (fp 0 : ℂ)).re +
            (g₁ (fp 1 : ℂ)).re + (g₁ (fp 2 : ℂ)).re))) -
          (Λof g₂ hg₂ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₂ (fp 0 : ℂ)).re +
            (g₂ (fp 1 : ℂ)).re + (g₂ (fp 2 : ℂ)).re))) =
          ((Λof g₁ hg₁ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₁ (ξ1z 0 : ℂ)).re +
            (g₁ (ξ1z 1 : ℂ)).re + (g₁ (ξ1z 2 : ℂ)).re))) -
           (Λof g₂ hg₂ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₂ (ξ2z 0 : ℂ)).re +
            (g₂ (ξ2z 1 : ℂ)).re + (g₂ (ξ2z 2 : ℂ)).re)))) +
          (2 / 9 : ℝ) * ε * ((((g₁ (ξ1z 0 : ℂ)).re - (g₁ (fp 0 : ℂ)).re) -
              ((g₂ (ξ2z 0 : ℂ)).re - (g₂ (fp 0 : ℂ)).re)) +
            (((g₁ (ξ1z 1 : ℂ)).re - (g₁ (fp 1 : ℂ)).re) -
              ((g₂ (ξ2z 1 : ℂ)).re - (g₂ (fp 1 : ℂ)).re)) +
            (((g₁ (ξ1z 2 : ℂ)).re - (g₁ (fp 2 : ℂ)).re) -
              ((g₂ (ξ2z 2 : ℂ)).re - (g₂ (fp 2 : ℂ)).re))) := by ring
      rw [htot_eq]
      have htri := abs_add_le
        ((Λof g₁ hg₁ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₁ (ξ1z 0 : ℂ)).re +
          (g₁ (ξ1z 1 : ℂ)).re + (g₁ (ξ1z 2 : ℂ)).re))) -
         (Λof g₂ hg₂ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₂ (ξ2z 0 : ℂ)).re +
          (g₂ (ξ2z 1 : ℂ)).re + (g₂ (ξ2z 2 : ℂ)).re))))
        ((2 / 9 : ℝ) * ε * ((((g₁ (ξ1z 0 : ℂ)).re - (g₁ (fp 0 : ℂ)).re) -
            ((g₂ (ξ2z 0 : ℂ)).re - (g₂ (fp 0 : ℂ)).re)) +
          (((g₁ (ξ1z 1 : ℂ)).re - (g₁ (fp 1 : ℂ)).re) -
            ((g₂ (ξ2z 1 : ℂ)).re - (g₂ (fp 1 : ℂ)).re)) +
          (((g₁ (ξ1z 2 : ℂ)).re - (g₁ (fp 2 : ℂ)).re) -
            ((g₂ (ξ2z 2 : ℂ)).re - (g₂ (fp 2 : ℂ)).re))))
      have hlin_b : |(2 / 9 : ℝ) * ε * ((((g₁ (ξ1z 0 : ℂ)).re - (g₁ (fp 0 : ℂ)).re) -
            ((g₂ (ξ2z 0 : ℂ)).re - (g₂ (fp 0 : ℂ)).re)) +
          (((g₁ (ξ1z 1 : ℂ)).re - (g₁ (fp 1 : ℂ)).re) -
            ((g₂ (ξ2z 1 : ℂ)).re - (g₂ (fp 1 : ℂ)).re)) +
          (((g₁ (ξ1z 2 : ℂ)).re - (g₁ (fp 2 : ℂ)).re) -
            ((g₂ (ξ2z 2 : ℂ)).re - (g₂ (fp 2 : ℂ)).re)))| ≤
          ((8 / 3 : ℝ) * K_η + (4 / 3 : ℝ) * M * K_ξ) * ε ^ 2 * Δg := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / 9 : ℝ) * ε)]
        have ht1 := abs_add_le
          (((g₁ (ξ1z 0 : ℂ)).re - (g₁ (fp 0 : ℂ)).re) - ((g₂ (ξ2z 0 : ℂ)).re - (g₂ (fp 0 : ℂ)).re))
          (((g₁ (ξ1z 1 : ℂ)).re - (g₁ (fp 1 : ℂ)).re) - ((g₂ (ξ2z 1 : ℂ)).re - (g₂ (fp 1 : ℂ)).re))
        have ht2 := abs_add_le
          ((((g₁ (ξ1z 0 : ℂ)).re - (g₁ (fp 0 : ℂ)).re) - ((g₂ (ξ2z 0 : ℂ)).re - (g₂ (fp 0 : ℂ)).re)) +
           (((g₁ (ξ1z 1 : ℂ)).re - (g₁ (fp 1 : ℂ)).re) - ((g₂ (ξ2z 1 : ℂ)).re - (g₂ (fp 1 : ℂ)).re)))
          (((g₁ (ξ1z 2 : ℂ)).re - (g₁ (fp 2 : ℂ)).re) - ((g₂ (ξ2z 2 : ℂ)).re - (g₂ (fp 2 : ℂ)).re))
        nlinarith [ht1, ht2, hterm_i 0, hterm_i 1, hterm_i 2, hε_pos]
      have hKE3_le : K_E3 ≤ K_E := (le_max_right _ _).trans (le_max_right _ _)
      have hQ' : |(Λof g₁ hg₁ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₁ (ξ1z 0 : ℂ)).re +
          (g₁ (ξ1z 1 : ℂ)).re + (g₁ (ξ1z 2 : ℂ)).re))) -
          (Λof g₂ hg₂ ε hε z - (1 + (2 / 9 : ℝ) * ε * ((g₂ (ξ2z 0 : ℂ)).re +
          (g₂ (ξ2z 1 : ℂ)).re + (g₂ (ξ2z 2 : ℂ)).re)))| ≤
          K_Q * M * (1 + 2 * M * K_ξ * εM) * ε ^ 2 * Δg := by
        exact hQ.trans (le_of_eq (by ring))
      have hsum_eq : K_Q * M * (1 + 2 * M * K_ξ * εM) * ε ^ 2 * Δg +
          ((8 / 3 : ℝ) * K_η + (4 / 3 : ℝ) * M * K_ξ) * ε ^ 2 * Δg = K_E3 * ε ^ 2 * Δg := by
        dsimp only [K_E3]; ring
      calc _ ≤ K_Q * M * (1 + 2 * M * K_ξ * εM) * ε ^ 2 * Δg +
              ((8 / 3 : ℝ) * K_η + (4 / 3 : ℝ) * M * K_ξ) * ε ^ 2 * Δg := by linarith [htri, hQ', hlin_b]
        _ = K_E3 * ε ^ 2 * Δg := hsum_eq
        _ ≤ K_E * ε ^ 2 * Δg := by
          have hnn : 0 ≤ ε ^ 2 * Δg := by positivity
          calc K_E3 * ε ^ 2 * Δg = K_E3 * (ε ^ 2 * Δg) := by ring
            _ ≤ K_E * (ε ^ 2 * Δg) := mul_le_mul_of_nonneg_right hKE3_le hnn
            _ = K_E * ε ^ 2 * Δg := by ring

/-- Exact Fourier coefficients of the cubic first-order linear term
`lin_g(z) = 1 + (2/9) ε [g(x) + g(-x/2 + √3 y/2) + g(-x/2 - √3 y/2)]` at `1, ω, ω²` and at `m + 1`. -/
private lemma cubic_lin_fourier (g : AdmissibleProfile) (ε : ℝ) :
    let lin : ℂ → ℝ := fun z =>
      1 + (2 / 9 : ℝ) * ε * ((g (z.re : ℂ)).re +
        (g ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (g ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
    let g1 : ℝ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (g (x : ℂ)).re * Real.cos x
    (torusFourierCoeffR GammaHex lin (1 : ℂ) = (((2 / 9 : ℝ) * ε * g1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin omegaHex = (((2 / 9 : ℝ) * ε * g1 : ℝ) : ℂ)) ∧
    (torusFourierCoeffR GammaHex lin (omegaHex ^ 2) = (((2 / 9 : ℝ) * ε * g1 : ℝ) : ℂ)) ∧
    (∀ r : ℕ, 1 ≤ r →
      torusFourierCoeffR GammaHex lin (r : ℂ) =
        (((2 / 9 : ℝ) * ε * ((1 / (2 * Real.pi)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), (g (x : ℂ)).re * Real.cos ((r : ℝ) * x)) : ℝ) : ℂ)) := by
  dsimp only
  let lin : ℂ → ℝ := fun z =>
    1 + (2 / 9 : ℝ) * ε * ((g (z.re : ℂ)).re +
      (g ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
      (g ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
  let h : ℝ → ℂ := fun x => ((g (x : ℂ)).re : ℂ)
  have hh_cont : Continuous h :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
      (g.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt))
  have hh_per : ∀ x : ℝ, h (x + 2 * Real.pi) = h x := fun x => by
    dsimp only [h]; congr 2
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using g.periodic (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hh_even : ∀ x : ℝ, h (-x) = h x := fun x => by
    dsimp only [h]; congr 2
    simpa [Complex.ofReal_neg] using g.even (x : ℂ) (by show |((x : ℂ)).im| < 1; simp)
  have hlin_eq : (fun z => (lin z : ℂ)) =
      fun z => (1 : ℂ) + ((2 / 9 : ℝ) * ε : ℂ) *
        (h (rInner (1 : ℂ) z) + h (rInner (omegaHex ^ 2) z) + h (rInner omegaHex z)) := by
    funext z
    have h0 : rInner (1 : ℂ) z = z.re := by simp [rInner, Lattice2D.rInner]
    have hom2 : omegaHex ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
      rw [pow_two]; apply Complex.ext
      · simp only [omegaHex, Complex.mul_re]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp only [omegaHex, Complex.mul_im]; ring
    have h1 : rInner (omegaHex ^ 2) z = -(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im := by
      simp [rInner, Lattice2D.rInner, hom2]
    have h2 : rInner omegaHex z = -(-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im) := by
      simp [rInner, Lattice2D.rInner, omegaHex]; ring
    rw [h0, h1, h2, hh_even]; simp only [lin, h]; push_cast; ring
  have hrb := rInner_gammaHex_basis
  have hcoeff : ∀ (k : ℂ) (b1 b2 : ℤ),
      rInner k GammaHex.e1 = (b1 : ℝ) * (2 * Real.pi) →
      rInner k GammaHex.e2 = (b2 : ℝ) * (2 * Real.pi) →
      (b1 ≠ 0 ∨ b2 ≠ 0) →
      torusFourierCoeffR GammaHex lin k =
        ((2 / 9 : ℝ) * ε : ℂ) *
          (torusFourierCoeff GammaHex (fun z => h (rInner (1 : ℂ) z)) k +
           torusFourierCoeff GammaHex (fun z => h (rInner (omegaHex ^ 2) z)) k +
           torusFourierCoeff GammaHex (fun z => h (rInner omegaHex z)) k) := by
    intro k b1 b2 hb1 hb2 hbnz
    unfold torusFourierCoeffR; rw [hlin_eq]
    have hcont_pw : ∀ v : ℂ, Continuous (fun z => h (rInner v z)) := fun v =>
      hh_cont.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    have hadd0 := torusFourierCoeff_add GammaHex
      (f := fun _ => (1 : ℂ))
      (g := fun z => ((2 / 9 : ℝ) * ε : ℂ) * (h (rInner (1 : ℂ) z) + h (rInner (omegaHex ^ 2) z) + h (rInner omegaHex z)))
      continuous_const (continuous_const.mul (((hcont_pw 1).add (hcont_pw (omegaHex ^ 2))).add (hcont_pw omegaHex))) k
    rw [hadd0]
    have hconst0 : torusFourierCoeff GammaHex (fun _ => (1 : ℂ)) k = 0 := by
      rcases hbnz with hb1nz | hb2nz
      · exact (torusFourierCoeff_plane_wave GammaHex (h := fun _ => (1 : ℂ)) continuous_const (fun _ => rfl)
          (omegaHex ^ 2) k 0 (-1) b1 b2 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hb1 hb2).1 (by omega)
      · exact (torusFourierCoeff_plane_wave GammaHex (h := fun _ => (1 : ℂ)) continuous_const (fun _ => rfl)
          omegaHex k 1 0 b1 b2 hrb.2.2.1 hrb.2.2.2.1 hb1 hb2).1 (by omega)
    have hadd1 := torusFourierCoeff_add GammaHex
      (f := fun z => h (rInner (1 : ℂ) z) + h (rInner (omegaHex ^ 2) z))
      (g := fun z => h (rInner omegaHex z))
      ((hcont_pw 1).add (hcont_pw (omegaHex ^ 2))) (hcont_pw omegaHex) k
    have hadd2 := torusFourierCoeff_add GammaHex
      (f := fun z => h (rInner (1 : ℂ) z))
      (g := fun z => h (rInner (omegaHex ^ 2) z))
      (hcont_pw 1) (hcont_pw (omegaHex ^ 2)) k
    rw [hconst0, zero_add, torusFourierCoeff_const_mul, hadd1, hadd2]
  have hmode : ∀ (r : ℤ),
      (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * h x =
        (((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (g (x : ℂ)).re * Real.cos ((r : ℝ) * x) : ℝ) : ℂ) := fun r => by
    have hcont_re : Continuous (fun x : ℝ => (g (x : ℂ)).re) :=
      Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
        (g.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)
    have hper_re : Function.Periodic (fun x : ℝ => (g (x : ℂ)).re) (2 * Real.pi) := fun x =>
      Complex.ofReal_injective (hh_per x)
    have heven_re : ∀ x, (g ((-x : ℝ) : ℂ)).re = (g (x : ℂ)).re := fun x =>
      Complex.ofReal_injective (hh_even x)
    exact fourier_even_eq_cos_integral hcont_re heven_re hper_re r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcoeff 1 1 1 hrb.1 hrb.2.1 (Or.inl one_ne_zero)]
    have hp1 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per 1 1 1 1 1 1 hrb.1 hrb.2.1 hrb.1 hrb.2.1).2 1 rfl rfl (Or.inl rfl)
    have hp2 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per (omegaHex ^ 2) 1 0 (-1) 1 1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    have hp3 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per omegaHex 1 1 0 1 1 hrb.2.2.1 hrb.2.2.2.1 hrb.1 hrb.2.1).1 (by norm_num)
    rw [hp1, hp2, hp3, add_zero, add_zero, hmode 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff omegaHex 1 0 hrb.2.2.1 hrb.2.2.2.1 (Or.inl one_ne_zero)]
    have hp1 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per 1 omegaHex 1 1 1 0 hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have hp2 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per (omegaHex ^ 2) omegaHex 0 (-1) 1 0 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).1 (by norm_num)
    have hp3 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per omegaHex omegaHex 1 0 1 0 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.1 hrb.2.2.2.1).2 1 rfl rfl (Or.inl rfl)
    rw [hp1, hp2, hp3, zero_add, zero_add, hmode 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · rw [hcoeff (omegaHex ^ 2) 0 (-1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 (Or.inr (by norm_num))]
    have hp1 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per 1 (omegaHex ^ 2) 1 1 0 (-1) hrb.1 hrb.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    have hp2 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per (omegaHex ^ 2) (omegaHex ^ 2) 0 (-1) 0 (-1) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).2 1 (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inr rfl)))
    have hp3 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per omegaHex (omegaHex ^ 2) 1 0 0 (-1) hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1).1 (by norm_num)
    rw [hp1, hp2, hp3, zero_add, add_zero, hmode 1]; simp only [Int.cast_one, one_mul]; push_cast; ring
  · intro r hr
    have hb1 : rInner (r : ℂ) GammaHex.e1 = ((r : ℤ) : ℝ) * (2 * Real.pi) := by
      simp [rInner, Lattice2D.rInner, GammaHex]
    have hb2 : rInner (r : ℂ) GammaHex.e2 = ((r : ℤ) : ℝ) * (2 * Real.pi) := by
      simp [rInner, Lattice2D.rInner, GammaHex]
    rw [hcoeff (r : ℂ) (r : ℤ) (r : ℤ) hb1 hb2 (Or.inl (by omega))]
    have hp1 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per 1 (r : ℂ) 1 1 (r : ℤ) (r : ℤ) hrb.1 hrb.2.1 hb1 hb2).2 (r : ℤ) (by ring) (by ring) (Or.inl rfl)
    have hp2 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per (omegaHex ^ 2) (r : ℂ) 0 (-1) (r : ℤ) (r : ℤ) hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hb1 hb2).1 (by omega)
    have hp3 := (torusFourierCoeff_plane_wave GammaHex hh_cont hh_per omegaHex (r : ℂ) 1 0 (r : ℤ) (r : ℤ) hrb.2.2.1 hrb.2.2.2.1 hb1 hb2).1 (by omega)
    rw [hp1, hp2, hp3, add_zero, add_zero, hmode (r : ℤ)]; simp only [Int.cast_natCast]; push_cast; ring

/-- Helper: `1, ω, ω²` are in `GammaHex.dualMem` and satisfy `OnThreeDistinctLines`. -/
private lemma hex_three_dual_lines :
    (GammaHex.dualMem (1 : ℂ) ∧ GammaHex.dualMem omegaHex ∧ GammaHex.dualMem (omegaHex ^ 2)) ∧
    OnThreeDistinctLines (1 : ℂ) omegaHex (omegaHex ^ 2) := by
  have hdu := sec2_1_lattice_duality_hex_sq_proved.1
  have hom2 : omegaHex ^ 2 = (-1 : ℂ) + (1 : ℂ) * omegaHex := by
    rw [pow_two]; apply Complex.ext
    · simp only [omegaHex, Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.one_im,
        zero_mul, sub_zero]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [omegaHex, Complex.mul_im, Complex.add_im, Complex.neg_im, Complex.one_re, Complex.one_im,
        zero_mul, add_zero]; ring
  refine ⟨⟨(hdu 1).mpr ⟨1, 0, by simp⟩, (hdu omegaHex).mpr ⟨0, 1, by simp⟩,
    (hdu (omegaHex ^ 2)).mpr ⟨-1, 1, by simpa using hom2⟩⟩, ?_⟩
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hom2_c : omegaHex ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    rw [pow_two]; apply Complex.ext
    · simp only [omegaHex, Complex.mul_re]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [omegaHex, Complex.mul_im]; ring
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.im h; simp [omegaHex] at this
  · intro h; have := congrArg Complex.im h; simp [hom2_c] at this
  · intro t ht; have hre := congrArg Complex.re ht; have him := congrArg Complex.im ht
    simp [omegaHex] at hre him; rw [him] at hre; norm_num at hre
  · intro t ht; have hre := congrArg Complex.re ht; have him := congrArg Complex.im ht
    simp [hom2_c] at hre him; rw [him] at hre; norm_num at hre
  · intro t ht; rw [hom2_c] at ht
    have hre := congrArg Complex.re ht; have him := congrArg Complex.im ht
    simp [omegaHex] at hre him
    have ht1 : t = 1 := by
      have : (t - 1) * (Real.sqrt 3 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd (by linarith : Real.sqrt 3 = 0) hs3_ne
    subst ht1; norm_num at hre

/-- Theorem 1.1 (proved): Real-analytic Morse--Bott disproof for `n = 3` on `𝕋²_hex`. -/
theorem theorem_1_1_cubic_disproof_proved :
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
  obtain ⟨B⟩ := exists_psi3BaseData
  -- Shared helper: given `(Λ, cF)` from `cubic_uniform_construction` with `K_E * ε < (2/9) * |g1|`,
  -- deduce `IsCubicCounterexampleFor g ε Λ cF` via `theorem_2_3_part1..3_proved`!
  have hmk_ce : ∀ {M K_E : ℝ} (hM : 0 < M) (hKE : 0 ≤ K_E)
      (g : AdmissibleProfile) (ε : ℝ) (hε : 0 < ε)
      (Λ : ConformalFactor GammaHex) (cF : Fin 4 → ℂ → ℝ)
      (ξ : ℂ → Fin 3 → ℝ) (θ : Fin 3 → ℂ → ℝ),
      AnalyticOnNhd ℝ Λ Set.univ → IsD6Invariant Λ.toFun →
      (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) →
      (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) →
      (∀ z, ξ (z + GammaHex.e1) = ![ξ z 0 + 2 * Real.pi, ξ z 1, ξ z 2 - 2 * Real.pi]) →
      (∀ z, ξ (z + GammaHex.e2) = ![ξ z 0 + 2 * Real.pi, ξ z 1 - 2 * Real.pi, ξ z 2]) →
      (∀ z, |ξ z 0 - z.re| < Real.pi / 2 ∧
            |ξ z 1 - (-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
            |ξ z 2 - (-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2) →
      (∀ z i,
        let g3z : ℝ → ℝ := fun t => evalHomogMom 3 cF (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        let sgn : ℝ := if i = 0 then 1 else -1
        deriv g3z (θ i z) = 0 ∧ sgn * g3z (θ i z) = 1 + ε * (g (ξ z i)).re) →
      IsFirstIntegral Λ (evalHomogMom 3 cF) →
      (∀ E > 0, FunctionallyIndependentOnEnergy Λ (evalHomogMom 3 cF) E) →
      (∀ z, |Λ z - (1 + (2 / 9 : ℝ) * ε * ((g (z.re : ℂ)).re +
        (g ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (g ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re))| ≤ K_E * ε ^ 2) →
      K_E * ε < (2 / 9 : ℝ) * |(1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (g (x : ℂ)).re * Real.cos x| →
      IsCubicCounterexampleFor g ε Λ cF := by
    intro M K_E _ hKE g ε hε Λ cF ξ θ hΛ_an hD6 hcF hξ_an hξ1 hξ2 hξb hbind hFI hInd hlin hsm
    let lin : ℂ → ℝ := fun z =>
      1 + (2 / 9 : ℝ) * ε * ((g (z.re : ℂ)).re +
        (g ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
        (g ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
    have hlin_cont : Continuous (fun z => (lin z : ℂ)) := by
      have hg_c : Continuous (fun x : ℝ => (g (x : ℂ)).re) :=
        Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
          (g.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
            Complex.continuous_ofReal.continuousAt)
      exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        (((hg_c.comp Complex.continuous_re).add
          (hg_c.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))).add
          (hg_c.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im))))))
    have hfc_nz : ∀ k : ℂ,
        torusFourierCoeffR GammaHex lin k =
          (((2 / 9 : ℝ) * ε * ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (g (x : ℂ)).re * Real.cos x) : ℝ) : ℂ) →
        torusFourierCoeffR GammaHex Λ k ≠ 0 := by
      intro k hk hzero
      have hdiff_c : torusFourierCoeffR GammaHex Λ k - torusFourierCoeffR GammaHex lin k =
          torusFourierCoeff GammaHex (fun z => (Λ z : ℂ) - (lin z : ℂ)) k := by
        unfold torusFourierCoeffR
        have h1 := torusFourierCoeff_add GammaHex (f := fun z => (Λ z : ℂ)) (g := fun z => -(lin z : ℂ))
          (Complex.continuous_ofReal.comp Λ.continuous) hlin_cont.neg k
        have h2 := torusFourierCoeff_const_mul GammaHex (-1 : ℂ) (fun z => (lin z : ℂ)) k
        simp only [neg_mul, one_mul] at h2
        have h3 : (fun z => (Λ z : ℂ) + -(lin z : ℂ)) = fun z => (Λ z : ℂ) - (lin z : ℂ) := by
          funext z; ring
        rw [← h3, h1, h2]; ring
      have hbd := torusFourierCoeff_norm_le GammaHex (f := fun z => (Λ z : ℂ) - (lin z : ℂ))
        (by positivity : 0 ≤ K_E * ε ^ 2)
        (fun z => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hlin z) k
      rw [← hdiff_c, hzero, zero_sub, norm_neg, hk, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 9), abs_of_pos hε] at hbd
      nlinarith [hsm, hε]
    have hlf := cubic_lin_fourier g ε
    have hnz : torusFourierCoeffR GammaHex Λ (1 : ℂ) ≠ 0 ∧
        torusFourierCoeffR GammaHex Λ omegaHex ≠ 0 ∧
        torusFourierCoeffR GammaHex Λ (omegaHex ^ 2) ≠ 0 :=
      ⟨hfc_nz 1 hlf.1, hfc_nz omegaHex hlf.2.1, hfc_nz (omegaHex ^ 2) hlf.2.2.1⟩
    have hΛ_c2 : ContDiff ℝ 2 Λ.toFun := contDiff_iff_contDiffAt.mpr fun z => (hΛ_an z (Set.mem_univ _)).contDiffAt
    have hT1 := theorem_2_3_part1_curvature_signs_proved GammaHex Λ hΛ_c2 Λ.periodic Λ.pos
      1 omegaHex (omegaHex ^ 2) hex_three_dual_lines.1 hex_three_dual_lines.2 hnz
    have hT2 := theorem_2_3_part2_no_linear_integral_proved GammaHex Λ hΛ_c2 Λ.periodic Λ.pos
      1 omegaHex (omegaHex ^ 2) hex_three_dual_lines.1 hex_three_dual_lines.2 hnz
    have hT3 := theorem_2_3_part3_deg_le_2_reduction_proved GammaHex Λ hΛ_c2 Λ.periodic Λ.pos
      1 omegaHex (omegaHex ^ 2) hex_three_dual_lines.1 hex_three_dual_lines.2 hnz
    exact ⟨hΛ_an, hD6, hcF, ⟨ξ, θ, hξ_an, hξ1, hξ2, hξb, hbind⟩, hFI, hInd,
      hT1.2.1, hT1.2.2, hT2, hT3⟩
  constructor
  · -- Part 1: arbitrary `g : AdmissibleProfile`
    intro g
    obtain ⟨M0, hM0⟩ := g.bounded
    let M : ℝ := max M0 1
    have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M := fun z hz => (hM0 z hz).trans (le_max_left _ _)
    obtain ⟨εM, C_Λ, K_E, hεM, _, hKE, Λof, cFof, ξof, θof, hA, _⟩ := cubic_uniform_construction B hM
    let g1abs : ℝ := |(1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (g (x : ℂ)).re * Real.cos x|
    have hg1_pos : 0 < g1abs := abs_pos.mpr g.first_fourier_ne_zero
    let εstar : ℝ := min εM (((2 / 9 : ℝ) * g1abs) / (2 * (K_E + 1)))
    refine ⟨εstar, lt_min hεM (by positivity), fun ε hε => ?_⟩
    have hε' : ε ∈ Set.Ioc 0 εM := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hAg := hA g hgM ε hε'
    have hsm : K_E * ε < (2 / 9 : ℝ) * g1abs := by
      have h1 : ε ≤ ((2 / 9 : ℝ) * g1abs) / (2 * (K_E + 1)) := hε.2.trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (K_E + 1))).mp h1
      nlinarith [hε.1, hg1_pos]
    exact ⟨Λof g hgM ε hε', cFof g hgM ε hε',
      hmk_ce hM hKE g ε hε.1 (Λof g hgM ε hε') (cFof g hgM ε hε') (ξof g hgM ε hε') (θof g hgM ε hε')
        hAg.1 hAg.2.1 hAg.2.2.2.2.1 hAg.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.1
        hAg.2.2.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.2.2.2.1
        hAg.2.2.2.2.2.2.2.2.2.2.2.2.1 hAg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsm⟩
  · -- Part 2: `BMB N` Morse--Bott family
    intro N hN
    let M : ℝ := (N : ℝ) * Real.cosh (N : ℝ)
    have hM : 0 < M := mul_pos (Nat.cast_pos.mpr (by omega)) (Real.cosh_pos _)
    obtain ⟨εM, C_Λ, K_E, hεM, _, hKE, Λof, cFof, ξof, θof, hA, hB⟩ := cubic_uniform_construction B hM
    let K_tot : ℝ := K_E * max 1 M
    have hKtot_nn : 0 ≤ K_tot := by positivity
    let εN : ℝ := min εM (min ((1 / 36 : ℝ) / (2 * (K_E + 1))) ((1 / 9 : ℝ) / (64 * (N : ℝ) ^ 3 * (K_tot + 1))))
    have hεN_pos : 0 < εN := lt_min hεM (lt_min (by positivity) (by positivity))
    refine ⟨εN, hεN_pos, fun ε hε => ?_⟩
    have hε' : ε ∈ Set.Ioc 0 εM := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    let gOf : BMB N → AdmissibleProfile := fun c => profileGcAdmissible hN c.1 c.2
    have hgM_of : ∀ c : BMB N, ∀ z ∈ stripOne, ‖(gOf c) z‖ ≤ M := fun c z hz =>
      (profileGc_uniform_and_lip hN).1 c.1 c.2 z hz
    let Λfam : BMB N → ConformalFactor GammaHex := fun c => Λof (gOf c) (hgM_of c) ε hε'
    let Ffam : BMB N → Fin 4 → ℂ → ℝ := fun c => cFof (gOf c) (hgM_of c) ε hε'
    refine ⟨Λfam, Ffam, ?_, ?_, ?_⟩
    · -- Counterexample + Morse--Bott 12 circles for every `c ∈ BMB N`
      intro c
      have hAc := hA (gOf c) (hgM_of c) ε hε'
      have hmb_c := sec4_3_BMB_profile_critical_points_proved N hN c.1 c.2
      have hsm : K_E * ε < (2 / 9 : ℝ) * |(1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ((gOf c) (x : ℂ)).re * Real.cos x| := by
        have hm0 := fourier_profileGc_mode c.1 ⟨0, by omega⟩
        simp only [Nat.zero_add, Nat.cast_one, one_mul] at hm0
        have hc0 : (1 / 4 : ℝ) ≤ c.1 ⟨0, by omega⟩ := (c.2.1 (by omega)).1
        have hre_eq : (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ((gOf c) (x : ℂ)).re * Real.cos x =
            (1 / 2 : ℝ) * c.1 ⟨0, by omega⟩ := by
          dsimp only [gOf, profileGcAdmissible]; linarith [hm0]
        rw [hre_eq, abs_of_pos (by linarith)]
        have h1 : ε ≤ (1 / 36 : ℝ) / (2 * (K_E + 1)) := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (K_E + 1))).mp h1
        nlinarith [hε.1, hc0]
      refine ⟨hmk_ce hM hKE (gOf c) ε hε.1 (Λfam c) (Ffam c) (ξof (gOf c) (hgM_of c) ε hε')
          (θof (gOf c) (hgM_of c) ε hε')
          hAc.1 hAc.2.1 hAc.2.2.2.2.1 hAc.2.2.2.2.2.1 hAc.2.2.2.2.2.2.2.1 hAc.2.2.2.2.2.2.2.2.1
          hAc.2.2.2.2.2.2.2.2.2.1 hAc.2.2.2.2.2.2.2.2.2.2.1 hAc.2.2.2.2.2.2.2.2.2.2.2.1
          hAc.2.2.2.2.2.2.2.2.2.2.2.2.1 hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsm,
        hAc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun u => ⟨hmb_c.1 u, fun h => by
          have hpos := hmb_c.2 u h; intro hz; dsimp only [gOf, profileGcAdmissible] at hz
          rw [hz, abs_zero] at hpos; linarith⟩)⟩
    · -- Continuity in `GHSpace`
      have hε_pos : 0 < ε := hε.1
      refine continuous_toGHSpace_of_uniform_lip GammaHex Λfam (K := K_E * ε * M) (by positivity)
        (fun c => (hA (gOf c) (hgM_of c) ε hε').2.2.1) (fun c₁ c₂ z => ?_)
      have hdiff := (profileGc_uniform_and_lip hN).2 c₁.1 c₂.1
      have hlip := (hB (gOf c₁) (gOf c₂) (hgM_of c₁) (hgM_of c₂) ε hε' (M * ‖c₁.1 - c₂.1‖) (by positivity) hdiff).1 z
      simpa [Λfam, mul_assoc] using hlip
    · -- Pairwise `C¹` Riemannian non-isometry via `bmb_isometry_separation`
      refine bmb_isometry_separation hN GammaHex (Or.inl rfl) (α := 1 / 9) (K_E := K_tot)
        (by norm_num) hKtot_nn hε.1 ?_ Λfam
        (fun c => contDiff_iff_contDiffAt.mpr fun z => ((hA (gOf c) (hgM_of c) ε hε').1 z (Set.mem_univ _)).contDiffAt)
        (fun c => autGamma_of_isD6Invariant (hA (gOf c) (hgM_of c) ε hε').2.1)
        (fun m => (sec2_1_lattice_duality_hex_sq_proved.1 _).mpr ⟨((m : ℕ) + 1 : ℕ), 0, by simp⟩)
        ?_ ?_
      · have h1 : ε ≤ (1 / 9 : ℝ) / (64 * (N : ℝ) ^ 3 * (K_tot + 1)) :=
          hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h2 := (le_div_iff₀ (by positivity : 0 < 64 * (N : ℝ) ^ 3 * (K_tot + 1))).mp h1
        rw [lt_div_iff₀ (by positivity : 0 < 32 * (N : ℝ) ^ 3)]
        nlinarith [hε.1, hKtot_nn]
      · -- Mode formula `torusFourierCoeffR GammaHex (Λfam c) (m + 1) = (1/9) ε c_m + e` with `‖e‖ ≤ K_tot * ε²`
        intro c m
        let lin_c : ℂ → ℝ := fun z =>
          1 + (2 / 9 : ℝ) * ε * (((gOf c) (z.re : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
        have hlin_m := (cubic_lin_fourier (gOf c) ε).2.2.2 ((m : ℕ) + 1) (by omega)
        dsimp only [gOf, profileGcAdmissible] at hlin_m
        rw [fourier_profileGc_mode c.1 m] at hlin_m
        have hlin_m' : torusFourierCoeffR GammaHex lin_c (((m : ℕ) + 1 : ℕ) : ℂ) = (((1 / 9 : ℝ) * ε * c.1 m : ℝ) : ℂ) := by
          have hr : (2 / 9 : ℝ) * ε * (c.1 m / 2) = (1 / 9 : ℝ) * ε * c.1 m := by ring
          simpa [lin_c, gOf, profileGcAdmissible, hr] using hlin_m
        refine ⟨torusFourierCoeffR GammaHex (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) - (((1 / 9 : ℝ) * ε * c.1 m : ℝ) : ℂ), by ring, ?_⟩
        rw [← hlin_m']
        have hlin_cont : Continuous (fun z => (lin_c z : ℂ)) := by
          have hg_c : Continuous (fun x : ℝ => ((gOf c) (x : ℂ)).re) :=
            Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
              ((gOf c).holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
                Complex.continuous_ofReal.continuousAt)
          exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            (((hg_c.comp Complex.continuous_re).add
              (hg_c.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))).add
              (hg_c.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im))))))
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
          (fun z => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hA (gOf c) (hgM_of c) ε hε').2.2.2.2.2.2.2.2.2.2.2.2.2.1 z)
          (((m : ℕ) + 1 : ℕ) : ℂ)
        exact hbd.trans (by
          have h1 : K_E ≤ K_tot := by dsimp only [K_tot]; exact le_mul_of_one_le_right hKE (le_max_left 1 M)
          nlinarith [sq_nonneg ε])
      · -- Mode remainder Lipschitz bound `≤ K_tot * ε² * ‖c₁ - c₂‖`
        intro c₁ c₂ m
        let lin_of (c : BMB N) : ℂ → ℝ := fun z =>
          1 + (2 / 9 : ℝ) * ε * (((gOf c) (z.re : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re +
            ((gOf c) ((-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im : ℝ) : ℂ)).re)
        have hlm : ∀ c : BMB N, torusFourierCoeffR GammaHex (lin_of c) (((m : ℕ) + 1 : ℕ) : ℂ) =
            (((1 / 9 : ℝ) * ε * c.1 m : ℝ) : ℂ) := fun c => by
          have h := (cubic_lin_fourier (gOf c) ε).2.2.2 ((m : ℕ) + 1) (by omega)
          dsimp only [gOf, profileGcAdmissible] at h
          rw [fourier_profileGc_mode c.1 m] at h
          have hr : (2 / 9 : ℝ) * ε * (c.1 m / 2) = (1 / 9 : ℝ) * ε * c.1 m := by ring
          simpa [lin_of, gOf, profileGcAdmissible, hr] using h
        rw [← hlm c₁, ← hlm c₂]
        have hlin_c : ∀ c : BMB N, Continuous (fun z => (lin_of c z : ℂ)) := fun c => by
          have hg_c : Continuous (fun x : ℝ => ((gOf c) (x : ℂ)).re) :=
            Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x =>
              ((gOf c).holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((x : ℂ)).im| < 1; simp))).continuousAt.comp
                Complex.continuous_ofReal.continuousAt)
          exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
            (((hg_c.comp Complex.continuous_re).add
              (hg_c.comp ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)))).add
              (hg_c.comp ((continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im))))))
        have hE_eq : ∀ c : BMB N, torusFourierCoeffR GammaHex (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) -
            torusFourierCoeffR GammaHex (lin_of c) (((m : ℕ) + 1 : ℕ) : ℂ) =
            torusFourierCoeff GammaHex (fun z => ((Λfam c) z - lin_of c z : ℝ)) (((m : ℕ) + 1 : ℕ) : ℂ) := fun c => by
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
          have h1 := torusFourierCoeff_add GammaHex
            (f := fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ))
            (g := fun z => -(((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ))
            hc1 hc2.neg (((m : ℕ) + 1 : ℕ) : ℂ)
          have h2 := torusFourierCoeff_const_mul GammaHex (-1 : ℂ) (fun z => (((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) (((m : ℕ) + 1 : ℕ) : ℂ)
          simp only [neg_mul, one_mul] at h2
          have h3 : (fun z => (((Λfam c₁) z - lin_of c₁ z : ℝ) : ℂ) + -(((Λfam c₂) z - lin_of c₂ z : ℝ) : ℂ)) =
              fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ) := by
            funext z; push_cast; ring
          rw [← h3, h1, h2]; ring
        rw [hsub_c]
        have hdiff := (profileGc_uniform_and_lip hN).2 c₁.1 c₂.1
        have hlip2 := (hB (gOf c₁) (gOf c₂) (hgM_of c₁) (hgM_of c₂) ε hε' (M * ‖c₁.1 - c₂.1‖) (by positivity) hdiff).2
        have hbd := torusFourierCoeff_norm_le GammaHex
          (f := fun z => ((((Λfam c₁) z - lin_of c₁ z) - ((Λfam c₂) z - lin_of c₂ z) : ℝ) : ℂ))
          (by positivity : 0 ≤ K_E * ε ^ 2 * (M * ‖c₁.1 - c₂.1‖))
          (fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlip2 z) (((m : ℕ) + 1 : ℕ) : ℂ)
        exact hbd.trans (by
          have h1 : K_E * M ≤ K_tot := by dsimp only [K_tot]; exact mul_le_mul_of_nonneg_left (le_max_right 1 M) hKE
          have hnn : 0 ≤ ε ^ 2 * ‖c₁.1 - c₂.1‖ := by positivity
          calc K_E * ε ^ 2 * (M * ‖c₁.1 - c₂.1‖) = (K_E * M) * (ε ^ 2 * ‖c₁.1 - c₂.1‖) := by ring
            _ ≤ K_tot * (ε ^ 2 * ‖c₁.1 - c₂.1‖) := mul_le_mul_of_nonneg_right h1 hnn
            _ = K_tot * ε ^ 2 * ‖c₁.1 - c₂.1‖ := by ring)

/-- Theorem 1.1 (proved): Gromov--Hausdorff topological embedding of `B_N^{MB}` on `𝕋²_hex`. -/
theorem theorem_1_1_cubic_gh_embedding_proved
    (hMS : MyersSteenrodTorus GammaHex) (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 4 → ℂ → ℝ),
        (∀ c : BMB N,
          IsCubicCounterexampleFor (profileGc N c.1) ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 3 (Ffam c)) E 12)) ∧
        Topology.IsEmbedding (fun c : BMB N => toGHSpaceConformal GammaHex (Λfam c)) := by
  obtain ⟨εN, hεN, hfam⟩ := theorem_1_1_cubic_disproof_proved.2 N hN
  have : CompactSpace (BMB N) := isCompact_iff_compactSpace.mp (nonvacuity_BMB_proved N hN).2
  refine ⟨εN, hεN, fun ε hε => ?_⟩
  obtain ⟨Λfam, Ffam, hce, hcont, hsep⟩ := hfam ε hε
  refine ⟨Λfam, Ffam, hce, ?_⟩
  exact (isClosedEmbedding_toGHSpaceConformal_of_MyersSteenrod GammaHex hMS Λfam
    (fun c => contDiff_iff_contDiffAt.mpr fun z => ((hce c).1.1 z (Set.mem_univ _)).contDiffAt)
    hcont hsep).isEmbedding

end BKFTorus.Proofs
