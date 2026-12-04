module

/-
BKFTorus/Proofs/HodographAndMorseBott.lean — Generic compact-box C¹ & Lipschitz bounds for
(TS_d) solutions, global real-analytic Γ-equivariant hodograph recovery, real-analytic first
integral {H, F_n} = 0, O(ε² Δg) remainder Lipschitz stability, and Morse--Bott 4n critical circles.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.QuasiperiodicityStability
public import BKFTorus.Proofs.RiemannInvariant
public import BKFTorus.Proofs.ProfileAndGH
public import BKFTorus.Proofs.FourierExclusion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate
open Set Filter Topology Metric BKFTorus

/-! ### 1. Compact-box `O_{C¹}(ε)` and `O_{C⁰}(ε Δg)` estimates for `(TS_d)` solutions -/

/-- Compact complex box `{ξ : Fin d → ℂ | ∀ j, |(ξ j).re| ≤ R ∧ |(ξ j).im| ≤ δ}`. -/
def complexBox (d : ℕ) (R δ : ℝ) : Set (Fin d → ℂ) :=
  {ξ | ∀ j, |(ξ j).re| ≤ R ∧ |(ξ j).im| ≤ δ}

lemma complexBox_subset_stripD {d : ℕ} {R δ : ℝ} (hδ : δ < 1 / 2) :
    complexBox d R δ ⊆ stripD d := fun _ hξ j => (hξ j).2.trans_lt hδ

lemma isCompact_complexBox (d : ℕ) (R δ : ℝ) : IsCompact (complexBox d R δ) := by
  have heq : complexBox d R δ =
      Set.pi Set.univ (fun _ : Fin d => {z : ℂ | |z.re| ≤ R} ∩ {z : ℂ | |z.im| ≤ δ}) := by
    ext ξ; simp [complexBox]
  rw [heq]
  apply isCompact_univ_pi; intro _
  have hsub : ({z : ℂ | |z.re| ≤ R} ∩ {z : ℂ | |z.im| ≤ δ}) ⊆ Metric.closedBall (0 : ℂ) (|R| + |δ|) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hre : |z.re| ≤ R := hz.1
    have him : |z.im| ≤ δ := hz.2
    linarith [h1, hre, him, le_abs_self R, le_abs_self δ]
  have hcl : IsClosed ({z : ℂ | |z.re| ≤ R} ∩ {z : ℂ | |z.im| ≤ δ}) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  exact (isCompact_closedBall (0 : ℂ) (|R| + |δ|)).of_isClosed_subset hcl hsub

/-- Complex-segment FTC along a single coordinate `j` inside `stripD d`. -/
lemma norm_sub_holo_coord_segment {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (stripD d))
    {ξ : Fin d → ℂ} {j : Fin d} {w₁ w₂ : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Function.update ξ j (w₁ + (t : ℂ) * (w₂ - w₁)) ∈ stripD d ∧
      ‖fderiv ℂ F (Function.update ξ j (w₁ + (t : ℂ) * (w₂ - w₁))) (Pi.single j 1)‖ ≤ K) :
    ‖F (Function.update ξ j w₂) - F (Function.update ξ j w₁)‖ ≤ K * ‖w₂ - w₁‖ := by
  have _ := hK
  have hUopen : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  let γ : ℝ → Fin d → ℂ := fun t => Function.update ξ j (w₁ + (t : ℂ) * (w₂ - w₁))
  let h : ℝ → ℂ := fun t => F (γ t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Pi.single j (w₂ - w₁)) t := by
    intro t
    have hfd : HasFDerivAt (fun u m => γ u m)
        (ContinuousLinearMap.pi fun m => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((Pi.single j (w₂ - w₁) : Fin d → ℂ) m)) t := by
      rw [hasFDerivAt_pi]; intro m
      by_cases hm : m = j
      · subst hm
        have h0 : HasDerivAt (fun u : ℝ => w₁ + (u : ℂ) * (w₂ - w₁)) (1 * (w₂ - w₁)) t :=
          (Complex.ofRealCLM.hasDerivAt.mul_const (w₂ - w₁)).const_add w₁
        have h1 : HasDerivAt (fun u : ℝ => γ u m) (w₂ - w₁) t := by
          simpa [γ] using h0
        convert h1.hasFDerivAt using 1
        ext; simp
      · have h1 : HasDerivAt (fun u : ℝ => γ u m) 0 t := by
          simpa [γ, hm] using hasDerivAt_const t (ξ m)
        convert h1.hasFDerivAt using 1
        ext; simp [hm]
    convert hfd.hasDerivAt using 1
    ext m; simp
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h (fderiv ℂ F (γ t) (Pi.single j 1) * (w₂ - w₁)) t := by
    intro t ht
    have hF_at := hF.differentiableAt (hUopen.mem_nhds (hseg t ht).1)
    have hcomp : HasDerivAt h
        ((fderiv ℂ F (γ t)).restrictScalars ℝ (Pi.single j (w₂ - w₁))) t :=
      (hF_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)
    have hlin : (Pi.single j (w₂ - w₁) : Fin d → ℂ) = (w₂ - w₁) • (Pi.single j (1 : ℂ) : Fin d → ℂ) := by
      ext m; by_cases hm : m = j <;> simp [hm]
    have hval : (fderiv ℂ F (γ t)).restrictScalars ℝ (Pi.single j (w₂ - w₁)) =
        fderiv ℂ F (γ t) (Pi.single j 1) * (w₂ - w₁) := by
      change fderiv ℂ F (γ t) (Pi.single j (w₂ - w₁)) = _
      rw [hlin, map_smul, smul_eq_mul]; ring
    rwa [hval] at hcomp
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := fun t => fderiv ℂ F (γ t) (Pi.single j 1) * (w₂ - w₁))
    (s := Set.Icc (0 : ℝ) 1) (C := K * ‖w₂ - w₁‖)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hseg t ht).2 (norm_nonneg _))
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : h 0 = F (Function.update ξ j w₁) := by simp [h, γ]
  have h1 : h 1 = F (Function.update ξ j w₂) := by simp [h, γ]
  rw [h0, h1] at hlip
  simpa [Real.norm_of_nonneg zero_le_one] using hlip

/-- Telescoping a function `F` from `Pi.single m (ξ m)` to `ξ` in `d` coordinate steps. -/
private lemma norm_sub_from_axis_box {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (stripD d))
    {R δ : ℝ} (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    {ξ : Fin d → ℂ} (hξ : ξ ∈ complexBox d R δ) (m : Fin d) {K : ℝ} (hK : 0 ≤ K)
    (hder : ∀ j : Fin d, j ≠ m → ∀ η ∈ complexBox d R δ, ‖fderiv ℂ F η (Pi.single j 1)‖ ≤ K) :
    ‖F ξ - F (Pi.single m (ξ m))‖ ≤ ((d : ℝ) - 1) * (R + δ) * K := by
  let pt : ℕ → Fin d → ℂ := fun k i =>
    if i = m ∨ (i : ℕ) < k then ξ i else 0
  have hpt_box : ∀ k, pt k ∈ complexBox d R δ := by
    intro k i; dsimp only [pt]; split_ifs
    · exact hξ i
    · simp [hR, hδ0]
  have hpt_0 : pt 0 = Pi.single m (ξ m) := by
    ext i; dsimp only [pt]; by_cases hm : i = m
    · subst hm; simp
    · simp [hm]
  have hpt_d : pt d = ξ := by
    ext i; dsimp only [pt]; rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inr i.isLt) h)]
  have hstep : ∀ k : ℕ, (hk : k < d) →
      ‖F (pt (k + 1)) - F (pt k)‖ ≤ if (⟨k, hk⟩ : Fin d) = m then 0 else K * (R + δ) := by
    intro k hk
    let j : Fin d := ⟨k, hk⟩
    by_cases hjm : j = m
    · rw [ite_eq_left_iff.mpr (fun h => absurd hjm h)]
      have heq : pt (k + 1) = pt k := by
        ext i; dsimp only [pt]
        by_cases him : i = m
        · simp [him]
        · have hne : (i : ℕ) ≠ k := fun h => him (Fin.ext (by simpa [j] using h.trans (congrArg Fin.val hjm)))
          have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
          simp [him, hiff]
      rw [heq, sub_self, norm_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hjm)]
      have hupd0 : Function.update (pt k) j 0 = pt k := by
        ext i; by_cases hij : i = j
        · subst hij; simp [pt, hjm, j]
        · simp [Function.update_of_ne hij]
      have hupd1 : Function.update (pt k) j (ξ j) = pt (k + 1) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [pt, j]
        · simp only [Function.update_of_ne hij, pt]
          have hne : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
          have hiff : (i : ℕ) < k ↔ (i : ℕ) < k + 1 := by omega
          simp [hiff]
      have hlhs : F (pt (k + 1)) - F (pt k) =
          F (Function.update (pt k) j (ξ j)) - F (Function.update (pt k) j 0) := by
        rw [hupd1, hupd0]
      rw [hlhs]
      have hseg := norm_sub_holo_coord_segment hF (ξ := pt k) (j := j) (w₁ := 0) (w₂ := ξ j) hK (by
        intro t ht
        have hbox : Function.update (pt k) j (0 + (t : ℂ) * (ξ j - 0)) ∈ complexBox d R δ := by
          intro i; by_cases hij : i = j
          · subst hij
            simp only [Function.update_self, zero_add, sub_zero, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul,
              abs_of_nonneg ht.1]
            exact ⟨by nlinarith [ht.2, (hξ j).1, abs_nonneg (ξ j).re],
                   by nlinarith [ht.2, (hξ j).2, abs_nonneg (ξ j).im]⟩
          · rw [Function.update_of_ne hij]; exact hpt_box k i
        exact ⟨complexBox_subset_stripD hδ hbox, hder j hjm _ hbox⟩)
      have hnorm_le : ‖ξ j - 0‖ ≤ R + δ := by
        rw [sub_zero]
        exact (Complex.norm_le_abs_re_add_abs_im (ξ j)).trans (add_le_add (hξ j).1 (hξ j).2)
      exact hseg.trans (mul_le_mul_of_nonneg_left hnorm_le hK)
  have hsum : ‖F (pt d) - F (pt 0)‖ ≤
      ∑ k ∈ Finset.range d, ‖F (pt (k + 1)) - F (pt k)‖ := by
    have htelesc : F (pt d) - F (pt 0) = ∑ k ∈ Finset.range d, (F (pt (k + 1)) - F (pt k)) :=
      (Finset.sum_range_sub (fun k => F (pt k)) d).symm
    rw [htelesc]; exact norm_sum_le _ _
  have hfin : ∑ k ∈ Finset.range d, ‖F (pt (k + 1)) - F (pt k)‖ ≤
      ∑ j : Fin d, if j = m then 0 else K * (R + δ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ‖F (pt (k + 1)) - F (pt k)‖)]
    exact Finset.sum_le_sum (fun j _ => hstep j.1 j.2)
  have heval : (∑ j : Fin d, if j = m then (0 : ℝ) else K * (R + δ)) = ((d : ℝ) - 1) * (R + δ) * K := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun j : Fin d => ¬j = m)).card = d - 1 := by
      have : Finset.univ.filter (fun j : Fin d => ¬j = m) = Finset.univ.erase m := by
        ext j; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt m.pos
    rw [hcard, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]; ring
  rw [hpt_d, hpt_0] at hsum
  exact hsum.trans (hfin.trans heval.le)

/-- Compact-box `O(ε)` bound `‖S ξ m - ξ m‖ ≤ C * ε` for any `(TS_d)` solution `S` whose
axis data satisfy `‖φ_m - id‖_α ≤ K_ax * ε`. -/
lemma ts_box_diff_id_bound {d : ℕ} (hd : 1 ≤ d) {C0 ε R K_ax : ℝ}
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hR : 0 ≤ R) (hKax : 0 ≤ K_ax)
    {sys : CompatibleTS d C0 ε} {S : (Fin d → ℂ) → (Fin d → ℂ)}
    (hS : IsTSSolution sys S) (φ : Fin d → HInftyAlpha)
    (hax : ∀ m : Fin d, ∀ z ∈ stripHalf, S (Pi.single m z) m = φ m z)
    (hφ_close : ∀ m : Fin d, weightedDiffNorm (φ m) phi0HInfty ≤ K_ax * ε)
    (hsmall : 3 * ((d : ℝ) - 1) * (R + 3 / 8) * C0 * ε ≤ 1 / 2) :
    ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d,
      ‖S ξ m - ξ m‖ ≤
        2 * (Real.exp (alphaWeight * R) * K_ax +
          3 * ((d : ℝ) - 1) * (R + 3 / 8) ^ 2 * C0) * ε := by
  have _ := hKax
  have hcomp : IsCompact (complexBox d R (3 / 8)) := isCompact_complexBox d R (3 / 8)
  have hsub : complexBox d R (3 / 8) ⊆ stripD d := complexBox_subset_stripD (by norm_num)
  have hbdd_m : ∀ m : Fin d, ∃ B : ℝ, ∀ ξ ∈ complexBox d R (3 / 8), ‖S ξ m - ξ m‖ ≤ B := by
    intro m
    have hcont : ContinuousOn (fun ξ => S ξ m - ξ m) (complexBox d R (3 / 8)) :=
      ((hS.1 m).continuousOn.sub (continuous_apply m).continuousOn).mono hsub
    exact hcomp.exists_bound_of_continuousOn hcont
  choose Bf hBf using hbdd_m
  let Bmax : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun m => max (Bf m) 0)
  let vals : Set ℝ := {r : ℝ | ∃ ξ ∈ complexBox d R (3 / 8), ∃ m : Fin d, r = ‖S ξ m - ξ m‖}
  have hne : vals.Nonempty := ⟨‖S 0 ⟨0, hd⟩ - 0‖, 0, fun j => by simp [hR]; norm_num, ⟨0, hd⟩, rfl⟩
  have hbdd : BddAbove vals := ⟨Bmax, by
    rintro r ⟨ξ, hξ, m, rfl⟩
    exact (hBf m ξ hξ).trans ((le_max_left _ _).trans
      (Finset.le_sup' (f := fun j => max (Bf j) 0) (Finset.mem_univ m)))⟩
  let M_D : ℝ := sSup vals
  have hMD_nn : 0 ≤ M_D := le_trans (norm_nonneg _)
    (le_csSup hbdd ⟨0, fun j => by simp [hR]; norm_num, ⟨0, hd⟩, rfl⟩)
  have hMD_ge : ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d, ‖S ξ m - ξ m‖ ≤ M_D := fun ξ hξ m =>
    le_csSup hbdd ⟨ξ, hξ, m, rfl⟩
  have hstep : ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d,
      ‖S ξ m - ξ m‖ ≤
        Real.exp (alphaWeight * R) * K_ax * ε +
        3 * ((d : ℝ) - 1) * (R + 3 / 8) ^ 2 * C0 * ε + (1 / 2 : ℝ) * M_D := by
    intro ξ hξ m
    have hξm_half : ξ m ∈ stripHalf := (hξ m).2.trans_lt (by norm_num)
    have hax_bd : ‖S (Pi.single m (ξ m)) m - ξ m‖ ≤ Real.exp (alphaWeight * R) * K_ax * ε := by
      rw [hax m (ξ m) hξm_half]
      have h1 := (exp_mul_norm_sub_le_weightedDiffNorm (φ m) phi0HInfty hξm_half).trans (hφ_close m)
      have hphi0 : phi0HInfty (ξ m) = ξ m := mkHInftyAlpha_apply hξm_half
      rw [hphi0] at h1
      have hexp : Real.exp (alphaWeight * |(ξ m).re|) ≤ Real.exp (alphaWeight * R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hξ m).1 (by unfold alphaWeight; norm_num))
      calc ‖φ m (ξ m) - ξ m‖
          = Real.exp (alphaWeight * |(ξ m).re|) * (Real.exp (-alphaWeight * |(ξ m).re|) * ‖φ m (ξ m) - ξ m‖) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (alphaWeight * R) * (K_ax * ε) :=
            mul_le_mul hexp h1 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
        _ = Real.exp (alphaWeight * R) * K_ax * ε := by ring
    have hK_nn : 0 ≤ C0 * ε * (3 * M_D + 3 * (R + 3 / 8)) := by positivity
    have hfrom := norm_sub_from_axis_box (hS.1 m) hR (by norm_num) (by norm_num) hξ m hK_nn (by
      intro j hjm η hη
      rw [hS.2 m j hjm.symm η (hsub hη), norm_mul]
      have hΓ := sys.bound_Γ m j hjm.symm η (hsub hη)
      have hc := sys.bound_c m j hjm.symm η (hsub hη)
      have hSj : ‖S η j‖ ≤ M_D + (R + 3 / 8) := by
        have h1 := hMD_ge η hη j
        have h2 : ‖η j‖ ≤ R + 3 / 8 := (Complex.norm_le_abs_re_add_abs_im (η j)).trans (add_le_add (hη j).1 (hη j).2)
        have h3 : ‖S η j‖ ≤ ‖S η j - η j‖ + ‖η j‖ := by
          simpa [sub_add_cancel] using norm_add_le (S η j - η j) (η j)
        linarith
      have hSm : ‖S η m‖ ≤ M_D + (R + 3 / 8) := by
        have h1 := hMD_ge η hη m
        have h2 : ‖η m‖ ≤ R + 3 / 8 := (Complex.norm_le_abs_re_add_abs_im (η m)).trans (add_le_add (hη m).1 (hη m).2)
        have h3 : ‖S η m‖ ≤ ‖S η m - η m‖ + ‖η m‖ := by
          simpa [sub_add_cancel] using norm_add_le (S η m - η m) (η m)
        linarith
      have hbr : ‖S η j - sys.cCoef m j η * S η m‖ ≤ 3 * M_D + 3 * (R + 3 / 8) := by
        have h1 := norm_sub_le (S η j) (sys.cCoef m j η * S η m)
        rw [norm_mul] at h1
        have h2 := mul_le_mul hc hSm (norm_nonneg _) (by norm_num)
        linarith
      exact mul_le_mul hΓ hbr (norm_nonneg _) (mul_nonneg hC0 hε))
    have htri : ‖S ξ m - ξ m‖ ≤ ‖S ξ m - S (Pi.single m (ξ m)) m‖ + ‖S (Pi.single m (ξ m)) m - ξ m‖ := by
      rw [show S ξ m - ξ m = (S ξ m - S (Pi.single m (ξ m)) m) + (S (Pi.single m (ξ m)) m - ξ m) by ring]
      exact norm_add_le _ _
    have hmul : ((d : ℝ) - 1) * (R + 3 / 8) * (C0 * ε * (3 * M_D + 3 * (R + 3 / 8))) ≤
        3 * ((d : ℝ) - 1) * (R + 3 / 8) ^ 2 * C0 * ε + (1 / 2 : ℝ) * M_D := by
      have heq : ((d : ℝ) - 1) * (R + 3 / 8) * (C0 * ε * (3 * M_D + 3 * (R + 3 / 8))) =
          3 * ((d : ℝ) - 1) * (R + 3 / 8) ^ 2 * C0 * ε +
          (3 * ((d : ℝ) - 1) * (R + 3 / 8) * C0 * ε) * M_D := by ring
      rw [heq]; nlinarith only [hsmall, hMD_nn]
    linarith only [htri, hfrom, hax_bd, hmul]
  have hMD_le : M_D ≤ 2 * (Real.exp (alphaWeight * R) * K_ax +
      3 * ((d : ℝ) - 1) * (R + 3 / 8) ^ 2 * C0) * ε := by
    have hsup : M_D ≤ Real.exp (alphaWeight * R) * K_ax * ε +
        3 * ((d : ℝ) - 1) * (R + 3 / 8) ^ 2 * C0 * ε + (1 / 2 : ℝ) * M_D :=
      csSup_le hne (by rintro r ⟨ξ, hξ, m, rfl⟩; exact hstep ξ hξ m)
    linarith only [hsup]
  intro ξ hξ m
  exact (hMD_ge ξ hξ m).trans hMD_le

/-- Cauchy derivative bound on `complexBox d (R - 1/4) (1/4)` from a uniform bound `M_F` on
`complexBox d R (3/8)`. -/
lemma holo_box_deriv_bound {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (stripD d)) {R M_F : ℝ} (hR : 1 / 4 ≤ R) (hMF : 0 ≤ M_F)
    (hbd : ∀ ξ ∈ complexBox d R (3 / 8), ‖F ξ‖ ≤ M_F) :
    ∀ ξ ∈ complexBox d (R - 1 / 4) (1 / 4), ∀ j : Fin d,
      ‖fderiv ℂ F ξ (Pi.single j 1)‖ ≤ 8 * M_F := by
  have _ := hR; have _ := hMF
  intro ξ hξ j
  have hUopen : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  let g : ℂ → ℂ := fun z => F (Function.update ξ j z)
  have hg_diff : DifferentiableOn ℂ g stripHalf := by
    intro z hz
    have hstrip : Function.update ξ j z ∈ stripD d := by
      intro i; by_cases hij : i = j
      · rcases hij with rfl; rw [Function.update_self]; exact hz
      · rw [Function.update_of_ne hij]; exact (hξ i).2.trans_lt (by norm_num)
    have hupd : DifferentiableAt ℂ (fun w : ℂ => Function.update ξ j w) z := by
      rw [differentiableAt_pi]; intro i; by_cases hij : i = j
      · rcases hij with rfl; simp
      · simp [hij]
    exact ((hF.differentiableAt (hUopen.mem_nhds hstrip)).comp z hupd).differentiableWithinAt
  have hder_eq : fderiv ℂ F ξ (Pi.single j 1) = deriv g (ξ j) := by
    have hξ_strip : ξ ∈ stripD d := complexBox_subset_stripD (by norm_num : (1 / 4 : ℝ) < 1 / 2) hξ
    have hF_at := hF.differentiableAt (hUopen.mem_nhds hξ_strip)
    have hupd : HasDerivAt (fun w : ℂ => Function.update ξ j w) (Pi.single j 1) (ξ j) := by
      have hfd : HasFDerivAt (fun w m => Function.update ξ j w m)
          (ContinuousLinearMap.pi fun m => ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            ((Pi.single j (1 : ℂ) : Fin d → ℂ) m)) (ξ j) := by
        rw [hasFDerivAt_pi]; intro m; by_cases hm : m = j
        · rcases hm with rfl; convert (hasDerivAt_id (ξ m)).hasFDerivAt using 1
          · funext w; simp
          · ext; simp
        · convert (hasDerivAt_const (ξ j) (ξ m)).hasFDerivAt using 1
          · funext w; simp [hm]
          · ext; simp [hm]
      convert hfd.hasDerivAt using 1; ext m; simp
    have hF_at' : HasFDerivAt F (fderiv ℂ F ξ) (Function.update ξ j (ξ j)) := by
      rw [Function.update_eq_self]; exact hF_at.hasFDerivAt
    have hcomp : HasDerivAt g (fderiv ℂ F ξ (Pi.single j 1)) (ξ j) :=
      hF_at'.comp_hasDerivAt (ξ j) hupd
    exact hcomp.deriv.symm
  rw [hder_eq]
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hball_sub : Metric.closedBall (ξ j) (1 / 8) ⊆ stripHalf := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have him : |(w - ξ j).im| ≤ 1 / 8 := (Complex.abs_im_le_norm _).trans hw
    have h2 : |w.im| ≤ |(w - ξ j).im| + |(ξ j).im| := by simpa using abs_add_le (w - ξ j).im (ξ j).im
    show |w.im| < 1 / 2
    linarith [(hξ j).2]
  have hcderiv_eq : deriv g (ξ j) = Complex.cderiv (1 / 8) g (ξ j) :=
    (Complex.cderiv_eq_deriv isOpen_stripHalf hg_diff hr hball_sub).symm
  have havg := cderiv_eq_circleAvg (f := g) (z := ξ j) hr
  rw [hcderiv_eq, havg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * (1 / 8))]
  have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(θ : ℂ) * Complex.I) *
        g (ξ j + ((1 / 8 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M_F * (2 * Real.pi) := by
    calc _ ≤ M_F * |2 * Real.pi - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro θ _
          let w : ℂ := ξ j + ((1 / 8 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hw_dist : ‖w - ξ j‖ = 1 / 8 := by
            simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hr, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hbox : Function.update ξ j w ∈ complexBox d R (3 / 8) := by
            intro i; by_cases hij : i = j
            · rcases hij with rfl; rw [Function.update_self]
              have hre : |(w - ξ i).re| ≤ 1 / 8 := (Complex.abs_re_le_norm _).trans hw_dist.le
              have him : |(w - ξ i).im| ≤ 1 / 8 := (Complex.abs_im_le_norm _).trans hw_dist.le
              have h1 : |w.re| ≤ |(w - ξ i).re| + |(ξ i).re| := by simpa using abs_add_le (w - ξ i).re (ξ i).re
              have h2 : |w.im| ≤ |(w - ξ i).im| + |(ξ i).im| := by simpa using abs_add_le (w - ξ i).im (ξ i).im
              exact ⟨by linarith [(hξ i).1], by linarith [(hξ i).2]⟩
            · rw [Function.update_of_ne hij]
              exact ⟨by linarith [(hξ i).1], by linarith [(hξ i).2]⟩
          rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hbd _ hbox
      _ = M_F * (2 * Real.pi) := by rw [sub_zero, abs_of_pos (by positivity)]
  calc (2 * Real.pi * (1 / 8))⁻¹ *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) *
            g (ξ j + ((1 / 8 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi * (1 / 8))⁻¹ * (M_F * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 8 * M_F := by field_simp [Real.pi_ne_zero]

/-- Compact-box perturbation bound for two `(TS_d)` solutions `S₁, S₂` with different systems
and possibly different axis data. -/
lemma ts_box_perturbation_bound {d : ℕ} (hd : 1 ≤ d) {C0 ε R η_ax η_Γ η_c M_S2 : ℝ}
    (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hR : 0 ≤ R) (_hax_nn : 0 ≤ η_ax)
    (hΓ_nn : 0 ≤ η_Γ) (hc_nn : 0 ≤ η_c) (hM2 : 0 ≤ M_S2)
    {sys₁ sys₂ : CompatibleTS d C0 ε} {S₁ S₂ : (Fin d → ℂ) → (Fin d → ℂ)}
    (hS₁ : IsTSSolution sys₁ S₁) (hS₂ : IsTSSolution sys₂ S₂)
    (hax_diff : ∀ m : Fin d, ∀ z : ℂ, |z.re| ≤ R → |z.im| ≤ 3 / 8 →
      ‖S₁ (Pi.single m z) m - S₂ (Pi.single m z) m‖ ≤ η_ax)
    (hS2_bd : ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d, ‖S₂ ξ m‖ ≤ M_S2)
    (hΓ_diff : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ η_Γ)
    (hc_diff : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ η_c)
    (hsmall : 3 * ((d : ℝ) - 1) * (R + 3 / 8) * C0 * ε ≤ 1 / 2) :
    ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d,
      ‖S₁ ξ m - S₂ ξ m‖ ≤
        2 * (η_ax + ((d : ℝ) - 1) * (R + 3 / 8) * (3 * η_Γ + C0 * ε * η_c) * M_S2) := by
  have hcomp : IsCompact (complexBox d R (3 / 8)) := isCompact_complexBox d R (3 / 8)
  have hsub : complexBox d R (3 / 8) ⊆ stripD d := complexBox_subset_stripD (by norm_num)
  have hbdd_m : ∀ m : Fin d, ∃ B : ℝ, ∀ ξ ∈ complexBox d R (3 / 8), ‖S₁ ξ m - S₂ ξ m‖ ≤ B := by
    intro m
    have hcont : ContinuousOn (fun ξ => S₁ ξ m - S₂ ξ m) (complexBox d R (3 / 8)) :=
      ((hS₁.1 m).continuousOn.sub (hS₂.1 m).continuousOn).mono hsub
    exact hcomp.exists_bound_of_continuousOn hcont
  choose Bf hBf using hbdd_m
  let Bmax : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun m => max (Bf m) 0)
  let vals : Set ℝ := {r : ℝ | ∃ ξ ∈ complexBox d R (3 / 8), ∃ m : Fin d, r = ‖S₁ ξ m - S₂ ξ m‖}
  have hne : vals.Nonempty := ⟨‖S₁ 0 ⟨0, hd⟩ - S₂ 0 ⟨0, hd⟩‖, 0, fun j => by simp [hR]; norm_num, ⟨0, hd⟩, rfl⟩
  have hbdd : BddAbove vals := ⟨Bmax, by
    rintro r ⟨ξ, hξ, m, rfl⟩
    exact (hBf m ξ hξ).trans ((le_max_left _ _).trans
      (Finset.le_sup' (f := fun j => max (Bf j) 0) (Finset.mem_univ m)))⟩
  let M_Δ : ℝ := sSup vals
  have hMΔ_nn : 0 ≤ M_Δ := le_trans (norm_nonneg _)
    (le_csSup hbdd ⟨0, fun j => by simp [hR]; norm_num, ⟨0, hd⟩, rfl⟩)
  have hMΔ_ge : ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d, ‖S₁ ξ m - S₂ ξ m‖ ≤ M_Δ := fun ξ hξ m =>
    le_csSup hbdd ⟨ξ, hξ, m, rfl⟩
  have hUopen : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hstep : ∀ ξ ∈ complexBox d R (3 / 8), ∀ m : Fin d,
      ‖S₁ ξ m - S₂ ξ m‖ ≤
        η_ax + ((d : ℝ) - 1) * (R + 3 / 8) * (3 * η_Γ + C0 * ε * η_c) * M_S2 + (1 / 2 : ℝ) * M_Δ := by
    intro ξ hξ m
    have hax_b := hax_diff m (ξ m) (hξ m).1 (hξ m).2
    have hK_nn : 0 ≤ 3 * C0 * ε * M_Δ + (3 * η_Γ + C0 * ε * η_c) * M_S2 := by positivity
    have hfrom := norm_sub_from_axis_box (F := fun ζ => S₁ ζ m - S₂ ζ m) ((hS₁.1 m).sub (hS₂.1 m)) hR (by norm_num) (by norm_num) hξ m hK_nn (by
      intro j hjm η hη
      have hηs := hsub hη
      have hfd_sub : fderiv ℂ (fun ζ => S₁ ζ m - S₂ ζ m) η (Pi.single j 1) =
          fderiv ℂ (fun ζ => S₁ ζ m) η (Pi.single j 1) - fderiv ℂ (fun ζ => S₂ ζ m) η (Pi.single j 1) := by
        have h1 := (hS₁.1 m).differentiableAt (hUopen.mem_nhds hηs)
        have h2 := (hS₂.1 m).differentiableAt (hUopen.mem_nhds hηs)
        exact congrArg (fun L => L (Pi.single j 1)) (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
      rw [hfd_sub, hS₁.2 m j hjm.symm η hηs, hS₂.2 m j hjm.symm η hηs]
      have hsp : sys₁.Γcoef m j η * (S₁ η j - sys₁.cCoef m j η * S₁ η m) -
          sys₂.Γcoef m j η * (S₂ η j - sys₂.cCoef m j η * S₂ η m) =
          sys₁.Γcoef m j η * ((S₁ η j - S₂ η j) - sys₁.cCoef m j η * (S₁ η m - S₂ η m)) +
          (sys₁.Γcoef m j η - sys₂.Γcoef m j η) * (S₂ η j - sys₂.cCoef m j η * S₂ η m) -
          sys₁.Γcoef m j η * ((sys₁.cCoef m j η - sys₂.cCoef m j η) * S₂ η m) := by ring
      rw [hsp]
      have hΓ1 := sys₁.bound_Γ m j hjm.symm η hηs
      have hc1 := sys₁.bound_c m j hjm.symm η hηs
      have hc2 := sys₂.bound_c m j hjm.symm η hηs
      have hΔΓ := hΓ_diff m j hjm.symm η hηs
      have hΔc := hc_diff m j hjm.symm η hηs
      have h1 : ‖sys₁.Γcoef m j η * ((S₁ η j - S₂ η j) - sys₁.cCoef m j η * (S₁ η m - S₂ η m))‖ ≤
          3 * C0 * ε * M_Δ := by
        rw [norm_mul]
        have hb : ‖(S₁ η j - S₂ η j) - sys₁.cCoef m j η * (S₁ η m - S₂ η m)‖ ≤ 3 * M_Δ := by
          have ht := norm_sub_le (S₁ η j - S₂ η j) (sys₁.cCoef m j η * (S₁ η m - S₂ η m))
          rw [norm_mul] at ht
          have hm := mul_le_mul hc1 (hMΔ_ge η hη m) (norm_nonneg _) (by norm_num)
          linarith [hMΔ_ge η hη j]
        calc _ ≤ (C0 * ε) * (3 * M_Δ) := mul_le_mul hΓ1 hb (norm_nonneg _) (mul_nonneg hC0 hε)
          _ = 3 * C0 * ε * M_Δ := by ring
      have h2 : ‖(sys₁.Γcoef m j η - sys₂.Γcoef m j η) * (S₂ η j - sys₂.cCoef m j η * S₂ η m)‖ ≤
          3 * η_Γ * M_S2 := by
        rw [norm_mul]
        have hb : ‖S₂ η j - sys₂.cCoef m j η * S₂ η m‖ ≤ 3 * M_S2 := by
          have ht := norm_sub_le (S₂ η j) (sys₂.cCoef m j η * S₂ η m)
          rw [norm_mul] at ht
          have hm := mul_le_mul hc2 (hS2_bd η hη m) (norm_nonneg _) (by norm_num)
          linarith [hS2_bd η hη j]
        calc _ ≤ η_Γ * (3 * M_S2) := mul_le_mul hΔΓ hb (norm_nonneg _) hΓ_nn
          _ = 3 * η_Γ * M_S2 := by ring
      have h3 : ‖sys₁.Γcoef m j η * ((sys₁.cCoef m j η - sys₂.cCoef m j η) * S₂ η m)‖ ≤
          C0 * ε * η_c * M_S2 := by
        rw [norm_mul, norm_mul]
        have hm := mul_le_mul hΔc (hS2_bd η hη m) (norm_nonneg _) hc_nn
        calc _ ≤ (C0 * ε) * (η_c * M_S2) :=
              mul_le_mul hΓ1 hm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC0 hε)
          _ = C0 * ε * η_c * M_S2 := by ring
      have ht1 := norm_sub_le
        (sys₁.Γcoef m j η * ((S₁ η j - S₂ η j) - sys₁.cCoef m j η * (S₁ η m - S₂ η m)) +
          (sys₁.Γcoef m j η - sys₂.Γcoef m j η) * (S₂ η j - sys₂.cCoef m j η * S₂ η m))
        (sys₁.Γcoef m j η * ((sys₁.cCoef m j η - sys₂.cCoef m j η) * S₂ η m))
      have ht2 := norm_add_le
        (sys₁.Γcoef m j η * ((S₁ η j - S₂ η j) - sys₁.cCoef m j η * (S₁ η m - S₂ η m)))
        ((sys₁.Γcoef m j η - sys₂.Γcoef m j η) * (S₂ η j - sys₂.cCoef m j η * S₂ η m))
      linarith only [ht1, ht2, h1, h2, h3])
    have htri : ‖S₁ ξ m - S₂ ξ m‖ ≤
        ‖(S₁ ξ m - S₂ ξ m) - (S₁ (Pi.single m (ξ m)) m - S₂ (Pi.single m (ξ m)) m)‖ +
        ‖S₁ (Pi.single m (ξ m)) m - S₂ (Pi.single m (ξ m)) m‖ := by
      simpa [sub_add_cancel] using norm_add_le
        ((S₁ ξ m - S₂ ξ m) - (S₁ (Pi.single m (ξ m)) m - S₂ (Pi.single m (ξ m)) m))
        (S₁ (Pi.single m (ξ m)) m - S₂ (Pi.single m (ξ m)) m)
    have hmul : ((d : ℝ) - 1) * (R + 3 / 8) * (3 * C0 * ε * M_Δ + (3 * η_Γ + C0 * ε * η_c) * M_S2) ≤
        ((d : ℝ) - 1) * (R + 3 / 8) * (3 * η_Γ + C0 * ε * η_c) * M_S2 + (1 / 2 : ℝ) * M_Δ := by
      have heq : ((d : ℝ) - 1) * (R + 3 / 8) * (3 * C0 * ε * M_Δ + (3 * η_Γ + C0 * ε * η_c) * M_S2) =
          ((d : ℝ) - 1) * (R + 3 / 8) * (3 * η_Γ + C0 * ε * η_c) * M_S2 +
          (3 * ((d : ℝ) - 1) * (R + 3 / 8) * C0 * ε) * M_Δ := by ring
      rw [heq]; nlinarith only [hsmall, hMΔ_nn]
    linarith only [htri, hfrom, hax_b, hmul]
  have hMΔ_le : M_Δ ≤ 2 * (η_ax + ((d : ℝ) - 1) * (R + 3 / 8) * (3 * η_Γ + C0 * ε * η_c) * M_S2) := by
    have hsup := csSup_le hne (by rintro r ⟨ξ, hξ, m, rfl⟩; exact hstep ξ hξ m)
    linarith only [hsup]
  intro ξ hξ m
  exact (hMΔ_ge ξ hξ m).trans hMΔ_le

/-! ### 2. Generic real-analytic `Γ`-equivariant hodograph recovery & `(RIn)` PDE -/

private noncomputable def latticeInvCoord (Γ : Lattice2D) (z : ℂ) : Fin 2 → ℝ :=
  ![(z.re * Γ.e2.im - z.im * Γ.e2.re) / Γ.det, (Γ.e1.re * z.im - Γ.e1.im * z.re) / Γ.det]

private lemma coordMap_latticeInvCoord (Γ : Lattice2D) (z : ℂ) :
    Γ.coordMap (latticeInvCoord Γ z) = z := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  apply Complex.ext
  · dsimp only [Lattice2D.coordMap, latticeInvCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hd]; unfold Lattice2D.det; ring
  · dsimp only [Lattice2D.coordMap, latticeInvCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    field_simp [hd]; unfold Lattice2D.det; ring

private lemma latticeInvCoord_coordMap (Γ : Lattice2D) (t : Fin 2 → ℝ) :
    latticeInvCoord Γ (Γ.coordMap t) = t := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  ext i; fin_cases i
  · change ((Γ.coordMap t).re * Γ.e2.im - (Γ.coordMap t).im * Γ.e2.re) / Γ.det = t 0
    simp only [Lattice2D.coordMap, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hd]; unfold Lattice2D.det; ring
  · change (Γ.e1.re * (Γ.coordMap t).im - Γ.e1.im * (Γ.coordMap t).re) / Γ.det = t 1
    simp only [Lattice2D.coordMap, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hd]; unfold Lattice2D.det; ring

private lemma analyticAt_pi_fin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {f : E → Fin d → F} {x : E}
    (hf : ∀ i : Fin d, AnalyticAt ℝ (fun y => f y i) x) : AnalyticAt ℝ f x := by
  have heq : f = ∑ i : Fin d, (fun y => ContinuousLinearMap.single ℝ (fun _ : Fin d => F) i (f y i)) := by
    funext y; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_sum Finset.univ fun i _ =>
    ((ContinuousLinearMap.single ℝ (fun _ : Fin d => F) i).analyticAt _).comp (hf i)

private lemma analyticAt_prodMk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => (f y, g y)) x := by
  have heq : (fun y => (f y, g y)) =
      fun y => ContinuousLinearMap.inl ℝ F G (f y) + ContinuousLinearMap.inr ℝ F G (g y) := by
    funext y; ext <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.inl ℝ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℝ F G).analyticAt _).comp hg)

private lemma analyticAt_real_sqrt {x₀ : ℝ} (hx₀ : 0 < x₀) : AnalyticAt ℝ Real.sqrt x₀ := by
  let y₀ : ℝ := Real.sqrt x₀
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr hx₀
  have hsq_an : AnalyticAt ℝ (fun y : ℝ => y ^ 2) y₀ := analyticAt_id.pow 2
  have hne : (2 * y₀ : ℝ) ≠ 0 := (mul_pos (by norm_num) hy₀_pos).ne'
  let eLin : ℝ ≃ₗ[ℝ] ℝ :=
    { toFun := fun t => (2 * y₀) * t
      invFun := fun t => t / (2 * y₀)
      map_add' := fun a b => by ring
      map_smul' := fun c a => by simp; ring
      left_inv := fun t => by field_simp [hne]
      right_inv := fun t => by field_simp [hne] }
  let E : ℝ ≃L[ℝ] ℝ := eLin.toContinuousLinearEquiv
  have hderiv : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y₀) y₀ := by
    simpa [pow_one] using hasDerivAt_pow 2 y₀
  have hfd : HasFDerivAt (fun y : ℝ => y ^ 2) (E : ℝ →L[ℝ] ℝ) y₀ := by
    refine hderiv.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro t
    simp [E, eLin, mul_comm]
  have hstrict : HasStrictFDerivAt (fun y : ℝ => y ^ 2) (E : ℝ →L[ℝ] ℝ) y₀ :=
    ((hsq_an.contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero).congr_fderiv hfd.fderiv
  let e := hstrict.toOpenPartialHomeomorph (fun y : ℝ => y ^ 2)
  have hy₀_src : y₀ ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have he_y0 : e y₀ = x₀ := Real.sq_sqrt hx₀.le
  have hsymm_an : AnalyticAt ℝ e.symm x₀ := by
    rw [← he_y0]
    exact e.analyticAt_symm' hy₀_src hsq_an hfd.fderiv
  have hsymm_x0 : e.symm x₀ = y₀ := by rw [← he_y0]; exact e.left_inv hy₀_src
  have hev : Real.sqrt =ᶠ[nhds x₀] e.symm := by
    have h1 : ∀ᶠ x in nhds x₀, x ∈ e.target :=
      e.open_target.mem_nhds (by rw [← he_y0]; exact e.map_source hy₀_src)
    have h2 : ∀ᶠ x in nhds x₀, 0 < e.symm x :=
      hsymm_an.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hsymm_x0]; exact hy₀_pos))
    filter_upwards [h1, h2] with x hxt hpos
    have hinv : (e.symm x) ^ 2 = x := e.right_inv hxt
    rw [← hinv, Real.sqrt_sq hpos.le, hinv]
  exact hsymm_an.congr hev.symm

/-- If `f : (Fin d → ℂ) → ℂ` is holomorphic on `stripD d` and real-valued on `ℝ^d`, then
`ξ ↦ (f (fun j => (ξ j : ℂ))).re` is real-analytic on all of `ℝ^d`, with directional derivative
`(fderiv ℂ f (fun j => (ξ j : ℂ)) (Pi.single m 1)).re`. -/
lemma analyticOnNhd_re_of_holo_stripD {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (stripD d))
    (_hreal : ∀ ξ : Fin d → ℝ, (f (fun j => (ξ j : ℂ))).im = 0) :
    AnalyticOnNhd ℝ (fun ξ : Fin d → ℝ => (f (fun j => (ξ j : ℂ))).re) Set.univ ∧
    (∀ (ξ : Fin d → ℝ) (m : Fin d),
      fderiv ℝ (fun η : Fin d → ℝ => (f (fun j => (η j : ℂ))).re) ξ (Pi.single m 1) =
        (fderiv ℂ f (fun j => (ξ j : ℂ)) (Pi.single m 1)).re) := by
  have hUopen : IsOpen (stripD d) := by
    have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hf_an : AnalyticOnNhd ℂ f (stripD d) := analyticOnNhd_of_differentiableOn_fin hUopen hf
  let emb : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)
  have hemb_apply : ∀ ξ : Fin d → ℝ, emb ξ = fun j => (ξ j : ℂ) := fun ξ => rfl
  have hmem : ∀ ξ : Fin d → ℝ, emb ξ ∈ stripD d := fun ξ j => by
    show |((ξ j : ℂ)).im| < 1 / 2; simp
  constructor
  · intro ξ _
    have h1 : AnalyticAt ℝ f (emb ξ) := (hf_an (emb ξ) (hmem ξ)).restrictScalars
    have h2 : AnalyticAt ℝ (fun η : Fin d → ℝ => f (emb η)) ξ := h1.comp (emb.analyticAt ξ)
    exact (Complex.reCLM.analyticAt _).comp h2
  · intro ξ m
    have hf_at : DifferentiableAt ℂ f (emb ξ) := hf.differentiableAt (hUopen.mem_nhds (hmem ξ))
    have hfd := Complex.reCLM.hasFDerivAt.comp ξ ((hf_at.hasFDerivAt.restrictScalars ℝ).comp ξ emb.hasFDerivAt)
    have hval := congrArg (fun L => L (Pi.single m 1)) hfd.fderiv
    have hemb_single : emb (Pi.single m 1) = Pi.single m (1 : ℂ) := by
      ext j; by_cases hj : j = m <;> simp [emb, hj]
    change fderiv ℝ (fun η : Fin d → ℝ => (f (fun j => (η j : ℂ))).re) ξ (Pi.single m 1) =
      (fderiv ℂ f (fun j => (ξ j : ℂ)) (emb (Pi.single m 1))).re at hval
    simpa [hemb_single] using hval

/-- Invertibility of a continuous linear endomorphism `L` of `Fin d → ℝ` satisfying
`‖L v + v‖ ≤ (1 / 2) * ‖v‖`, producing a `ContinuousLinearEquiv` for the block-triangular
map `(dz, dξ) ↦ (dz, A dz + L dξ)` on `ℂ × (Fin d → ℝ)`. -/
private lemma blockTriangularEquiv_of_near_neg_id {d : ℕ}
    (A : ℂ →L[ℝ] (Fin d → ℝ)) (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hL : ∀ v : Fin d → ℝ, ‖L v + v‖ ≤ (1 / 2 : ℝ) * ‖v‖) :
    ∃ E : (ℂ × (Fin d → ℝ)) ≃L[ℝ] (ℂ × (Fin d → ℝ)),
      ∀ p : ℂ × (Fin d → ℝ), E p = (p.1, A p.1 + L p.2) := by
  let M : (ℂ × (Fin d → ℝ)) →L[ℝ] (ℂ × (Fin d → ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ)).prod
      ((A.comp (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ))) +
       (L.comp (ContinuousLinearMap.snd ℝ ℂ (Fin d → ℝ))))
  have hinj : Function.Injective M.toLinearMap := by
    intro p q hpq
    have h1 : p.1 = q.1 := by simpa [M] using congrArg Prod.fst hpq
    have h2 : A p.1 + L p.2 = A q.1 + L q.2 := by simpa [M] using congrArg Prod.snd hpq
    rw [h1] at h2
    have hL0 : L (p.2 - q.2) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (add_left_cancel h2)
    have hnorm := hL (p.2 - q.2)
    rw [hL0, zero_add] at hnorm
    have hzero : ‖p.2 - q.2‖ = 0 := by linarith [norm_nonneg (p.2 - q.2)]
    have hp2 : p.2 = q.2 := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    exact Prod.ext h1 hp2
  have hbij : Function.Bijective M.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eLin : (ℂ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℂ × (Fin d → ℝ)) := LinearEquiv.ofBijective M.toLinearMap hbij
  refine ⟨eLin.toContinuousLinearEquiv, fun p => rfl⟩

/-- Input package for generic real-analytic `Γ`-equivariant hodograph recovery. -/
structure HodographInput (d : ℕ) (Γ : Lattice2D) where
  hd : 1 ≤ d
  C0 : ℝ
  ε : ℝ
  hC0 : 0 ≤ C0
  hε : 0 ≤ ε
  sys : CompatibleTS d C0 ε
  φ0 : Fin d → ℝ
  φang : Fin d → (Fin d → ℂ) → ℂ
  S : (Fin d → ℂ) → (Fin d → ℂ)
  τ1 : Fin d → ℝ
  τ2 : Fin d → ℝ
  R_box : ℝ
  η0 : ℝ
  hη0_nn : 0 ≤ η0
  hη0_lt : η0 < Real.pi / 16
  hR_box : 4 * (‖Γ.e1‖ + ‖Γ.e2‖) + 3 ≤ R_box
  φ_holo : ∀ i, DifferentiableOn ℂ (φang i) (stripD d)
  φ_real : ∀ i, ∀ ξ : Fin d → ℝ, (φang i (fun j => (ξ j : ℂ))).im = 0
  sin_ne : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d, Complex.sin (φang j ξ - φang i ξ) ≠ 0
  Γ_eq : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
    sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ)
  c_eq : ∀ i j, i ≠ j → ∀ ξ ∈ stripD d,
    sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)
  S_sol : IsTSSolution sys S
  S_real : ∀ i, ∀ ξ : Fin d → ℝ, (S (fun j => (ξ j : ℂ)) i).im = 0
  -- Periodicity of `φang` and quasiperiodicity of `S` under `(Γ.e1, τ1)` and `(Γ.e2, τ2)`
  τ1_flat : ∀ i, τ1 i = Γ.e1.re * Real.cos (φ0 i) + Γ.e1.im * Real.sin (φ0 i)
  τ2_flat : ∀ i, τ2 i = Γ.e2.re * Real.cos (φ0 i) + Γ.e2.im * Real.sin (φ0 i)
  φ_per1 : ∀ i, ∀ ξ : Fin d → ℝ, φang i (fun j => ((ξ j + τ1 j : ℝ) : ℂ)) = φang i (fun j => (ξ j : ℂ))
  φ_per2 : ∀ i, ∀ ξ : Fin d → ℝ, φang i (fun j => ((ξ j + τ2 j : ℝ) : ℂ)) = φang i (fun j => (ξ j : ℂ))
  S_qp1 : ∀ i, ∀ ξ : Fin d → ℝ,
    (S (fun j => ((ξ j + τ1 j : ℝ) : ℂ)) i).re - (S (fun j => (ξ j : ℂ)) i).re =
      Γ.e1.re * Real.cos (φang i (fun j => (ξ j : ℂ))).re + Γ.e1.im * Real.sin (φang i (fun j => (ξ j : ℂ))).re
  S_qp2 : ∀ i, ∀ ξ : Fin d → ℝ,
    (S (fun j => ((ξ j + τ2 j : ℝ) : ℂ)) i).re - (S (fun j => (ξ j : ℂ)) i).re =
      Γ.e2.re * Real.cos (φang i (fun j => (ξ j : ℂ))).re + Γ.e2.im * Real.sin (φang i (fun j => (ξ j : ℂ))).re
  -- Smallness on the real box `[-R_box, R_box]^d`
  φ_close : ∀ i, ∀ ξ : Fin d → ℝ, |(φang i (fun j => (ξ j : ℂ))).re - φ0 i| ≤ η0 / (2 * R_box + 2)
  S_close : ∀ i, ∀ ξ : Fin d → ℝ, (∀ j, |ξ j| ≤ R_box) → |(S (fun j => (ξ j : ℂ)) i).re - ξ i| ≤ η0 / 2
  φ_der_small : ∀ i j, ∀ ξ : Fin d → ℝ, (∀ m, |ξ m| ≤ R_box) →
    ‖fderiv ℂ (φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤ 1 / (8 * (d : ℝ) * (R_box + 1))
  S_der_small : ∀ i j, ∀ ξ : Fin d → ℝ, (∀ m, |ξ m| ≤ R_box) →
    ‖fderiv ℂ (fun η => S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)‖ ≤ 1 / (4 * (d : ℝ))

/-- Flat hodograph projection `ξ^{(0)}_i(z) = x cos φ_i^{(0)} + y sin φ_i^{(0)}`. -/
noncomputable def flatProj {d : ℕ} (φ0 : Fin d → ℝ) (z : ℂ) (i : Fin d) : ℝ :=
  z.re * Real.cos (φ0 i) + z.im * Real.sin (φ0 i)

/-- Real hodograph residual `F_i(z, ξ) = x cos φ_i(ξ) + y sin φ_i(ξ) - S_i(ξ)`. -/
noncomputable def hodoRes {d : ℕ} {Γ : Lattice2D} (I : HodographInput d Γ)
    (z : ℂ) (ξ : Fin d → ℝ) (i : Fin d) : ℝ :=
  z.re * Real.cos (I.φang i (fun j => (ξ j : ℂ))).re +
  z.im * Real.sin (I.φang i (fun j => (ξ j : ℂ))).re -
  (I.S (fun j => (ξ j : ℂ)) i).re

/-- Helper: integer lattice-shift periodicity of `φang`, `S`, and `hodoRes`. -/
private lemma hodoRes_shift_int {d : ℕ} {Γ : Lattice2D} (I : HodographInput d Γ)
    (m n : ℤ) (z : ℂ) (ξ : Fin d → ℝ) (i : Fin d) :
    I.φang i (fun j => ((ξ j + (m : ℝ) * I.τ1 j + (n : ℝ) * I.τ2 j : ℝ) : ℂ)) =
      I.φang i (fun j => (ξ j : ℂ)) ∧
    hodoRes I (z + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2)
      (fun j => ξ j + (m : ℝ) * I.τ1 j + (n : ℝ) * I.τ2 j) i = hodoRes I z ξ i := by
  have h1 : ∀ k : ℤ, ∀ w : ℂ, ∀ η : Fin d → ℝ,
      I.φang i (fun j => ((η j + (k : ℝ) * I.τ1 j : ℝ) : ℂ)) = I.φang i (fun j => (η j : ℂ)) ∧
      hodoRes I (w + (k : ℝ) • Γ.e1) (fun j => η j + (k : ℝ) * I.τ1 j) i = hodoRes I w η i := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w η; simp [hodoRes]
    | succ a ih =>
      intro w η
      let η' : Fin d → ℝ := fun j => η j + (a : ℝ) * I.τ1 j
      have hstep : (fun j => ((η j + (((a : ℤ) + 1 : ℤ) : ℝ) * I.τ1 j : ℝ) : ℂ)) =
          (fun j => ((η' j + I.τ1 j : ℝ) : ℂ)) := by ext j; dsimp only [η']; push_cast; ring
      have hstepR : (fun j => η j + (((a : ℤ) + 1 : ℤ) : ℝ) * I.τ1 j) = fun j => η' j + I.τ1 j := by
        ext j; dsimp only [η']; push_cast; ring
      have hφ := (I.φ_per1 i η').trans (ih w η).1
      refine ⟨by rw [hstep]; exact hφ, ?_⟩
      rw [hstepR]
      have hw : w + (((a : ℤ) + 1 : ℤ) : ℝ) • Γ.e1 = (w + (a : ℝ) • Γ.e1) + Γ.e1 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hw]
      have hres1 : hodoRes I ((w + (a : ℝ) • Γ.e1) + Γ.e1) (fun j => η' j + I.τ1 j) i =
          hodoRes I (w + (a : ℝ) • Γ.e1) η' i := by
        unfold hodoRes
        have hqp := I.S_qp1 i η'
        have hp := I.φ_per1 i η'
        simp only [hp, Complex.add_re, Complex.add_im]
        linarith only [hqp]
      exact hres1.trans (by simpa [η'] using (ih w η).2)
    | pred a ih =>
      intro w η
      let η' : Fin d → ℝ := fun j => η j + (((-(a : ℤ) - 1 : ℤ) : ℝ) * I.τ1 j)
      have hstep : (fun j => ((η' j + I.τ1 j : ℝ) : ℂ)) =
          (fun j => ((η j + (((-(a : ℤ) : ℤ) : ℝ) * I.τ1 j) : ℝ) : ℂ)) := by
        ext j; dsimp only [η']; push_cast; ring
      have hih_φ := (ih w η).1
      rw [← hstep] at hih_φ
      have hφ : I.φang i (fun j => ((η j + ((-(a : ℤ) - 1 : ℤ) : ℝ) * I.τ1 j : ℝ) : ℂ)) =
          I.φang i (fun j => (η j : ℂ)) :=
        (I.φ_per1 i η').symm.trans hih_φ
      refine ⟨hφ, ?_⟩
      have hw : (w + (((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1)) + Γ.e1 = w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e1 := by
        push_cast; rw [sub_smul, one_smul]; abel
      have hres1 : hodoRes I ((w + (((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1)) + Γ.e1) (fun j => η' j + I.τ1 j) i =
          hodoRes I (w + (((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1)) η' i := by
        unfold hodoRes
        have hqp := I.S_qp1 i η'
        have hp := I.φ_per1 i η'
        simp only [hp, Complex.add_re, Complex.add_im]
        linarith only [hqp]
      have hstepR : (fun j => η' j + I.τ1 j) = fun j => η j + ((-(a : ℤ) : ℤ) : ℝ) * I.τ1 j := by
        ext j; dsimp only [η']; push_cast; ring
      rw [hw, hstepR] at hres1
      exact hres1.symm.trans (ih w η).2
  have h2 : ∀ k : ℤ, ∀ w : ℂ, ∀ η : Fin d → ℝ,
      I.φang i (fun j => ((η j + (k : ℝ) * I.τ2 j : ℝ) : ℂ)) = I.φang i (fun j => (η j : ℂ)) ∧
      hodoRes I (w + (k : ℝ) • Γ.e2) (fun j => η j + (k : ℝ) * I.τ2 j) i = hodoRes I w η i := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w η; simp [hodoRes]
    | succ a ih =>
      intro w η
      let η' : Fin d → ℝ := fun j => η j + (a : ℝ) * I.τ2 j
      have hstep : (fun j => ((η j + (((a : ℤ) + 1 : ℤ) : ℝ) * I.τ2 j : ℝ) : ℂ)) =
          (fun j => ((η' j + I.τ2 j : ℝ) : ℂ)) := by ext j; dsimp only [η']; push_cast; ring
      have hstepR : (fun j => η j + (((a : ℤ) + 1 : ℤ) : ℝ) * I.τ2 j) = fun j => η' j + I.τ2 j := by
        ext j; dsimp only [η']; push_cast; ring
      have hφ := (I.φ_per2 i η').trans (ih w η).1
      refine ⟨by rw [hstep]; exact hφ, ?_⟩
      rw [hstepR]
      have hw : w + (((a : ℤ) + 1 : ℤ) : ℝ) • Γ.e2 = (w + (a : ℝ) • Γ.e2) + Γ.e2 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hw]
      have hres1 : hodoRes I ((w + (a : ℝ) • Γ.e2) + Γ.e2) (fun j => η' j + I.τ2 j) i =
          hodoRes I (w + (a : ℝ) • Γ.e2) η' i := by
        unfold hodoRes
        have hqp := I.S_qp2 i η'
        have hp := I.φ_per2 i η'
        simp only [hp, Complex.add_re, Complex.add_im]
        linarith only [hqp]
      exact hres1.trans (by simpa [η'] using (ih w η).2)
    | pred a ih =>
      intro w η
      let η' : Fin d → ℝ := fun j => η j + (((-(a : ℤ) - 1 : ℤ) : ℝ) * I.τ2 j)
      have hstep : (fun j => ((η' j + I.τ2 j : ℝ) : ℂ)) =
          (fun j => ((η j + (((-(a : ℤ) : ℤ) : ℝ) * I.τ2 j) : ℝ) : ℂ)) := by
        ext j; dsimp only [η']; push_cast; ring
      have hih_φ := (ih w η).1
      rw [← hstep] at hih_φ
      have hφ : I.φang i (fun j => ((η j + ((-(a : ℤ) - 1 : ℤ) : ℝ) * I.τ2 j : ℝ) : ℂ)) =
          I.φang i (fun j => (η j : ℂ)) :=
        (I.φ_per2 i η').symm.trans hih_φ
      refine ⟨hφ, ?_⟩
      have hw : (w + (((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2)) + Γ.e2 = w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e2 := by
        push_cast; rw [sub_smul, one_smul]; abel
      have hres1 : hodoRes I ((w + (((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2)) + Γ.e2) (fun j => η' j + I.τ2 j) i =
          hodoRes I (w + (((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2)) η' i := by
        unfold hodoRes
        have hqp := I.S_qp2 i η'
        have hp := I.φ_per2 i η'
        simp only [hp, Complex.add_re, Complex.add_im]
        linarith only [hqp]
      have hstepR : (fun j => η' j + I.τ2 j) = fun j => η j + ((-(a : ℤ) : ℤ) : ℝ) * I.τ2 j := by
        ext j; dsimp only [η']; push_cast; ring
      rw [hw, hstepR] at hres1
      exact hres1.symm.trans (ih w η).2
  have ha := h2 n (z + (m : ℝ) • Γ.e1) (fun j => ξ j + (m : ℝ) * I.τ1 j)
  have hb := h1 m z ξ
  exact ⟨ha.1.trans hb.1, ha.2.trans hb.2⟩

/-- Real-analyticity and partial derivatives of `hodoRes I`. -/
private lemma hodoRes_analytic_and_fderiv {d : ℕ} {Γ : Lattice2D} (I : HodographInput d Γ) :
    AnalyticOnNhd ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2) Set.univ ∧
    (∀ (z : ℂ) (ξ : Fin d → ℝ) (i : Fin d),
      fderiv ℝ (fun w : ℂ => hodoRes I w ξ i) z 1 = Real.cos (I.φang i (fun j => (ξ j : ℂ))).re ∧
      fderiv ℝ (fun w : ℂ => hodoRes I w ξ i) z Complex.I = Real.sin (I.φang i (fun j => (ξ j : ℂ))).re) ∧
    (∀ (z : ℂ) (ξ : Fin d → ℝ) (i j : Fin d),
      fderiv ℝ (fun η : Fin d → ℝ => hodoRes I z η i) ξ (Pi.single j 1) =
        (-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re +
          z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re) *
          (fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re -
        (fderiv ℂ (fun ζ => I.S ζ i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re) := by
  have hφ_an : ∀ i, AnalyticOnNhd ℝ (fun ξ : Fin d → ℝ => (I.φang i (fun m => (ξ m : ℂ))).re) Set.univ ∧
      ∀ ξ j, fderiv ℝ (fun η : Fin d → ℝ => (I.φang i (fun m => (η m : ℂ))).re) ξ (Pi.single j 1) =
        (fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re :=
    fun i => analyticOnNhd_re_of_holo_stripD (I.φ_holo i) (I.φ_real i)
  have hS_an : ∀ i, AnalyticOnNhd ℝ (fun ξ : Fin d → ℝ => (I.S (fun m => (ξ m : ℂ)) i).re) Set.univ ∧
      ∀ ξ j, fderiv ℝ (fun η : Fin d → ℝ => (I.S (fun m => (η m : ℂ)) i).re) ξ (Pi.single j 1) =
        (fderiv ℂ (fun ζ => I.S ζ i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re :=
    fun i => analyticOnNhd_re_of_holo_stripD (I.S_sol.1 i) (I.S_real i)
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    apply analyticAt_pi_fin
    intro i
    have h1 : AnalyticAt ℝ (fun q : ℂ × (Fin d → ℝ) => q.1.re) p :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ))).analyticAt p
    have h2 : AnalyticAt ℝ (fun q : ℂ × (Fin d → ℝ) => q.1.im) p :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ))).analyticAt p
    have hφi : AnalyticAt ℝ (fun q : ℂ × (Fin d → ℝ) => (I.φang i (fun m => (q.2 m : ℂ))).re) p :=
      ((hφ_an i).1 p.2 (Set.mem_univ _)).comp ((ContinuousLinearMap.snd ℝ ℂ (Fin d → ℝ)).analyticAt p)
    have hSi : AnalyticAt ℝ (fun q : ℂ × (Fin d → ℝ) => (I.S (fun m => (q.2 m : ℂ)) i).re) p :=
      ((hS_an i).1 p.2 (Set.mem_univ _)).comp ((ContinuousLinearMap.snd ℝ ℂ (Fin d → ℝ)).analyticAt p)
    exact ((h1.mul (Real.analyticAt_cos.comp hφi)).add (h2.mul (Real.analyticAt_sin.comp hφi))).sub hSi
  · intro z ξ i
    let c := Real.cos (I.φang i (fun j => (ξ j : ℂ))).re
    let s := Real.sin (I.φang i (fun j => (ξ j : ℂ))).re
    have hf : HasFDerivAt (fun w : ℂ => hodoRes I w ξ i)
        (c • Complex.reCLM + s • Complex.imCLM) z := by
      have h1 : HasFDerivAt (fun w : ℂ => w.re * c) (c • Complex.reCLM) z := by
        simpa [mul_comm] using Complex.reCLM.hasFDerivAt.mul_const c
      have h2 : HasFDerivAt (fun w : ℂ => w.im * s) (s • Complex.imCLM) z := by
        simpa [mul_comm] using Complex.imCLM.hasFDerivAt.mul_const s
      exact (h1.add h2).sub_const _
    rw [hf.fderiv]
    exact ⟨by simp [c, s], by simp [c, s]⟩
  · intro z ξ i j
    have hφ_d : DifferentiableAt ℝ (fun η : Fin d → ℝ => (I.φang i (fun m => (η m : ℂ))).re) ξ :=
      ((hφ_an i).1 ξ (Set.mem_univ _)).differentiableAt
    have hS_d : DifferentiableAt ℝ (fun η : Fin d → ℝ => (I.S (fun m => (η m : ℂ)) i).re) ξ :=
      ((hS_an i).1 ξ (Set.mem_univ _)).differentiableAt
    have hcos := (Real.hasDerivAt_cos (I.φang i (fun m => (ξ m : ℂ))).re).comp_hasFDerivAt ξ hφ_d.hasFDerivAt
    have hsin := (Real.hasDerivAt_sin (I.φang i (fun m => (ξ m : ℂ))).re).comp_hasFDerivAt ξ hφ_d.hasFDerivAt
    have htot := ((hcos.const_mul z.re).add (hsin.const_mul z.im)).sub hS_d.hasFDerivAt
    have hval := congrArg (fun L => L (Pi.single j 1)) htot.fderiv
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hφ_an i).2 ξ j, (hS_an i).2 ξ j] at hval
    change fderiv ℝ (fun η : Fin d → ℝ => hodoRes I z η i) ξ (Pi.single j 1) = _ at hval
    rw [hval]; ring

/-- Local `(1/2)`-contraction of `T_z(ξ) = ξ + F(z, ξ)` on `closedBall (flatProj I.φ0 z) (π / 4)`
whenever `|z.re| + |z.im| ≤ I.R_box - 1`. -/
private lemma hodo_local_contraction {d : ℕ} {Γ : Lattice2D} (I : HodographInput d Γ)
    {z : ℂ} (hz : |z.re| + |z.im| ≤ I.R_box - 1) :
    let ξ0 := flatProj I.φ0 z
    let T : (Fin d → ℝ) → (Fin d → ℝ) := fun ξ i => ξ i + hodoRes I z ξ i
    (∀ ξ ∈ Metric.closedBall ξ0 (Real.pi / 4), ∀ j, |ξ j| ≤ I.R_box) ∧
    (∀ ξ ∈ Metric.closedBall ξ0 (Real.pi / 4), ∀ v : Fin d → ℝ,
      ‖fderiv ℝ T ξ v‖ ≤ (1 / 2 : ℝ) * ‖v‖) ∧
    (∀ ξ ∈ Metric.closedBall ξ0 (Real.pi / 4), T ξ ∈ Metric.closedBall ξ0 (Real.pi / 4)) ∧
    (∀ ξ₁ ∈ Metric.closedBall ξ0 (Real.pi / 4), ∀ ξ₂ ∈ Metric.closedBall ξ0 (Real.pi / 4),
      ‖T ξ₁ - T ξ₂‖ ≤ (1 / 2 : ℝ) * ‖ξ₁ - ξ₂‖) ∧
    ‖T ξ0 - ξ0‖ ≤ I.η0 := by
  let ξ0 := flatProj I.φ0 z
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun ξ i => ξ i + hodoRes I z ξ i
  have hR_pos : 0 < I.R_box := by linarith [I.hR_box, norm_nonneg Γ.e1, norm_nonneg Γ.e2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := I.hd; omega))
  have hbox : ∀ ξ ∈ Metric.closedBall ξ0 (Real.pi / 4), ∀ j, |ξ j| ≤ I.R_box := by
    intro ξ hξ j
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)] at hξ
    have h0 : |ξ0 j| ≤ |z.re| + |z.im| := by
      unfold ξ0 flatProj
      have h1 := abs_add_le (z.re * Real.cos (I.φ0 j)) (z.im * Real.sin (I.φ0 j))
      rw [abs_mul, abs_mul] at h1
      have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (I.φ0 j)) (abs_nonneg z.re)
      have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (I.φ0 j)) (abs_nonneg z.im)
      linarith
    have hdiff : |ξ j - ξ0 j| ≤ Real.pi / 4 := by simpa [Real.norm_eq_abs] using hξ j
    have htri : |ξ j| ≤ |ξ j - ξ0 j| + |ξ0 j| := by simpa using abs_add_le (ξ j - ξ0 j) (ξ0 j)
    linarith [Real.pi_lt_four]
  have hT_an : AnalyticOnNhd ℝ T Set.univ := by
    intro ξ _
    have hres := (hodoRes_analytic_and_fderiv I).1 (z, ξ) (Set.mem_univ _)
    exact analyticAt_id.add (hres.comp (analyticAt_prodMk analyticAt_const analyticAt_id))
  have hT_fd : ∀ ξ ∈ Metric.closedBall ξ0 (Real.pi / 4), ∀ v : Fin d → ℝ,
      ‖fderiv ℝ T ξ v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    intro ξ hξ v
    have hξbox := hbox ξ hξ
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hproj_fd : fderiv ℝ (fun η : Fin d → ℝ => T η i) ξ v = fderiv ℝ T ξ v i := by
      have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp ξ
        (hT_an ξ (Set.mem_univ _)).differentiableAt.hasFDerivAt).fderiv
      simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using congrArg (fun L => L v) hc
    rw [← hproj_fd, Real.norm_eq_abs]
    have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum, map_sum]
    have hterm : ∀ j : Fin d,
        |fderiv ℝ (fun η : Fin d → ℝ => T η i) ξ (Pi.single j 1)| ≤ 3 / (8 * (d : ℝ)) := by
      intro j
      have hres_fd := (hodoRes_analytic_and_fderiv I).2.2 z ξ i j
      have hres_diff : DifferentiableAt ℝ (fun η : Fin d → ℝ => hodoRes I z η i) ξ := by
        have h1 := ((hodoRes_analytic_and_fderiv I).1 (z, ξ) (Set.mem_univ _)).comp
          (analyticAt_prodMk analyticAt_const analyticAt_id)
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt _ |>.comp h1).differentiableAt
      have hTi_fd : fderiv ℝ (fun η : Fin d → ℝ => T η i) ξ (Pi.single j 1) =
          (Pi.single j (1 : ℝ) : Fin d → ℝ) i + fderiv ℝ (fun η : Fin d → ℝ => hodoRes I z η i) ξ (Pi.single j 1) := by
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.add hres_diff.hasFDerivAt).fderiv
        exact congrArg (fun L => L (Pi.single j 1)) h1
      rw [hTi_fd, hres_fd]
      -- Identify `(Pi.single j 1 i) - (fderiv S_i)_j = -(fderiv (S_i - id_i))_j`
      have hUopen : IsOpen (stripD d) := by
        have heq : stripD d = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
        rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
      have hξc_mem : (fun m => (ξ m : ℂ)) ∈ stripD d := fun m => by show |((ξ m : ℂ)).im| < 1 / 2; simp
      have hSsub_fd : (fderiv ℂ (fun η => I.S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re =
          (fderiv ℂ (fun η => I.S η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re - (Pi.single j (1 : ℝ) : Fin d → ℝ) i := by
        have hS_at := (I.S_sol.1 i).differentiableAt (hUopen.mem_nhds hξc_mem)
        have hpi_at := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt (x := fun m => (ξ m : ℂ))
        have hsub_at : HasFDerivAt (fun η => I.S η i - η i)
            (fderiv ℂ (fun η => I.S η i) (fun m => (ξ m : ℂ)) - ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i)
            (fun m => (ξ m : ℂ)) := hS_at.hasFDerivAt.sub hpi_at
        have hv := congrArg (fun L => (L (Pi.single j (1 : ℂ))).re) hsub_at.fderiv
        have hsing : ((Pi.single j (1 : ℂ) : Fin d → ℂ) i).re = (Pi.single j (1 : ℝ) : Fin d → ℝ) i := by
          by_cases hij : i = j <;> simp [hij]
        simpa [hsing] using hv
      rw [show (Pi.single j (1 : ℝ) : Fin d → ℝ) i +
          ((-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re +
            z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re) *
            (fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re -
          (fderiv ℂ (fun ζ => I.S ζ i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re) =
          (-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re +
            z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re) *
            (fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re -
          (fderiv ℂ (fun η => I.S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re by
        rw [hSsub_fd]; ring]
      have hcoef : |-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re +
          z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re| ≤ I.R_box + 1 := by
        have h1 := abs_add_le (-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re)
          (z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re)
        rw [abs_mul, abs_neg, abs_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (I.φang i (fun m => (ξ m : ℂ))).re) (abs_nonneg z.re)
        have h3 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (I.φang i (fun m => (ξ m : ℂ))).re) (abs_nonneg z.im)
        linarith
      have hφd : |(fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re| ≤ 1 / (8 * (d : ℝ) * (I.R_box + 1)) :=
        (Complex.abs_re_le_norm _).trans (I.φ_der_small i j ξ hξbox)
      have hSd : |(fderiv ℂ (fun η => I.S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re| ≤ 1 / (4 * (d : ℝ)) :=
        (Complex.abs_re_le_norm _).trans (I.S_der_small i j ξ hξbox)
      have hterm1 : |(-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re +
            z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re) *
            (fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re| ≤ 1 / (8 * (d : ℝ)) := by
        rw [abs_mul]
        calc _ ≤ (I.R_box + 1) * (1 / (8 * (d : ℝ) * (I.R_box + 1))) :=
              mul_le_mul hcoef hφd (abs_nonneg _) (by linarith)
          _ = 1 / (8 * (d : ℝ)) := by field_simp [show (I.R_box + 1 : ℝ) ≠ 0 by linarith, hd_pos.ne']
      have htri := abs_sub_le
        ((-z.re * Real.sin (I.φang i (fun m => (ξ m : ℂ))).re +
            z.im * Real.cos (I.φang i (fun m => (ξ m : ℂ))).re) *
            (fderiv ℂ (I.φang i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re)
        0
        (fderiv ℂ (fun η => I.S η i - η i) (fun m => (ξ m : ℂ)) (Pi.single j 1)).re
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith only [htri, hterm1, hSd, show 1 / (8 * (d : ℝ)) + 1 / (4 * (d : ℝ)) = 3 / (8 * (d : ℝ)) by ring]
    have hsum_le : |∑ j : Fin d, fderiv ℝ (fun η : Fin d → ℝ => T η i) ξ (v j • Pi.single j 1)| ≤
        ∑ j : Fin d, (3 / (8 * (d : ℝ))) * ‖v‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [map_smul, smul_eq_mul, abs_mul]
      have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      exact mul_le_mul hvj (hterm j) (abs_nonneg _) (norm_nonneg _) |>.trans_eq (mul_comm _ _)
    have hcard : ∑ _j : Fin d, (3 / (8 * (d : ℝ))) * ‖v‖ = (3 / 8 : ℝ) * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd_pos.ne']
    rw [hcard] at hsum_le
    linarith [norm_nonneg v]
  have hlip : ∀ ξ₁ ∈ Metric.closedBall ξ0 (Real.pi / 4), ∀ ξ₂ ∈ Metric.closedBall ξ0 (Real.pi / 4),
      ‖T ξ₁ - T ξ₂‖ ≤ (1 / 2 : ℝ) * ‖ξ₁ - ξ₂‖ := by
    intro ξ₁ h1 ξ₂ h2
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := T)
      (fun ξ _ => (hT_an ξ (Set.mem_univ _)).differentiableAt)
      (fun ξ hξ => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (hT_fd ξ hξ))
      (convex_closedBall ξ0 (Real.pi / 4)) h2 h1
  have hT0 : ‖T ξ0 - ξ0‖ ≤ I.η0 := by
    have hξ0_mem : ξ0 ∈ Metric.closedBall ξ0 (Real.pi / 4) := Metric.mem_closedBall_self (by positivity)
    have hξ0_box := hbox ξ0 hξ0_mem
    rw [pi_norm_le_iff_of_nonneg I.hη0_nn]
    intro i
    simp only [Pi.sub_apply, T, add_sub_cancel_left, Real.norm_eq_abs, hodoRes]
    have hsp : z.re * Real.cos (I.φang i (fun j => (ξ0 j : ℂ))).re +
        z.im * Real.sin (I.φang i (fun j => (ξ0 j : ℂ))).re - (I.S (fun j => (ξ0 j : ℂ)) i).re =
        z.re * (Real.cos (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.cos (I.φ0 i)) +
        z.im * (Real.sin (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.sin (I.φ0 i)) -
        ((I.S (fun j => (ξ0 j : ℂ)) i).re - ξ0 i) := by
      simp only [ξ0, flatProj]; ring
    rw [hsp]
    have hcos_lip : |Real.cos (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.cos (I.φ0 i)| ≤
        |(I.φang i (fun j => (ξ0 j : ℂ))).re - I.φ0 i| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
    have hsin_lip : |Real.sin (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.sin (I.φ0 i)| ≤
        |(I.φang i (fun j => (ξ0 j : ℂ))).re - I.φ0 i| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul _ _
    have hφ_c := I.φ_close i ξ0
    have hS_c := I.S_close i ξ0 hξ0_box
    have htri1 := abs_sub_le
      (z.re * (Real.cos (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.cos (I.φ0 i)) +
       z.im * (Real.sin (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.sin (I.φ0 i)))
      0 ((I.S (fun j => (ξ0 j : ℂ)) i).re - ξ0 i)
    simp only [sub_zero, zero_sub, abs_neg] at htri1
    have htri2 := abs_add_le
      (z.re * (Real.cos (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.cos (I.φ0 i)))
      (z.im * (Real.sin (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.sin (I.φ0 i)))
    rw [abs_mul, abs_mul] at htri2
    have h1 : |z.re| * |Real.cos (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.cos (I.φ0 i)| +
        |z.im| * |Real.sin (I.φang i (fun j => (ξ0 j : ℂ))).re - Real.sin (I.φ0 i)| ≤
        (|z.re| + |z.im|) * (I.η0 / (2 * I.R_box + 2)) := by
      have ha := mul_le_mul_of_nonneg_left (hcos_lip.trans hφ_c) (abs_nonneg z.re)
      have hb := mul_le_mul_of_nonneg_left (hsin_lip.trans hφ_c) (abs_nonneg z.im)
      linarith
    have h2 : (|z.re| + |z.im|) * (I.η0 / (2 * I.R_box + 2)) ≤ I.η0 / 2 := by
      have hnum : |z.re| + |z.im| ≤ I.R_box + 1 := by linarith
      calc (|z.re| + |z.im|) * (I.η0 / (2 * I.R_box + 2))
          ≤ (I.R_box + 1) * (I.η0 / (2 * I.R_box + 2)) :=
            mul_le_mul_of_nonneg_right hnum (div_nonneg I.hη0_nn (by linarith))
        _ = I.η0 / 2 := by field_simp [show (I.R_box + 1 : ℝ) ≠ 0 by linarith]
    linarith only [htri1, htri2, h1, h2, hS_c]
  have hmaps : ∀ ξ ∈ Metric.closedBall ξ0 (Real.pi / 4), T ξ ∈ Metric.closedBall ξ0 (Real.pi / 4) := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hξ0_mem : ξ0 ∈ Metric.closedBall ξ0 (Real.pi / 4) := Metric.mem_closedBall_self (by positivity)
    have h1 := hlip ξ hξ ξ0 hξ0_mem
    have h2 : ‖ξ - ξ0‖ ≤ Real.pi / 4 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hξ
    have htri : ‖T ξ - ξ0‖ ≤ ‖T ξ - T ξ0‖ + ‖T ξ0 - ξ0‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T ξ - T ξ0) (T ξ0 - ξ0)
    linarith [I.hη0_lt, Real.pi_pos]
  exact ⟨hbox, hT_fd, hmaps, hlip, hT0⟩

/-- Global real-analytic `Γ`-equivariant hodograph recovery theorem for any `HodographInput d Γ`. -/
theorem real_hodograph_recovery {d : ℕ} {Γ : Lattice2D} (I : HodographInput d Γ) :
    ∃ ξ : ℂ → Fin d → ℝ,
      AnalyticOnNhd ℝ ξ Set.univ ∧
      (∀ z i, |ξ z i - flatProj I.φ0 z i| ≤ 2 * I.η0) ∧
      (∀ z i, hodoRes I z (ξ z) i = 0) ∧
      (∀ z, ∀ η ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4),
        (∀ i, hodoRes I z η i = 0) → η = ξ z) ∧
      (∀ z, ξ (z + Γ.e1) = fun i => ξ z i + I.τ1 i) ∧
      (∀ z, ξ (z + Γ.e2) = fun i => ξ z i + I.τ2 i) ∧
      (∀ z i, Real.sin (I.φang i (fun j => (ξ z j : ℂ))).re * partialX (fun w => ξ w i) z -
              Real.cos (I.φang i (fun j => (ξ z j : ℂ))).re * partialY (fun w => ξ w i) z = 0) ∧
      (∀ z i, (1 / 3 : ℝ) < fderiv ℝ (fun w => ξ w i) z ⟨Real.cos (I.φ0 i), Real.sin (I.φ0 i)⟩) ∧
      (∀ z i, ‖fderiv ℝ (fun w => ξ w i) z‖ ≤ 4) ∧
      (∀ z i (v : ℂ), ∃ d_i : ℝ, |d_i + 1| ≤ 1 / 2 ∧
        (v.re * Real.cos (I.φang i (fun m => (ξ z m : ℂ))).re +
          v.im * Real.sin (I.φang i (fun m => (ξ z m : ℂ))).re) +
          d_i * fderiv ℝ (fun w => ξ w i) z v = 0) := by
  let U0 : Set ℂ := {z : ℂ | |z.re| + |z.im| < I.R_box - 1}
  have hU0_open : IsOpen U0 :=
    isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const
  -- Step 1: Local unique fixed point `ξ_loc` on `U0`
  have hloc_ex : ∀ z : ℂ, |z.re| + |z.im| ≤ I.R_box - 1 →
      ∃ ξ : Fin d → ℝ,
        ξ ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4) ∧
        ‖ξ - flatProj I.φ0 z‖ ≤ 2 * I.η0 ∧
        (∀ i, hodoRes I z ξ i = 0) ∧
        (∀ η ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4), (∀ i, hodoRes I z η i = 0) → η = ξ) := by
    intro z hz
    have hc := hodo_local_contraction I hz
    let B := Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4)
    have hB_comp : CompleteSpace B := (Metric.isClosed_closedBall (x := flatProj I.φ0 z) (ε := Real.pi / 4)).completeSpace_coe
    let Tsub : B → B := fun ⟨ξ, hξ⟩ => ⟨fun i => ξ i + hodoRes I z ξ i, hc.2.2.1 ξ hξ⟩
    have hcontr : ContractingWith ⟨1 / 2, by norm_num⟩ Tsub := by
      refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change ‖(fun i => x.1 i + hodoRes I z x.1 i) - (fun i => y.1 i + hodoRes I z y.1 i)‖ ≤
        (1 / 2 : ℝ) * ‖x.1 - y.1‖
      exact hc.2.2.2.1 x.1 x.2 y.1 y.2
    let x0 : B := ⟨flatProj I.φ0 z, Metric.mem_closedBall_self (by positivity)⟩
    have : Nonempty B := ⟨x0⟩
    let xstar : B := hcontr.fixedPoint Tsub
    have hfix : Tsub xstar = xstar := hcontr.fixedPoint_isFixedPt
    have hres0 : ∀ i, hodoRes I z xstar.1 i = 0 := fun i => by
      have h1 : xstar.1 i + hodoRes I z xstar.1 i = xstar.1 i := congrFun (congrArg Subtype.val hfix) i
      linarith
    have hdist : ‖xstar.1 - flatProj I.φ0 z‖ ≤ 2 * I.η0 := by
      have h1 := hc.2.2.2.1 xstar.1 xstar.2 x0.1 x0.2
      dsimp only at h1
      have hfix_val : (fun i => xstar.1 i + hodoRes I z xstar.1 i) = xstar.1 := congrArg Subtype.val hfix
      rw [hfix_val] at h1
      have htri : ‖xstar.1 - x0.1‖ ≤ ‖xstar.1 - (fun i => x0.1 i + hodoRes I z x0.1 i)‖ +
          ‖(fun i => x0.1 i + hodoRes I z x0.1 i) - x0.1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (xstar.1 - (fun i => x0.1 i + hodoRes I z x0.1 i))
          ((fun i => x0.1 i + hodoRes I z x0.1 i) - x0.1)
      linarith only [htri, h1, hc.2.2.2.2]
    have huniq : ∀ η ∈ B, (∀ i, hodoRes I z η i = 0) → η = xstar.1 := by
      intro η hη h0
      have hfixη : Function.IsFixedPt Tsub ⟨η, hη⟩ := by ext i; simp [Tsub, h0 i]
      exact congrArg Subtype.val (hcontr.fixedPoint_unique hfixη)
    exact ⟨xstar.1, xstar.2, hdist, hres0, huniq⟩
  -- Step 2: Real-analyticity of `ξ_loc` on `U0` via real-analytic IFT
  let ξloc : ℂ → Fin d → ℝ := fun z =>
    if hz : |z.re| + |z.im| ≤ I.R_box - 1 then Classical.choose (hloc_ex z hz) else flatProj I.φ0 z
  have hξloc_spec : ∀ z, (hz : |z.re| + |z.im| ≤ I.R_box - 1) →
      ξloc z ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4) ∧
      ‖ξloc z - flatProj I.φ0 z‖ ≤ 2 * I.η0 ∧
      (∀ i, hodoRes I z (ξloc z) i = 0) ∧
      (∀ η ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4), (∀ i, hodoRes I z η i = 0) → η = ξloc z) := by
    intro z hz; simp only [ξloc, hz, ↓reduceDIte]; exact Classical.choose_spec (hloc_ex z hz)
  have hξloc_an : AnalyticOnNhd ℝ ξloc U0 := by
    intro z0 hz0
    have hz0_le : |z0.re| + |z0.im| ≤ I.R_box - 1 := le_of_lt hz0
    have hsp0 := hξloc_spec z0 hz0_le
    have hc0 := hodo_local_contraction I hz0_le
    let Φ : ℂ × (Fin d → ℝ) → ℂ × (Fin d → ℝ) := fun p => (p.1, hodoRes I p.1 p.2)
    have hΦ_an : AnalyticOnNhd ℝ Φ Set.univ := fun p _ =>
      analyticAt_prodMk ((ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ)).analyticAt p) ((hodoRes_analytic_and_fderiv I).1 p (Set.mem_univ _))
    let p0 : ℂ × (Fin d → ℝ) := (z0, ξloc z0)
    have hΦ_p0 : Φ p0 = (z0, 0) := Prod.ext rfl (funext hsp0.2.2.1)
    let A : ℂ →L[ℝ] (Fin d → ℝ) := fderiv ℝ (fun w => hodoRes I w (ξloc z0)) z0
    let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fderiv ℝ (fun η => hodoRes I z0 η) (ξloc z0)
    have hL_near : ∀ v : Fin d → ℝ, ‖L v + v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      intro v
      have hT_fd : fderiv ℝ (fun η : Fin d → ℝ => fun i => η i + hodoRes I z0 η i) (ξloc z0) =
          ContinuousLinearMap.id ℝ (Fin d → ℝ) + L := by
        have hres_d : DifferentiableAt ℝ (fun η => hodoRes I z0 η) (ξloc z0) :=
          (((hodoRes_analytic_and_fderiv I).1 p0 (Set.mem_univ _)).comp
            (analyticAt_prodMk analyticAt_const analyticAt_id)).differentiableAt
        exact ((hasFDerivAt_id (ξloc z0)).add hres_d.hasFDerivAt).fderiv
      have h1 := hc0.2.1 (ξloc z0) hsp0.1 v
      rw [hT_fd] at h1
      simpa [add_comm] using h1
    obtain ⟨E, hE⟩ := blockTriangularEquiv_of_near_neg_id A L hL_near
    have hΦ_fderiv : HasFDerivAt Φ (E : (ℂ × (Fin d → ℝ)) →L[ℝ] (ℂ × (Fin d → ℝ))) p0 := by
      have hres_at : DifferentiableAt ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2) p0 :=
        ((hodoRes_analytic_and_fderiv I).1 p0 (Set.mem_univ _)).differentiableAt
      have h1 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ)).prod (fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2) p0)) p0 :=
        (ContinuousLinearMap.fst ℝ ℂ (Fin d → ℝ)).hasFDerivAt.prodMk hres_at.hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨dz, dξ⟩
      apply Prod.ext
      · simp [hE]
      · change fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2) p0 (dz, dξ) = (E (dz, dξ)).2
        rw [hE]
        have hsp_v : (dz, dξ) = (dz, (0 : Fin d → ℝ)) + ((0 : ℂ), dξ) := by ext <;> simp
        conv_lhs => rw [hsp_v]
        rw [map_add]
        have hA : fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2) p0 (dz, 0) = A dz := by
          have hι : HasFDerivAt (fun w : ℂ => (w, ξloc z0)) ((ContinuousLinearMap.id ℝ ℂ).prod 0) z0 :=
            (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.prodMk (hasFDerivAt_const (ξloc z0) z0)
          have hc := (hres_at.hasFDerivAt.comp z0 hι).fderiv
          exact (congrArg (fun M => M dz) hc).symm
        have hL : fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2) p0 (0, dξ) = L dξ := by
          have hι : HasFDerivAt (fun η : Fin d → ℝ => (z0, η)) ((0 : (Fin d → ℝ) →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) (ξloc z0) :=
            (hasFDerivAt_const z0 (ξloc z0)).prodMk (ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt
          have hc := (hres_at.hasFDerivAt.comp (ξloc z0) hι).fderiv
          exact (congrArg (fun M => M dξ) hc).symm
        rw [hA, hL]
    have hΦ_strict : HasStrictFDerivAt Φ (E : (ℂ × (Fin d → ℝ)) →L[ℝ] (ℂ × (Fin d → ℝ))) p0 :=
      (((hΦ_an p0 (Set.mem_univ _)).contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero).congr_fderiv
        hΦ_fderiv.fderiv
    let hph := hΦ_strict.toOpenPartialHomeomorph Φ
    have hp0_src : p0 ∈ hph.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hsymm_an : AnalyticAt ℝ hph.symm (z0, 0) := by
      rw [← hΦ_p0]
      exact hph.analyticAt_symm' hp0_src (hΦ_an p0 (Set.mem_univ _)) hΦ_fderiv.fderiv
    let g : ℂ → Fin d → ℝ := fun z => (hph.symm (z, 0)).2
    have hpair_an : AnalyticAt ℝ (fun z : ℂ => (z, (0 : Fin d → ℝ))) z0 :=
      analyticAt_prodMk analyticAt_id analyticAt_const
    have hg_an : AnalyticAt ℝ g z0 := by
      have h1 : AnalyticAt ℝ (fun z : ℂ => hph.symm (z, (0 : Fin d → ℝ))) z0 :=
        AnalyticAt.comp (g := hph.symm) (f := fun z : ℂ => (z, (0 : Fin d → ℝ))) hsymm_an hpair_an
      exact ((ContinuousLinearMap.snd ℝ ℂ (Fin d → ℝ)).analyticAt _).comp h1
    have hg_z0 : g z0 = ξloc z0 := by
      have h1 : hph.symm (z0, 0) = p0 := by
        rw [← hΦ_p0]; exact hph.left_inv hp0_src
      exact congrArg Prod.snd h1
    have hflat_cont : Continuous (flatProj I.φ0) := by
      rw [continuous_pi_iff]; intro i
      exact (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)
    have hev_eq : ξloc =ᶠ[nhds z0] g := by
      have h1 : ∀ᶠ z in nhds z0, z ∈ U0 := hU0_open.mem_nhds hz0
      have h2 : ∀ᶠ z in nhds z0, (z, (0 : Fin d → ℝ)) ∈ hph.target := by
        have ht_mem : (z0, (0 : Fin d → ℝ)) ∈ hph.target := by rw [← hΦ_p0]; exact hph.map_source hp0_src
        have ht := hph.open_target.mem_nhds ht_mem
        exact ((continuousAt_id.prodMk continuousAt_const).eventually ht)
      have h3 : ∀ᶠ z in nhds z0, ‖g z - flatProj I.φ0 z‖ < Real.pi / 4 := by
        have hcont : ContinuousAt (fun z => ‖g z - flatProj I.φ0 z‖) z0 :=
          (hg_an.continuousAt.sub hflat_cont.continuousAt).norm
        have hlt : ‖g z0 - flatProj I.φ0 z0‖ < Real.pi / 4 := by
          rw [hg_z0]
          have h1 := hsp0.2.1
          have h2 := I.hη0_lt
          linarith [Real.pi_pos]
        exact hcont.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds hlt)
      filter_upwards [h1, h2, h3] with z hzU hzt hzball
      have hinv := hph.right_inv hzt
      have hfst : (hph.symm (z, 0)).1 = z := congrArg Prod.fst hinv
      have hsnd : hodoRes I (hph.symm (z, 0)).1 (g z) = 0 := congrArg Prod.snd hinv
      rw [hfst] at hsnd
      have hmem : g z ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hzball.le
      exact ((hξloc_spec z hzU.le).2.2.2 (g z) hmem (fun i => congrFun hsnd i)).symm
    exact hg_an.congr hev_eq.symm
  -- Step 3: Global `Γ`-equivariant patching via `latticeInvCoord`
  let shiftZ : ℂ → ℤ × ℤ := fun z => (⌊latticeInvCoord Γ z 0⌋, ⌊latticeInvCoord Γ z 1⌋)
  let zFund : ℂ → ℂ := fun z => z - ((shiftZ z).1 : ℝ) • Γ.e1 - ((shiftZ z).2 : ℝ) • Γ.e2
  have hzFund_U0 : ∀ z : ℂ, zFund z ∈ U0 := by
    intro z
    have hcoord := coordMap_latticeInvCoord Γ z
    have hzf : zFund z = (latticeInvCoord Γ z 0 - ⌊latticeInvCoord Γ z 0⌋) • Γ.e1 +
        (latticeInvCoord Γ z 1 - ⌊latticeInvCoord Γ z 1⌋) • Γ.e2 := by
      have hz_eq : z = latticeInvCoord Γ z 0 • Γ.e1 + latticeInvCoord Γ z 1 • Γ.e2 := hcoord.symm
      calc zFund z = (latticeInvCoord Γ z 0 • Γ.e1 + latticeInvCoord Γ z 1 • Γ.e2) -
            (⌊latticeInvCoord Γ z 0⌋ : ℝ) • Γ.e1 - (⌊latticeInvCoord Γ z 1⌋ : ℝ) • Γ.e2 := by
              dsimp only [zFund, shiftZ]; rw [← hz_eq]
        _ = (latticeInvCoord Γ z 0 - ⌊latticeInvCoord Γ z 0⌋) • Γ.e1 +
            (latticeInvCoord Γ z 1 - ⌊latticeInvCoord Γ z 1⌋) • Γ.e2 := by
              rw [sub_smul, sub_smul]; abel
    have h0 : |latticeInvCoord Γ z 0 - ⌊latticeInvCoord Γ z 0⌋| ≤ 1 := by
      have ha := Int.fract_nonneg (latticeInvCoord Γ z 0); have hb := Int.fract_lt_one (latticeInvCoord Γ z 0)
      rw [Int.fract] at ha hb; rw [abs_of_nonneg ha]; exact hb.le
    have h1 : |latticeInvCoord Γ z 1 - ⌊latticeInvCoord Γ z 1⌋| ≤ 1 := by
      have ha := Int.fract_nonneg (latticeInvCoord Γ z 1); have hb := Int.fract_lt_one (latticeInvCoord Γ z 1)
      rw [Int.fract] at ha hb; rw [abs_of_nonneg ha]; exact hb.le
    have hnorm : ‖zFund z‖ ≤ ‖Γ.e1‖ + ‖Γ.e2‖ := by
      rw [hzf]
      have ht := norm_add_le ((latticeInvCoord Γ z 0 - ⌊latticeInvCoord Γ z 0⌋) • Γ.e1) ((latticeInvCoord Γ z 1 - ⌊latticeInvCoord Γ z 1⌋) • Γ.e2)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have ha := mul_le_mul_of_nonneg_right h0 (norm_nonneg Γ.e1)
      have hb := mul_le_mul_of_nonneg_right h1 (norm_nonneg Γ.e2)
      linarith
    have hre := Complex.abs_re_le_norm (zFund z)
    have him := Complex.abs_im_le_norm (zFund z)
    show |(zFund z).re| + |(zFund z).im| < I.R_box - 1
    linarith [I.hR_box, norm_nonneg Γ.e1, norm_nonneg Γ.e2]
  let ξglob : ℂ → Fin d → ℝ := fun z i =>
    ξloc (zFund z) i + ((shiftZ z).1 : ℝ) * I.τ1 i + ((shiftZ z).2 : ℝ) * I.τ2 i
  have hflat_shift : ∀ (m n : ℤ) (w : ℂ) (i : Fin d),
      flatProj I.φ0 (w + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) i =
        flatProj I.φ0 w i + (m : ℝ) * I.τ1 i + (n : ℝ) * I.τ2 i := by
    intro m n w i
    simp only [flatProj, I.τ1_flat i, I.τ2_flat i, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hglob_eq_any : ∀ (z : ℂ) (m n : ℤ),
      z - (m : ℝ) • Γ.e1 - (n : ℝ) • Γ.e2 ∈ U0 →
      ξglob z = fun i => ξloc (z - (m : ℝ) • Γ.e1 - (n : ℝ) • Γ.e2) i + (m : ℝ) * I.τ1 i + (n : ℝ) * I.τ2 i := by
    intro z m n hU
    let w := z - (m : ℝ) • Γ.e1 - (n : ℝ) • Γ.e2
    let m0 := (shiftZ z).1
    let n0 := (shiftZ z).2
    have hdiff_w : zFund z = w + ((m - m0 : ℤ) : ℝ) • Γ.e1 + ((n - n0 : ℤ) : ℝ) • Γ.e2 := by
      dsimp only [zFund, w, m0, n0]; push_cast; rw [sub_smul, sub_smul]; abel
    let cand : Fin d → ℝ := fun i => ξloc w i + ((m - m0 : ℤ) : ℝ) * I.τ1 i + ((n - n0 : ℤ) : ℝ) * I.τ2 i
    have hcand_res : ∀ i, hodoRes I (zFund z) cand i = 0 := by
      intro i; rw [hdiff_w]
      have hsh := (hodoRes_shift_int I (m - m0) (n - n0) w (ξloc w) i).2
      exact hsh.trans ((hξloc_spec w hU.le).2.2.1 i)
    have hcand_ball : cand ∈ Metric.closedBall (flatProj I.φ0 (zFund z)) (Real.pi / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : cand - flatProj I.φ0 (zFund z) = ξloc w - flatProj I.φ0 w := by
        ext i; simp only [Pi.sub_apply, cand, hdiff_w, hflat_shift]; ring
      rw [hsub]
      have h1 := (hξloc_spec w hU.le).1
      rwa [Metric.mem_closedBall, dist_eq_norm] at h1
    have heq := (hξloc_spec (zFund z) (hzFund_U0 z).le).2.2.2 cand hcand_ball hcand_res
    ext i
    have hci := congrFun heq i
    dsimp only [ξglob, cand, m0, n0] at hci ⊢
    push_cast at hci; linarith only [hci]
  have hglob_an : AnalyticOnNhd ℝ ξglob Set.univ := by
    intro z0 _
    let m0 := (shiftZ z0).1
    let n0 := (shiftZ z0).2
    have hU0_z0 : z0 - (m0 : ℝ) • Γ.e1 - (n0 : ℝ) • Γ.e2 ∈ U0 := hzFund_U0 z0
    let g : ℂ → Fin d → ℝ := fun z i => ξloc (z - (m0 : ℝ) • Γ.e1 - (n0 : ℝ) • Γ.e2) i + (m0 : ℝ) * I.τ1 i + (n0 : ℝ) * I.τ2 i
    have htr_cont : Continuous (fun z : ℂ => z - (m0 : ℝ) • Γ.e1 - (n0 : ℝ) • Γ.e2) :=
      (continuous_id.sub continuous_const).sub continuous_const
    have hg_an : AnalyticAt ℝ g z0 := by
      apply analyticAt_pi_fin; intro i
      have htr_an : AnalyticAt ℝ (fun z : ℂ => z - (m0 : ℝ) • Γ.e1 - (n0 : ℝ) • Γ.e2) z0 :=
        (analyticAt_id.sub analyticAt_const).sub analyticAt_const
      have hcomp : AnalyticAt ℝ (fun z => ξloc (z - (m0 : ℝ) • Γ.e1 - (n0 : ℝ) • Γ.e2)) z0 :=
        AnalyticAt.comp (g := ξloc) (f := fun z : ℂ => z - (m0 : ℝ) • Γ.e1 - (n0 : ℝ) • Γ.e2)
          (hξloc_an _ hU0_z0) htr_an
      exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt _).comp hcomp).add
        analyticAt_const).add analyticAt_const
    have hev : ξglob =ᶠ[nhds z0] g := by
      filter_upwards [htr_cont.continuousAt.eventually (hU0_open.mem_nhds hU0_z0)] with z hz
      exact hglob_eq_any z m0 n0 hz
    exact hg_an.congr hev.symm
  have hglob_close : ∀ z i, |ξglob z i - flatProj I.φ0 z i| ≤ 2 * I.η0 := by
    intro z i
    have hz_eq : z = zFund z + ((shiftZ z).1 : ℝ) • Γ.e1 + ((shiftZ z).2 : ℝ) • Γ.e2 := by
      dsimp only [zFund]; abel
    have hflat_z : flatProj I.φ0 z i =
        flatProj I.φ0 (zFund z) i + ((shiftZ z).1 : ℝ) * I.τ1 i + ((shiftZ z).2 : ℝ) * I.τ2 i := by
      conv_lhs => rw [hz_eq]
      exact hflat_shift (shiftZ z).1 (shiftZ z).2 (zFund z) i
    have hsub : ξglob z i - flatProj I.φ0 z i = ξloc (zFund z) i - flatProj I.φ0 (zFund z) i := by
      rw [hflat_z]; dsimp only [ξglob]; ring
    rw [hsub]
    have h1 := (hξloc_spec (zFund z) (hzFund_U0 z).le).2.1
    have h2 : |ξloc (zFund z) i - flatProj I.φ0 (zFund z) i| ≤ ‖ξloc (zFund z) - flatProj I.φ0 (zFund z)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (ξloc (zFund z) - flatProj I.φ0 (zFund z)) i
    exact h2.trans h1
  have hglob_res : ∀ z i, hodoRes I z (ξglob z) i = 0 := by
    intro z i
    have hz_eq : z = zFund z + ((shiftZ z).1 : ℝ) • Γ.e1 + ((shiftZ z).2 : ℝ) • Γ.e2 := by
      dsimp only [zFund]; abel
    have hsh := (hodoRes_shift_int I (shiftZ z).1 (shiftZ z).2 (zFund z) (ξloc (zFund z)) i).2
    rw [← hz_eq] at hsh
    exact hsh.trans ((hξloc_spec (zFund z) (hzFund_U0 z).le).2.2.1 i)
  have hglob_uniq : ∀ z, ∀ η ∈ Metric.closedBall (flatProj I.φ0 z) (Real.pi / 4),
      (∀ i, hodoRes I z η i = 0) → η = ξglob z := by
    intro z η hη h0
    let m0 := (shiftZ z).1
    let n0 := (shiftZ z).2
    let η' : Fin d → ℝ := fun i => η i - (m0 : ℝ) * I.τ1 i - (n0 : ℝ) * I.τ2 i
    have hz_eq : z = zFund z + (m0 : ℝ) • Γ.e1 + (n0 : ℝ) • Γ.e2 := by dsimp only [zFund, m0, n0]; abel
    have hη_eq : η = fun i => η' i + (m0 : ℝ) * I.τ1 i + (n0 : ℝ) * I.τ2 i := by ext i; dsimp only [η']; ring
    have hη'_res : ∀ i, hodoRes I (zFund z) η' i = 0 := by
      intro i
      have hsh := (hodoRes_shift_int I m0 n0 (zFund z) η' i).2
      rw [← hz_eq, ← hη_eq] at hsh
      exact hsh.symm.trans (h0 i)
    have hη'_ball : η' ∈ Metric.closedBall (flatProj I.φ0 (zFund z)) (Real.pi / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : η' - flatProj I.φ0 (zFund z) = η - flatProj I.φ0 z := by
        ext i; simp only [Pi.sub_apply, η']
        have hf : flatProj I.φ0 z i = flatProj I.φ0 (zFund z) i + (m0 : ℝ) * I.τ1 i + (n0 : ℝ) * I.τ2 i := by
          conv_lhs => rw [hz_eq]
          exact hflat_shift m0 n0 (zFund z) i
        rw [hf]; ring
      rw [hsub]; rwa [Metric.mem_closedBall, dist_eq_norm] at hη
    have heq := (hξloc_spec (zFund z) (hzFund_U0 z).le).2.2.2 η' hη'_ball hη'_res
    ext i; have hi := congrFun heq i; dsimp only [ξglob, η', m0, n0] at hi ⊢; linarith only [hi]
  have hglob_eq1 : ∀ z, ξglob (z + Γ.e1) = fun i => ξglob z i + I.τ1 i := by
    intro z
    have hU : (z + Γ.e1) - (((shiftZ z).1 + 1 : ℤ) : ℝ) • Γ.e1 - ((shiftZ z).2 : ℝ) • Γ.e2 ∈ U0 := by
      have heq : (z + Γ.e1) - (((shiftZ z).1 + 1 : ℤ) : ℝ) • Γ.e1 - ((shiftZ z).2 : ℝ) • Γ.e2 = zFund z := by
        dsimp only [zFund]; push_cast; rw [add_smul, one_smul]; abel
      rw [heq]; exact hzFund_U0 z
    rw [hglob_eq_any (z + Γ.e1) ((shiftZ z).1 + 1) (shiftZ z).2 hU]
    have heq : (z + Γ.e1) - (((shiftZ z).1 + 1 : ℤ) : ℝ) • Γ.e1 - ((shiftZ z).2 : ℝ) • Γ.e2 = zFund z := by
      dsimp only [zFund]; push_cast; rw [add_smul, one_smul]; abel
    rw [heq]; ext i; dsimp only [ξglob]; push_cast; ring
  have hglob_eq2 : ∀ z, ξglob (z + Γ.e2) = fun i => ξglob z i + I.τ2 i := by
    intro z
    have hU : (z + Γ.e2) - ((shiftZ z).1 : ℝ) • Γ.e1 - (((shiftZ z).2 + 1 : ℤ) : ℝ) • Γ.e2 ∈ U0 := by
      have heq : (z + Γ.e2) - ((shiftZ z).1 : ℝ) • Γ.e1 - (((shiftZ z).2 + 1 : ℤ) : ℝ) • Γ.e2 = zFund z := by
        dsimp only [zFund]; push_cast; rw [add_smul, one_smul]; abel
      rw [heq]; exact hzFund_U0 z
    rw [hglob_eq_any (z + Γ.e2) (shiftZ z).1 ((shiftZ z).2 + 1) hU]
    have heq : (z + Γ.e2) - ((shiftZ z).1 : ℝ) • Γ.e1 - (((shiftZ z).2 + 1 : ℤ) : ℝ) • Γ.e2 = zFund z := by
      dsimp only [zFund]; push_cast; rw [add_smul, one_smul]; abel
    rw [heq]; ext i; dsimp only [ξglob]; push_cast; ring
  -- Step 4: Differentiate `hodoRes I z (ξglob z) i = 0` → diagonal Jacobian, `(RIn)`, transverse deriv, C¹ bound!
  have hderiv_diag : ∀ z i (v : ℂ),
      let φi := (I.φang i (fun m => (ξglob z m : ℂ))).re
      let diag_i := fderiv ℝ (fun η : Fin d → ℝ => hodoRes I z η i) (ξglob z) (Pi.single i 1)
      (v.re * Real.cos φi + v.im * Real.sin φi) + diag_i * fderiv ℝ (fun w => ξglob w i) z v = 0 ∧
      |diag_i + 1| ≤ 1 / 2 := by
    intro z i v
    -- Translate to `zFund z ∈ U0` so `|z'| + |ξ'|` is inside the box!
    let m0 := (shiftZ z).1
    let n0 := (shiftZ z).2
    let w0 := zFund z
    let ξ0' := ξloc w0
    have hw0_U0 : w0 ∈ U0 := hzFund_U0 z
    have hc_w0 := hodo_local_contraction I hw0_U0.le
    have hξ0'_sp := hξloc_spec w0 hw0_U0.le
    -- Off-diagonal partial derivative `∂_{ξ_j} F_i(z, ξglob z) = 0` for `j ≠ i` by `(TS_d)`!
    have hoff_zero : ∀ j : Fin d, j ≠ i →
        fderiv ℝ (fun η : Fin d → ℝ => hodoRes I z η i) (ξglob z) (Pi.single j 1) = 0 := by
      intro j hji
      rw [(hodoRes_analytic_and_fderiv I).2.2 z (ξglob z) i j]
      have hξc_mem : (fun m => (ξglob z m : ℂ)) ∈ stripD d := fun m => by show |((ξglob z m : ℂ)).im| < 1 / 2; simp
      have hTS := I.S_sol.2 i j hji.symm (fun m => (ξglob z m : ℂ)) hξc_mem
      rw [I.Γ_eq i j hji.symm _ hξc_mem, I.c_eq i j hji.symm _ hξc_mem] at hTS
      have hφi_c : I.φang i (fun m => (ξglob z m : ℂ)) = ((I.φang i (fun m => (ξglob z m : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [I.φ_real i (ξglob z)])
      have hφj_c : I.φang j (fun m => (ξglob z m : ℂ)) = ((I.φang j (fun m => (ξglob z m : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [I.φ_real j (ξglob z)])
      have hSi_c : I.S (fun m => (ξglob z m : ℂ)) i = ((I.S (fun m => (ξglob z m : ℂ)) i).re : ℂ) :=
        Complex.ext (by simp) (by simp [I.S_real i (ξglob z)])
      have hSj_c : I.S (fun m => (ξglob z m : ℂ)) j = ((I.S (fun m => (ξglob z m : ℂ)) j).re : ℂ) :=
        Complex.ext (by simp) (by simp [I.S_real j (ξglob z)])
      have hres_i : (I.S (fun m => (ξglob z m : ℂ)) i).re =
          z.re * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re +
          z.im * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re := by
        have h := hglob_res z i; unfold hodoRes at h; linarith
      have hres_j : (I.S (fun m => (ξglob z m : ℂ)) j).re =
          z.re * Real.cos (I.φang j (fun m => (ξglob z m : ℂ))).re +
          z.im * Real.sin (I.φang j (fun m => (ξglob z m : ℂ))).re := by
        have h := hglob_res z j; unfold hodoRes at h; linarith
      let φi := (I.φang i (fun m => (ξglob z m : ℂ))).re
      let φj := (I.φang j (fun m => (ξglob z m : ℂ))).re
      have hsin_ne_r : Real.sin (φj - φi) ≠ 0 := by
        have hne := I.sin_ne i j hji.symm (fun m => (ξglob z m : ℂ)) hξc_mem
        rw [hφi_c, hφj_c, ← Complex.ofReal_sub, ← Complex.ofReal_sin] at hne
        exact_mod_cast hne
      have htrig_id : (z.re * Real.cos φj + z.im * Real.sin φj) -
          Real.cos (φj - φi) * (z.re * Real.cos φi + z.im * Real.sin φi) =
          Real.sin (φj - φi) * (-z.re * Real.sin φi + z.im * Real.cos φi) := by
        rw [Real.cos_sub, Real.sin_sub]
        linear_combination -(z.re * Real.cos φj + z.im * Real.sin φj) * Real.cos_sq_add_sin_sq φi
      have hTS_re := congrArg Complex.re hTS
      rw [hφi_c, hφj_c, hSi_c, hSj_c, hres_i, hres_j] at hTS_re
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, htrig_id, Complex.ofReal_mul,
        show fderiv ℂ (I.φang i) (fun m => (ξglob z m : ℂ)) (Pi.single j 1) / (Real.sin (φj - φi) : ℂ) *
            ((Real.sin (φj - φi) : ℂ) * ((-z.re * Real.sin φi + z.im * Real.cos φi : ℝ) : ℂ)) =
            fderiv ℂ (I.φang i) (fun m => (ξglob z m : ℂ)) (Pi.single j 1) *
            ((-z.re * Real.sin φi + z.im * Real.cos φi : ℝ) : ℂ) by
          have hsn : (Real.sin (φj - φi) : ℂ) ≠ 0 := by exact_mod_cast hsin_ne_r
          field_simp [hsn]] at hTS_re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hTS_re
      rw [hTS_re]; ring
    -- Total derivative of `w ↦ hodoRes I w (ξglob w) i = 0` at `z` in direction `v`
    have hcomp_zero : fderiv ℝ (fun w => hodoRes I w (ξglob w) i) z v = 0 := by
      have heq : (fun w => hodoRes I w (ξglob w) i) = fun _ => (0 : ℝ) := funext (fun w => hglob_res w i)
      rw [heq]; simp
    have hres_at : DifferentiableAt ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2 i) (z, ξglob z) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt _ |>.comp
        ((hodoRes_analytic_and_fderiv I).1 (z, ξglob z) (Set.mem_univ _))).differentiableAt
    have hξ_at : DifferentiableAt ℝ ξglob z := (hglob_an z (Set.mem_univ _)).differentiableAt
    have hchain := (hres_at.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hξ_at.hasFDerivAt)).fderiv
    have hval := congrArg (fun L => L v) hchain
    change fderiv ℝ (fun w => hodoRes I w (ξglob w) i) z v = _ at hval
    rw [hcomp_zero] at hval
    have hv_sp : (v, fderiv ℝ ξglob z v) = (v, (0 : Fin d → ℝ)) + ((0 : ℂ), fderiv ℝ ξglob z v) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hval
    rw [hv_sp, map_add] at hval
    have hdz : fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2 i) (z, ξglob z) (v, 0) =
        v.re * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re +
        v.im * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re := by
      have hι : HasFDerivAt (fun w : ℂ => (w, ξglob z)) ((ContinuousLinearMap.id ℝ ℂ).prod 0) z :=
        (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.prodMk (hasFDerivAt_const (ξglob z) z)
      have hc := (hres_at.hasFDerivAt.comp z hι).fderiv
      have h1 : fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2 i) (z, ξglob z) (v, 0) =
          fderiv ℝ (fun w : ℂ => hodoRes I w (ξglob z) i) z v := (congrArg (fun L => L v) hc).symm
      rw [h1]
      have hv_ri : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv_ri]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        (hodoRes_analytic_and_fderiv I).2.1 z (ξglob z) i |>.1,
        (hodoRes_analytic_and_fderiv I).2.1 z (ξglob z) i |>.2]
    have hdξ : fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2 i) (z, ξglob z) (0, fderiv ℝ ξglob z v) =
        fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1) * fderiv ℝ (fun w => ξglob w i) z v := by
      have hι : HasFDerivAt (fun η : Fin d → ℝ => (z, η))
          ((0 : (Fin d → ℝ) →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) (ξglob z) :=
        (hasFDerivAt_const z (ξglob z)).prodMk (ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt
      have hc := (hres_at.hasFDerivAt.comp (ξglob z) hι).fderiv
      have h1 : fderiv ℝ (fun p : ℂ × (Fin d → ℝ) => hodoRes I p.1 p.2 i) (z, ξglob z) (0, fderiv ℝ ξglob z v) =
          fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (fderiv ℝ ξglob z v) :=
        (congrArg (fun L => L (fderiv ℝ ξglob z v)) hc).symm
      rw [h1]
      have hdecomp : fderiv ℝ ξglob z v = ∑ j : Fin d, (fderiv ℝ ξglob z v j) • Pi.single j (1 : ℝ) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum, Finset.sum_eq_single i]
      · rw [map_smul, smul_eq_mul]
        have hpi : fderiv ℝ ξglob z v i = fderiv ℝ (fun w => ξglob w i) z v := by
          have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp z hξ_at.hasFDerivAt).fderiv
          exact (congrArg (fun L => L v) hp).symm
        rw [hpi, mul_comm]
      · intro j _ hji; rw [map_smul, smul_eq_mul, hoff_zero j hji, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdz, hdξ] at hval
    -- Bound `|diag_i + 1| ≤ 3/8` by shifting `hodoRes` back to `(w0, ξ0')`!
    have hdiag_eq : fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1) =
        fderiv ℝ (fun η => hodoRes I w0 η i) ξ0' (Pi.single i 1) := by
      have hz_eq : z = w0 + (m0 : ℝ) • Γ.e1 + (n0 : ℝ) • Γ.e2 := by dsimp only [w0, zFund, m0, n0]; abel
      let sh : (Fin d → ℝ) → (Fin d → ℝ) := fun η j => η j + (m0 : ℝ) * I.τ1 j + (n0 : ℝ) * I.τ2 j
      have hsh_eq : sh ξ0' = ξglob z := rfl
      have hfn_eq : (fun η => hodoRes I z (sh η) i) = fun η => hodoRes I w0 η i := by
        funext η; conv_lhs => rw [hz_eq]; exact (hodoRes_shift_int I m0 n0 w0 η i).2
      have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ (Fin d → ℝ)) ξ0' := by
        have heq_sh : sh = fun η => η + fun j => (m0 : ℝ) * I.τ1 j + (n0 : ℝ) * I.τ2 j := by
          funext η; ext j; simp [sh, add_assoc]
        rw [heq_sh]
        exact (ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt.add_const _
      have hres_z_at : DifferentiableAt ℝ (fun η => hodoRes I z η i) (ξglob z) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt _ |>.comp
          ((hodoRes_analytic_and_fderiv I).1 (z, ξglob z) (Set.mem_univ _))).comp
            (analyticAt_prodMk analyticAt_const analyticAt_id)).differentiableAt
      have hcomp := (hres_z_at.hasFDerivAt.comp ξ0' hsh_fd).fderiv
      have hfn_comp : (fun η => hodoRes I z η i) ∘ sh = fun η => hodoRes I w0 η i := hfn_eq
      rw [hfn_comp] at hcomp
      exact (congrArg (fun L => L (Pi.single i 1)) hcomp).symm
    have hdiag_bd : |fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1) + 1| ≤ 1 / 2 := by
      rw [hdiag_eq]
      have h1 := hc_w0.2.1 ξ0' hξ0'_sp.1 (Pi.single i 1)
      have hT_fd : fderiv ℝ (fun η : Fin d → ℝ => fun k => η k + hodoRes I w0 η k) ξ0' (Pi.single i 1) i =
          1 + fderiv ℝ (fun η => hodoRes I w0 η i) ξ0' (Pi.single i 1) := by
        have hres_w0 : DifferentiableAt ℝ (fun η => hodoRes I w0 η i) ξ0' :=
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt _ |>.comp
            ((hodoRes_analytic_and_fderiv I).1 (w0, ξ0') (Set.mem_univ _))).comp
              (analyticAt_prodMk analyticAt_const analyticAt_id)).differentiableAt
        have hT_at : DifferentiableAt ℝ (fun η : Fin d → ℝ => fun k => η k + hodoRes I w0 η k) ξ0' :=
          differentiableAt_id.add ((((hodoRes_analytic_and_fderiv I).1 (w0, ξ0') (Set.mem_univ _)).comp
            (analyticAt_prodMk analyticAt_const analyticAt_id)).differentiableAt)
        have hp1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp ξ0' hT_at.hasFDerivAt).fderiv
        have hadd_at : HasFDerivAt (fun η : Fin d → ℝ => η i + hodoRes I w0 η i)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i + fderiv ℝ (fun η => hodoRes I w0 η i) ξ0') ξ0' :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.add hres_w0.hasFDerivAt
        have hv1 : fderiv ℝ (fun η : Fin d → ℝ => η i + hodoRes I w0 η i) ξ0' (Pi.single i 1) =
            fderiv ℝ (fun η : Fin d → ℝ => fun k => η k + hodoRes I w0 η k) ξ0' (Pi.single i 1) i :=
          congrArg (fun L => L (Pi.single i 1)) hp1
        have hv2 : fderiv ℝ (fun η : Fin d → ℝ => η i + hodoRes I w0 η i) ξ0' (Pi.single i 1) =
            1 + fderiv ℝ (fun η => hodoRes I w0 η i) ξ0' (Pi.single i 1) := by
          simpa using congrArg (fun L => L (Pi.single i 1)) hadd_at.fderiv
        exact hv1.symm.trans hv2
      have hnorm_s : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ = 1 := by simp [Pi.norm_single]
      have hcoord : |fderiv ℝ (fun η : Fin d → ℝ => fun k => η k + hodoRes I w0 η k) ξ0' (Pi.single i 1) i| ≤ 1 / 2 := by
        have hle := norm_le_pi_norm (fderiv ℝ (fun η : Fin d → ℝ => fun k => η k + hodoRes I w0 η k) ξ0' (Pi.single i 1)) i
        rw [Real.norm_eq_abs] at hle; rw [hnorm_s, mul_one] at h1; exact hle.trans h1
      rwa [hT_fd, add_comm] at hcoord
    exact ⟨hval.symm, hdiag_bd⟩
  refine ⟨ξglob, hglob_an, hglob_close, hglob_res, hglob_uniq, hglob_eq1, hglob_eq2, ?_, ?_, ?_, ?_⟩
  · -- `(RIn)`: `sin φ_i ∂_x ξ_i - cos φ_i ∂_y ξ_i = 0`
    intro z i
    have hx := (hderiv_diag z i 1).1
    have hy := (hderiv_diag z i Complex.I).1
    have hdiag := (hderiv_diag z i 1).2
    have hdiag_ne : fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1) ≠ 0 := by
      intro hz; rw [hz, zero_add, abs_one] at hdiag; linarith
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      one_mul, zero_mul, add_zero, zero_add] at hx hy
    have hprod : fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1) *
        (Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re * partialX (fun w => ξglob w i) z -
         Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re * partialY (fun w => ξglob w i) z) = 0 := by
      unfold partialX partialY
      linear_combination Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re * hx -
        Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re * hy
    exact (mul_eq_zero.mp hprod).resolve_left hdiag_ne
  · -- Transverse directional derivative `> 1 / 3`
    intro z i
    let v : ℂ := ⟨Real.cos (I.φ0 i), Real.sin (I.φ0 i)⟩
    have hd := hderiv_diag z i v
    have hdiag_bounds := abs_le.mp hd.2
    have hcos_sub : Real.cos (I.φ0 i) * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re +
        Real.sin (I.φ0 i) * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re =
        Real.cos ((I.φang i (fun m => (ξglob z m : ℂ))).re - I.φ0 i) := by
      rw [Real.cos_sub]; ring
    have hφ_c : |(I.φang i (fun m => (ξglob z m : ℂ))).re - I.φ0 i| < 1 / 4 := by
      have h1 := I.φ_close i (ξglob z)
      have hR : 1 ≤ I.R_box := by linarith [I.hR_box, norm_nonneg Γ.e1, norm_nonneg Γ.e2]
      have hden : (1 : ℝ) ≤ 2 * I.R_box + 2 := by linarith
      have h2 : I.η0 / (2 * I.R_box + 2) ≤ I.η0 := div_le_self I.hη0_nn hden
      linarith [I.hη0_lt, Real.pi_lt_four, h1, h2]
    have hcos_ge : 3 / 4 < Real.cos ((I.φang i (fun m => (ξglob z m : ℂ))).re - I.φ0 i) := by
      have hlip : |Real.cos ((I.φang i (fun m => (ξglob z m : ℂ))).re - I.φ0 i) - 1| ≤
          |(I.φang i (fun m => (ξglob z m : ℂ))).re - I.φ0 i| := by
        simpa [Real.dist_eq, Real.cos_zero] using Real.lipschitzWith_cos.dist_le_mul _ 0
      linarith [(abs_le.mp hlip).1, hφ_c]
    have heq := hd.1
    dsimp only [v] at heq
    rw [hcos_sub] at heq
    nlinarith only [heq, hdiag_bounds.1, hdiag_bounds.2, hcos_ge]
  · -- Global `C¹` bound `‖fderiv ℝ (fun w => ξglob w i) z‖ ≤ 4`
    intro z i
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hd := hderiv_diag z i v
    have hdiag_bounds := abs_le.mp hd.2
    have hlin_bd : |v.re * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re +
        v.im * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re| ≤ 2 * ‖v‖ := by
      have h1 := abs_add_le (v.re * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re)
        (v.im * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re)
      rw [abs_mul, abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (I.φang i (fun m => (ξglob z m : ℂ))).re) (abs_nonneg v.re)
      have h3 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (I.φang i (fun m => (ξglob z m : ℂ))).re) (abs_nonneg v.im)
      linarith [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v]
    have hmul_eq : |fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1)| *
        |fderiv ℝ (fun w => ξglob w i) z v| =
        |v.re * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re +
         v.im * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re| := by
      rw [← abs_mul, show fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1) *
          fderiv ℝ (fun w => ξglob w i) z v =
          -(v.re * Real.cos (I.φang i (fun m => (ξglob z m : ℂ))).re +
            v.im * Real.sin (I.φang i (fun m => (ξglob z m : ℂ))).re) by linarith only [hd.1], abs_neg]
    have hge : (1 / 2 : ℝ) ≤ |fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1)| := by
      rw [abs_of_neg (by linarith only [hdiag_bounds.2])]; linarith only [hdiag_bounds.2]
    rw [Real.norm_eq_abs]
    nlinarith only [hmul_eq, hge, hlin_bd, abs_nonneg (fderiv ℝ (fun w => ξglob w i) z v)]
  · intro z i v
    exact ⟨fderiv ℝ (fun η => hodoRes I z η i) (ξglob z) (Pi.single i 1),
      (hderiv_diag z i v).2, (hderiv_diag z i v).1⟩

/-- Uniform Lipschitz dependence of the recovered hodograph map `ξ` on the residual `hodoRes`. -/
lemma real_hodograph_lipschitz {d : ℕ} {Γ : Lattice2D}
    (I₁ I₂ : HodographInput d Γ) (hφ0 : I₁.φ0 = I₂.φ0) (hτ1 : I₁.τ1 = I₂.τ1) (hτ2 : I₁.τ2 = I₂.τ2)
    (hR : I₁.R_box = I₂.R_box)
    {ξ₁ ξ₂ : ℂ → Fin d → ℝ}
    (h1_close : ∀ z i, |ξ₁ z i - flatProj I₁.φ0 z i| ≤ 2 * I₁.η0)
    (h1_res : ∀ z i, hodoRes I₁ z (ξ₁ z) i = 0)
    (h1_eq1 : ∀ z, ξ₁ (z + Γ.e1) = fun i => ξ₁ z i + I₁.τ1 i)
    (h1_eq2 : ∀ z, ξ₁ (z + Γ.e2) = fun i => ξ₁ z i + I₁.τ2 i)
    (h2_close : ∀ z i, |ξ₂ z i - flatProj I₂.φ0 z i| ≤ 2 * I₂.η0)
    (h2_res : ∀ z i, hodoRes I₂ z (ξ₂ z) i = 0)
    (h2_eq1 : ∀ z, ξ₂ (z + Γ.e1) = fun i => ξ₂ z i + I₂.τ1 i)
    (h2_eq2 : ∀ z, ξ₂ (z + Γ.e2) = fun i => ξ₂ z i + I₂.τ2 i)
    {δ_res : ℝ} (hδ : 0 ≤ δ_res)
    (hres_diff : ∀ z : ℂ, |z.re| + |z.im| ≤ I₁.R_box - 1 →
      ∀ ξ : Fin d → ℝ, (∀ j, |ξ j| ≤ I₁.R_box) →
      ∀ i, |hodoRes I₁ z ξ i - hodoRes I₂ z ξ i| ≤ δ_res) :
    ∀ z : ℂ, ‖ξ₁ z - ξ₂ z‖ ≤ 2 * δ_res := by
  have _ := hR
  -- First prove on `{|z.re| + |z.im| ≤ I₁.R_box - 1}` via `(1/2)`-contraction of `T₁`
  have hloc : ∀ w : ℂ, |w.re| + |w.im| ≤ I₁.R_box - 1 → ‖ξ₁ w - ξ₂ w‖ ≤ 2 * δ_res := by
    intro w hw
    have hc1 := hodo_local_contraction I₁ hw
    have hmem1 : ξ₁ w ∈ Metric.closedBall (flatProj I₁.φ0 w) (Real.pi / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [Pi.sub_apply, Real.norm_eq_abs]; linarith [h1_close w i, I₁.hη0_lt, Real.pi_pos]
    have hmem2 : ξ₂ w ∈ Metric.closedBall (flatProj I₁.φ0 w) (Real.pi / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; rw [Pi.sub_apply, Real.norm_eq_abs, hφ0]; linarith [h2_close w i, I₂.hη0_lt, Real.pi_pos]
    have hfix1 : (fun i => ξ₁ w i + hodoRes I₁ w (ξ₁ w) i) = ξ₁ w := by ext i; simp [h1_res w i]
    have hcontr := hc1.2.2.2.1 (ξ₁ w) hmem1 (ξ₂ w) hmem2
    dsimp only at hcontr
    rw [hfix1] at hcontr
    have hdiff2 : ‖(fun i => ξ₂ w i + hodoRes I₁ w (ξ₂ w) i) - ξ₂ w‖ ≤ δ_res := by
      rw [pi_norm_le_iff_of_nonneg hδ]; intro i
      simp only [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs]
      have h20 := h2_res w i
      rw [show hodoRes I₁ w (ξ₂ w) i = hodoRes I₁ w (ξ₂ w) i - hodoRes I₂ w (ξ₂ w) i by linarith]
      exact hres_diff w hw (ξ₂ w) (hc1.1 (ξ₂ w) hmem2) i
    have htri : ‖ξ₁ w - ξ₂ w‖ ≤ ‖ξ₁ w - (fun i => ξ₂ w i + hodoRes I₁ w (ξ₂ w) i)‖ +
        ‖(fun i => ξ₂ w i + hodoRes I₁ w (ξ₂ w) i) - ξ₂ w‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (ξ₁ w - (fun i => ξ₂ w i + hodoRes I₁ w (ξ₂ w) i))
        ((fun i => ξ₂ w i + hodoRes I₁ w (ξ₂ w) i) - ξ₂ w)
    linarith only [htri, hcontr, hdiff2]
  -- Extend to ALL `z : ℂ` since `ξ₁ - ξ₂` is `Γ`-periodic!
  have hper : ∀ (m n : ℤ) (w : ℂ), ξ₁ (w + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) - ξ₂ (w + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) =
      ξ₁ w - ξ₂ w := by
    have hper1 : ∀ (k : ℤ) (w : ℂ), ξ₁ (w + (k : ℝ) • Γ.e1) - ξ₂ (w + (k : ℝ) • Γ.e1) = ξ₁ w - ξ₂ w := by
      intro k; induction k using Int.induction_on with
      | zero => intro w; simp
      | succ a ih =>
        intro w
        rw [show w + (((a : ℤ) + 1 : ℤ) : ℝ) • Γ.e1 = (w + (a : ℝ) • Γ.e1) + Γ.e1 by
          push_cast; rw [add_smul, one_smul, add_assoc], h1_eq1, h2_eq1, ← hτ1]
        have hsub : (fun i => ξ₁ (w + (a : ℝ) • Γ.e1) i + I₁.τ1 i) - (fun i => ξ₂ (w + (a : ℝ) • Γ.e1) i + I₁.τ1 i) =
            ξ₁ (w + (a : ℝ) • Γ.e1) - ξ₂ (w + (a : ℝ) • Γ.e1) := by ext i; simp
        rw [hsub]; exact ih w
      | pred a ih =>
        intro w
        have hstep := h1_eq1 (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1)
        have hstep2 := h2_eq1 (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1)
        have hw : (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1) + Γ.e1 = w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e1 := by
          push_cast; rw [sub_smul, one_smul]; abel
        rw [hw] at hstep hstep2
        have hsub : ξ₁ (w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e1) - ξ₂ (w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e1) =
            ξ₁ (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1) - ξ₂ (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e1) := by
          rw [hstep, hstep2, ← hτ1]; ext i; simp
        rw [← hsub]; exact ih w
    have hper2 : ∀ (k : ℤ) (w : ℂ), ξ₁ (w + (k : ℝ) • Γ.e2) - ξ₂ (w + (k : ℝ) • Γ.e2) = ξ₁ w - ξ₂ w := by
      intro k; induction k using Int.induction_on with
      | zero => intro w; simp
      | succ a ih =>
        intro w
        rw [show w + (((a : ℤ) + 1 : ℤ) : ℝ) • Γ.e2 = (w + (a : ℝ) • Γ.e2) + Γ.e2 by
          push_cast; rw [add_smul, one_smul, add_assoc], h1_eq2, h2_eq2, ← hτ2]
        have hsub : (fun i => ξ₁ (w + (a : ℝ) • Γ.e2) i + I₁.τ2 i) - (fun i => ξ₂ (w + (a : ℝ) • Γ.e2) i + I₁.τ2 i) =
            ξ₁ (w + (a : ℝ) • Γ.e2) - ξ₂ (w + (a : ℝ) • Γ.e2) := by ext i; simp
        rw [hsub]; exact ih w
      | pred a ih =>
        intro w
        have hstep := h1_eq2 (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2)
        have hstep2 := h2_eq2 (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2)
        have hw : (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2) + Γ.e2 = w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e2 := by
          push_cast; rw [sub_smul, one_smul]; abel
        rw [hw] at hstep hstep2
        have hsub : ξ₁ (w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e2) - ξ₂ (w + ((-(a : ℤ) : ℤ) : ℝ) • Γ.e2) =
            ξ₁ (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2) - ξ₂ (w + ((-(a : ℤ) - 1 : ℤ) : ℝ) • Γ.e2) := by
          rw [hstep, hstep2, ← hτ2]; ext i; simp
        rw [← hsub]; exact ih w
    intro m n w
    exact (hper2 n (w + (m : ℝ) • Γ.e1)).trans (hper1 m w)
  intro z
  let m : ℤ := ⌊latticeInvCoord Γ z 0⌋
  let n : ℤ := ⌊latticeInvCoord Γ z 1⌋
  let w : ℂ := z - (m : ℝ) • Γ.e1 - (n : ℝ) • Γ.e2
  have hz_eq : z = w + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := by dsimp only [w]; abel
  have hw_le : |w.re| + |w.im| ≤ I₁.R_box - 1 := by
    have hcoord := coordMap_latticeInvCoord Γ z
    have hzf : w = (latticeInvCoord Γ z 0 - m) • Γ.e1 + (latticeInvCoord Γ z 1 - n) • Γ.e2 := by
      have hz_id : z = latticeInvCoord Γ z 0 • Γ.e1 + latticeInvCoord Γ z 1 • Γ.e2 := hcoord.symm
      calc w = (latticeInvCoord Γ z 0 • Γ.e1 + latticeInvCoord Γ z 1 • Γ.e2) - (m : ℝ) • Γ.e1 - (n : ℝ) • Γ.e2 := by
              dsimp only [w]; rw [← hz_id]
        _ = (latticeInvCoord Γ z 0 - m) • Γ.e1 + (latticeInvCoord Γ z 1 - n) • Γ.e2 := by
              rw [sub_smul, sub_smul]; abel
    have h0 : |latticeInvCoord Γ z 0 - m| ≤ 1 := by
      have ha := Int.fract_nonneg (latticeInvCoord Γ z 0); have hb := Int.fract_lt_one (latticeInvCoord Γ z 0)
      rw [Int.fract] at ha hb; rw [abs_of_nonneg ha]; exact hb.le
    have h1 : |latticeInvCoord Γ z 1 - n| ≤ 1 := by
      have ha := Int.fract_nonneg (latticeInvCoord Γ z 1); have hb := Int.fract_lt_one (latticeInvCoord Γ z 1)
      rw [Int.fract] at ha hb; rw [abs_of_nonneg ha]; exact hb.le
    have hnorm : ‖w‖ ≤ ‖Γ.e1‖ + ‖Γ.e2‖ := by
      rw [hzf]
      have ht := norm_add_le ((latticeInvCoord Γ z 0 - m) • Γ.e1) ((latticeInvCoord Γ z 1 - n) • Γ.e2)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have ha := mul_le_mul_of_nonneg_right h0 (norm_nonneg Γ.e1)
      have hb := mul_le_mul_of_nonneg_right h1 (norm_nonneg Γ.e2)
      linarith
    linarith [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w, I₁.hR_box, norm_nonneg Γ.e1, norm_nonneg Γ.e2]
  rw [hz_eq, hper m n w]
  exact hloc w hw_le


/-! ### 3. Generic Morse--Bott `4n` critical circles & `O(ε² Δg)` remainder stability -/

/-- `Γ.addSubgroup` is closed in `ℂ`, hence `Γ.Torus` is `T2Space`. -/
lemma isClosed_lattice_addSubgroup (Γ : Lattice2D) : IsClosed (Γ.addSubgroup : Set ℂ) := by
  have hcont : Continuous (latticeInvCoord Γ) := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp [latticeInvCoord]
    · exact (((Complex.continuous_re.mul continuous_const).sub (Complex.continuous_im.mul continuous_const)).div_const _)
    · exact (((continuous_const.mul Complex.continuous_im).sub (continuous_const.mul Complex.continuous_re)).div_const _)
  have hpre : (Γ.addSubgroup : Set ℂ) =
      latticeInvCoord Γ ⁻¹' ({x : Fin 2 → ℝ | x 0 ∈ Set.range ((↑) : ℤ → ℝ)} ∩
                      {x : Fin 2 → ℝ | x 1 ∈ Set.range ((↑) : ℤ → ℝ)}) := by
    ext z; simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨m, n, rfl⟩
      have hinv := latticeInvCoord_coordMap Γ ![((m : ℤ) : ℝ), ((n : ℤ) : ℝ)]
      have hcm : Γ.coordMap ![((m : ℤ) : ℝ), ((n : ℤ) : ℝ)] = (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := by
        simp [Lattice2D.coordMap]
      rw [hcm] at hinv
      exact ⟨⟨m, by simpa using (congrFun hinv 0).symm⟩, ⟨n, by simpa using (congrFun hinv 1).symm⟩⟩
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      refine ⟨m, n, ?_⟩
      have h := coordMap_latticeInvCoord Γ z
      simp only [Lattice2D.coordMap] at h
      rw [← hm, ← hn] at h
      exact h.symm
  rw [hpre]
  have hZ : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  exact ((hZ.preimage (continuous_apply 0)).inter (hZ.preimage (continuous_apply 1))).preimage hcont

/-- Input package for generic Morse--Bott `4n` critical circles on `Σ_E`. -/
structure MorseBottInput (n : ℕ) (Γ : Lattice2D) (Λ : ℂ → ℝ) (cF : Fin (n + 1) → ℂ → ℝ) (E : ℝ) where
  hn : 3 ≤ n
  hE : 0 < E
  hΛ_an : AnalyticOnNhd ℝ Λ Set.univ
  hΛ_pos : ∀ z, 0 < Λ z
  hΛ_per : IsLatticePeriodic Γ Λ
  hcF_an : ∀ j, AnalyticOnNhd ℝ (cF j) Set.univ
  hcF_per : ∀ j, IsLatticePeriodic Γ (cF j)
  ξ : ℂ → Fin n → ℝ
  hξ_an : ∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ
  θ : Fin n → ℂ → ℝ
  hθ_an : ∀ i, AnalyticOnNhd ℝ (θ i) Set.univ
  hθ_per : ∀ i, IsLatticePeriodic Γ (θ i)
  s_scale : Fin n → ℝ
  hs_pos : ∀ i, 0 < s_scale i
  sgn : Fin n → ℝ
  hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1
  g_prof : Fin n → ℝ → ℝ
  hg_an : ∀ i, AnalyticOnNhd ℝ (g_prof i) Set.univ
  ε : ℝ
  hε : 0 < ε
  -- Critical-angle characterization
  hθ_crit : ∀ z i, deriv (fun t => evalHomogMom n cF (z, ⟨Real.cos t, Real.sin t⟩)) (θ i z) = 0
  hθ_nondeg : ∀ z i, deriv (deriv (fun t => evalHomogMom n cF (z, ⟨Real.cos t, Real.sin t⟩))) (θ i z) ≠ 0
  hθ_exhaust : ∀ z t, deriv (fun u => evalHomogMom n cF (z, ⟨Real.cos u, Real.sin u⟩)) t = 0 →
    ∃ (i : Fin n) (k : ℤ), t = θ i z + (k : ℝ) * Real.pi
  hθ_sep : ∀ z i j, i ≠ j → ∀ k : ℤ, θ i z ≠ θ j z + (k : ℝ) * Real.pi
  hR_val : ∀ z i,
    sgn i * (Real.sqrt (Λ z)) ^ n * evalHomogMom n cF (z, ⟨Real.cos (θ i z), Real.sin (θ i z)⟩) =
      1 + ε * g_prof i (s_scale i * ξ z i)
  -- Profile critical-point characterization
  hg_crit : ∀ i u,
    (deriv (g_prof i) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
    (deriv (g_prof i) u = 0 → deriv (deriv (g_prof i)) u ≠ 0)
  -- Primitive `ℤ`-basis `(v_per i, v_trans i)` of `Γ` adapted to `s_scale i * ξ · i`
  v_per : Fin n → ℂ
  v_trans : Fin n → ℂ
  hv_basis_mem : ∀ i, Γ.mem (v_per i) ∧ Γ.mem (v_trans i)
  hv_basis_iff : ∀ i γ, Γ.mem γ ↔ ∃ p q : ℤ, γ = (p : ℝ) • v_per i + (q : ℝ) • v_trans i
  hv_linind : ∀ i (a b : ℝ), a • v_per i + b • v_trans i = 0 → a = 0 ∧ b = 0
  hv_per_eq : ∀ i z, s_scale i * ξ (z + v_per i) i = s_scale i * ξ z i
  hv_trans_eq : ∀ i z, s_scale i * ξ (z + v_trans i) i = s_scale i * ξ z i + 2 * Real.pi
  hv_trans_pos : ∀ i z, 0 < fderiv ℝ (fun w => s_scale i * ξ w i) z (v_trans i)

/-- Parity of `evalHomogMom n cF (z, ⟨cos t, sin t⟩)` under `t ↦ t + k * π`. -/
private lemma evalHomogMom_unit_add_int_pi {n : ℕ} (cF : Fin (n + 1) → ℂ → ℝ) (z : ℂ) (t : ℝ) (k : ℤ) :
    evalHomogMom n cF (z, ⟨Real.cos (t + (k : ℝ) * Real.pi), Real.sin (t + (k : ℝ) * Real.pi)⟩) =
      ((-1 : ℝ) ^ n) ^ k * evalHomogMom n cF (z, ⟨Real.cos t, Real.sin t⟩) := by
  have hstep : ∀ s : ℝ, evalHomogMom n cF (z, ⟨Real.cos (s + Real.pi), Real.sin (s + Real.pi)⟩) =
      (-1 : ℝ) ^ n * evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩) := by
    intro s
    unfold evalHomogMom
    rw [Real.cos_add_pi, Real.sin_add_pi, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have hpow : (-Real.cos s) ^ (j : ℕ) * (-Real.sin s) ^ (n - (j : ℕ)) =
        (-1 : ℝ) ^ n * (Real.cos s ^ (j : ℕ) * Real.sin s ^ (n - (j : ℕ))) := by
      rw [neg_eq_neg_one_mul (Real.cos s), neg_eq_neg_one_mul (Real.sin s), mul_pow, mul_pow]
      have hadd : (j : ℕ) + (n - (j : ℕ)) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
      calc ((-1 : ℝ) ^ (j : ℕ) * Real.cos s ^ (j : ℕ)) * ((-1 : ℝ) ^ (n - (j : ℕ)) * Real.sin s ^ (n - (j : ℕ)))
          = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (n - (j : ℕ))) * (Real.cos s ^ (j : ℕ) * Real.sin s ^ (n - (j : ℕ))) := by ring
        _ = (-1 : ℝ) ^ n * (Real.cos s ^ (j : ℕ) * Real.sin s ^ (n - (j : ℕ))) := by rw [← pow_add, hadd]
    calc cF j z * (-Real.cos s) ^ (j : ℕ) * (-Real.sin s) ^ (n - (j : ℕ))
        = cF j z * ((-Real.cos s) ^ (j : ℕ) * (-Real.sin s) ^ (n - (j : ℕ))) := by ring
      _ = cF j z * ((-1 : ℝ) ^ n * (Real.cos s ^ (j : ℕ) * Real.sin s ^ (n - (j : ℕ)))) := by rw [hpow]
      _ = (-1 : ℝ) ^ n * (cF j z * Real.cos s ^ (j : ℕ) * Real.sin s ^ (n - (j : ℕ))) := by ring
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_natCast] at ih
    rw [show t + (((m : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (t + (m : ℝ) * Real.pi) + Real.pi by push_cast; ring,
      hstep, ih, zpow_add_one₀ (pow_ne_zero n (by norm_num))]
    ring
  | pred m ih =>
    have h1 := hstep (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.pi)
    rw [show t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = t + ((-(m : ℤ) : ℤ) : ℝ) * Real.pi by
      push_cast; ring, ih] at h1
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hinv : ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n := inv_eq_of_mul_eq_one_right hsq
    have hmul : evalHomogMom n cF (z, ⟨Real.cos (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.pi),
          Real.sin (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.pi)⟩) =
        (-1 : ℝ) ^ n * (((-1 : ℝ) ^ n) ^ (-(m : ℤ)) * evalHomogMom n cF (z, ⟨Real.cos t, Real.sin t⟩)) := by
      have hm := congrArg (fun x => (-1 : ℝ) ^ n * x) h1.symm
      rw [← mul_assoc, hsq, one_mul] at hm
      exact hm
    rw [hmul, zpow_sub_one₀ (pow_ne_zero n (by norm_num)), hinv]; ring

/-- Factorization `energyPullback Λ (evalHomogMom n cF) E (z, t) = (√(2 E Λ z))^n * g_z(t)`. -/
private lemma energyPullback_eq_pow_mul {n : ℕ} (Λ : ℂ → ℝ) (cF : Fin (n + 1) → ℂ → ℝ)
    (E : ℝ) (z : ℂ) (t : ℝ) :
    energyPullback Λ (evalHomogMom n cF) E (z, t) =
      (Real.sqrt (2 * E * Λ z)) ^ n * evalHomogMom n cF (z, ⟨Real.cos t, Real.sin t⟩) := by
  unfold energyPullback evalHomogMom
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hre : (((Real.sqrt (2 * E * Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re) =
      Real.sqrt (2 * E * Λ z) * Real.cos t := by
    rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  have him : (((Real.sqrt (2 * E * Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).im) =
      Real.sqrt (2 * E * Λ z) * Real.sin t := by
    rw [Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  rw [hre, him, mul_pow, mul_pow]
  have hadd : (j : ℕ) + (n - (j : ℕ)) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  calc cF j z * (Real.sqrt (2 * E * Λ z) ^ (j : ℕ) * Real.cos t ^ (j : ℕ)) *
        (Real.sqrt (2 * E * Λ z) ^ (n - (j : ℕ)) * Real.sin t ^ (n - (j : ℕ)))
      = (Real.sqrt (2 * E * Λ z) ^ (j : ℕ) * Real.sqrt (2 * E * Λ z) ^ (n - (j : ℕ))) *
        (cF j z * Real.cos t ^ (j : ℕ) * Real.sin t ^ (n - (j : ℕ))) := by ring
    _ = Real.sqrt (2 * E * Λ z) ^ n * (cF j z * Real.cos t ^ (j : ℕ) * Real.sin t ^ (n - (j : ℕ))) := by
        rw [← pow_add, hadd]

/-- Generic Schur-complement Hessian identity for `f : ℂ × ℝ → ℝ` along a real-analytic critical
angle sheet `z ↦ (z, θ(z))` with `∂_θ f(z, θ(z)) = 0` everywhere: at any point `z₀` where
`fderiv ℝ f (z₀, θ z₀) = 0`, for any `v : ℂ`,
`H11 * H22 - H12 * H21 = H22 * (d²/ds²|_{s=0} f(z₀ + s v, θ(z₀ + s v)))`. -/
private lemma schur_complement_hessian_eq
    {f : ℂ × ℝ → ℝ} {θ : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hθ : ContDiff ℝ 2 θ)
    (hcrit_θ : ∀ z : ℂ, fderiv ℝ f (z, θ z) (0, 1) = 0)
    (z₀ v : ℂ) :
    let u₀ : ℂ × ℝ := (z₀, θ z₀)
    let v₁ : ℂ × ℝ := (v, 0)
    let v₂ : ℂ × ℝ := (0, 1)
    let H11 := fderiv ℝ (fun u => fderiv ℝ f u v₁) u₀ v₁
    let H12 := fderiv ℝ (fun u => fderiv ℝ f u v₁) u₀ v₂
    let H21 := fderiv ℝ (fun u => fderiv ℝ f u v₂) u₀ v₁
    let H22 := fderiv ℝ (fun u => fderiv ℝ f u v₂) u₀ v₂
    H11 * H22 - H12 * H21 =
      H22 * deriv (deriv (fun s : ℝ => f (z₀ + s • v, θ (z₀ + s • v)))) 0 := by
  intro u₀ v₁ v₂ H11 H12 H21 H22
  -- Schwarz symmetry: `H12 = H21`
  have hsym : H12 = H21 := by
    have h1 := hf.contDiffAt (x := u₀) |>.isSymmSndFDerivAt (by simp)
    have heq1 : H12 = fderiv ℝ (fderiv ℝ f) u₀ v₂ v₁ := by
      have hc := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp u₀
        ((hf.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      exact congrArg (fun L => L v₂) hc
    have heq2 : H21 = fderiv ℝ (fderiv ℝ f) u₀ v₁ v₂ := by
      have hc := ((ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp u₀
        ((hf.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      exact congrArg (fun L => L v₁) hc
    rw [heq1, heq2]; exact h1 v₂ v₁
  -- Curve `γ(s) = (z₀ + s • v, θ(z₀ + s • v))` has `γ'(s) = v₁ + α(s) • v₂` where `α(s) = d/ds θ(z₀ + s • v)`
  let γ : ℝ → ℂ × ℝ := fun s => (z₀ + s • v, θ (z₀ + s • v))
  let α : ℝ → ℝ := fun s => deriv (fun t => θ (z₀ + t • v)) s
  have hγ_line : ∀ s : ℝ, HasDerivAt (fun t : ℝ => z₀ + t • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z₀
  have hθ_comp : ContDiff ℝ 2 (fun s : ℝ => θ (z₀ + s • v)) :=
    hθ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (v₁ + α s • v₂) s := fun s => by
    have h2 : HasDerivAt (fun t : ℝ => θ (z₀ + t • v)) (α s) s :=
      (hθ_comp.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
    have hp : HasDerivAt γ (v, α s) s := (hγ_line s).prodMk h2
    have heq : (v, α s) = v₁ + α s • v₂ := by ext <;> simp [v₁, v₂]
    exact heq ▸ hp
  -- First derivative of `s ↦ f (γ s)` is `s ↦ fderiv ℝ f (γ s) v₁` (since `fderiv f (γ s) v₂ = 0`!)
  have h1st : ∀ s : ℝ, deriv (fun t => f (γ t)) s = fderiv ℝ f (γ s) v₁ := by
    intro s
    have hf_at := (hf.contDiffAt (x := γ s)).differentiableAt (by norm_num)
    have hc := hf_at.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hcd : deriv (fun t => f (γ t)) s = fderiv ℝ f (γ s) (v₁ + α s • v₂) := hc.deriv
    rw [hcd, map_add, map_smul, smul_eq_mul, hcrit_θ (z₀ + s • v), mul_zero, add_zero]
  -- Differentiate `s ↦ fderiv ℝ f (γ s) v₁` at `s = 0`: equals `H11 + α 0 * H12`
  have h2nd : deriv (deriv (fun s => f (γ s))) 0 = H11 + α 0 * H12 := by
    rw [show deriv (fun s => f (γ s)) = fun s => fderiv ℝ f (γ s) v₁ from funext h1st]
    have hfd1_diff : DifferentiableAt ℝ (fun u => fderiv ℝ f u v₁) u₀ :=
      (ContinuousLinearMap.apply ℝ ℝ v₁).differentiableAt.comp u₀
        ((hf.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num))
    have hγ0 : γ 0 = u₀ := by simp [γ, u₀]
    have hc := (by rw [← hγ0] at hfd1_diff; exact hfd1_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0))
    have hcd : deriv (fun s => fderiv ℝ f (γ s) v₁) 0 = fderiv ℝ (fun u => fderiv ℝ f u v₁) (γ 0) (v₁ + α 0 • v₂) := hc.deriv
    rw [hcd, hγ0, map_add, map_smul, smul_eq_mul]
  -- Differentiate `s ↦ fderiv ℝ f (γ s) v₂ = 0` at `s = 0`: gives `H21 + α 0 * H22 = 0`!
  have hcrit_deriv : H21 + α 0 * H22 = 0 := by
    have hconst : (fun s : ℝ => fderiv ℝ f (γ s) v₂) = fun _ => (0 : ℝ) :=
      funext (fun s => hcrit_θ (z₀ + s • v))
    have hfd2_diff : DifferentiableAt ℝ (fun u => fderiv ℝ f u v₂) u₀ :=
      (ContinuousLinearMap.apply ℝ ℝ v₂).differentiableAt.comp u₀
        ((hf.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num))
    have hγ0 : γ 0 = u₀ := by simp [γ, u₀]
    have hc := (by rw [← hγ0] at hfd2_diff; exact hfd2_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0))
    have h0 : deriv (fun s => fderiv ℝ f (γ s) v₂) 0 = 0 := by rw [hconst]; simp
    have hcd : deriv (fun s => fderiv ℝ f (γ s) v₂) 0 = fderiv ℝ (fun u => fderiv ℝ f u v₂) (γ 0) (v₁ + α 0 • v₂) := hc.deriv
    rw [hcd, hγ0, map_add, map_smul, smul_eq_mul] at h0
    exact h0
  rw [h2nd, hsym]
  linear_combination -H21 * hcrit_deriv

/-- Real-analytic `1`-periodic implicit curve `u : ℝ → ℝ` solving `ψ(t, u(t)) = target` when
`ψ(t + 1, u) = ψ(t, u)`, `ψ(t, u + 1) = ψ(t, u) + 2π`, and `∂_u ψ(t, u) > 0`. -/
private lemma morse_bott_implicit_curve
    {ψ : ℝ × ℝ → ℝ} (hψ_an : AnalyticOnNhd ℝ ψ Set.univ)
    (hper_t : ∀ t u, ψ (t + 1, u) = ψ (t, u))
    (hshift_u : ∀ t u, ψ (t, u + 1) = ψ (t, u) + 2 * Real.pi)
    (hpos_u : ∀ t u, 0 < fderiv ℝ ψ (t, u) (0, 1))
    (target : ℝ) :
    ∃ u : ℝ → ℝ,
      AnalyticOnNhd ℝ u Set.univ ∧
      (∀ t, ψ (t, u t) = target) ∧
      (∀ t v, ψ (t, v) = target → v = u t) ∧
      (∀ t, u (t + 1) = u t) := by
  have hshift_int : ∀ (t u : ℝ) (k : ℤ), ψ (t, u + (k : ℝ)) = ψ (t, u) + (k : ℝ) * (2 * Real.pi) := by
    intro t u k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [Int.cast_natCast] at ih
      rw [show u + (((m : ℤ) + 1 : ℤ) : ℝ) = (u + (m : ℝ)) + 1 by push_cast; ring, hshift_u, ih]
      push_cast; ring
    | pred m ih =>
      have h1 := hshift_u t (u + ((-(m : ℤ) - 1 : ℤ) : ℝ))
      rw [show u + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at h1
      push_cast at h1 ⊢; linarith
  have hstrict : ∀ t : ℝ, StrictMono (fun v : ℝ => ψ (t, v)) := by
    intro t
    refine strictMono_of_deriv_pos (f := fun v => ψ (t, v)) fun v => ?_
    have hψ_at := (hψ_an (t, v) (Set.mem_univ _)).differentiableAt
    have hline : HasDerivAt (fun w : ℝ => (t, w)) ((0 : ℝ), (1 : ℝ)) v :=
      (hasDerivAt_const v t).prodMk (hasDerivAt_id v)
    have hc := hψ_at.hasFDerivAt.comp_hasDerivAt v hline
    have hcd : deriv (fun w : ℝ => ψ (t, w)) v = fderiv ℝ ψ (t, v) (0, 1) := hc.deriv
    rw [hcd]; exact hpos_u t v
  have hex : ∀ t : ℝ, ∃! v : ℝ, ψ (t, v) = target := by
    intro t
    have hcont : Continuous (fun v : ℝ => ψ (t, v)) :=
      continuous_iff_continuousAt.mpr fun v =>
        (hψ_an (t, v) (Set.mem_univ _)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (|target - ψ (t, 0)| / (2 * Real.pi))
    have hM_mul : |target - ψ (t, 0)| < (M : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi_pos).mp hM
    have hlo : ψ (t, -(M : ℝ)) ≤ target := by
      have h1 := hshift_int t 0 (-(M : ℤ))
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at h1
      rw [h1]; linarith [(abs_le.mp hM_mul.le).1]
    have hhi : target ≤ ψ (t, (M : ℝ)) := by
      have h1 := hshift_int t 0 (M : ℤ)
      simp only [zero_add, Int.cast_natCast] at h1
      rw [h1]; linarith [(abs_le.mp hM_mul.le).2]
    have hle : (-(M : ℝ)) ≤ (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨v, hv, fun w hw => (hstrict t).injective (hw.trans hv.symm)⟩
  let u : ℝ → ℝ := fun t => Classical.choose (hex t)
  have hu_eq : ∀ t, ψ (t, u t) = target := fun t => (Classical.choose_spec (hex t)).1
  have hu_uniq : ∀ t v, ψ (t, v) = target → v = u t := fun t v hv => (Classical.choose_spec (hex t)).2 v hv
  have hu_per : ∀ t, u (t + 1) = u t := fun t => (hu_uniq (t + 1) (u t) (by rw [hper_t, hu_eq])).symm
  have hu_an : AnalyticOnNhd ℝ u Set.univ := by
    intro t0 _
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ψ p)
    have hΦ_an : AnalyticOnNhd ℝ Φ Set.univ := fun p _ =>
      analyticAt_prodMk ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p) (hψ_an p (Set.mem_univ _))
    let p0 : ℝ × ℝ := (t0, u t0)
    have hψ_at := (hψ_an p0 (Set.mem_univ _)).differentiableAt
    let d1 : ℝ := fderiv ℝ ψ p0 (1, 0)
    let d2 : ℝ := fderiv ℝ ψ p0 (0, 1)
    have hd2_ne : d2 ≠ 0 := (hpos_u t0 (u t0)).ne'
    let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun q => (q.1, d1 * q.1 + d2 * q.2)
        invFun := fun q => (q.1, (q.2 - d1 * q.1) / d2)
        map_add' := fun a b => by ext <;> simp <;> ring
        map_smul' := fun c a => by ext <;> simp <;> ring
        left_inv := fun q => Prod.ext rfl (by dsimp only; field_simp [hd2_ne]; ring)
        right_inv := fun q => Prod.ext rfl (by dsimp only; field_simp [hd2_ne]; ring) }
    let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := eLin.toContinuousLinearEquiv
    have hΦ_fd : HasFDerivAt Φ (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p0 := by
      have h1 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ ψ p0)) p0 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hψ_at.hasFDerivAt
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
      apply Prod.ext
      · simp [E, eLin]
      · simp only [E, eLin, ContinuousLinearMap.prod_apply]
        change fderiv ℝ ψ p0 (a, b) = d1 * a + d2 * b
        have hsp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hsp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [d1, d2]; ring
    have hΦ_strict : HasStrictFDerivAt Φ (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p0 :=
      (((hΦ_an p0 (Set.mem_univ _)).contDiffAt (n := 1)).hasStrictFDerivAt one_ne_zero).congr_fderiv
        hΦ_fd.fderiv
    let hph := hΦ_strict.toOpenPartialHomeomorph Φ
    have hp0_src : p0 ∈ hph.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
    have hΦ_p0 : Φ p0 = (t0, target) := Prod.ext rfl (hu_eq t0)
    have hsymm_an : AnalyticAt ℝ hph.symm (t0, target) := by
      rw [← hΦ_p0]
      exact hph.analyticAt_symm' hp0_src (hΦ_an p0 (Set.mem_univ _)) hΦ_fd.fderiv
    let g : ℝ → ℝ := fun t => (hph.symm (t, target)).2
    have hpair_an : AnalyticAt ℝ (fun t : ℝ => (t, target)) t0 :=
      analyticAt_prodMk analyticAt_id analyticAt_const
    have hg_an : AnalyticAt ℝ g t0 := by
      have h1 : AnalyticAt ℝ (fun t : ℝ => hph.symm (t, target)) t0 :=
        AnalyticAt.comp (g := hph.symm) (f := fun t : ℝ => (t, target)) hsymm_an hpair_an
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp h1
    have hev : u =ᶠ[nhds t0] g := by
      have ht_mem : (t0, target) ∈ hph.target := by rw [← hΦ_p0]; exact hph.map_source hp0_src
      have ht := hph.open_target.mem_nhds ht_mem
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually ht] with t htm
      have hinv := hph.right_inv htm
      have h1 : (hph.symm (t, target)).1 = t := congrArg Prod.fst hinv
      have h2 : ψ (hph.symm (t, target)) = target := congrArg Prod.snd hinv
      have h3 : ψ (t, g t) = target := by
        have hpair_eq : (t, g t) = hph.symm (t, target) := Prod.ext h1.symm rfl
        rw [hpair_eq]; exact h2
      exact (hu_uniq t (g t) h3).symm
    exact hg_an.congr hev.symm
  exact ⟨u, hu_an, hu_eq, hu_uniq, hu_per⟩

/-- Sheet constant `C_{i, σ} = (√(2E))^n * ((-1)^n)^σ * sgn_i`. -/
private noncomputable def mbCSheet {n : ℕ} {Γ : Lattice2D} {Λ : ℂ → ℝ}
    {cF : Fin (n + 1) → ℂ → ℝ} {E : ℝ} (M : MorseBottInput n Γ Λ cF E)
    (i : Fin n) (σ : Fin 2) : ℝ :=
  (Real.sqrt (2 * E)) ^ n * ((-1 : ℝ) ^ n) ^ (σ : ℕ) * M.sgn i

/-- Helper 1 for `morse_bott_4n_critical_circles`: analyticity, sheet formula, `∂_t`/`∂²_{tt}`,
and exact critical-point characterization on `ℂ × ℝ`. -/
private lemma morse_bott_crit_setup {n : ℕ} {Γ : Lattice2D} {Λ : ℂ → ℝ}
    {cF : Fin (n + 1) → ℂ → ℝ} {E : ℝ} (M : MorseBottInput n Γ Λ cF E) :
    let f : ℂ × ℝ → ℝ := energyPullback Λ (evalHomogMom n cF) E
    AnalyticOnNhd ℝ f Set.univ ∧
    ContDiff ℝ 2 f ∧
    (∀ i σ, mbCSheet M i σ ≠ 0) ∧
    (∀ (i : Fin n) (σ : Fin 2) (z : ℂ),
      f (z, M.θ i z + (σ : ℝ) * Real.pi) = mbCSheet M i σ * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ z i))) ∧
    (∀ z t, fderiv ℝ f (z, t) (0, 1) =
      (Real.sqrt (2 * E * Λ z)) ^ n * deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩)) t) ∧
    (∀ z t, fderiv ℝ (fun u => fderiv ℝ f u (0, 1)) (z, t) (0, 1) =
      (Real.sqrt (2 * E * Λ z)) ^ n * deriv (deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩))) t) ∧
    (∀ z i (k : ℤ),
      deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩)) (M.θ i z + (k : ℝ) * Real.pi) = 0 ∧
      deriv (deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩))) (M.θ i z + (k : ℝ) * Real.pi) ≠ 0) ∧
    (∀ u : ℂ × ℝ,
      fderiv ℝ f u = 0 ↔
        ∃ (i : Fin n) (σ : Fin 2) (a : Fin 2) (m1 m2 : ℤ),
          u.2 = M.θ i u.1 + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi) ∧
          M.s_scale i * M.ξ u.1 i = (a : ℝ) * Real.pi + (m2 : ℝ) * (2 * Real.pi)) := by
  dsimp only
  let f : ℂ × ℝ → ℝ := energyPullback Λ (evalHomogMom n cF) E
  have hf_an : AnalyticOnNhd ℝ f Set.univ := by
    have heq : f = fun u => (Real.sqrt (2 * E * Λ u.1)) ^ n * evalHomogMom n cF (u.1, ⟨Real.cos u.2, Real.sin u.2⟩) := by
      funext ⟨z, t⟩; exact energyPullback_eq_pow_mul Λ cF E z t
    rw [heq]; intro u _
    have hpos : 0 < 2 * E * Λ u.1 := mul_pos (mul_pos (by norm_num) M.hE) (M.hΛ_pos u.1)
    have hΛu : AnalyticAt ℝ (fun p : ℂ × ℝ => 2 * E * Λ p.1) u :=
      analyticAt_const.mul ((M.hΛ_an u.1 (Set.mem_univ _)).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).analyticAt u))
    have hsqrt : AnalyticAt ℝ (fun p : ℂ × ℝ => Real.sqrt (2 * E * Λ p.1)) u :=
      AnalyticAt.comp (g := Real.sqrt) (f := fun p : ℂ × ℝ => 2 * E * Λ p.1) (analyticAt_real_sqrt hpos) hΛu
    have hpoly : AnalyticAt ℝ (fun p : ℂ × ℝ => evalHomogMom n cF (p.1, ⟨Real.cos p.2, Real.sin p.2⟩)) u := by
      have heq_p : (fun p : ℂ × ℝ => evalHomogMom n cF (p.1, ⟨Real.cos p.2, Real.sin p.2⟩)) =
          ∑ j : Fin (n + 1), fun p : ℂ × ℝ => cF j p.1 * Real.cos p.2 ^ (j : ℕ) * Real.sin p.2 ^ (n - (j : ℕ)) := by
        funext p; simp [evalHomogMom, Finset.sum_apply]
      rw [heq_p]
      refine Finset.analyticAt_sum Finset.univ fun j _ => ?_
      have hc := (M.hcF_an j u.1 (Set.mem_univ _)).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).analyticAt u)
      have hcos := Real.analyticAt_cos.comp ((ContinuousLinearMap.snd ℝ ℂ ℝ).analyticAt u)
      have hsin := Real.analyticAt_sin.comp ((ContinuousLinearMap.snd ℝ ℂ ℝ).analyticAt u)
      exact (hc.mul (hcos.pow _)).mul (hsin.pow _)
    exact (hsqrt.pow n).mul hpoly
  have hf_c2 : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun p => (hf_an p (Set.mem_univ _)).contDiffAt
  have hf_fact : ∀ z t, f (z, t) = (Real.sqrt (2 * E * Λ z)) ^ n * evalHomogMom n cF (z, ⟨Real.cos t, Real.sin t⟩) :=
    fun z t => energyPullback_eq_pow_mul Λ cF E z t
  have hsqrt_pos : ∀ z, 0 < (Real.sqrt (2 * E * Λ z)) ^ n := fun z =>
    pow_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) M.hE) (M.hΛ_pos z))) n
  have hcSheet_ne : ∀ i σ, mbCSheet M i σ ≠ 0 := fun i σ => by
    have h1 : (Real.sqrt (2 * E)) ^ n ≠ 0 := (pow_pos (Real.sqrt_pos.mpr (by linarith [M.hE])) n).ne'
    have h2 : ((-1 : ℝ) ^ n) ^ (σ : ℕ) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
    have h3 : M.sgn i ≠ 0 := by rcases M.hsgn i with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hf_sheet : ∀ (i : Fin n) (σ : Fin 2) (z : ℂ),
      f (z, M.θ i z + (σ : ℝ) * Real.pi) = mbCSheet M i σ * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ z i)) := by
    intro i σ z
    rw [hf_fact]
    have hpar := evalHomogMom_unit_add_int_pi cF z (M.θ i z) (σ : ℤ)
    simp only [Int.cast_natCast, zpow_natCast] at hpar
    rw [hpar, Real.sqrt_mul (by linarith [M.hE]), mul_pow]
    have hsq : M.sgn i * M.sgn i = 1 := by rcases M.hsgn i with h | h <;> rw [h] <;> norm_num
    have hR := M.hR_val z i
    have hmul := congrArg (fun x => M.sgn i * x) hR
    rw [← mul_assoc, ← mul_assoc, hsq, one_mul] at hmul
    calc (Real.sqrt (2 * E) ^ n * Real.sqrt (Λ z) ^ n) *
          (((-1 : ℝ) ^ n) ^ (σ : ℕ) * evalHomogMom n cF (z, ⟨Real.cos (M.θ i z), Real.sin (M.θ i z)⟩))
        = (Real.sqrt (2 * E)) ^ n * ((-1 : ℝ) ^ n) ^ (σ : ℕ) *
          (Real.sqrt (Λ z) ^ n * evalHomogMom n cF (z, ⟨Real.cos (M.θ i z), Real.sin (M.θ i z)⟩)) := by ring
      _ = (Real.sqrt (2 * E)) ^ n * ((-1 : ℝ) ^ n) ^ (σ : ℕ) *
          (M.sgn i * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ z i))) := by rw [hmul]
      _ = mbCSheet M i σ * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ z i)) := by simp only [mbCSheet]; ring
  have hf_dt : ∀ z t, fderiv ℝ f (z, t) (0, 1) =
      (Real.sqrt (2 * E * Λ z)) ^ n * deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩)) t := by
    intro z t
    have hf_at := (hf_an (z, t) (Set.mem_univ _)).differentiableAt
    have hline : HasDerivAt (fun s : ℝ => (z, s)) ((0 : ℂ), (1 : ℝ)) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    have hc := hf_at.hasFDerivAt.comp_hasDerivAt t hline
    have hcd : deriv (fun s : ℝ => f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := hc.deriv
    rw [← hcd]
    have hfn : (fun s : ℝ => f (z, s)) = fun s => (Real.sqrt (2 * E * Λ z)) ^ n * evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩) :=
      funext (fun s => hf_fact z s)
    rw [hfn, deriv_const_mul_field]
  have hf_dtt : ∀ z t, fderiv ℝ (fun u => fderiv ℝ f u (0, 1)) (z, t) (0, 1) =
      (Real.sqrt (2 * E * Λ z)) ^ n * deriv (deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩))) t := by
    intro z t
    have hfd_at : DifferentiableAt ℝ (fun u => fderiv ℝ f u (0, 1)) (z, t) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℂ), (1 : ℝ))).differentiableAt.comp (z, t)
        ((hf_c2.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num))
    have hline : HasDerivAt (fun s : ℝ => (z, s)) ((0 : ℂ), (1 : ℝ)) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    have hc := hfd_at.hasFDerivAt.comp_hasDerivAt t hline
    have hcd : deriv (fun s : ℝ => fderiv ℝ f (z, s) (0, 1)) t = fderiv ℝ (fun u => fderiv ℝ f u (0, 1)) (z, t) (0, 1) := hc.deriv
    rw [← hcd]
    have hfn : (fun s : ℝ => fderiv ℝ f (z, s) (0, 1)) =
        fun s => (Real.sqrt (2 * E * Λ z)) ^ n * deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩)) s :=
      funext (fun s => hf_dt z s)
    rw [hfn, deriv_const_mul_field]
  have hθ_crit_shift : ∀ z i (k : ℤ),
      deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩)) (M.θ i z + (k : ℝ) * Real.pi) = 0 ∧
      deriv (deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩))) (M.θ i z + (k : ℝ) * Real.pi) ≠ 0 := by
    intro z i k
    have hsh : (fun s : ℝ => evalHomogMom n cF (z, ⟨Real.cos (s + (k : ℝ) * Real.pi), Real.sin (s + (k : ℝ) * Real.pi)⟩)) =
        fun s => ((-1 : ℝ) ^ n) ^ k * evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩) :=
      funext (fun s => evalHomogMom_unit_add_int_pi cF z s k)
    have hd1 : ∀ s : ℝ, deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩)) (s + (k : ℝ) * Real.pi) =
        ((-1 : ℝ) ^ n) ^ k * deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩)) s := by
      intro s
      have h1 : deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos (r + (k : ℝ) * Real.pi), Real.sin (r + (k : ℝ) * Real.pi)⟩)) s =
          deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩)) (s + (k : ℝ) * Real.pi) :=
        deriv_comp_add_const (f := fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩)) ((k : ℝ) * Real.pi) s
      rw [← h1, hsh, deriv_const_mul_field]
    have hd2 : deriv (deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩))) (M.θ i z + (k : ℝ) * Real.pi) =
        ((-1 : ℝ) ^ n) ^ k * deriv (deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩))) (M.θ i z) := by
      have h1 := deriv_comp_add_const (f := deriv (fun r => evalHomogMom n cF (z, ⟨Real.cos r, Real.sin r⟩))) ((k : ℝ) * Real.pi) (M.θ i z)
      rw [← h1, show (fun r => deriv (fun r' => evalHomogMom n cF (z, ⟨Real.cos r', Real.sin r'⟩)) (r + (k : ℝ) * Real.pi)) =
          fun r => ((-1 : ℝ) ^ n) ^ k * deriv (fun r' => evalHomogMom n cF (z, ⟨Real.cos r', Real.sin r'⟩)) r from funext hd1,
        deriv_const_mul_field]
    exact ⟨by rw [hd1, M.hθ_crit z i, mul_zero],
      by rw [hd2]; exact mul_ne_zero (zpow_ne_zero k (pow_ne_zero n (by norm_num))) (M.hθ_nondeg z i)⟩
  have hcrit_iff : ∀ u : ℂ × ℝ,
      fderiv ℝ f u = 0 ↔
        ∃ (i : Fin n) (σ : Fin 2) (a : Fin 2) (m1 m2 : ℤ),
          u.2 = M.θ i u.1 + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi) ∧
          M.s_scale i * M.ξ u.1 i = (a : ℝ) * Real.pi + (m2 : ℝ) * (2 * Real.pi) := by
    rintro ⟨z, t⟩
    constructor
    · intro hfd0
      have hdt0 : fderiv ℝ f (z, t) (0, 1) = 0 := by rw [hfd0]; simp
      rw [hf_dt z t] at hdt0
      have hgz0 : deriv (fun s => evalHomogMom n cF (z, ⟨Real.cos s, Real.sin s⟩)) t = 0 :=
        (mul_eq_zero.mp hdt0).resolve_left (hsqrt_pos z).ne'
      obtain ⟨i, k, hk⟩ := M.hθ_exhaust z t hgz0
      let σ : Fin 2 := ⟨(k % 2).toNat, by omega⟩
      let m1 : ℤ := k / 2
      have hk_split : (k : ℝ) = (σ : ℝ) + 2 * (m1 : ℝ) := by
        have h1 : k = k % 2 + 2 * (k / 2) := by omega
        have h2 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
        have h3 : ((σ : ℕ) : ℤ) = k % 2 := Int.toNat_of_nonneg h2
        exact_mod_cast (by linarith : k = ((σ : ℕ) : ℤ) + 2 * m1)
      have ht_eq : t = M.θ i z + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi) := by
        rw [hk, hk_split]; ring
      have hfd_sheet0 : fderiv ℝ (fun w => f (w, M.θ i w + (σ : ℝ) * Real.pi)) z (M.v_trans i) = 0 := by
        have hsh_eq : fderiv ℝ f (z, M.θ i z + (σ : ℝ) * Real.pi) = 0 := by
          have hper2pi : ∀ p : ℂ × ℝ, f (p.1, p.2 + (m1 : ℝ) * (2 * Real.pi)) = f p := by
            intro p; rw [hf_fact, hf_fact]
            rw [Real.cos_add_int_mul_two_pi p.2 m1, Real.sin_add_int_mul_two_pi p.2 m1]
          have htr : HasFDerivAt (fun p : ℂ × ℝ => (p.1, p.2 + (m1 : ℝ) * (2 * Real.pi)))
              (ContinuousLinearMap.id ℝ (ℂ × ℝ)) (z, M.θ i z + (σ : ℝ) * Real.pi) := by
            refine ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.prodMk
              ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.add_const _)).congr_fderiv ?_
            apply ContinuousLinearMap.ext; rintro ⟨w, s⟩; simp
          have hf_at : HasFDerivAt f (fderiv ℝ f (z, t)) (z, M.θ i z + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi)) := by
            rw [← ht_eq]; exact (hf_an (z, t) (Set.mem_univ _)).differentiableAt.hasFDerivAt
          have hcomp := (hf_at.comp (z, M.θ i z + (σ : ℝ) * Real.pi) htr).fderiv
          have hfn : (f ∘ fun p : ℂ × ℝ => (p.1, p.2 + (m1 : ℝ) * (2 * Real.pi))) = f := funext hper2pi
          rw [hfn, hfd0] at hcomp; simpa using hcomp
        have hf_at := (hf_an (z, M.θ i z + (σ : ℝ) * Real.pi) (Set.mem_univ _)).differentiableAt
        have hθ_at := (M.hθ_an i z (Set.mem_univ _)).differentiableAt
        have hcomp := (hf_at.hasFDerivAt.comp z ((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.prodMk (hθ_at.hasFDerivAt.add_const _))).fderiv
        have hval := congrArg (fun L => L (M.v_trans i)) hcomp
        change fderiv ℝ (fun w => f (w, M.θ i w + (σ : ℝ) * Real.pi)) z (M.v_trans i) = _ at hval
        rw [hsh_eq] at hval; simpa using hval
      have hfd_sheet_val : fderiv ℝ (fun w => f (w, M.θ i w + (σ : ℝ) * Real.pi)) z (M.v_trans i) =
          mbCSheet M i σ * (M.ε * (deriv (M.g_prof i) (M.s_scale i * M.ξ z i) *
            fderiv ℝ (fun w => M.s_scale i * M.ξ w i) z (M.v_trans i))) := by
        rw [show (fun w => f (w, M.θ i w + (σ : ℝ) * Real.pi)) =
            fun w => mbCSheet M i σ * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ w i)) from funext (hf_sheet i σ)]
        have hξs_at : DifferentiableAt ℝ (fun w => M.s_scale i * M.ξ w i) z :=
          (analyticAt_const.mul (M.hξ_an i z (Set.mem_univ _))).differentiableAt
        have hg_at : HasDerivAt (M.g_prof i) (deriv (M.g_prof i) (M.s_scale i * M.ξ z i)) (M.s_scale i * M.ξ z i) :=
          (M.hg_an i _ (Set.mem_univ _)).differentiableAt.hasDerivAt
        have hc := (((hg_at.comp_hasFDerivAt z hξs_at.hasFDerivAt).const_mul M.ε).const_add 1).const_mul (mbCSheet M i σ)
        have hval := congrArg (fun L => L (M.v_trans i)) hc.fderiv
        simpa [mul_assoc] using hval
      rw [hfd_sheet_val] at hfd_sheet0
      have hgp0 : deriv (M.g_prof i) (M.s_scale i * M.ξ z i) = 0 := by
        have h1 := (mul_eq_zero.mp hfd_sheet0).resolve_left (hcSheet_ne i σ)
        have h2 := (mul_eq_zero.mp h1).resolve_left M.hε.ne'
        exact (mul_eq_zero.mp h2).resolve_right (M.hv_trans_pos i z).ne'
      obtain ⟨k2, hk2⟩ := (M.hg_crit i (M.s_scale i * M.ξ z i)).1.mp hgp0
      let a : Fin 2 := ⟨(k2 % 2).toNat, by omega⟩
      let m2 : ℤ := k2 / 2
      have hk2_split : (k2 : ℝ) = (a : ℝ) + 2 * (m2 : ℝ) := by
        have h1 : k2 = k2 % 2 + 2 * (k2 / 2) := by omega
        have h2 : 0 ≤ k2 % 2 := Int.emod_nonneg k2 (by norm_num)
        have h3 : ((a : ℕ) : ℤ) = k2 % 2 := Int.toNat_of_nonneg h2
        exact_mod_cast (by linarith : k2 = ((a : ℕ) : ℤ) + 2 * m2)
      exact ⟨i, σ, a, m1, m2, ht_eq, by rw [hk2, hk2_split]; ring⟩
    · rintro ⟨i, σ, a, m1, m2, ht_eq, hξ_eq⟩
      dsimp only at ht_eq hξ_eq
      have hdt0 : fderiv ℝ f (z, t) (0, 1) = 0 := by
        rw [hf_dt z t, ht_eq, show M.θ i z + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi) =
            M.θ i z + (((σ : ℤ) + 2 * m1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
          (hθ_crit_shift z i ((σ : ℤ) + 2 * m1)).1, mul_zero]
      have hgp0 : deriv (M.g_prof i) (M.s_scale i * M.ξ z i) = 0 :=
        (M.hg_crit i _).1.mpr ⟨(a : ℤ) + 2 * m2, by rw [hξ_eq]; push_cast; ring⟩
      have hdz0 : ∀ w : ℂ, fderiv ℝ f (z, t) (w, 0) = 0 := by
        intro w
        have hper2pi : ∀ w' : ℂ, f (w', M.θ i w' + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi)) =
            f (w', M.θ i w' + (σ : ℝ) * Real.pi) := by
          intro w'; rw [hf_fact, hf_fact]
          rw [Real.cos_add_int_mul_two_pi _ m1, Real.sin_add_int_mul_two_pi _ m1]
        have hf_at : HasFDerivAt f (fderiv ℝ f (z, t)) (z, M.θ i z + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi)) := by
          rw [← ht_eq]; exact (hf_an (z, t) (Set.mem_univ _)).differentiableAt.hasFDerivAt
        have hθ_at := (M.hθ_an i z (Set.mem_univ _)).differentiableAt
        have hmap_at : HasFDerivAt (fun w' : ℂ => (w', M.θ i w' + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi)))
            ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ (M.θ i) z)) z :=
          (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.prodMk ((hθ_at.hasFDerivAt.add_const _).add_const _)
        have hcomp := (hf_at.comp z hmap_at).fderiv
        have hval1 := congrArg (fun L => L w) hcomp
        change fderiv ℝ (fun w' => f (w', M.θ i w' + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi))) z w =
          fderiv ℝ f (z, t) (w, fderiv ℝ (M.θ i) z w) at hval1
        have hsp : (w, fderiv ℝ (M.θ i) z w) = (w, (0 : ℝ)) + (fderiv ℝ (M.θ i) z w) • ((0 : ℂ), (1 : ℝ)) := by
          ext <;> simp
        rw [hsp, map_add, map_smul, smul_eq_mul, hdt0, mul_zero, add_zero] at hval1
        have hval2 : fderiv ℝ (fun w' : ℂ => f (w', M.θ i w' + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi))) z w = 0 := by
          have hfn : (fun w' : ℂ => f (w', M.θ i w' + (σ : ℝ) * Real.pi + (m1 : ℝ) * (2 * Real.pi))) =
              fun w' => mbCSheet M i σ * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ w' i)) :=
            funext (fun w' => (hper2pi w').trans (hf_sheet i σ w'))
          rw [hfn]
          have hξs_at : DifferentiableAt ℝ (fun w' => M.s_scale i * M.ξ w' i) z :=
            (analyticAt_const.mul (M.hξ_an i z (Set.mem_univ _))).differentiableAt
          have hg_at : HasDerivAt (M.g_prof i) (deriv (M.g_prof i) (M.s_scale i * M.ξ z i)) (M.s_scale i * M.ξ z i) :=
            (M.hg_an i _ (Set.mem_univ _)).differentiableAt.hasDerivAt
          have hc := (((hg_at.comp_hasFDerivAt z hξs_at.hasFDerivAt).const_mul M.ε).const_add 1).const_mul (mbCSheet M i σ)
          have hv := congrArg (fun L => L w) hc.fderiv
          change fderiv ℝ (fun w' => mbCSheet M i σ * (1 + M.ε * M.g_prof i (M.s_scale i * M.ξ w' i))) z w = _ at hv
          rw [hv]; simp [hgp0]
        exact hval1.symm.trans hval2
      apply ContinuousLinearMap.ext; rintro ⟨w, s⟩
      have hsp : (w, s) = (w, (0 : ℝ)) + s • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
      rw [hsp, map_add, map_smul, smul_eq_mul, hdz0 w, hdt0]; simp
  exact ⟨hf_an, hf_c2, hcSheet_ne, hf_sheet, hf_dt, hf_dtt, hθ_crit_shift, hcrit_iff⟩

/-- Helper 2: Real-analyticity, periodicity, non-vanishing velocity, `AddCircle 1` embedding, and
non-degenerate `2 × 2` transverse Hessian for a single critical circle `(i, σ, a)`. -/
private lemma morse_bott_single_circle {n : ℕ} {Γ : Lattice2D} {Λ : ℂ → ℝ}
    {cF : Fin (n + 1) → ℂ → ℝ} {E : ℝ} (M : MorseBottInput n Γ Λ cF E)
    (i : Fin n) (σ a : Fin 2) (u : ℝ → ℝ)
    (hu_an : AnalyticOnNhd ℝ u Set.univ)
    (hu_eq : ∀ t, M.s_scale i * M.ξ (t • M.v_per i + u t • M.v_trans i) i = (a : ℝ) * Real.pi)
    (hu_per : ∀ t, u (t + 1) = u t) :
    let γ : ℝ → ℂ × ℝ := fun t =>
      let z := t • M.v_per i + u t • M.v_trans i
      (z, M.θ i z + (σ : ℝ) * Real.pi)
    let Ck : Set (IsoEnergyQuot Γ) := Set.range (fun t : ℝ => toIsoEnergyQuot Γ (γ t))
    AnalyticOnNhd ℝ γ Set.univ ∧
    (∀ t, toIsoEnergyQuot Γ (γ (t + 1)) = toIsoEnergyQuot Γ (γ t)) ∧
    (∀ t, deriv γ t ≠ 0) ∧
    (∃ (qγ : AddCircle (1 : ℝ) → IsoEnergyQuot Γ),
      (∀ t : ℝ, qγ (t : AddCircle (1 : ℝ)) = toIsoEnergyQuot Γ (γ t)) ∧
      Topology.IsEmbedding qγ ∧ Set.range qγ = Ck) ∧
    (∀ t : ℝ, ∃ v₁ v₂ : ℂ × ℝ,
      LinearIndependent ℝ ![deriv γ t, v₁, v₂] ∧
      let H11 := fderiv ℝ (fun p => fderiv ℝ (energyPullback Λ (evalHomogMom n cF) E) p v₁) (γ t) v₁
      let H12 := fderiv ℝ (fun p => fderiv ℝ (energyPullback Λ (evalHomogMom n cF) E) p v₁) (γ t) v₂
      let H21 := fderiv ℝ (fun p => fderiv ℝ (energyPullback Λ (evalHomogMom n cF) E) p v₂) (γ t) v₁
      let H22 := fderiv ℝ (fun p => fderiv ℝ (energyPullback Λ (evalHomogMom n cF) E) p v₂) (γ t) v₂
      H11 * H22 - H12 * H21 ≠ 0) := by
  dsimp only
  let f : ℂ × ℝ → ℝ := energyPullback Λ (evalHomogMom n cF) E
  let γ : ℝ → ℂ × ℝ := fun t =>
    let z := t • M.v_per i + u t • M.v_trans i
    (z, M.θ i z + (σ : ℝ) * Real.pi)
  let Ck : Set (IsoEnergyQuot Γ) := Set.range (fun t : ℝ => toIsoEnergyQuot Γ (γ t))
  obtain ⟨_, hf_c2, hcSheet_ne, hf_sheet, hf_dt, hf_dtt, hθ_crit_shift, _⟩ := morse_bott_crit_setup M
  have hsqrt_pos : ∀ z, 0 < (Real.sqrt (2 * E * Λ z)) ^ n := fun z =>
    pow_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) M.hE) (M.hΛ_pos z))) n
  have : IsClosed (Γ.addSubgroup : Set ℂ) := isClosed_lattice_addSubgroup Γ
  have : T2Space Γ.Torus := inferInstance
  have hper_mem : ∀ {h : ℂ → ℝ}, IsLatticePeriodic Γ h → ∀ z γ0, Γ.mem γ0 → h (z + γ0) = h z := by
    intro h hh z γ0 hγ0; rcases hγ0 with ⟨m, n, rfl⟩; rw [← add_assoc]; exact hh z m n
  have hγ_an : AnalyticOnNhd ℝ γ Set.univ := by
    intro t _
    have hz_an : AnalyticAt ℝ (fun s : ℝ => s • M.v_per i + u s • M.v_trans i) t :=
      (analyticAt_id.smul analyticAt_const).add ((hu_an t (Set.mem_univ _)).smul analyticAt_const)
    have hθ_an : AnalyticAt ℝ (fun s : ℝ => M.θ i (s • M.v_per i + u s • M.v_trans i) + (σ : ℝ) * Real.pi) t :=
      ((M.hθ_an i _ (Set.mem_univ _)).comp hz_an).add analyticAt_const
    exact analyticAt_prodMk hz_an hθ_an
  have hγ_per : ∀ t : ℝ, toIsoEnergyQuot Γ (γ (t + 1)) = toIsoEnergyQuot Γ (γ t) := by
    intro t
    have hz_sh : (γ (t + 1)).1 = (γ t).1 + M.v_per i := by
      simp only [γ, hu_per t, add_smul, one_smul]; abel
    have hθ_sh : (γ (t + 1)).2 = (γ t).2 := by
      simp only [γ] at hz_sh ⊢
      rw [hz_sh, hper_mem (M.hθ_per i) _ _ (M.hv_basis_mem i).1]
    apply Prod.ext
    · apply QuotientAddGroup.eq.mpr
      rw [hz_sh, show -((γ t).1 + M.v_per i) + (γ t).1 = -M.v_per i by abel]
      exact Γ.addSubgroup.neg_mem (M.hv_basis_mem i).1
    · simp only [toIsoEnergyQuot]; rw [hθ_sh]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s => (γ s).1)
      (M.v_per i + deriv u t • M.v_trans i) t := by
    intro t
    have hu_d := (hu_an t (Set.mem_univ _)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => s • M.v_per i) (M.v_per i) t := by
      simpa using (hasDerivAt_id t).smul_const (M.v_per i)
    have h2 : HasDerivAt (fun s : ℝ => u s • M.v_trans i) (deriv u t • M.v_trans i) t :=
      hu_d.smul_const (M.v_trans i)
    exact h1.add h2
  have hγ_ne : ∀ t : ℝ, deriv γ t ≠ 0 := by
    intro t h0
    have h1 : deriv (fun s => (γ s).1) t = 0 := by
      have hp := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hγ_an t (Set.mem_univ _)).differentiableAt.hasDerivAt
      have heq : deriv (fun s => (γ s).1) t = (deriv γ t).1 := hp.deriv
      rw [h0] at heq; simpa using heq
    rw [(hγ_deriv t).deriv] at h1
    have hli := M.hv_linind i 1 (deriv u t) (by simpa using h1)
    norm_num at hli
  let qγ : AddCircle (1 : ℝ) → IsoEnergyQuot Γ :=
    Quotient.lift (fun t : ℝ => toIsoEnergyQuot Γ (γ t)) (by
      intro t₁ t₂ hrel
      have hsub : -t₁ + t₂ ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.leftRel_apply.mp hrel
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
      simp only [zsmul_eq_mul, mul_one] at hm
      have hstep : ∀ (p : ℤ) (s : ℝ), toIsoEnergyQuot Γ (γ (s + (p : ℝ))) = toIsoEnergyQuot Γ (γ s) := by
        intro p; induction p using Int.induction_on with
        | zero => intro s; simp
        | succ r ih =>
          intro s; have ihr := ih s; rw [Int.cast_natCast] at ihr
          rw [show s + (((r : ℤ) + 1 : ℤ) : ℝ) = (s + (r : ℝ)) + 1 by push_cast; ring, hγ_per, ihr]
        | pred r ih =>
          intro s; have h1 := hγ_per (s + ((-(r : ℤ) - 1 : ℤ) : ℝ))
          rw [show s + ((-(r : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(r : ℤ) : ℤ) : ℝ) by push_cast; ring] at h1
          rw [← h1]; exact ih s
      rw [show t₂ = t₁ + (m : ℝ) by linarith, hstep m t₁])
  have hqγ_cont : Continuous qγ := by
    refine continuous_quot_lift _ ?_
    have hcont_γ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_an t (Set.mem_univ _)).continuousAt
    exact (QuotientAddGroup.continuous_mk.comp (continuous_fst.comp hcont_γ)).prodMk
      (QuotientAddGroup.continuous_mk.comp (continuous_snd.comp hcont_γ))
  have hqγ_inj : Function.Injective qγ := by
    intro x₁ x₂ hx
    induction x₁ using Quotient.inductionOn' with | h t₁ =>
    induction x₂ using Quotient.inductionOn' with | h t₂ =>
    have hrel : toIsoEnergyQuot Γ (γ t₁) = toIsoEnergyQuot Γ (γ t₂) := hx
    have hq_z : (γ t₁).1 - (γ t₂).1 ∈ Γ.addSubgroup := by
      have hz := congrArg Prod.fst hrel
      have hneg : -(γ t₁).1 + (γ t₂).1 ∈ Γ.addSubgroup := QuotientAddGroup.eq.mp hz
      simpa [sub_eq_add_neg, add_comm] using Γ.addSubgroup.neg_mem hneg
    obtain ⟨p, q, hpq⟩ := (M.hv_basis_iff i _).mp hq_z
    have hdiff : ((t₁ - t₂) - (p : ℝ)) • M.v_per i + ((u t₁ - u t₂) - (q : ℝ)) • M.v_trans i = 0 := by
      dsimp only [γ] at hpq
      rw [sub_smul, sub_smul, sub_smul, sub_smul]
      have hrearr : (t₁ • M.v_per i - t₂ • M.v_per i - (p : ℝ) • M.v_per i) +
          (u t₁ • M.v_trans i - u t₂ • M.v_trans i - (q : ℝ) • M.v_trans i) =
          ((t₁ • M.v_per i + u t₁ • M.v_trans i) - (t₂ • M.v_per i + u t₂ • M.v_trans i)) -
          ((p : ℝ) • M.v_per i + (q : ℝ) • M.v_trans i) := by abel
      rw [hrearr, hpq, sub_self]
    have hli := M.hv_linind i _ _ hdiff
    apply QuotientAddGroup.eq.mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-p, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; linarith [hli.1]⟩
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hqγ_emb : Topology.IsEmbedding qγ := (hqγ_cont.isClosedEmbedding hqγ_inj).isEmbedding
  have hqγ_range : Set.range qγ = Ck := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; induction x using Quotient.inductionOn' with | h t => exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨(t : AddCircle (1 : ℝ)), rfl⟩
  refine ⟨hγ_an, hγ_per, hγ_ne, ⟨qγ, fun _ => rfl, hqγ_emb, hqγ_range⟩, ?_⟩
  intro t
  refine ⟨(M.v_trans i, 0), (0, 1), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hfst := congrArg Prod.fst hg
    have hsnd := congrArg Prod.snd hg
    have hd_fst : (deriv γ t).1 = M.v_per i + deriv u t • M.v_trans i := by
      have hp := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hγ_an t (Set.mem_univ _)).differentiableAt.hasDerivAt
      have h1 : deriv (fun s => (γ s).1) t = (deriv γ t).1 := hp.deriv
      rw [(hγ_deriv t).deriv] at h1; exact h1.symm
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_zero, add_zero] at hfst
    change g 0 • (deriv γ t).1 + g 1 • M.v_trans i = 0 at hfst
    rw [hd_fst] at hfst
    have hlin : g 0 • M.v_per i + (g 0 * deriv u t + g 1) • M.v_trans i = 0 := by
      rw [smul_add, smul_smul] at hfst
      rw [add_smul, ← add_assoc]
      exact hfst
    have h01 := M.hv_linind i _ _ hlin
    have hg0 : g 0 = 0 := h01.1
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at h01; exact h01.2
    simp only [Prod.smul_snd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hg0, hg1, zero_smul, zero_add, smul_eq_mul, mul_one] at hsnd
    intro idx; fin_cases idx
    · exact hg0
    · exact hg1
    · exact hsnd
  · let z0 := (γ t).1
    let θσ : ℂ → ℝ := fun w => M.θ i w + (σ : ℝ) * Real.pi
    have hθσ_c2 : ContDiff ℝ 2 θσ :=
      (contDiff_iff_contDiffAt.mpr fun p => (M.hθ_an i p (Set.mem_univ _)).contDiffAt).add contDiff_const
    have hcrit_θ : ∀ z : ℂ, fderiv ℝ f (z, θσ z) (0, 1) = 0 := fun z => by
      rw [hf_dt z (θσ z)]
      have h := (hθ_crit_shift z i (σ : ℤ)).1
      simp only [Int.cast_natCast] at h; rw [h, mul_zero]
    have hschur := schur_complement_hessian_eq hf_c2 hθσ_c2 hcrit_θ z0 (M.v_trans i)
    dsimp only [θσ] at hschur
    change fderiv ℝ (fun p => fderiv ℝ f p (M.v_trans i, 0)) (z0, M.θ i z0 + (σ : ℝ) * Real.pi) (M.v_trans i, 0) *
        fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (z0, M.θ i z0 + (σ : ℝ) * Real.pi) (0, 1) -
      fderiv ℝ (fun p => fderiv ℝ f p (M.v_trans i, 0)) (z0, M.θ i z0 + (σ : ℝ) * Real.pi) (0, 1) *
        fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (z0, M.θ i z0 + (σ : ℝ) * Real.pi) (M.v_trans i, 0) ≠ 0
    rw [hschur]
    have hH22_ne : fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (z0, M.θ i z0 + (σ : ℝ) * Real.pi) (0, 1) ≠ 0 := by
      rw [hf_dtt z0 (M.θ i z0 + (σ : ℝ) * Real.pi)]
      have h := (hθ_crit_shift z0 i (σ : ℤ)).2
      simp only [Int.cast_natCast] at h
      exact mul_ne_zero (hsqrt_pos z0).ne' h
    let α : ℝ → ℝ := fun s => M.s_scale i * M.ξ (z0 + s • M.v_trans i) i
    have hα_c2 : ContDiff ℝ 2 α :=
      contDiff_const.mul ((contDiff_iff_contDiffAt.mpr fun p => (M.hξ_an i p (Set.mem_univ _)).contDiffAt).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hg_c2 : ContDiff ℝ 2 (M.g_prof i) :=
      contDiff_iff_contDiffAt.mpr fun p => (M.hg_an i p (Set.mem_univ _)).contDiffAt
    have hα0 : α 0 = (a : ℝ) * Real.pi := by simpa [α, z0, γ] using hu_eq t
    have hgp0 : deriv (M.g_prof i) (α 0) = 0 := (M.hg_crit i (α 0)).1.mpr ⟨(a : ℤ), by simpa using hα0⟩
    have hgpp0 : deriv (deriv (M.g_prof i)) (α 0) ≠ 0 := (M.hg_crit i (α 0)).2 hgp0
    have hα'0 : deriv α 0 = fderiv ℝ (fun w => M.s_scale i * M.ξ w i) z0 (M.v_trans i) := by
      have hξs_at : DifferentiableAt ℝ (fun w => M.s_scale i * M.ξ w i) z0 :=
        (analyticAt_const.mul (M.hξ_an i z0 (Set.mem_univ _))).differentiableAt
      have hline : HasDerivAt (fun s : ℝ => z0 + s • M.v_trans i) (M.v_trans i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (M.v_trans i)).const_add z0
      have hξs_at' : HasFDerivAt (fun w => M.s_scale i * M.ξ w i)
          (fderiv ℝ (fun w => M.s_scale i * M.ξ w i) z0) (z0 + (0 : ℝ) • M.v_trans i) := by
        simpa using hξs_at.hasFDerivAt
      exact (hξs_at'.comp_hasDerivAt 0 hline).deriv
    have h2nd_val : deriv (deriv (fun s : ℝ => f (z0 + s • M.v_trans i, M.θ i (z0 + s • M.v_trans i) + (σ : ℝ) * Real.pi))) 0 =
        mbCSheet M i σ * M.ε * deriv (deriv (M.g_prof i)) (α 0) * (deriv α 0) ^ 2 := by
      rw [show (fun s : ℝ => f (z0 + s • M.v_trans i, M.θ i (z0 + s • M.v_trans i) + (σ : ℝ) * Real.pi)) =
          fun s => mbCSheet M i σ * (1 + M.ε * M.g_prof i (α s)) from funext (fun s => hf_sheet i σ (z0 + s • M.v_trans i))]
      have hd1 : deriv (fun s => mbCSheet M i σ * (1 + M.ε * M.g_prof i (α s))) =
          fun s => (mbCSheet M i σ * M.ε) * (deriv (M.g_prof i) (α s) * deriv α s) := by
        funext s
        have h1 := ((hg_c2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.comp s
          (hα_c2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt)
        have h2 := ((h1.const_mul M.ε).const_add 1).const_mul (mbCSheet M i σ)
        have hd2 := h2.deriv
        dsimp only [Function.comp_def] at hd2
        rw [hd2]; ring
      rw [hd1, deriv_const_mul_field]
      have hgp_d : HasDerivAt (fun s => deriv (M.g_prof i) (α s))
          (deriv (deriv (M.g_prof i)) (α 0) * deriv α 0) 0 :=
        ((hg_c2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn (by norm_num) |>.differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))).hasDerivAt.comp 0
          (hα_c2.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
      have hα'_d : HasDerivAt (deriv α) (deriv (deriv α) 0) 0 :=
        ((hα_c2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn (by norm_num) |>.differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ _))).hasDerivAt
      have hprod := hgp_d.mul hα'_d
      have hpd := hprod.deriv
      change deriv (fun s => deriv (M.g_prof i) (α s) * deriv α s) 0 = _ at hpd
      rw [hpd, hgp0]; ring
    rw [h2nd_val]
    refine mul_ne_zero hH22_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (hcSheet_ne i σ) M.hε.ne') hgpp0) ?_)
    rw [hα'0]; exact pow_ne_zero 2 (M.hv_trans_pos i z0).ne'

/-- Generic Morse--Bott `4n` critical circles theorem on `Σ_E` for any `MorseBottInput`. -/
theorem morse_bott_4n_critical_circles {n : ℕ} {Γ : Lattice2D} {Λ : ℂ → ℝ}
    {cF : Fin (n + 1) → ℂ → ℝ} {E : ℝ} (M : MorseBottInput n Γ Λ cF E) :
    IsMorseBottCriticalCircles Γ Λ (evalHomogMom n cF) E (4 * n) := by
  obtain ⟨_, _, _, _, _, _, _, hcrit_iff⟩ := morse_bott_crit_setup M
  -- Build the `1`-periodic real-analytic implicit curve `uCurve i a : ℝ → ℝ` for each `(i, a)`
  have huCurve_mk : ∀ (i : Fin n) (a : Fin 2), ∃ u : ℝ → ℝ,
      AnalyticOnNhd ℝ u Set.univ ∧
      (∀ t, M.s_scale i * M.ξ (t • M.v_per i + u t • M.v_trans i) i = (a : ℝ) * Real.pi) ∧
      (∀ t v, M.s_scale i * M.ξ (t • M.v_per i + v • M.v_trans i) i = (a : ℝ) * Real.pi → v = u t) ∧
      (∀ t, u (t + 1) = u t) := by
    intro i a
    let ψ : ℝ × ℝ → ℝ := fun p => M.s_scale i * M.ξ (p.1 • M.v_per i + p.2 • M.v_trans i) i
    have hψ_an : AnalyticOnNhd ℝ ψ Set.univ := by
      intro p _
      let lin : (ℝ × ℝ) →L[ℝ] ℂ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (M.v_per i)) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (M.v_trans i))
      exact analyticAt_const.mul ((M.hξ_an i _ (Set.mem_univ _)).comp (lin.analyticAt p))
    refine morse_bott_implicit_curve hψ_an
      (fun t u => by
        dsimp only [ψ]
        rw [add_smul, one_smul, show t • M.v_per i + M.v_per i + u • M.v_trans i =
          (t • M.v_per i + u • M.v_trans i) + M.v_per i by abel, M.hv_per_eq])
      (fun t u => by
        dsimp only [ψ]
        rw [add_smul, one_smul, show t • M.v_per i + (u • M.v_trans i + M.v_trans i) =
          (t • M.v_per i + u • M.v_trans i) + M.v_trans i by abel, M.hv_trans_eq])
      (fun t u => by
        let lin : (ℝ × ℝ) →L[ℝ] ℂ :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (M.v_per i)) +
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (M.v_trans i))
        have hξs_at : DifferentiableAt ℝ (fun w => M.s_scale i * M.ξ w i) (lin (t, u)) :=
          (analyticAt_const.mul (M.hξ_an i _ (Set.mem_univ _))).differentiableAt
        have hc := (hξs_at.hasFDerivAt.comp (t, u) lin.hasFDerivAt).fderiv
        have hval := congrArg (fun L => L ((0 : ℝ), (1 : ℝ))) hc
        have hlin01 : lin (0, 1) = M.v_trans i := by simp [lin]
        rw [ContinuousLinearMap.comp_apply, hlin01] at hval
        change fderiv ℝ (fun p => M.s_scale i * M.ξ (lin p) i) (t, u) (0, 1) = _ at hval
        change 0 < fderiv ℝ (fun p => M.s_scale i * M.ξ (lin p) i) (t, u) (0, 1)
        rw [hval]; exact M.hv_trans_pos i _)
      ((a : ℝ) * Real.pi)
  choose uCurve huCurve_an huCurve_eq huCurve_uniq huCurve_per using huCurve_mk
  let idxEquiv : Fin (4 * n) ≃ Fin n × Fin 2 × Fin 2 :=
    (finCongr (by ring : 4 * n = n * (2 * 2))).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv.symm))
  let γOf : Fin (4 * n) → ℝ → ℂ × ℝ := fun k t =>
    let (i, σ, a) := idxEquiv k
    let z := t • M.v_per i + uCurve i a t • M.v_trans i
    (z, M.θ i z + (σ : ℝ) * Real.pi)
  let C : Fin (4 * n) → Set (IsoEnergyQuot Γ) := fun k => Set.range (fun t : ℝ => toIsoEnergyQuot Γ (γOf k t))
  have hper_mem : ∀ {h : ℂ → ℝ}, IsLatticePeriodic Γ h → ∀ z γ, Γ.mem γ → h (z + γ) = h z := by
    intro h hh z γ hγ; rcases hγ with ⟨m, n, rfl⟩; rw [← add_assoc]; exact hh z m n
  have hξ_shift_basis : ∀ (i : Fin n) (z : ℂ) (p q : ℤ),
      M.s_scale i * M.ξ (z + (p : ℝ) • M.v_per i + (q : ℝ) • M.v_trans i) i =
        M.s_scale i * M.ξ z i + (q : ℝ) * (2 * Real.pi) := by
    intro i z p q
    have hp : ∀ (k : ℤ) (w : ℂ), M.s_scale i * M.ξ (w + (k : ℝ) • M.v_per i) i = M.s_scale i * M.ξ w i := by
      intro k; induction k using Int.induction_on with
      | zero => intro w; simp
      | succ m ih =>
        intro w; have ihm := ih w; rw [Int.cast_natCast] at ihm
        rw [show w + (((m : ℤ) + 1 : ℤ) : ℝ) • M.v_per i = (w + (m : ℝ) • M.v_per i) + M.v_per i by
          push_cast; rw [add_smul, one_smul, add_assoc], M.hv_per_eq, ihm]
      | pred m ih =>
        intro w
        have h1 := M.hv_per_eq i (w + ((-(m : ℤ) - 1 : ℤ) : ℝ) • M.v_per i)
        rw [show (w + ((-(m : ℤ) - 1 : ℤ) : ℝ) • M.v_per i) + M.v_per i = w + ((-(m : ℤ) : ℤ) : ℝ) • M.v_per i by
          push_cast; rw [sub_smul, one_smul]; abel] at h1
        rw [← h1]; exact ih w
    have hq : ∀ (k : ℤ) (w : ℂ), M.s_scale i * M.ξ (w + (k : ℝ) • M.v_trans i) i =
        M.s_scale i * M.ξ w i + (k : ℝ) * (2 * Real.pi) := by
      intro k; induction k using Int.induction_on with
      | zero => intro w; simp
      | succ m ih =>
        intro w; have ihm := ih w; rw [Int.cast_natCast] at ihm
        rw [show w + (((m : ℤ) + 1 : ℤ) : ℝ) • M.v_trans i = (w + (m : ℝ) • M.v_trans i) + M.v_trans i by
          push_cast; rw [add_smul, one_smul, add_assoc], M.hv_trans_eq, ihm]; push_cast; ring
      | pred m ih =>
        intro w
        have h1 := M.hv_trans_eq i (w + ((-(m : ℤ) - 1 : ℤ) : ℝ) • M.v_trans i)
        rw [show (w + ((-(m : ℤ) - 1 : ℤ) : ℝ) • M.v_trans i) + M.v_trans i = w + ((-(m : ℤ) : ℤ) : ℝ) • M.v_trans i by
          push_cast; rw [sub_smul, one_smul]; abel] at h1
        rw [ih w] at h1; push_cast at h1 ⊢; linarith
    rw [hq q (z + (p : ℝ) • M.v_per i), hp p z]
  have hbasis_span : ∀ (i : Fin n) (z : ℂ), ∃ t u : ℝ, z = t • M.v_per i + u • M.v_trans i := by
    intro i z
    let v1 := M.v_per i
    let v2 := M.v_trans i
    let det : ℝ := v1.re * v2.im - v1.im * v2.re
    have hdet : det ≠ 0 := by
      intro h0
      by_cases hv1 : v1 = 0
      · have h := M.hv_linind i 1 0 (by simp [v1, hv1]); norm_num at h
      · have hcomb : (-v2.re) • v1 + v1.re • v2 = 0 := by
          apply Complex.ext
          · simp [Complex.real_smul]; ring
          · simp [Complex.real_smul]; dsimp only [det] at h0; linear_combination h0
        have hcomb2 : (-v2.im) • v1 + v1.im • v2 = 0 := by
          apply Complex.ext
          · simp [Complex.real_smul]; dsimp only [det] at h0; linear_combination -h0
          · simp [Complex.real_smul]; ring
        have h1 := M.hv_linind i (-v2.re) v1.re hcomb
        have h2 := M.hv_linind i (-v2.im) v1.im hcomb2
        exact hv1 (Complex.ext h1.2 h2.2)
    refine ⟨(z.re * v2.im - z.im * v2.re) / det, (v1.re * z.im - v1.im * z.re) / det, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hdet]; dsimp only [det]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      field_simp [hdet]; dsimp only [det]; ring
  refine ⟨C, ?_, ?_, ?_⟩
  · -- (1) Pairwise disjointness
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro q ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    have hidx_ne : idxEquiv k₁ ≠ idxEquiv k₂ := fun h => hne (idxEquiv.injective h)
    rcases hk1 : idxEquiv k₁ with ⟨i₁, σ₁, a₁⟩
    rcases hk2 : idxEquiv k₂ with ⟨i₂, σ₂, a₂⟩
    have hq_z : (γOf k₂ t₂).1 - (γOf k₁ t₁).1 ∈ Γ.addSubgroup := by
      have hz : ((γOf k₂ t₂).1 : Γ.Torus) = ((γOf k₁ t₁).1 : Γ.Torus) := congrArg Prod.fst ht₂
      have hneg : -(γOf k₁ t₁).1 + (γOf k₂ t₂).1 ∈ Γ.addSubgroup := QuotientAddGroup.eq.mp hz.symm
      rw [sub_eq_add_neg, add_comm]; exact hneg
    have hq_θ : ∃ m : ℤ, (γOf k₂ t₂).2 - (γOf k₁ t₁).2 = (m : ℝ) * (2 * Real.pi) := by
      have hθ : ((γOf k₂ t₂).2 : AddCircle (2 * Real.pi)) = ((γOf k₁ t₁).2 : AddCircle (2 * Real.pi)) := congrArg Prod.snd ht₂
      have hsub : -(γOf k₁ t₁).2 + (γOf k₂ t₂).2 ∈ AddSubgroup.zmultiples (2 * Real.pi) := QuotientAddGroup.eq.mp hθ.symm
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
      refine ⟨m, ?_⟩
      simp only [zsmul_eq_mul] at hm; linarith
    have hθ_per_eq : M.θ i₂ (γOf k₂ t₂).1 = M.θ i₂ (γOf k₁ t₁).1 := by
      have h1 := hper_mem (M.hθ_per i₂) (γOf k₁ t₁).1 ((γOf k₂ t₂).1 - (γOf k₁ t₁).1) hq_z
      simpa [add_sub_cancel] using h1
    obtain ⟨m, hm⟩ := hq_θ
    have hγ1_2 : (γOf k₁ t₁).2 = M.θ i₁ (γOf k₁ t₁).1 + (σ₁ : ℝ) * Real.pi := by dsimp only [γOf]; rw [hk1]
    have hγ2_2 : (γOf k₂ t₂).2 = M.θ i₂ (γOf k₂ t₂).1 + (σ₂ : ℝ) * Real.pi := by dsimp only [γOf]; rw [hk2]
    rw [hγ1_2, hγ2_2, hθ_per_eq] at hm
    have hi_eq : i₁ = i₂ := by
      by_contra hine
      exact M.hθ_sep (γOf k₁ t₁).1 i₁ i₂ hine ((σ₂ : ℤ) - (σ₁ : ℤ) - 2 * m) (by push_cast; linarith)
    subst hi_eq
    have hσ_eq : σ₁ = σ₂ := by
      have hdiff : ((σ₂ : ℤ) - (σ₁ : ℤ) - 2 * m : ℤ) * Real.pi = 0 := by push_cast; linarith
      have hzero : ((σ₂ : ℤ) - (σ₁ : ℤ) - 2 * m : ℤ) = 0 := by
        exact_mod_cast (mul_eq_zero.mp hdiff).resolve_right Real.pi_ne_zero
      ext; omega
    subst hσ_eq
    obtain ⟨p, q, hpq⟩ := (M.hv_basis_iff i₁ _).mp hq_z
    have hξ1 : M.s_scale i₁ * M.ξ (γOf k₁ t₁).1 i₁ = (a₁ : ℝ) * Real.pi := by
      dsimp only [γOf]; rw [hk1]; exact huCurve_eq i₁ a₁ t₁
    have hξ2 : M.s_scale i₁ * M.ξ (γOf k₂ t₂).1 i₁ = (a₂ : ℝ) * Real.pi := by
      dsimp only [γOf]; rw [hk2]; exact huCurve_eq i₁ a₂ t₂
    have hsh := hξ_shift_basis i₁ (γOf k₁ t₁).1 p q
    rw [show (γOf k₁ t₁).1 + (p : ℝ) • M.v_per i₁ + (q : ℝ) • M.v_trans i₁ = (γOf k₂ t₂).1 by
      rw [add_assoc, ← hpq]; abel, hξ1, hξ2] at hsh
    have ha_eq : a₁ = a₂ := by
      have hdiff : ((a₂ : ℤ) - (a₁ : ℤ) - 2 * q : ℤ) * Real.pi = 0 := by push_cast; linarith
      have hzero : ((a₂ : ℤ) - (a₁ : ℤ) - 2 * q : ℤ) = 0 := by
        exact_mod_cast (mul_eq_zero.mp hdiff).resolve_right Real.pi_ne_zero
      ext; omega
    subst ha_eq
    exact hidx_ne (hk1.trans hk2.symm)
  · -- (2) Union equals exact critical set
    ext q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C, Set.mem_range]
    constructor
    · rintro ⟨k, t, rfl⟩
      rcases hk : idxEquiv k with ⟨i, σ, a⟩
      refine ⟨γOf k t, rfl, (hcrit_iff (γOf k t)).mpr ⟨i, σ, a, 0, 0, ?_, ?_⟩⟩
      · dsimp only [γOf]; rw [hk]; simp
      · dsimp only [γOf]; rw [hk]; simpa using huCurve_eq i a t
    · rintro ⟨⟨z, t⟩, rfl, hfd0⟩
      obtain ⟨i, σ, a, m1, m2, ht_eq, hξ_eq⟩ := (hcrit_iff (z, t)).mp hfd0
      let z' : ℂ := z + (-(m2 : ℤ) : ℝ) • M.v_trans i
      have hξ' : M.s_scale i * M.ξ z' i = (a : ℝ) * Real.pi := by
        have h := hξ_shift_basis i z 0 (-m2)
        simp only [Int.cast_zero, zero_smul, add_zero, Int.cast_neg] at h
        dsimp only [z']
        rw [h, hξ_eq]; ring
      obtain ⟨t0, u0, htu⟩ := hbasis_span i z'
      have hu0_eq : u0 = uCurve i a t0 := huCurve_uniq i a t0 u0 (by rwa [← htu])
      let k := idxEquiv.symm (i, σ, a)
      refine ⟨k, t0, ?_⟩
      have hγ_eq : γOf k t0 = (z', M.θ i z' + (σ : ℝ) * Real.pi) := by
        dsimp only [γOf, k]; rw [Equiv.apply_symm_apply, ← hu0_eq, ← htu]
      rw [hγ_eq]
      apply Prod.ext
      · apply QuotientAddGroup.eq.mpr
        show -z' + z ∈ Γ.addSubgroup
        rw [show -z' + z = (m2 : ℝ) • M.v_trans i by dsimp only [z']; rw [neg_smul]; abel]
        exact (M.hv_basis_iff i _).mpr ⟨0, m2, by simp⟩
      · apply QuotientAddGroup.eq.mpr
        have hθ_eq : M.θ i z' = M.θ i z := by
          have hm : Γ.mem ((-(m2 : ℤ) : ℝ) • M.v_trans i) := (M.hv_basis_iff i _).mpr ⟨0, -m2, by simp⟩
          exact hper_mem (M.hθ_per i) z _ hm
        rw [hθ_eq, ht_eq]
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m1, ?_⟩
        simp only [zsmul_eq_mul]; ring
  · -- (3) Circle properties & transverse Hessian
    intro k
    rcases hk : idxEquiv k with ⟨i, σ, a⟩
    have hγ_eq : γOf k = fun t => let z := t • M.v_per i + uCurve i a t • M.v_trans i; (z, M.θ i z + (σ : ℝ) * Real.pi) := by
      funext t; dsimp only [γOf]; rw [hk]
    have hCk_eq : C k = Set.range (fun t : ℝ => toIsoEnergyQuot Γ (let z := t • M.v_per i + uCurve i a t • M.v_trans i; (z, M.θ i z + (σ : ℝ) * Real.pi))) := by
      dsimp only [C]; rw [hγ_eq]
    obtain ⟨h1, h2, h3, h4, h5⟩ := morse_bott_single_circle M i σ a (uCurve i a) (huCurve_an i a) (huCurve_eq i a) (huCurve_per i a)
    rw [hCk_eq]
    exact ⟨1, by norm_num, _, h1, h2, h3, h4, h5⟩

/-- Order-2 Taylor Lipschitz stability of `Q(R) := f(R) - (f(1) + ∑ α_j (R_j - 1))`:
if `f : (Fin d → ℂ) → ℂ` is holomorphic on `complexPolydisk (fun _ => 1) δ0`, `δ1 < δ0`,
and `fderiv ℂ f (fun _ => 1) (Pi.single j 1) = α_j`, then on `closedComplexPolydisk (fun _ => 1) r`
(`r ≤ δ1`), `‖Q(R₁) - Q(R₂)‖ ≤ K_Q * r * ‖R₁ - R₂‖`! -/
lemma holo_order2_remainder_lipschitz {d : ℕ} {f : (Fin d → ℂ) → ℂ} {δ0 δ1 : ℝ}
    (hδ1 : 0 < δ1) (hδ : δ1 < δ0)
    (hf : DifferentiableOn ℂ f (complexPolydisk (fun _ => 1) δ0))
    (α : Fin d → ℂ)
    (hder1 : ∀ j : Fin d, fderiv ℂ f (fun _ => 1) (Pi.single j 1) = α j) :
    ∃ K_Q : ℝ, 0 ≤ K_Q ∧
      ∀ {r : ℝ}, 0 ≤ r → r ≤ δ1 →
        ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) r,
        ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) r,
          ‖(f R₁ - (f (fun _ => 1) + ∑ j : Fin d, α j * (R₁ j - 1))) -
           (f R₂ - (f (fun _ => 1) + ∑ j : Fin d, α j * (R₂ j - 1)))‖ ≤
            K_Q * r * ‖R₁ - R₂‖ := by
  obtain ⟨_, _, _, K1, _, _, _, hK1_nn, _, _, _, hdlip⟩ :=
    polydisk_holo_bounds_and_lipschitz hδ1 hδ hf
  let Q : (Fin d → ℂ) → ℂ := fun R => f R - (f (fun _ => 1) + ∑ j : Fin d, α j * (R j - 1))
  have hQ_diff : DifferentiableOn ℂ Q (complexPolydisk (fun _ => 1) δ0) := by
    refine hf.sub ((differentiableOn_const _).add ?_)
    refine DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul ?_
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).differentiable.differentiableOn).sub
      (differentiableOn_const _)
  have hQ_fd : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ j : Fin d,
      fderiv ℂ Q R (Pi.single j 1) = fderiv ℂ f R (Pi.single j 1) - α j := by
    intro R hR j
    have hRopen : R ∈ complexPolydisk (fun _ => 1) δ0 := closedComplexPolydisk_subset_open hδ hR
    have hUopen := isOpen_complexPolydisk (fun _ : Fin d => (1 : ℝ)) δ0
    have hf_at := hf.differentiableAt (hUopen.mem_nhds hRopen)
    let L : (Fin d → ℂ) →L[ℂ] ℂ := ∑ m : Fin d, α m • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) m
    have hlin : HasFDerivAt (fun X : Fin d → ℂ => f (fun _ => 1) + ∑ m : Fin d, α m * (X m - 1)) L R := by
      have heq : (fun X : Fin d → ℂ => f (fun _ => 1) + ∑ m : Fin d, α m * (X m - 1)) =
          fun X => L X + (f (fun _ => 1) - ∑ m : Fin d, α m) := by
        funext X
        simp only [L, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
        ring
      rw [heq]; exact L.hasFDerivAt.add_const _
    have hsub := (hf_at.hasFDerivAt.sub hlin).fderiv
    have hv := congrArg (fun M => M (Pi.single j 1)) hsub
    have hLj : L (Pi.single j 1) = α j := by
      simp only [L, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change fderiv ℂ Q R (Pi.single j 1) = fderiv ℂ f R (Pi.single j 1) - L (Pi.single j 1) at hv
    rw [hv, hLj]
  refine ⟨(d : ℝ) * K1, by positivity, fun {r} hr0 hr1 R₁ h1 R₂ h2 => ?_⟩
  have hconv : Convex ℝ (closedComplexPolydisk (fun _ : Fin d => (1 : ℝ)) r) :=
    convex_closedComplexPolydisk (fun _ => 1) r
  have hsub_δ1 : closedComplexPolydisk (fun _ : Fin d => (1 : ℝ)) r ⊆ closedComplexPolydisk (fun _ => 1) δ1 :=
    fun _ hR j => (hR j).trans hr1
  have h1_mem : (fun _ : Fin d => (1 : ℂ)) ∈ closedComplexPolydisk (fun _ => 1) δ1 := fun j => by simp [hδ1.le]
  have hUopen := isOpen_complexPolydisk (fun _ : Fin d => (1 : ℝ)) δ0
  have hfd_bd : ∀ R ∈ closedComplexPolydisk (fun _ => 1) r,
      ‖fderiv ℝ Q R‖ ≤ ((d : ℝ) * K1) * r := by
    intro R hR
    have hR1 : R ∈ closedComplexPolydisk (fun _ => 1) δ1 := hsub_δ1 hR
    have hQ_at : DifferentiableAt ℂ Q R := hQ_diff.differentiableAt (hUopen.mem_nhds (closedComplexPolydisk_subset_open hδ hR1))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℂ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have hre_eq : fderiv ℝ Q R v = fderiv ℂ Q R v := by
      have := (hQ_at.hasFDerivAt.restrictScalars ℝ).fderiv; rw [this]; rfl
    rw [hre_eq]
    conv_lhs => rw [hv_sum, map_sum]
    have hRnorm : ‖R - (fun _ => 1)‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg hr0]; intro j; exact hR j
    have hsum : ‖∑ j : Fin d, fderiv ℂ Q R (v j • Pi.single j (1 : ℂ))‖ ≤
        ∑ j : Fin d, (K1 * r * ‖v‖) := by
      refine (norm_sum_le Finset.univ fun j : Fin d => fderiv ℂ Q R (v j • Pi.single j (1 : ℂ))).trans
        (Finset.sum_le_sum fun j _ => ?_)
      rw [map_smul, smul_eq_mul, norm_mul, hQ_fd R hR1 j, ← hder1 j]
      have hvj : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm v j
      have hd := (hdlip j R hR1 (fun _ => 1) h1_mem).trans (mul_le_mul_of_nonneg_left hRnorm hK1_nn)
      exact mul_le_mul hvj hd (norm_nonneg _) (norm_nonneg _) |>.trans_eq (by ring)
    exact hsum.trans (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring))
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := Q)
    (fun R hR => (hQ_diff.differentiableAt (hUopen.mem_nhds (closedComplexPolydisk_subset_open hδ (hsub_δ1 hR)))).restrictScalars ℝ)
    hfd_bd hconv h2 h1

end BKFTorus.Proofs
