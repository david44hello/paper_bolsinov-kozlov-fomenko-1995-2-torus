module

/-
BKFTorus/Proofs/ProfileAndGH.lean
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.TorusMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

@[expose] public section
namespace BKFTorus.Proofs

open Set Filter Topology
open scoped Topology ContDiff
noncomputable section

private theorem sine_multiple_bound (m : ℕ) (x : ℝ) :
    |Real.sin ((m:ℝ)*x)| ≤ m*|Real.sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _ ≤ |Real.sin (m*x)*Real.cos x| + |Real.cos (m*x)*Real.sin x| := abs_add_le _ _
      _ ≤ |Real.sin (m*x)| *1 + 1*|Real.sin x| := by
        simp only [abs_mul]; gcongr <;> exact Real.abs_cos_le_one _
      _ ≤ _ := by linarith

private theorem profile_sum_sq (N : ℕ) :
    6*(∑ m : Fin N, ((m:ℕ)+1:ℝ)^2) = (N:ℝ)*(N+1)*(2*N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    linear_combination ih

/-- The first harmonic dominates all remaining harmonics both in the critical equation
and in its derivative along the real circle. -/
theorem sec4_3_BMB_profile_critical_points_proved (N : ℕ) (hN : 1 ≤ N)
    (c : Fin N → ℝ) (hc : c ∈ BMB N) :
    let gc : ℝ → ℝ := fun x => (profileGc N c x).re
    (∀ x : ℝ, deriv gc x = 0 ↔ ∃ k : ℤ, x = k * Real.pi) ∧
    (∀ x : ℝ, deriv gc x = 0 → (1 / 8 : ℝ) < |deriv (deriv gc) x|) := by
  classical
  let w := fun m : Fin N => ((m:ℕ)+1:ℝ)
  let i : Fin N := ⟨0,hN⟩
  let T := Finset.univ.erase i
  have wi : w i = 1 := by simp [w,i]
  have wpos (m) : 0 < w m := by dsimp [w]; positivity
  have ci := (hc.1 hN).1
  change (1/4:ℝ) ≤ c i at ci
  have cpos (m : Fin N) : 0 ≤ c m := by
    by_cases e : m=i
    · subst m; linarith
    · have hm : 1 ≤ (m:ℕ) := by
        by_contra! h; apply e; apply Fin.ext; dsimp [i]; omega
      exact (by positivity : 0 ≤ 1/(16*(N:ℝ)^3)).trans (hc.2 m hm).1
  let K := ∑ m ∈ T, c m*(w m)^2
  have NK : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have npos : 0 < (N:ℝ) := by linarith
  have hK : K < 1/8 := by
    have hu : K ≤ (∑ m ∈ T, (w m)^2) / (8*(N:ℝ)^3) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro m hm
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      have h : 1 ≤ (m:ℕ) := by
        by_contra! h; apply hmi; apply Fin.ext; dsimp [i]; omega
      have b := mul_le_mul_of_nonneg_right (hc.2 m h).2 (sq_nonneg (w m))
      simpa only [one_div,div_eq_inv_mul,mul_one] using b
    have sum := Finset.sum_erase_add Finset.univ (fun m => (w m)^2) (Finset.mem_univ i)
    change (∑ m ∈ T, (w m)^2) + (w i)^2 = _ at sum
    rw [wi,one_pow] at sum
    have exactSum := profile_sum_sq N
    change 6*(∑ m, (w m)^2) = _ at exactSum
    have poly : 0 < 4*(N:ℝ)^3-3*(N:ℝ)^2-N+6 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr NK) (by positivity : 0 ≤ 4*(N:ℝ)^2+N)]
    apply hu.trans_lt
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [show (N:ℝ)*((N:ℝ)+1)*(2*N+1) = 2*(N:ℝ)^3+3*(N:ℝ)^2+N by ring]
  let S := fun x => ∑ m, (-(c m*w m))*Real.sin (w m*x)
  let H := fun x => ∑ m, (-(c m*(w m)^2))*Real.cos (w m*x)
  have eg : (fun x : ℝ => (profileGc N c x).re) = fun x => ∑ m, c m*Real.cos (w m*x) := by
    funext x
    simp only [profileGc,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro m _
    have ew : ((((m:ℕ)+1:ℕ):ℂ) * (x:ℂ)) = ((w m*x:ℝ):ℂ) := by simp [w]
    rw [ew,←Complex.ofReal_cos,←Complex.ofReal_mul,Complex.ofReal_re]
  have ds : deriv (fun x : ℝ => (profileGc N c x).re) = S := by
    rw [eg]; funext x
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro m _
    convert (((Real.hasDerivAt_cos (w m*x)).comp x ((hasDerivAt_id x).const_mul (w m))).const_mul (c m)) using 1
    · rfl
    · simp; ring
  have dh : deriv S = H := by
    funext x
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro m _
    convert (((Real.hasDerivAt_sin (w m*x)).comp x ((hasDerivAt_id x).const_mul (w m))).const_mul (-(c m*w m))) using 1
    · rfl
    · simp; ring
  have eb (x : ℝ) :
      |∑ m ∈ T, (-(c m*w m))*Real.sin (w m*x)| ≤ K*|Real.sin x| := by
    rw [show K * |Real.sin x| = ∑ m ∈ T, (c m * (w m)^2)*|Real.sin x| by apply Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro m _
    rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (cpos _) (wpos _).le)]
    have v : |Real.sin (w m*x)| ≤ w m*|Real.sin x| := by
      simpa [w] using sine_multiple_bound ((m:ℕ)+1) x
    calc
      _ ≤ c m*w m*(w m*|Real.sin x|) := mul_le_mul_of_nonneg_left v (mul_nonneg (cpos _) (wpos _).le)
      _ = _ := by ring
  have roots (x) : S x = 0 ↔ Real.sin x = 0 := by
    constructor
    · intro hz
      by_contra hn
      have hp := abs_pos.mpr hn
      have e := Finset.sum_erase_add Finset.univ (fun m => (-(c m*w m))*Real.sin (w m*x)) (Finset.mem_univ i)
      change (∑ m ∈ T, _) + _ = S x at e
      rw [hz,wi,mul_one,one_mul] at e
      have he : (∑ m ∈ T, (-(c m*w m))*Real.sin (w m*x)) = c i*Real.sin x := by linarith
      have bound := eb x
      rw [he,abs_mul,abs_of_nonneg (cpos i)] at bound
      nlinarith [mul_lt_mul_of_pos_right (show K < c i by linarith) hp]
    · intro hz
      apply Finset.sum_eq_zero
      intro m _
      have h := sine_multiple_bound ((m:ℕ)+1) x
      rw [hz,abs_zero,mul_zero] at h
      have e := abs_nonpos_iff.mp h
      simpa [w] using congrArg (fun z => -(c m*w m)*z) e
  change (∀ x, deriv (fun x : ℝ => (profileGc N c x).re) x = 0 ↔ _) ∧ _
  rw [ds,dh]
  refine ⟨fun x => (roots x).trans (by simpa only [eq_comm] using Real.sin_eq_zero_iff (x := x)),?_⟩
  intro x hx
  have cosx : |Real.cos x| = 1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp ((roots x).mp hx) with h | h <;> simp [h]
  have e := Finset.sum_erase_add Finset.univ (fun m => (-(c m*(w m)^2))*Real.cos (w m*x)) (Finset.mem_univ i)
  change (∑ m ∈ T, _) + _ = H x at e
  have tail : |∑ m ∈ T, (-(c m*(w m)^2))*Real.cos (w m*x)| ≤ K := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro m _
    rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (cpos _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (mul_nonneg (cpos _) (sq_nonneg _)) (Real.abs_cos_le_one _)
  have one : |(-(c i*(w i)^2))*Real.cos (w i*x)| = c i := by simp [wi,abs_mul,cosx,abs_of_nonneg (cpos i)]
  have tri := abs_sub (H x) (∑ m ∈ T, (-(c m*(w m)^2))*Real.cos (w m*x))
  rw [← e,add_sub_cancel_left,one,e] at tri
  linarith

/-- The conformal factor on the closed fundamental parallelogram, in unit-square coordinates.
The distance on this continuous-map space is the uniform norm of the difference. -/
def conformalFactorOnCell {Γ : Lattice2D} (Λ : ConformalFactor Γ) :
    C((Fin 2 → Icc (0:ℝ) 1),ℝ) where
  toFun t := Λ (Γ.coordMap (fun i => (t i).val))
  continuous_toFun := Λ.continuous.comp (Γ.continuous_coordMap.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)))

private theorem cell_controls_factor {Γ : Lattice2D} (Λ M : ConformalFactor Γ) (z : ℂ) :
    |Λ z-M z| ≤ dist (conformalFactorOnCell Λ) (conformalFactorOnCell M) := by
  obtain ⟨t,ht,p,q,eq⟩ := Γ.exists_unit_shift z
  rw [eq,Λ.periodic _ p q,M.periodic _ p q]
  exact ContinuousMap.dist_apply_le_dist (f := conformalFactorOnCell Λ) (g := conformalFactorOnCell M)
    (fun i => ⟨t i,ht i⟩)

/-- A pointwise comparison of length densities passes through the infimum over curves,
using the very same lifted paths for both metrics. -/
private theorem conformal_dist_compare {Γ : Lattice2D} (Λ M : ConformalFactor Γ)
    {K : ℝ} (hK : 0 < K) (h : ∀ z, Real.sqrt (Λ z) ≤ K*Real.sqrt (M z)) (x y : Γ.Torus) :
    riemannianDist Γ Λ x y ≤ K*riemannianDist Γ M x y := by
  rw [mul_comm K,← div_le_iff₀ hK]
  apply le_csInf (riemannianDist_nonempty M x y)
  rintro L ⟨γ,hγ,h0,h1,rfl⟩
  apply (div_le_iff₀ hK).mpr
  have one := csInf_le (riemannianDist_bddBelow Λ x y)
    (show conformalPathLength Λ γ ∈ {L : ℝ | ∃ u : ℝ → ℂ, ContDiff ℝ 1 u ∧ (u 0 : Γ.Torus) = x ∧
      (u 1 : Γ.Torus) = y ∧ L = conformalPathLength Λ u} from ⟨γ,hγ,h0,h1,rfl⟩)
  refine one.trans ?_
  rw [mul_comm (conformalPathLength M γ),conformalPathLength,conformalPathLength,←intervalIntegral.integral_const_mul]
  have density (A : ConformalFactor Γ) : Continuous (fun t => Real.sqrt (A (γ t))*‖deriv γ t‖) :=
    (Real.continuous_sqrt.comp (A.continuous.comp hγ.continuous)).mul
      (continuous_norm.comp (hγ.continuous_deriv le_rfl))
  apply intervalIntegral.integral_mono_on zero_le_one (density Λ |>.intervalIntegrable _ _)
    (continuous_const.mul (density M) |>.intervalIntegrable _ _)
  intro t _
  change Real.sqrt (Λ (γ t))*‖deriv γ t‖ ≤ K*(Real.sqrt (M (γ t))*‖deriv γ t‖)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h (γ t)) (norm_nonneg (deriv γ t))

private theorem sqrt_ratio {u v m δ : ℝ} (hm : 0 < m) (hv : m ≤ v) (hδ : 0 ≤ δ)
    (hd : u-v ≤ δ) : Real.sqrt u ≤ (1+δ/m)*Real.sqrt v := by
  have v0 := hm.le.trans hv
  have r0 : 0 ≤ δ/m := div_nonneg hδ hm.le
  have e : δ ≤ δ/m * v := by
    calc
      δ = δ/m*m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := by gcongr
  have sq : u ≤ (1+δ/m)^2*v := by
    nlinarith [mul_nonneg (sq_nonneg (δ/m)) v0]
  have H := Real.sqrt_le_sqrt sq
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at H

/-- The identity correspondence between two conformal tori bounds their GH distance in
terms of the sup distance of their conformal factors and the diameter of the reference torus. -/
theorem dist_toGHSpaceConformal_le {Γ : Lattice2D} (Λ M : ConformalFactor Γ)
    {m : ℝ} (hm : 0 < m) (hΛ : ∀ z, m ≤ Λ z) (hM : ∀ z, m ≤ M z) :
    dist (toGHSpaceConformal Γ Λ) (toGHSpaceConformal Γ M) ≤
      dist (conformalFactorOnCell Λ) (conformalFactorOnCell M) / m *
        Metric.diam (univ : Set (TorusMetricSpace Γ M)) / 2 := by
  let δ := dist (conformalFactorOnCell Λ) (conformalFactorOnCell M)
  let r := δ/m
  let D := Metric.diam (univ : Set (TorusMetricSpace Γ M))
  have hδ : 0 ≤ δ := dist_nonneg
  have hr : 0 ≤ r := div_nonneg hδ hm.le
  have dens (z) : Real.sqrt (Λ z) ≤ (1+r)*Real.sqrt (M z) :=
    sqrt_ratio hm (hM z) hδ ((abs_le.mp (cell_controls_factor Λ M z)).2)
  have rev (z) : Real.sqrt (M z) ≤ (1+r)*Real.sqrt (Λ z) := by
    apply sqrt_ratio hm (hΛ z) hδ
    have h := (abs_le.mp (cell_controls_factor Λ M z)).1
    change -δ ≤ Λ z-M z at h
    linarith
  let X := TorusMetricSpace Γ Λ
  let Y := TorusMetricSpace Γ M
  let Φ := fun x : (univ : Set X) => (⟨x.val.val⟩ : Y)
  have gh := GromovHausdorff.ghDist_le_of_approx_subsets (s := (univ : Set X)) Φ
    (ε₁ := 0) (ε₂ := r*D) (ε₃ := 0)
    (fun x => ⟨x,mem_univ _,by simp⟩)
    (fun y => ⟨⟨⟨y.val⟩,mem_univ _⟩, by cases y; exact le_of_eq (dist_self _)⟩) (by
      intro x y
      let d := riemannianDist Γ Λ x.val.val y.val.val
      let d' := riemannianDist Γ M x.val.val y.val.val
      have e : d ≤ (1+r)*d' := conformal_dist_compare Λ M (by positivity) dens _ _
      have e' : d' ≤ (1+r)*d := conformal_dist_compare M Λ (by positivity) rev _ _
      have bd : d' ≤ D := Metric.dist_le_diam_of_mem (isCompact_univ.isBounded)
        (x := Φ x) (y := Φ y) (mem_univ _) (mem_univ _)
      change |d-d'| ≤ r*D
      apply abs_le.mpr
      constructor
      · by_cases h : d ≤ d'
        · have := mul_le_mul_of_nonneg_left (h.trans bd) hr
          linarith
        · have zz : 0 ≤ r*D := mul_nonneg hr Metric.diam_nonneg
          linarith
      · have := mul_le_mul_of_nonneg_left bd hr
        linarith)
  simp only [zero_add,add_zero] at gh
  exact gh

/-- Uniform convergence of positive conformal factors on the fundamental cell gives GH
continuity. The parameter space can be any topological space. -/
theorem continuous_toGHSpaceConformal {B : Type*} [TopologicalSpace B] (Γ : Lattice2D)
    (Λ : B → ConformalFactor Γ) (hc : Continuous (fun b => conformalFactorOnCell (Λ b)))
    {cmin : ℝ} (hmin : 0 < cmin) (hlower : ∀ b z, cmin ≤ Λ b z) :
    Continuous (fun b => toGHSpaceConformal Γ (Λ b)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := Metric.diam (univ : Set (TorusMetricSpace Γ (Λ b)))
  have D0 : 0 ≤ D := Metric.diam_nonneg
  have C : 0 < (D+1)/cmin := div_pos (by linarith) hmin
  have ev := Metric.tendsto_nhds.mp (hc.continuousAt (x := b)) (ε/((D+1)/cmin)) (div_pos hε C)
  filter_upwards [ev] with a ha
  have e := dist_toGHSpaceConformal_le (Λ a) (Λ b) hmin (hlower a) (hlower b)
  have non := dist_nonneg (x := conformalFactorOnCell (Λ a)) (y := conformalFactorOnCell (Λ b))
  have E := (lt_div_iff₀ C).mp ha
  change dist (conformalFactorOnCell (Λ a)) (conformalFactorOnCell (Λ b)) * ((D+1)/cmin) < ε at E
  apply e.trans_lt
  change _ / cmin * D / 2 < ε
  have h₁ := div_nonneg non hmin.le
  have h₂ := mul_nonneg h₁ D0
  rw [show dist (conformalFactorOnCell (Λ a)) (conformalFactorOnCell (Λ b)) * ((D+1)/cmin) =
    dist (conformalFactorOnCell (Λ a)) (conformalFactorOnCell (Λ b)) / cmin * (D+1) by ring] at E
  linarith

/-- On a compact parameter space, a GH-continuous family that separates parameters by GH
distance gives a closed embedding. -/
theorem isClosedEmbedding_toGHSpaceConformal {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (Γ : Lattice2D) (Λ : B → ConformalFactor Γ)
    (hc : Continuous (fun b => toGHSpaceConformal Γ (Λ b)))
    (hsep : ∀ a b, dist (toGHSpaceConformal Γ (Λ a)) (toGHSpaceConformal Γ (Λ b)) = 0 → a = b) :
    IsClosedEmbedding (fun b => toGHSpaceConformal Γ (Λ b)) :=
  hc.isClosedEmbedding (fun a b h => hsep a b (dist_eq_zero.mpr h))

/-- Myers--Steenrod converts metric-space isometry into the separation hypothesis used by
the three finite-parameter embedding statements in the paper. -/
theorem isClosedEmbedding_toGHSpaceConformal_of_MyersSteenrod {B : Type*}
    [TopologicalSpace B] [CompactSpace B] (Γ : Lattice2D) (hMS : MyersSteenrodTorus Γ)
    (Λ : B → ConformalFactor Γ) (hsmooth : ∀ b, ContDiff ℝ 2 (Λ b).toFun)
    (hc : Continuous (fun b => toGHSpaceConformal Γ (Λ b)))
    (hsep : ∀ a b, Nonempty (C1RiemannianIsometry Γ (Λ a).toFun (Λ b).toFun) → a = b) :
    IsClosedEmbedding (fun b => toGHSpaceConformal Γ (Λ b)) := by
  apply isClosedEmbedding_toGHSpaceConformal Γ Λ hc
  intro a b hab
  apply hsep a b
  apply hMS (Λ a) (Λ b) (hsmooth a) (hsmooth b)
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (dist_eq_zero.mp hab)

end
end BKFTorus.Proofs
