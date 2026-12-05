module

/-
BKFTorus/Defs/TorusMetric.lean — compact Riemannian path-length metric space `(ℝ²/Γ, d_Λ)`
and Gromov--Hausdorff representation `toGHSpaceConformal`.
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace BKFTorus

open Set MeasureTheory

/-! ### 1. Basic coordinate inversion and uniform bounds for `Γ`-periodic functions -/

/-- Inverse of `Γ.coordMap : (Fin 2 → ℝ) → ℂ`, expressing `z` in the basis `(Γ.e1, Γ.e2)`. -/
noncomputable def Lattice2D.coordInv (Γ : Lattice2D) (z : ℂ) : Fin 2 → ℝ :=
  ![(z.re * Γ.e2.im - z.im * Γ.e2.re) / Γ.det,
    (Γ.e1.re * z.im - Γ.e1.im * z.re) / Γ.det]

lemma Lattice2D.coordMap_coordInv (Γ : Lattice2D) (z : ℂ) :
    Γ.coordMap (Γ.coordInv z) = z := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  apply Complex.ext
  · simp [coordMap, coordInv, Complex.real_smul]
    have hdet : Γ.det = Γ.e1.re * Γ.e2.im - Γ.e1.im * Γ.e2.re := rfl
    field_simp [hd]
    rw [hdet]; ring
  · simp [coordMap, coordInv, Complex.real_smul]
    have hdet : Γ.det = Γ.e1.re * Γ.e2.im - Γ.e1.im * Γ.e2.re := rfl
    field_simp [hd]
    rw [hdet]; ring

lemma Lattice2D.coordInv_coordMap (Γ : Lattice2D) (t : Fin 2 → ℝ) :
    Γ.coordInv (Γ.coordMap t) = t := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  have hdet : Γ.det = Γ.e1.re * Γ.e2.im - Γ.e1.im * Γ.e2.re := rfl
  ext i
  fin_cases i
  · simp [coordMap, coordInv, Complex.real_smul]
    field_simp [hd]
    rw [hdet]; ring
  · simp [coordMap, coordInv, Complex.real_smul]
    field_simp [hd]
    rw [hdet]; ring

lemma Lattice2D.continuous_coordMap (Γ : Lattice2D) : Continuous Γ.coordMap := by
  unfold coordMap
  fun_prop

lemma Lattice2D.continuous_coordInv (Γ : Lattice2D) : Continuous Γ.coordInv := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [coordInv] <;> fun_prop

lemma Lattice2D.coordMap_lipschitz (Γ : Lattice2D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : Fin 2 → ℝ, ‖Γ.coordMap t - Γ.coordMap s‖ ≤ C * dist t s := by
  refine ⟨‖Γ.e1‖ + ‖Γ.e2‖, by positivity, fun t s => ?_⟩
  have hdiff : Γ.coordMap t - Γ.coordMap s =
      (t 0 - s 0) • Γ.e1 + (t 1 - s 1) • Γ.e2 := by
    simp [coordMap, sub_smul]
    abel
  rw [hdiff]
  calc
    ‖(t 0 - s 0) • Γ.e1 + (t 1 - s 1) • Γ.e2‖
        ≤ ‖(t 0 - s 0) • Γ.e1‖ + ‖(t 1 - s 1) • Γ.e2‖ := norm_add_le _ _
    _ = |t 0 - s 0| * ‖Γ.e1‖ + |t 1 - s 1| * ‖Γ.e2‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ dist t s * ‖Γ.e1‖ + dist t s * ‖Γ.e2‖ := by
        have h0 : |t 0 - s 0| ≤ dist t s := by
          simpa [Real.dist_eq] using dist_le_pi_dist t s 0
        have h1 : |t 1 - s 1| ≤ dist t s := by
          simpa [Real.dist_eq] using dist_le_pi_dist t s 1
        gcongr
    _ = (‖Γ.e1‖ + ‖Γ.e2‖) * dist t s := by ring

lemma Lattice2D.exists_unit_shift (Γ : Lattice2D) (z : ℂ) :
    ∃ t : Fin 2 → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ m n : ℤ, z = Γ.coordMap t + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := by
  let u := Γ.coordInv z
  let m : ℤ := ⌊u 0⌋
  let n : ℤ := ⌊u 1⌋
  let t : Fin 2 → ℝ := ![u 0 - m, u 1 - n]
  refine ⟨t, ?_, m, n, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (Int.fract_lt_one _)⟩
    · exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (Int.fract_lt_one _)⟩
  · have hsum : Γ.coordMap t + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 = Γ.coordMap u := by
      simp [coordMap, t, sub_smul]
      abel
    rw [hsum, Γ.coordMap_coordInv]

lemma ConformalFactor.exists_pos_bounds {Γ : Lattice2D} (Λ : ConformalFactor Γ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ z : ℂ, m ≤ Λ z ∧ Λ z ≤ M := by
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hKne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hcont : ContinuousOn (fun t => Λ (Γ.coordMap t)) K :=
    (Λ.continuous.comp Γ.continuous_coordMap).continuousOn
  obtain ⟨tmin, htmin, hmin⟩ := hK.exists_isMinOn hKne hcont
  obtain ⟨tmax, htmax, hmax⟩ := hK.exists_isMaxOn hKne hcont
  refine ⟨Λ (Γ.coordMap tmin), Λ (Γ.coordMap tmax), Λ.pos _, fun z => ?_⟩
  obtain ⟨t, ht, m, n, hz⟩ := Γ.exists_unit_shift z
  have hper : Λ z = Λ (Γ.coordMap t) := by
    rw [hz]
    exact Λ.periodic (Γ.coordMap t) m n
  rw [hper]
  exact ⟨hmin (fun i _ => ht i), hmax (fun i _ => ht i)⟩

/-- Discreteness of `Γ`: every coset `z + Γ` not containing `0` is bounded away from `0`. -/
lemma Lattice2D.exists_pos_norm_coset (Γ : Lattice2D) {z : ℂ} (hz : ¬ Γ.mem z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, (w : Γ.Torus) = (z : Γ.Torus) → δ ≤ ‖w‖ := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  let A : ℝ := (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) / |Γ.det|
  have hApos : 0 < A := by
    apply div_pos _ (abs_pos.mpr hd)
    by_contra hle
    push Not at hle
    have h1 : Γ.e1.re = 0 := by
      have : |Γ.e1.re| ≤ 0 := by linarith [abs_nonneg Γ.e1.im, abs_nonneg Γ.e2.re, abs_nonneg Γ.e2.im]
      exact abs_nonpos_iff.mp this
    have h2 : Γ.e1.im = 0 := by
      have : |Γ.e1.im| ≤ 0 := by linarith [abs_nonneg Γ.e1.re, abs_nonneg Γ.e2.re, abs_nonneg Γ.e2.im]
      exact abs_nonpos_iff.mp this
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
        calc
          |w.re * Γ.e2.im - w.im * Γ.e2.re|
              ≤ |w.re * Γ.e2.im| + |w.im * Γ.e2.re| := abs_sub _ _
          _ = |w.re| * |Γ.e2.im| + |w.im| * |Γ.e2.re| := by simp [abs_mul]
          _ ≤ ‖w‖ * |Γ.e2.im| + ‖w‖ * |Γ.e2.re| := by gcongr
          _ ≤ (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
              nlinarith [abs_nonneg Γ.e1.re, abs_nonneg Γ.e1.im, norm_nonneg w]
      calc
        |w.re * Γ.e2.im - w.im * Γ.e2.re| / |Γ.det|
            ≤ ((|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖) / |Γ.det| := by gcongr
        _ = A * ‖w‖ := by ring
    · change |(Γ.e1.re * w.im - Γ.e1.im * w.re) / Γ.det| ≤ A * ‖w‖
      rw [abs_div]
      have hnum : |Γ.e1.re * w.im - Γ.e1.im * w.re| ≤
          (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
        calc
          |Γ.e1.re * w.im - Γ.e1.im * w.re|
              ≤ |Γ.e1.re * w.im| + |Γ.e1.im * w.re| := abs_sub _ _
          _ = |Γ.e1.re| * |w.im| + |Γ.e1.im| * |w.re| := by simp [abs_mul]
          _ ≤ |Γ.e1.re| * ‖w‖ + |Γ.e1.im| * ‖w‖ := by gcongr
          _ ≤ (|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖ := by
              nlinarith [abs_nonneg Γ.e2.re, abs_nonneg Γ.e2.im, norm_nonneg w]
      calc
        |Γ.e1.re * w.im - Γ.e1.im * w.re| / |Γ.det|
            ≤ ((|Γ.e1.re| + |Γ.e1.im| + |Γ.e2.re| + |Γ.e2.im|) * ‖w‖) / |Γ.det| := by gcongr
        _ = A * ‖w‖ := by ring
  let u := Γ.coordInv z
  have hnotint : (∀ m : ℤ, u 0 ≠ m) ∨ (∀ n : ℤ, u 1 ≠ n) := by
    by_contra h
    push Not at h
    rcases h with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    apply hz
    refine ⟨m, n, ?_⟩
    have := Γ.coordMap_coordInv z
    rw [← this]
    simp [Lattice2D.coordMap, u, hm, hn]
  have exists_dist_int : ∀ r : ℝ, (∀ k : ℤ, r ≠ k) → ∃ c > 0, ∀ k : ℤ, c ≤ |r - k| := by
    intro r hr
    let d1 := r - (⌊r⌋ : ℝ)
    let d2 := (⌊r⌋ : ℝ) + 1 - r
    have hd1 : 0 < d1 := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le r)) (Ne.symm (sub_ne_zero.mpr (hr ⌊r⌋)))
    have hd2 : 0 < d2 := sub_pos.mpr (Int.lt_floor_add_one r)
    refine ⟨min d1 d2, lt_min hd1 hd2, fun k => ?_⟩
    by_cases hk : k ≤ ⌊r⌋
    · have hk' : (k : ℝ) ≤ (⌊r⌋ : ℝ) := Int.cast_le.mpr hk
      have hsub : d1 ≤ r - k := by
        show r - (⌊r⌋ : ℝ) ≤ r - (k : ℝ)
        linarith
      calc
        min d1 d2 ≤ d1 := min_le_left _ _
        _ ≤ r - k := hsub
        _ ≤ |r - k| := le_abs_self _
    · have hk' : ⌊r⌋ + 1 ≤ k := by omega
      have hk'' : (⌊r⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk'
      have hsub : d2 ≤ (k : ℝ) - r := by
        show (⌊r⌋ : ℝ) + 1 - r ≤ (k : ℝ) - r
        linarith
      calc
        min d1 d2 ≤ d2 := min_le_right _ _
        _ ≤ (k : ℝ) - r := hsub
        _ ≤ |(k : ℝ) - r| := le_abs_self _
        _ = |r - k| := abs_sub_comm _ _
  have hex : ∃ c > 0, ∃ i : Fin 2, ∀ k : ℤ, c ≤ |u i - k| := by
    rcases hnotint with h0 | h1
    · obtain ⟨c, hc, h⟩ := exists_dist_int (u 0) h0
      exact ⟨c, hc, 0, h⟩
    · obtain ⟨c, hc, h⟩ := exists_dist_int (u 1) h1
      exact ⟨c, hc, 1, h⟩
  obtain ⟨c, hc, i, hci⟩ := hex
  refine ⟨c / A, div_pos hc hApos, fun w hw => ?_⟩
  have hmem : Γ.mem (z - w) := by
    have hq : (-w + z : ℂ) ∈ Γ.addSubgroup := QuotientAddGroup.eq.mp hw
    have heq : z - w = -w + z := by abel
    rw [heq]
    exact hq
  rcases hmem with ⟨m, n, hmn⟩
  have hw_eq : w = z - ((m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) := by
    rw [← hmn]; abel
  have hinv_w : Γ.coordInv w = ![u 0 - m, u 1 - n] := by
    have h1 : Γ.coordMap ![u 0 - m, u 1 - n] = w := by
      rw [hw_eq, ← Γ.coordMap_coordInv z]
      simp [Lattice2D.coordMap, u, sub_smul]
      abel
    rw [← h1, Γ.coordInv_coordMap]
  have hle : c ≤ |Γ.coordInv w i| := by
    fin_cases i
    · simpa [hinv_w] using hci m
    · simpa [hinv_w] using hci n
  have hA : c ≤ A * ‖w‖ := le_trans hle (hcoord_le w i)
  exact (div_le_iff₀' hApos).mpr hA

/-! ### 2. Smooth reparametrization and path-length properties -/

/-- Smooth monotone reparametrization `ψ(t) = 3t² - 2t³` with `ψ(0) = 0, ψ(1) = 1, ψ'(0) = ψ'(1) = 0`. -/
def smoothStep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

lemma hasDerivAt_smoothStep (t : ℝ) : HasDerivAt smoothStep (6 * t * (1 - t)) t := by
  unfold smoothStep
  have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * t ^ (3 - 1))) t :=
    (hasDerivAt_pow 3 t).const_mul 2
  convert h1.sub h2 using 1
  ring

lemma contDiff_smoothStep : ContDiff ℝ 1 smoothStep := by
  unfold smoothStep
  fun_prop

lemma smoothStep_zero : smoothStep 0 = 0 := by norm_num [smoothStep]
lemma smoothStep_one : smoothStep 1 = 1 := by norm_num [smoothStep]

lemma smoothStep_deriv_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 6 * t * (1 - t) := by
  nlinarith [ht.1, ht.2]

lemma smoothStep_mapsTo : Set.MapsTo smoothStep (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  constructor <;> unfold smoothStep <;> nlinarith [ht.1, ht.2, sq_nonneg t, sq_nonneg (1 - t)]

lemma conformalPathLength_nonneg {Γ : Lattice2D} (Λ : ConformalFactor Γ) (γ : ℝ → ℂ) :
    0 ≤ conformalPathLength Λ γ := by
  unfold conformalPathLength
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  positivity

lemma conformalPathLength_const {Γ : Lattice2D} (Λ : ConformalFactor Γ) (z : ℂ) :
    conformalPathLength Λ (fun _ => z) = 0 := by
  simp [conformalPathLength]

lemma conformalPathLength_reverse {Γ : Lattice2D} (Λ : ConformalFactor Γ) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) :
    conformalPathLength Λ (fun t => γ (1 - t)) = conformalPathLength Λ γ := by
  unfold conformalPathLength
  have hderiv : ∀ t : ℝ, deriv (fun s => γ (1 - s)) t = -deriv γ (1 - t) := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have := (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using this
    have h2 : HasDerivAt γ (deriv γ (1 - t)) (1 - t) :=
      (hγ.differentiable (by norm_num) (1 - t)).hasDerivAt
    simpa [Function.comp_def] using (h2.scomp t h1).deriv
  simp_rw [hderiv, norm_neg]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun s => Real.sqrt (Λ (γ s)) * ‖deriv γ s‖) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

lemma conformalPathLength_shift {Γ : Lattice2D} (Λ : ConformalFactor Γ) (γ : ℝ → ℂ)
    (m n : ℤ) :
    conformalPathLength Λ (fun t => γ t + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) =
    conformalPathLength Λ γ := by
  unfold conformalPathLength
  have hper : ∀ t, Λ (γ t + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) = Λ (γ t) :=
    fun t => Λ.periodic (γ t) m n
  have hder : ∀ t, deriv (fun s => γ s + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) t = deriv γ t := by
    intro t
    have heq : (fun s => γ s + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) =
        fun s => γ s + ((m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) := by
      ext s; abel
    rw [heq, deriv_add_const]
  simp_rw [hper, hder]

lemma conformalPathLength_comp_smoothStep {Γ : Lattice2D} (Λ : ConformalFactor Γ) (γ : ℝ → ℂ)
    (hγ : ContDiff ℝ 1 γ) :
    conformalPathLength Λ (fun t => γ (smoothStep t)) = conformalPathLength Λ γ := by
  unfold conformalPathLength
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv (fun s => γ (smoothStep s)) t‖ = ‖deriv γ (smoothStep t)‖ * (6 * t * (1 - t)) := by
    intro t ht
    have h1 := hasDerivAt_smoothStep t
    have h2 : HasDerivAt γ (deriv γ (smoothStep t)) (smoothStep t) :=
      (hγ.differentiable (by norm_num) (smoothStep t)).hasDerivAt
    have hc : deriv (fun s => γ (smoothStep s)) t = (6 * t * (1 - t)) • deriv γ (smoothStep t) := by
      simpa [Function.comp_def] using (h2.scomp t h1).deriv
    rw [hc, norm_smul, Real.norm_of_nonneg (smoothStep_deriv_nonneg ht), mul_comm]
  have hcongr : ∫ t in (0 : ℝ)..1, Real.sqrt (Λ (γ (smoothStep t))) *
        ‖deriv (fun s => γ (smoothStep s)) t‖ =
      ∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) *
        (Real.sqrt (Λ (γ (smoothStep t))) * ‖deriv γ (smoothStep t)‖) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [hderiv t ht]
    ring
  rw [hcongr]
  have hcont_f : Continuous (fun s => Real.sqrt (Λ (γ s)) * ‖deriv γ s‖) := by
    have h1 : Continuous (fun s => Real.sqrt (Λ (γ s))) :=
      Real.continuous_sqrt.comp (Λ.continuous.comp hγ.continuous)
    have h2 : Continuous (fun s => ‖deriv γ s‖) :=
      continuous_norm.comp (hγ.continuous_deriv le_rfl)
    exact h1.mul h2
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := smoothStep) (f' := fun t => 6 * t * (1 - t))
    (g := fun s => Real.sqrt (Λ (γ s)) * ‖deriv γ s‖)
    (a := (0 : ℝ)) (b := 1)
    (fun t _ => hasDerivAt_smoothStep t)
    (by fun_prop)
    hcont_f.continuousOn
  simpa [smoothStep_zero, smoothStep_one, mul_comm] using hsub

/-- Smoothly concatenated `C¹` curve of `γ₁` and `γ₂` (assuming `γ₁ 1 = γ₂ 0`). -/
noncomputable def concatSmooth (γ₁ γ₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ (1 / 2 : ℝ) then γ₁ (smoothStep (2 * t)) else γ₂ (smoothStep (2 * t - 1))

lemma hasDerivAt_concatSmooth {γ₁ γ₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂)
    (hjoin : γ₁ 1 = γ₂ 0) (t : ℝ) :
    HasDerivAt (concatSmooth γ₁ γ₂)
      (if t ≤ (1 / 2 : ℝ)
        then (2 * (6 * (2 * t) * (1 - 2 * t))) • deriv γ₁ (smoothStep (2 * t))
        else (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) • deriv γ₂ (smoothStep (2 * t - 1))) t := by
  have hL : ∀ s : ℝ, HasDerivAt (fun x => γ₁ (smoothStep (2 * x)))
      ((2 * (6 * (2 * s) * (1 - 2 * s))) • deriv γ₁ (smoothStep (2 * s))) s := by
    intro s
    have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have hb : HasDerivAt smoothStep (6 * (2 * s) * (1 - 2 * s)) (2 * s) :=
      hasDerivAt_smoothStep (2 * s)
    have hc : HasDerivAt γ₁ (deriv γ₁ (smoothStep (2 * s))) (smoothStep (2 * s)) :=
      (h₁.differentiable (by norm_num) _).hasDerivAt
    have := hc.scomp s (hb.comp s ha)
    simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using this
  have hR : ∀ s : ℝ, HasDerivAt (fun x => γ₂ (smoothStep (2 * x - 1)))
      ((2 * (6 * (2 * s - 1) * (1 - (2 * s - 1)))) • deriv γ₂ (smoothStep (2 * s - 1))) s := by
    intro s
    have ha : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hb : HasDerivAt smoothStep (6 * (2 * s - 1) * (1 - (2 * s - 1))) (2 * s - 1) :=
      hasDerivAt_smoothStep (2 * s - 1)
    have hc : HasDerivAt γ₂ (deriv γ₂ (smoothStep (2 * s - 1))) (smoothStep (2 * s - 1)) :=
      (h₂.differentiable (by norm_num) _).hasDerivAt
    have := hc.scomp s (hb.comp s ha)
    simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using this
  rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
  · simp only [le_of_lt hlt, ↓reduceIte]
    refine (hL t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs
    exact ite_eq_left (le_of_lt hs)
  · simp only [le_rfl, ↓reduceIte]
    have hzeroL : (2 * (6 * (2 * (1 / 2 : ℝ)) * (1 - 2 * (1 / 2 : ℝ)))) •
        deriv γ₁ (smoothStep (2 * (1 / 2 : ℝ))) = 0 := by norm_num
    have hzeroR : (2 * (6 * (2 * (1 / 2 : ℝ) - 1) * (1 - (2 * (1 / 2 : ℝ) - 1)))) •
        deriv γ₂ (smoothStep (2 * (1 / 2 : ℝ) - 1)) = 0 := by norm_num
    rw [hzeroL]
    have hleft : HasDerivWithinAt (concatSmooth γ₁ γ₂) 0 (Set.Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      have h1 := (hL (1 / 2 : ℝ)).hasDerivWithinAt (s := Set.Iic (1 / 2 : ℝ))
      rw [hzeroL] at h1
      refine h1.congr (fun s hs => ?_) (by simp [concatSmooth])
      exact ite_eq_left (Set.mem_Iic.mp hs)
    have hright : HasDerivWithinAt (concatSmooth γ₁ γ₂) 0 (Set.Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      have h2 := (hR (1 / 2 : ℝ)).hasDerivWithinAt (s := Set.Ici (1 / 2 : ℝ))
      rw [hzeroR] at h2
      refine h2.congr (fun s hs => ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hgt
        · simp [concatSmooth, smoothStep_one, smoothStep_zero, hjoin]
        · exact ite_eq_right (not_le.mpr hgt)
      · simp [concatSmooth, smoothStep_one, smoothStep_zero, hjoin]
    exact hleft.union hright |> fun h => by
      simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using h
  · simp only [not_le.mpr hgt, ↓reduceIte]
    refine (hR t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with s hs
    exact ite_eq_right (not_le.mpr hs)

lemma contDiff_concatSmooth {γ₁ γ₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂)
    (hjoin : γ₁ 1 = γ₂ 0) :
    ContDiff ℝ 1 (concatSmooth γ₁ γ₂) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_concatSmooth h₁ h₂ hjoin t).differentiableAt, ?_⟩
  have hder : deriv (concatSmooth γ₁ γ₂) = fun t =>
      if t ≤ (1 / 2 : ℝ)
        then (2 * (6 * (2 * t) * (1 - 2 * t))) • deriv γ₁ (smoothStep (2 * t))
        else (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) • deriv γ₂ (smoothStep (2 * t - 1)) := by
    ext t; exact (hasDerivAt_concatSmooth h₁ h₂ hjoin t).deriv
  rw [hder]
  have hc1 : Continuous (fun t : ℝ => (2 * (6 * (2 * t) * (1 - 2 * t))) • deriv γ₁ (smoothStep (2 * t))) := by
    have h1' := h₁.continuous_deriv le_rfl
    have hs := contDiff_smoothStep.continuous
    fun_prop
  have hc2 : Continuous (fun t : ℝ => (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) • deriv γ₂ (smoothStep (2 * t - 1))) := by
    have h2' := h₂.continuous_deriv le_rfl
    have hs := contDiff_smoothStep.continuous
    fun_prop
  exact Continuous.if_le hc1 hc2 continuous_id continuous_const (fun t ht => by
    subst ht; norm_num)

lemma conformalPathLength_concatSmooth {Γ : Lattice2D} (Λ : ConformalFactor Γ)
    {γ₁ γ₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    conformalPathLength Λ (concatSmooth γ₁ γ₂) =
      conformalPathLength Λ γ₁ + conformalPathLength Λ γ₂ := by
  have hc := contDiff_concatSmooth h₁ h₂ hjoin
  have hcont : Continuous (fun t => Real.sqrt (Λ (concatSmooth γ₁ γ₂ t)) * ‖deriv (concatSmooth γ₁ γ₂) t‖) :=
    (Real.continuous_sqrt.comp (Λ.continuous.comp hc.continuous)).mul
      (continuous_norm.comp (hc.continuous_deriv le_rfl))
  unfold conformalPathLength
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (1 / 2 : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  congr 1
  · have hleft : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        Real.sqrt (Λ (concatSmooth γ₁ γ₂ t)) * ‖deriv (concatSmooth γ₁ γ₂) t‖ =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (2 : ℝ) * (Real.sqrt (Λ (γ₁ (smoothStep (2 * t)))) * ‖deriv (fun s => γ₁ (smoothStep s)) (2 * t)‖) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hdt := (hasDerivAt_concatSmooth h₁ h₂ hjoin t).deriv
      have hds : deriv (fun s => γ₁ (smoothStep s)) (2 * t) =
          (6 * (2 * t) * (1 - 2 * t)) • deriv γ₁ (smoothStep (2 * t)) := by
        have h1' := hasDerivAt_smoothStep (2 * t)
        have h2' : HasDerivAt γ₁ (deriv γ₁ (smoothStep (2 * t))) (smoothStep (2 * t)) :=
          (h₁.differentiable (by norm_num) _).hasDerivAt
        simpa [Function.comp_def] using (h2'.scomp (2 * t) h1').deriv
      simp only [concatSmooth, ht.2, ↓reduceIte] at hdt ⊢
      rw [hdt, hds, norm_smul, norm_smul, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2]),
          Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
      ring
    rw [hleft]
    have hsc := intervalIntegral.integral_comp_mul_left
      (fun u => Real.sqrt (Λ (γ₁ (smoothStep u))) * ‖deriv (fun s => γ₁ (smoothStep s)) u‖)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (2 : ℝ)) (by norm_num)
    have hsmul : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (2 : ℝ) * (Real.sqrt (Λ (γ₁ (smoothStep (2 * t)))) * ‖deriv (fun s => γ₁ (smoothStep s)) (2 * t)‖) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (Λ (γ₁ (smoothStep u))) * ‖deriv (fun s => γ₁ (smoothStep s)) u‖ := by
      rw [intervalIntegral.integral_const_mul, hsc]
      simp only [smul_eq_mul, mul_zero]
      norm_num
      ring
    rw [hsmul]
    exact conformalPathLength_comp_smoothStep Λ γ₁ h₁
  · have hright : ∫ t in (1 / 2 : ℝ)..1,
        Real.sqrt (Λ (concatSmooth γ₁ γ₂ t)) * ‖deriv (concatSmooth γ₁ γ₂) t‖ =
      ∫ t in (1 / 2 : ℝ)..1,
        (2 : ℝ) * (Real.sqrt (Λ (γ₂ (smoothStep (2 * t - 1)))) * ‖deriv (fun s => γ₂ (smoothStep s)) (2 * t - 1)‖) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ (1 / 2 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t htne ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have hgt : (1 / 2 : ℝ) < t := ht.1
      have hdt := (hasDerivAt_concatSmooth h₁ h₂ hjoin t).deriv
      have hds : deriv (fun s => γ₂ (smoothStep s)) (2 * t - 1) =
          (6 * (2 * t - 1) * (1 - (2 * t - 1))) • deriv γ₂ (smoothStep (2 * t - 1)) := by
        have h1' := hasDerivAt_smoothStep (2 * t - 1)
        have h2' : HasDerivAt γ₂ (deriv γ₂ (smoothStep (2 * t - 1))) (smoothStep (2 * t - 1)) :=
          (h₂.differentiable (by norm_num) _).hasDerivAt
        simpa [Function.comp_def] using (h2'.scomp (2 * t - 1) h1').deriv
      simp only [concatSmooth, not_le.mpr hgt, ↓reduceIte] at hdt ⊢
      rw [hdt, hds, norm_smul, norm_smul,
          Real.norm_of_nonneg (by nlinarith [ht.1, ht.2]),
          Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
      ring
    rw [hright]
    have hsc := intervalIntegral.integral_comp_mul_sub
      (fun u => Real.sqrt (Λ (γ₂ (smoothStep u))) * ‖deriv (fun s => γ₂ (smoothStep s)) u‖)
      (a := (1 / 2 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := (1 : ℝ)) (by norm_num)
    have hsmul : ∫ t in (1 / 2 : ℝ)..1,
        (2 : ℝ) * (Real.sqrt (Λ (γ₂ (smoothStep (2 * t - 1)))) * ‖deriv (fun s => γ₂ (smoothStep s)) (2 * t - 1)‖) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (Λ (γ₂ (smoothStep u))) * ‖deriv (fun s => γ₂ (smoothStep s)) u‖ := by
      rw [intervalIntegral.integral_const_mul, hsc]
      simp only [smul_eq_mul]
      norm_num
      ring
    rw [hsmul]
    exact conformalPathLength_comp_smoothStep Λ γ₂ h₂

/-! ### 3. The compact metric space `TorusMetricSpace Γ Λ` and `toGHSpaceConformal` -/

/-- Wrapper type equipping the quotient torus `ℂ/Γ` with the Riemannian path-length metric `d_Λ`. -/
structure TorusMetricSpace (Γ : Lattice2D) (Λ : ConformalFactor Γ) where
  val : Γ.Torus

lemma riemannianDist_nonempty {Γ : Lattice2D} (Λ : ConformalFactor Γ) (x y : Γ.Torus) :
    {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧
      (γ 0 : Γ.Torus) = x ∧ (γ 1 : Γ.Torus) = y ∧ L = conformalPathLength Λ γ}.Nonempty := by
  obtain ⟨z₁, rfl⟩ := Quotient.exists_rep x
  obtain ⟨z₂, rfl⟩ := Quotient.exists_rep y
  refine ⟨conformalPathLength Λ (fun t => (1 - t) • z₁ + t • z₂),
    fun t => (1 - t) • z₁ + t • z₂, by fun_prop, ?_, ?_, rfl⟩
  · simp
  · simp

lemma riemannianDist_bddBelow {Γ : Lattice2D} (Λ : ConformalFactor Γ) (x y : Γ.Torus) :
    BddBelow {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧
      (γ 0 : Γ.Torus) = x ∧ (γ 1 : Γ.Torus) = y ∧ L = conformalPathLength Λ γ} := by
  refine ⟨0, ?_⟩
  rintro L ⟨γ, _, _, _, rfl⟩
  exact conformalPathLength_nonneg Λ γ

lemma riemannianDist_self {Γ : Lattice2D} (Λ : ConformalFactor Γ) (x : Γ.Torus) :
    riemannianDist Γ Λ x x = 0 := by
  apply le_antisymm
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    calc
      riemannianDist Γ Λ z z ≤ conformalPathLength Λ (fun _ => z) :=
        csInf_le (riemannianDist_bddBelow Λ z z) ⟨fun _ => z, contDiff_const, rfl, rfl, rfl⟩
      _ = 0 := conformalPathLength_const Λ z
  · exact le_csInf (riemannianDist_nonempty Λ x x) (by rintro L ⟨γ, _, _, _, rfl⟩; exact conformalPathLength_nonneg Λ γ)

lemma riemannianDist_comm {Γ : Lattice2D} (Λ : ConformalFactor Γ) (x y : Γ.Torus) :
    riemannianDist Γ Λ x y = riemannianDist Γ Λ y x := by
  have hle : ∀ a b : Γ.Torus, riemannianDist Γ Λ a b ≤ riemannianDist Γ Λ b a := by
    intro a b
    apply le_csInf (riemannianDist_nonempty Λ b a)
    rintro L ⟨γ, hγ, h0, h1, rfl⟩
    have hrev : ContDiff ℝ 1 (fun t => γ (1 - t)) := hγ.comp (by fun_prop)
    have hlen := conformalPathLength_reverse Λ γ hγ
    calc
      riemannianDist Γ Λ a b ≤ conformalPathLength Λ (fun t => γ (1 - t)) :=
        csInf_le (riemannianDist_bddBelow Λ a b)
          ⟨fun t => γ (1 - t), hrev, by simpa using h1, by simpa using h0, rfl⟩
      _ = conformalPathLength Λ γ := hlen
  exact le_antisymm (hle x y) (hle y x)

lemma riemannianDist_triangle {Γ : Lattice2D} (Λ : ConformalFactor Γ) (x y z : Γ.Torus) :
    riemannianDist Γ Λ x z ≤ riemannianDist Γ Λ x y + riemannianDist Γ Λ y z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L₁, ⟨γ₁, hγ₁, h₁0, h₁1, rfl⟩, hL₁⟩ :=
    exists_lt_of_csInf_lt (riemannianDist_nonempty Λ x y) (by linarith : riemannianDist Γ Λ x y < riemannianDist Γ Λ x y + ε / 2)
  obtain ⟨L₂, ⟨γ₂, hγ₂, h₂0, h₂1, rfl⟩, hL₂⟩ :=
    exists_lt_of_csInf_lt (riemannianDist_nonempty Λ y z) (by linarith : riemannianDist Γ Λ y z < riemannianDist Γ Λ y z + ε / 2)
  have hmem : Γ.mem (γ₁ 1 - γ₂ 0) := by
    have hq : (-(γ₂ 0) + γ₁ 1 : ℂ) ∈ Γ.addSubgroup := QuotientAddGroup.eq.mp (h₂0.trans h₁1.symm)
    have heq : γ₁ 1 - γ₂ 0 = -(γ₂ 0) + γ₁ 1 := by abel
    rw [heq]; exact hq
  rcases hmem with ⟨m, n, hmn⟩
  let γ₂' : ℝ → ℂ := fun t => γ₂ t + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2
  have hγ₂' : ContDiff ℝ 1 γ₂' := hγ₂.add contDiff_const |>.add contDiff_const
  have hjoin : γ₁ 1 = γ₂' 0 := by
    change γ₁ 1 = γ₂ 0 + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2
    have hsub : γ₁ 1 - γ₂ 0 = (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2 := hmn
    linear_combination hsub
  have h1_end : (γ₂' 1 : Γ.Torus) = z := by
    rw [← h₂1]
    apply QuotientAddGroup.eq.mpr
    show -(γ₂' 1) + γ₂ 1 ∈ Γ.addSubgroup
    have heq : -(γ₂' 1) + γ₂ 1 = ((-m : ℤ) : ℝ) • Γ.e1 + ((-n : ℤ) : ℝ) • Γ.e2 := by
      dsimp [γ₂']
      push_cast
      simp
      abel
    rw [heq]
    exact ⟨-m, -n, rfl⟩
  let γ := concatSmooth γ₁ γ₂'
  have hγ : ContDiff ℝ 1 γ := contDiff_concatSmooth hγ₁ hγ₂' hjoin
  have h0 : (γ 0 : Γ.Torus) = x := by
    have hle0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hval : γ 0 = γ₁ 0 := by
      change (if (0 : ℝ) ≤ 1 / 2 then γ₁ (smoothStep (2 * 0)) else _) = γ₁ 0
      rw [ite_eq_left hle0]
      norm_num [smoothStep_zero]
    rw [hval]; exact h₁0
  have h1 : (γ 1 : Γ.Torus) = z := by
    have hnotle1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have hval : γ 1 = γ₂' 1 := by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else γ₂' (smoothStep (2 * 1 - 1))) = γ₂' 1
      rw [ite_eq_right hnotle1]
      norm_num [smoothStep_one]
    rw [hval]; exact h1_end
  have hlen : conformalPathLength Λ γ = conformalPathLength Λ γ₁ + conformalPathLength Λ γ₂ := by
    rw [conformalPathLength_concatSmooth Λ hγ₁ hγ₂' hjoin, conformalPathLength_shift Λ γ₂ m n]
  have hle : riemannianDist Γ Λ x z ≤ conformalPathLength Λ γ :=
    csInf_le (riemannianDist_bddBelow Λ x z) ⟨γ, hγ, h0, h1, rfl⟩
  linarith

lemma riemannianDist_eq_zero {Γ : Lattice2D} (Λ : ConformalFactor Γ) {x y : Γ.Torus}
    (h : riemannianDist Γ Λ x y = 0) : x = y := by
  by_contra hne
  obtain ⟨z₁, rfl⟩ := Quotient.exists_rep x
  obtain ⟨z₂, rfl⟩ := Quotient.exists_rep y
  have hnotmem : ¬ Γ.mem (z₂ - z₁) := by
    intro hmem
    apply hne
    apply QuotientAddGroup.eq.mpr
    have heq : -z₁ + z₂ = z₂ - z₁ := by abel
    rw [heq]; exact hmem
  obtain ⟨δ, hδ, hcoset⟩ := Γ.exists_pos_norm_coset hnotmem
  obtain ⟨m, M, hm, hbounds⟩ := Λ.exists_pos_bounds
  have hlb : Real.sqrt m * δ ≤ riemannianDist Γ Λ z₁ z₂ := by
    apply le_csInf (riemannianDist_nonempty Λ z₁ z₂)
    rintro L ⟨γ, hγ, h0, h1, rfl⟩
    have hdiff_q : ((γ 1 - γ 0 : ℂ) : Γ.Torus) = ((z₂ - z₁ : ℂ) : Γ.Torus) := by
      have : (γ 1 : Γ.Torus) - (γ 0 : Γ.Torus) = (z₂ : Γ.Torus) - (z₁ : Γ.Torus) := by rw [h0, h1]
      simpa using this
    have hnorm : δ ≤ ‖γ 1 - γ 0‖ := hcoset (γ 1 - γ 0) hdiff_q
    have hftc : ∫ t in (0 : ℝ)..1, deriv γ t = γ 1 - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hγ.differentiable (by norm_num) t).hasDerivAt)
        ((hγ.continuous_deriv le_rfl).intervalIntegrable 0 1)
    have hnorm_int : ‖γ 1 - γ 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hlen_ge : Real.sqrt m * ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ ≤ conformalPathLength Λ γ := by
      rw [← intervalIntegral.integral_const_mul]
      unfold conformalPathLength
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (continuous_const.mul (continuous_norm.comp (hγ.continuous_deriv le_rfl))).intervalIntegrable 0 1
      · exact ((Real.continuous_sqrt.comp (Λ.continuous.comp hγ.continuous)).mul
          (continuous_norm.comp (hγ.continuous_deriv le_rfl))).intervalIntegrable 0 1
      · intro t _
        have hsqrt : Real.sqrt m ≤ Real.sqrt (Λ (γ t)) := Real.sqrt_le_sqrt (hbounds (γ t)).1
        exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
    calc
      Real.sqrt m * δ ≤ Real.sqrt m * ‖γ 1 - γ 0‖ := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg m)
      _ ≤ Real.sqrt m * ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := mul_le_mul_of_nonneg_left hnorm_int (Real.sqrt_nonneg m)
      _ ≤ conformalPathLength Λ γ := hlen_ge
  have hpos : 0 < Real.sqrt m * δ := mul_pos (Real.sqrt_pos.mpr hm) hδ
  linarith

noncomputable instance instMetricSpaceTorusMetricSpace (Γ : Lattice2D) (Λ : ConformalFactor Γ) :
    MetricSpace (TorusMetricSpace Γ Λ) where
  dist x y := riemannianDist Γ Λ x.val y.val
  dist_self x := riemannianDist_self Λ x.val
  dist_comm x y := riemannianDist_comm Λ x.val y.val
  dist_triangle x y z := riemannianDist_triangle Λ x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    cases x; cases y
    congr
    exact riemannianDist_eq_zero Λ h

instance instNonemptyTorusMetricSpace (Γ : Lattice2D) (Λ : ConformalFactor Γ) :
    Nonempty (TorusMetricSpace Γ Λ) :=
  ⟨⟨(0 : Γ.Torus)⟩⟩

lemma riemannianDist_le_sqrt_mul_norm {Γ : Lattice2D} (Λ : ConformalFactor Γ)
    {M : ℝ} (hM : ∀ z, Λ z ≤ M) (z₁ z₂ : ℂ) :
    riemannianDist Γ Λ z₁ z₂ ≤ Real.sqrt M * ‖z₂ - z₁‖ := by
  let γ : ℝ → ℂ := fun t => (1 - t) • z₁ + t • z₂
  have hγ : ContDiff ℝ 1 γ := by fun_prop
  have hder : ∀ t : ℝ, deriv γ t = z₂ - z₁ := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • z₁) ((-1 : ℝ) • z₁) t := by
      have := ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const z₁
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => s • z₂) ((1 : ℝ) • z₂) t := by
      simpa using (hasDerivAt_id t).smul_const z₂
    have h3 : HasDerivAt γ ((-1 : ℝ) • z₁ + (1 : ℝ) • z₂) t := h1.add h2
    rw [h3.deriv]
    simp [sub_eq_add_neg, add_comm]
  have hlen : conformalPathLength Λ γ ≤ Real.sqrt M * ‖z₂ - z₁‖ := by
    unfold conformalPathLength
    calc
      ∫ t in (0 : ℝ)..1, Real.sqrt (Λ (γ t)) * ‖deriv γ t‖
          ≤ ∫ t in (0 : ℝ)..1, Real.sqrt M * ‖z₂ - z₁‖ := by
            apply intervalIntegral.integral_mono_on zero_le_one
            · exact ((Real.continuous_sqrt.comp (Λ.continuous.comp hγ.continuous)).mul
                (continuous_norm.comp (hγ.continuous_deriv le_rfl))).intervalIntegrable 0 1
            · exact intervalIntegrable_const
            · intro t _
              rw [hder t]
              exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM (γ t))) (norm_nonneg _)
      _ = Real.sqrt M * ‖z₂ - z₁‖ := by simp
  exact le_trans (csInf_le (riemannianDist_bddBelow Λ z₁ z₂) ⟨γ, hγ, by simp [γ], by simp [γ], rfl⟩) hlen

instance instCompactSpaceTorusMetricSpace (Γ : Lattice2D) (Λ : ConformalFactor Γ) :
    CompactSpace (TorusMetricSpace Γ Λ) := by
  obtain ⟨m, M, _, hbounds⟩ := Λ.exists_pos_bounds
  obtain ⟨C, hC, hLip⟩ := Γ.coordMap_lipschitz
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let φ : (Fin 2 → ℝ) → TorusMetricSpace Γ Λ := fun t => ⟨(Γ.coordMap t : Γ.Torus)⟩
  have hcont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro t ε hε
    let L : ℝ := Real.sqrt M * C + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun s hs => ?_⟩
    have h1 : dist (φ s) (φ t) ≤ Real.sqrt M * ‖Γ.coordMap t - Γ.coordMap s‖ := by
      have := riemannianDist_le_sqrt_mul_norm Λ (fun z => (hbounds z).2) (Γ.coordMap s) (Γ.coordMap t)
      exact this
    have h2 : ‖Γ.coordMap t - Γ.coordMap s‖ ≤ C * dist s t := by
      simpa [dist_comm] using hLip t s
    calc
      dist (φ s) (φ t) ≤ Real.sqrt M * (C * dist s t) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg M))
      _ = (Real.sqrt M * C) * dist s t := by ring
      _ ≤ L * dist s t := by nlinarith [dist_nonneg (x := s) (y := t)]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hs hL
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
  have hsurj : φ '' K = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨z, hz⟩ := Quotient.exists_rep x.val
    obtain ⟨t, ht, p, q, hzt⟩ := Γ.exists_unit_shift z
    refine ⟨t, fun i _ => ht i, ?_⟩
    cases x with | mk v =>
    dsimp at hz
    subst hz
    dsimp [φ]
    congr 1
    apply QuotientAddGroup.eq.mpr
    show -(Γ.coordMap t) + z ∈ Γ.addSubgroup
    have heq : -(Γ.coordMap t) + z = (p : ℝ) • Γ.e1 + (q : ℝ) • Γ.e2 := by
      rw [hzt]; abel
    rw [heq]
    exact ⟨p, q, rfl⟩
  rw [← isCompact_univ_iff, ← hsurj]
  exact hK.image hcont

/-- The Riemannian isometry class of `(ℝ²/Γ, Λ|dz|²)` in Gromov--Hausdorff space `GHSpace`. -/
noncomputable def toGHSpaceConformal (Γ : Lattice2D) (Λ : ConformalFactor Γ) :
    GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace (TorusMetricSpace Γ Λ)

/-- Published Myers--Steenrod (1939) theorem on 2-tori (Ann. of Math. (2) 40, no. 2, 400--416,
Theorem 1, refereed): every surjective distance-preserving map between two `C²` conformal torus
metrics `(ℝ²/Γ, d_{Λ₁})` and `(ℝ²/Γ, d_{Λ₂})` is induced by a `C¹` Riemannian isometry. -/
def MyersSteenrodTorus (Γ : Lattice2D) : Prop :=
  ∀ Λ₁ Λ₂ : ConformalFactor Γ,
    ContDiff ℝ 2 Λ₁.toFun →
    ContDiff ℝ 2 Λ₂.toFun →
    Nonempty (TorusMetricSpace Γ Λ₁ ≃ᵢ TorusMetricSpace Γ Λ₂) →
    Nonempty (C1RiemannianIsometry Γ Λ₁.toFun Λ₂.toFun)

end BKFTorus
