module

/-
BKFTorus/Proofs/StripDifferenceInverse.lean — Section 3 strip Banach space `H^∞_{1/10}`,
completeness/contraction helpers, `φ₀(z) = z`, and Lemma 3.1 (`I^{(T)}` and `I_{odd}^{(T)}`).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

namespace BKFTorus

open Set Filter Topology

/-! ### 1. Basic geometry of `stripHalf` and properties of `HInftyAlpha` -/

lemma isOpen_stripHalf : IsOpen stripHalf := by
  unfold stripHalf
  exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma zero_mem_stripHalf : (0 : ℂ) ∈ stripHalf := by
  simp [stripHalf]

lemma neg_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) : -z ∈ stripHalf := by
  simpa [stripHalf] using hz

lemma conj_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) : starRingEnd ℂ z ∈ stripHalf := by
  simpa [stripHalf] using hz

lemma add_real_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) (r : ℝ) : z + (r : ℂ) ∈ stripHalf := by
  simpa [stripHalf] using hz

lemma sub_real_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) (r : ℝ) : z - (r : ℂ) ∈ stripHalf := by
  simpa [stripHalf] using hz

lemma HInftyAlpha.ext_strip {F G : HInftyAlpha} (h : ∀ z ∈ stripHalf, F z = G z) : F = G := by
  cases F with | mk f hf1 hf2 hf3 hf4 =>
  cases G with | mk g hg1 hg2 hg3 hg4 =>
  congr
  ext z
  by_cases hz : z ∈ stripHalf
  · exact h z hz
  · rw [hf4 z hz, hg4 z hz]

lemma HInftyAlpha.weightedNorm_nonneg (F : HInftyAlpha) : 0 ≤ F.weightedNorm := by
  obtain ⟨C, hC⟩ := F.bdd
  apply le_csSup_of_le
  · refine ⟨C, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    exact hC z hz
  · exact ⟨0, zero_mem_stripHalf, rfl⟩
  · positivity

lemma HInftyAlpha.exp_mul_norm_le_weightedNorm (F : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    Real.exp (-alphaWeight * |z.re|) * ‖F z‖ ≤ F.weightedNorm := by
  obtain ⟨C, hC⟩ := F.bdd
  apply le_csSup
  · refine ⟨C, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact hC w hw
  · exact ⟨z, hz, rfl⟩

lemma HInftyAlpha.norm_le_weightedNorm (F : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    ‖F z‖ ≤ F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
  have h := F.exp_mul_norm_le_weightedNorm hz
  have hpos : 0 < Real.exp (alphaWeight * |z.re|) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
  have hcancel : Real.exp (-alphaWeight * |z.re|) * ‖F z‖ * Real.exp (alphaWeight * |z.re|) = ‖F z‖ := by
    have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      Real.exp (-alphaWeight * |z.re|) * ‖F z‖ * Real.exp (alphaWeight * |z.re|)
          = (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) * ‖F z‖ := by ring
      _ = 1 * ‖F z‖ := by rw [this]
      _ = ‖F z‖ := one_mul _
  linarith

lemma HInftyAlpha.weightedNorm_le (F : HInftyAlpha) {C : ℝ}
    (h : ∀ z ∈ stripHalf, Real.exp (-alphaWeight * |z.re|) * ‖F z‖ ≤ C) :
    F.weightedNorm ≤ C := by
  apply csSup_le
  · exact ⟨Real.exp (-alphaWeight * |(0 : ℂ).re|) * ‖F 0‖, 0, zero_mem_stripHalf, rfl⟩
  · rintro r ⟨z, hz, rfl⟩
    exact h z hz

end BKFTorus

namespace BKFTorus.Proofs

open Set Filter Topology BKFTorus

lemma weightedDiffNorm_nonneg (F G : HInftyAlpha) : 0 ≤ weightedDiffNorm F G := by
  obtain ⟨CF, hCF⟩ := F.bdd
  obtain ⟨CG, hCG⟩ := G.bdd
  apply le_csSup_of_le
  · refine ⟨CF + CG, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    calc
      Real.exp (-alphaWeight * |z.re|) * ‖F z - G z‖
          ≤ Real.exp (-alphaWeight * |z.re|) * (‖F z‖ + ‖G z‖) := by
            gcongr; exact norm_sub_le _ _
      _ = Real.exp (-alphaWeight * |z.re|) * ‖F z‖ + Real.exp (-alphaWeight * |z.re|) * ‖G z‖ := by ring
      _ ≤ CF + CG := add_le_add (hCF z hz) (hCG z hz)
  · exact ⟨0, zero_mem_stripHalf, rfl⟩
  · positivity

lemma exp_mul_norm_sub_le_weightedDiffNorm (F G : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    Real.exp (-alphaWeight * |z.re|) * ‖F z - G z‖ ≤ weightedDiffNorm F G := by
  obtain ⟨CF, hCF⟩ := F.bdd
  obtain ⟨CG, hCG⟩ := G.bdd
  apply le_csSup
  · refine ⟨CF + CG, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    calc
      Real.exp (-alphaWeight * |w.re|) * ‖F w - G w‖
          ≤ Real.exp (-alphaWeight * |w.re|) * (‖F w‖ + ‖G w‖) := by
            gcongr; exact norm_sub_le _ _
      _ = Real.exp (-alphaWeight * |w.re|) * ‖F w‖ + Real.exp (-alphaWeight * |w.re|) * ‖G w‖ := by ring
      _ ≤ CF + CG := add_le_add (hCF w hw) (hCG w hw)
  · exact ⟨z, hz, rfl⟩

lemma weightedDiffNorm_le {F G : ℂ → ℂ} {C : ℝ}
    (h : ∀ z ∈ stripHalf, Real.exp (-alphaWeight * |z.re|) * ‖F z - G z‖ ≤ C) :
    weightedDiffNorm F G ≤ C := by
  apply csSup_le
  · exact ⟨Real.exp (-alphaWeight * |(0 : ℂ).re|) * ‖F 0 - G 0‖, 0, zero_mem_stripHalf, rfl⟩
  · rintro r ⟨z, hz, rfl⟩
    exact h z hz

lemma weightedDiffNorm_eq_zero_iff (F G : HInftyAlpha) :
    weightedDiffNorm F G = 0 ↔ F = G := by
  constructor
  · intro h
    apply HInftyAlpha.ext_strip
    intro z hz
    have hle := exp_mul_norm_sub_le_weightedDiffNorm F G hz
    rw [h] at hle
    have hpos : 0 < Real.exp (-alphaWeight * |z.re|) := Real.exp_pos _
    have h0 : ‖F z - G z‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  · rintro rfl
    apply le_antisymm
    · exact weightedDiffNorm_le (fun z _ => by simp)
    · exact weightedDiffNorm_nonneg F F

lemma weightedDiffNorm_triangle (F G H : HInftyAlpha) :
    weightedDiffNorm F H ≤ weightedDiffNorm F G + weightedDiffNorm G H := by
  apply weightedDiffNorm_le
  intro z hz
  have h1 := exp_mul_norm_sub_le_weightedDiffNorm F G hz
  have h2 := exp_mul_norm_sub_le_weightedDiffNorm G H hz
  calc
    Real.exp (-alphaWeight * |z.re|) * ‖F z - H z‖
        ≤ Real.exp (-alphaWeight * |z.re|) * (‖F z - G z‖ + ‖G z - H z‖) := by
          gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = Real.exp (-alphaWeight * |z.re|) * ‖F z - G z‖ +
          Real.exp (-alphaWeight * |z.re|) * ‖G z - H z‖ := by ring
    _ ≤ weightedDiffNorm F G + weightedDiffNorm G H := add_le_add h1 h2

/-- Helper constructor for `HInftyAlpha` that canonically sets values outside `stripHalf` to `0`. -/
noncomputable def mkHInftyAlpha (f : ℂ → ℂ)
    (hholo : DifferentiableOn ℂ f stripHalf)
    (hreal : ∀ z ∈ stripHalf, starRingEnd ℂ (f (starRingEnd ℂ z)) = f z)
    (hbdd : ∃ C : ℝ, ∀ z ∈ stripHalf, Real.exp (-alphaWeight * |z.re|) * ‖f z‖ ≤ C) :
    HInftyAlpha where
  toFun := fun z => open Classical in if z ∈ stripHalf then f z else 0
  holo := by
    refine hholo.congr (fun z hz => ?_)
    classical exact ite_eq_left hz
  real_sym := by
    intro z hz
    classical
    rw [ite_eq_left (conj_mem_stripHalf hz), ite_eq_left hz]
    exact hreal z hz
  bdd := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun z hz => ?_⟩
    classical rw [ite_eq_left hz]
    exact hC z hz
  zero_outside := by
    intro z hz
    classical exact ite_eq_right hz

lemma mkHInftyAlpha_apply {f : ℂ → ℂ} {h1 h2 h3} {z : ℂ} (hz : z ∈ stripHalf) :
    mkHInftyAlpha f h1 h2 h3 z = f z := by
  classical exact ite_eq_left hz

/-! ### 2. Completeness and `1/2`-contraction fixed-point theorem on `H^{∞,odd}_{1/10}` -/

/-- Bounded open sub-strip `U_M = {z ∈ S_{1/2} : |Re z| < M}`. -/
def boundedStrip (M : ℝ) : Set ℂ :=
  {z ∈ stripHalf | |z.re| < M}

lemma isOpen_boundedStrip (M : ℝ) : IsOpen (boundedStrip M) :=
  isOpen_stripHalf.inter (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)

/-- Geometric Cauchy completeness of `HInftyAlpha` (sufficient for all Banach contractions). -/
lemma exists_limit_of_geometric_cauchy (u : ℕ → HInftyAlpha) {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ n : ℕ, weightedDiffNorm (u (n + 1)) (u n) ≤ D * (1 / 2 : ℝ) ^ n) :
    ∃ L : HInftyAlpha,
      (∀ n : ℕ, weightedDiffNorm L (u n) ≤ 2 * D * (1 / 2 : ℝ) ^ n) ∧
      ((∀ n, IsOddOnStrip (u n)) → IsOddOnStrip L) := by
  -- Step 1: telescoping bound `weightedDiffNorm (u (n + k)) (u n) ≤ 2 D (1/2)^n`
  have htele : ∀ n k : ℕ,
      weightedDiffNorm (u (n + k)) (u n) ≤ 2 * D * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) := by
    intro n k
    induction k with
    | zero =>
      have : weightedDiffNorm (u n) (u n) = 0 := (weightedDiffNorm_eq_zero_iff _ _).mpr rfl
      simpa using this.le
    | succ k ih =>
      have htri := weightedDiffNorm_triangle (u (n + k + 1)) (u (n + k)) (u n)
      have hst := hstep (n + k)
      calc
        weightedDiffNorm (u (n + (k + 1))) (u n)
            ≤ weightedDiffNorm (u (n + k + 1)) (u (n + k)) + weightedDiffNorm (u (n + k)) (u n) := htri
        _ ≤ D * (1 / 2 : ℝ) ^ (n + k) + 2 * D * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ k) :=
            add_le_add hst ih
        _ = 2 * D * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [pow_add, pow_succ]; ring
  have htele_le : ∀ n k : ℕ, weightedDiffNorm (u (n + k)) (u n) ≤ 2 * D * (1 / 2 : ℝ) ^ n := by
    intro n k
    have h1 := htele n k
    have h2 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    have h3 : 0 ≤ 2 * D * (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  -- Step 2: pointwise Cauchy on `stripHalf`
  have hcauchy_pt : ∀ z ∈ stripHalf, CauchySeq (fun n => u n z) := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let E : ℝ := Real.exp (alphaWeight * |z.re|)
    have hEpos : 0 < E := Real.exp_pos _
    have htend : Tendsto (fun n : ℕ => (2 * D * E) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * D * E)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hle : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hwd := exp_mul_norm_sub_le_weightedDiffNorm (u (n + k)) (u n) hz
    have hbd := le_trans hwd (htele_le n k)
    have hnorm : ‖u (n + k) z - u n z‖ ≤ 2 * D * E * (1 / 2 : ℝ) ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hbd (le_of_lt hEpos)
      have hcancel : Real.exp (-alphaWeight * |z.re|) * ‖u (n + k) z - u n z‖ * E =
          ‖u (n + k) z - u n z‖ := by
        dsimp [E]
        have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          Real.exp (-alphaWeight * |z.re|) * ‖u (n + k) z - u n z‖ * Real.exp (alphaWeight * |z.re|)
              = (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) * ‖u (n + k) z - u n z‖ := by ring
          _ = ‖u (n + k) z - u n z‖ := by rw [this, one_mul]
      linarith
    have hlt := hN n hn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm hlt
  let f : ℂ → ℂ := fun z => limUnder atTop (fun n => u n z)
  have hf_tend : ∀ z ∈ stripHalf, Tendsto (fun n => u n z) atTop (𝓝 (f z)) := by
    intro z hz
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy_pt z hz)
    have : f z = l := hl.limUnder_eq
    rwa [this]
  -- Step 3: weighted bound `exp(-α|Re z|) * ‖f z - u n z‖ ≤ 2 D (1/2)^n`
  have hlim_bd : ∀ n : ℕ, ∀ z ∈ stripHalf,
      Real.exp (-alphaWeight * |z.re|) * ‖f z - u n z‖ ≤ 2 * D * (1 / 2 : ℝ) ^ n := by
    intro n z hz
    have ht : Tendsto (fun k : ℕ => Real.exp (-alphaWeight * |z.re|) * ‖u (n + k) z - u n z‖) atTop
        (𝓝 (Real.exp (-alphaWeight * |z.re|) * ‖f z - u n z‖)) := by
      have h1 : Tendsto (fun k : ℕ => u (n + k) z) atTop (𝓝 (f z)) := by
        have hcomp : Tendsto (fun k : ℕ => u (k + n) z) atTop (𝓝 (f z)) :=
          (hf_tend z hz).comp (tendsto_add_atTop_nat n)
        simpa [Nat.add_comm] using hcomp
      exact ((h1.sub tendsto_const_nhds).norm).const_mul _
    exact le_of_tendsto ht (Eventually.of_forall fun k =>
      le_trans (exp_mul_norm_sub_le_weightedDiffNorm (u (n + k)) (u n) hz) (htele_le n k))
  -- Step 4: holomorphicity on `stripHalf` via uniform convergence on each `boundedStrip M`
  have hf_holo : DifferentiableOn ℂ f stripHalf := by
    intro z hz
    let M : ℝ := |z.re| + 1
    have hzM : z ∈ boundedStrip M := ⟨hz, by dsimp [M]; linarith⟩
    have hEM : 0 < Real.exp (alphaWeight * M) := Real.exp_pos _
    have hunif : TendstoUniformlyOn (fun n w => u n w) f atTop (boundedStrip M) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend : Tendsto (fun n : ℕ => (2 * D * Real.exp (alphaWeight * M)) * (1 / 2 : ℝ) ^ n)
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
          (2 * D * Real.exp (alphaWeight * M))
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
      filter_upwards [eventually_ge_atTop N] with n hn w hw
      have h1 := hlim_bd n w hw.1
      have hwpos : 0 < Real.exp (alphaWeight * |w.re|) := Real.exp_pos _
      have hnorm : ‖f w - u n w‖ ≤ 2 * D * Real.exp (alphaWeight * |w.re|) * (1 / 2 : ℝ) ^ n := by
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hwpos)
        have hcancel : Real.exp (-alphaWeight * |w.re|) * ‖f w - u n w‖ * Real.exp (alphaWeight * |w.re|) =
            ‖f w - u n w‖ := by
          have : Real.exp (-alphaWeight * |w.re|) * Real.exp (alphaWeight * |w.re|) = 1 := by
            rw [← Real.exp_add]; simp
          calc
            Real.exp (-alphaWeight * |w.re|) * ‖f w - u n w‖ * Real.exp (alphaWeight * |w.re|)
                = (Real.exp (-alphaWeight * |w.re|) * Real.exp (alphaWeight * |w.re|)) * ‖f w - u n w‖ := by ring
            _ = ‖f w - u n w‖ := by rw [this, one_mul]
        linarith
      have hexp_le : Real.exp (alphaWeight * |w.re|) ≤ Real.exp (alphaWeight * M) := by
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) ≤ alphaWeight := by norm_num [alphaWeight]
        nlinarith [hw.2]
      have hlt := hN n hn
      rw [dist_eq_norm]
      have hbd2 : 2 * D * Real.exp (alphaWeight * |w.re|) * (1 / 2 : ℝ) ^ n ≤
          2 * D * Real.exp (alphaWeight * M) * (1 / 2 : ℝ) ^ n := by
        gcongr
      exact lt_of_le_of_lt (le_trans hnorm hbd2) hlt
    have hdiffM : DifferentiableOn ℂ f (boundedStrip M) :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n => (u n).holo.mono (fun w hw => hw.1))
        (isOpen_boundedStrip M)
    exact (hdiffM.differentiableAt ((isOpen_boundedStrip M).mem_nhds hzM)).differentiableWithinAt
  -- Step 5: reality symmetry and exponential bound
  have hf_real : ∀ z ∈ stripHalf, starRingEnd ℂ (f (starRingEnd ℂ z)) = f z := by
    intro z hz
    have h1 : Tendsto (fun n => starRingEnd ℂ (u n (starRingEnd ℂ z))) atTop (𝓝 (starRingEnd ℂ (f (starRingEnd ℂ z)))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp (hf_tend _ (conj_mem_stripHalf hz))
    have h2 : (fun n => starRingEnd ℂ (u n (starRingEnd ℂ z))) = (fun n => u n z) := by
      ext n; exact (u n).real_sym z hz
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hf_tend z hz)
  have hf_bdd : ∃ C : ℝ, ∀ z ∈ stripHalf, Real.exp (-alphaWeight * |z.re|) * ‖f z‖ ≤ C := by
    obtain ⟨C0, hC0⟩ := (u 0).bdd
    refine ⟨C0 + 2 * D, fun z hz => ?_⟩
    have h1 := hlim_bd 0 z hz
    have h2 := hC0 z hz
    calc
      Real.exp (-alphaWeight * |z.re|) * ‖f z‖
          ≤ Real.exp (-alphaWeight * |z.re|) * (‖u 0 z‖ + ‖f z - u 0 z‖) := by
            gcongr
            have htr : ‖f z‖ ≤ ‖u 0 z‖ + ‖f z - u 0 z‖ := by
              simpa [add_sub_cancel] using norm_add_le (u 0 z) (f z - u 0 z)
            exact htr
      _ = Real.exp (-alphaWeight * |z.re|) * ‖u 0 z‖ + Real.exp (-alphaWeight * |z.re|) * ‖f z - u 0 z‖ := by ring
      _ ≤ C0 + 2 * D := by linarith [show (1 / 2 : ℝ) ^ 0 = 1 by norm_num]
  let L : HInftyAlpha := mkHInftyAlpha f hf_holo hf_real hf_bdd
  refine ⟨L, ?_, ?_⟩
  · intro n
    apply weightedDiffNorm_le
    intro z hz
    rw [mkHInftyAlpha_apply hz]
    exact hlim_bd n z hz
  · intro hodd z hz
    rw [mkHInftyAlpha_apply (neg_mem_stripHalf hz), mkHInftyAlpha_apply hz]
    have h1 : Tendsto (fun n => u n (-z)) atTop (𝓝 (f (-z))) := hf_tend (-z) (neg_mem_stripHalf hz)
    have h2 : Tendsto (fun n => -u n z) atTop (𝓝 (-f z)) := (hf_tend z hz).neg
    have heq : (fun n => u n (-z)) = (fun n => -u n z) := by ext n; exact hodd n z hz
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

/-- Banach fixed-point theorem for a `1/2`-contraction on `H^{∞,odd}_{1/10}`. -/
lemma exists_unique_fixedPoint_HInftyOdd
    (L : HInftyAlpha → HInftyAlpha)
    (hodd_map : ∀ φ : HInftyAlpha, IsOddOnStrip φ → IsOddOnStrip (L φ))
    (hlip : ∀ φ₁ φ₂ : HInftyAlpha, IsOddOnStrip φ₁ → IsOddOnStrip φ₂ →
      weightedDiffNorm (L φ₁) (L φ₂) ≤ (1 / 2 : ℝ) * weightedDiffNorm φ₁ φ₂)
    (φ0 : HInftyAlpha) (hφ0 : IsOddOnStrip φ0) :
    ∃ φstar : HInftyAlpha,
      IsOddOnStrip φstar ∧ L φstar = φstar ∧
      (∀ ψ : HInftyAlpha, IsOddOnStrip ψ → L ψ = ψ → ψ = φstar) ∧
      weightedDiffNorm φstar φ0 ≤ 2 * weightedDiffNorm (L φ0) φ0 := by
  let u : ℕ → HInftyAlpha := fun n => L^[n] φ0
  have hu_odd : ∀ n, IsOddOnStrip (u n) := by
    intro n
    induction n with
    | zero => exact hφ0
    | succ n ih => simpa [u, Function.iterate_succ_apply'] using hodd_map (u n) ih
  have hu_step : ∀ n : ℕ, weightedDiffNorm (u (n + 1)) (u n) ≤
      weightedDiffNorm (L φ0) φ0 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have h1 : u (n + 2) = L (u (n + 1)) := Function.iterate_succ_apply' L (n + 1) φ0
      have h2 : u (n + 1) = L (u n) := Function.iterate_succ_apply' L n φ0
      calc
        weightedDiffNorm (u (n + 2)) (u (n + 1))
            = weightedDiffNorm (L (u (n + 1))) (L (u n)) := by rw [h1, h2]
        _ ≤ (1 / 2 : ℝ) * weightedDiffNorm (u (n + 1)) (u n) := hlip _ _ (hu_odd (n + 1)) (hu_odd n)
        _ ≤ (1 / 2 : ℝ) * (weightedDiffNorm (L φ0) φ0 * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = weightedDiffNorm (L φ0) φ0 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨φstar, hbd, hstar_odd⟩ :=
    exists_limit_of_geometric_cauchy u (weightedDiffNorm_nonneg (L φ0) φ0) hu_step
  have hodd_star : IsOddOnStrip φstar := hstar_odd hu_odd
  have hfix : L φstar = φstar := by
    rw [← weightedDiffNorm_eq_zero_iff]
    apply le_antisymm _ (weightedDiffNorm_nonneg _ _)
    apply le_of_forall_pos_le_add
    intro ε hε
    have htend : Tendsto (fun n : ℕ => (3 * weightedDiffNorm (L φ0) φ0) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (3 * weightedDiffNorm (L φ0) φ0)
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
    have htri := weightedDiffNorm_triangle (L φstar) (L (u n)) φstar
    have h1 := hlip φstar (u n) hodd_star (hu_odd n)
    have h2 : L (u n) = u (n + 1) := (Function.iterate_succ_apply' L n φ0).symm
    have h3 : weightedDiffNorm (u (n + 1)) φstar = weightedDiffNorm φstar (u (n + 1)) := by
      unfold weightedDiffNorm
      congr 1; ext r; simp [norm_sub_rev]
    have h4 := hbd n
    have h5 := hbd (n + 1)
    have h6 := hn n le_rfl
    have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    rw [hpow] at h5
    rw [h2] at htri h1
    linarith
  refine ⟨φstar, hodd_star, hfix, ?_, ?_⟩
  · intro ψ hψ_odd hψ_fix
    rw [← weightedDiffNorm_eq_zero_iff]
    have h1 : weightedDiffNorm ψ φstar = weightedDiffNorm (L ψ) (L φstar) := by
      rw [hψ_fix, hfix]
    have h2 := hlip ψ φstar hψ_odd hodd_star
    have hnn := weightedDiffNorm_nonneg ψ φstar
    linarith
  · simpa [u] using hbd 0

/-! ### 3. Section 3 running text: `φ₀(z) = z` in `H^{∞,odd}_{1/10}` with `‖φ₀‖_{1/10} < 12` -/

/-- Canonical identity element `φ₀ ∈ H^{∞,odd}_{1/10}` equal to `z` on `stripHalf`. -/
noncomputable def phi0HInfty : HInftyAlpha :=
  mkHInftyAlpha id differentiableOn_id
    (fun z _ => by simp)
    ⟨11, fun z hz => by
      have hre : 0 ≤ alphaWeight * |z.re| := by unfold alphaWeight; positivity
      have hexp : alphaWeight * |z.re| + 1 ≤ Real.exp (alphaWeight * |z.re|) := Real.add_one_le_exp _
      have hz_le : ‖z‖ ≤ |z.re| + 1 / 2 := by
        have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        have h2 : |z.im| < 1 / 2 := hz
        linarith
      have hnum : ‖z‖ ≤ 11 * Real.exp (alphaWeight * |z.re|) := by
        have hpos : 0 < Real.exp (alphaWeight * |z.re|) := Real.exp_pos _
        have hval : alphaWeight = 1 / 10 := rfl
        rw [hval] at hexp hpos ⊢
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hnum (le_of_lt (Real.exp_pos (-alphaWeight * |z.re|)))
      have hcancel : Real.exp (-alphaWeight * |z.re|) * (11 * Real.exp (alphaWeight * |z.re|)) = 11 := by
        have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          Real.exp (-alphaWeight * |z.re|) * (11 * Real.exp (alphaWeight * |z.re|))
              = 11 * (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
          _ = 11 := by rw [this, mul_one]
      simpa [id] using hmul.trans_eq hcancel⟩

theorem sec3_id_mem_HInftyOdd_proved :
    ∃ φ0 : HInftyAlpha,
      (∀ z ∈ stripHalf, φ0 z = z) ∧ IsOddOnStrip φ0 ∧ φ0.weightedNorm < 12 := by
  refine ⟨phi0HInfty, fun z hz => mkHInftyAlpha_apply hz, ?_, ?_⟩
  · intro z hz
    change mkHInftyAlpha id _ _ _ (-z) = -(mkHInftyAlpha id _ _ _ z)
    rw [mkHInftyAlpha_apply (neg_mem_stripHalf hz), mkHInftyAlpha_apply hz]
    rfl
  · have hle : phi0HInfty.weightedNorm ≤ 11 := by
      apply HInftyAlpha.weightedNorm_le
      intro z hz
      change Real.exp (-alphaWeight * |z.re|) * ‖mkHInftyAlpha id _ _ _ z‖ ≤ 11
      rw [mkHInftyAlpha_apply hz]
      have hre : 0 ≤ alphaWeight * |z.re| := by unfold alphaWeight; positivity
      have hexp : alphaWeight * |z.re| + 1 ≤ Real.exp (alphaWeight * |z.re|) := Real.add_one_le_exp _
      have hz_le : ‖z‖ ≤ |z.re| + 1 / 2 := by
        have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        have h2 : |z.im| < 1 / 2 := hz
        linarith
      have hnum : ‖z‖ ≤ 11 * Real.exp (alphaWeight * |z.re|) := by
        have hpos : 0 < Real.exp (alphaWeight * |z.re|) := Real.exp_pos _
        have hval : alphaWeight = 1 / 10 := rfl
        rw [hval] at hexp hpos ⊢
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hnum (le_of_lt (Real.exp_pos (-alphaWeight * |z.re|)))
      have hcancel : Real.exp (-alphaWeight * |z.re|) * (11 * Real.exp (alphaWeight * |z.re|)) = 11 := by
        have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          Real.exp (-alphaWeight * |z.re|) * (11 * Real.exp (alphaWeight * |z.re|))
              = 11 * (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
          _ = 11 := by rw [this, mul_one]
      exact hmul.trans_eq hcancel
    linarith

/-! ### 4. Logistic denominator bounds, nearest poles, and Lemma 3.1 -/

lemma logistic_ne_zero_of_abs_im_lt {z : ℂ} (hz : |z.im| < 2 * Real.pi) :
    1 + Complex.exp (-z / 2) ≠ 0 ∧ 1 + Complex.exp (z / 2) ≠ 0 := by
  have hgen : ∀ w : ℂ, |w.im| < Real.pi → 1 + Complex.exp w ≠ 0 := by
    intro w hw heq
    have hexp : Complex.exp w = Complex.exp (Real.pi * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
      linear_combination heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have him := congrArg Complex.im hn
    have h1 : w.im = (1 + 2 * (n : ℝ)) * Real.pi := by
      have him2 : w.im = (Real.pi * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I)).im := him
      simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at him2
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2 : |1 + 2 * (n : ℝ)| < 1 := by
      have habs : |w.im| = |1 + 2 * (n : ℝ)| * Real.pi := by
        rw [h1, abs_mul, abs_of_pos hpi]
      nlinarith
    rcases le_or_gt (0 : ℤ) n with hge | hlt
    · have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      have : 1 ≤ |1 + 2 * (n : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · have hnle : n ≤ -1 := by omega
      have : (n : ℝ) ≤ -1 := by exact_mod_cast hnle
      have : 1 ≤ |1 + 2 * (n : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
  refine ⟨hgen (-z / 2) ?_, hgen (z / 2) ?_⟩
  · have : (-z / 2).im = -z.im / 2 := by simp
    rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have : (z / 2).im = z.im / 2 := by simp
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

lemma logistic_poles_at_two_pi_I :
    1 + Complex.exp (-(2 * Real.pi * Complex.I) / 2) = 0 ∧
    1 + Complex.exp ((2 * Real.pi * Complex.I) / 2) = 0 := by
  constructor
  · have h1 : -(2 * Real.pi * Complex.I) / 2 = -(Real.pi * Complex.I) := by ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · have h1 : (2 * Real.pi * Complex.I) / 2 = Real.pi * Complex.I := by ring
    rw [h1, Complex.exp_pi_mul_I]
    norm_num

lemma cos_half_im_ge_half {z : ℂ} (hz : z ∈ stripHalf) :
    (1 / 2 : ℝ) ≤ Real.cos (z.im / 2) := by
  have him : |z.im / 2| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |z.im| < 1 / 2 := hz
    linarith
  have hpi3 : (1 / 4 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have habs_le : |z.im / 2| ≤ Real.pi / 3 := le_trans (le_of_lt him) hpi3
  have hcos : Real.cos (Real.pi / 3) ≤ Real.cos |z.im / 2| := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨abs_nonneg _, le_trans habs_le (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact habs_le
  rw [Real.cos_pi_div_three, Real.cos_abs] at hcos
  exact hcos

lemma norm_one_add_exp_neg_half_ge {z : ℂ} (hz : z ∈ stripHalf) :
    1 ≤ ‖1 + Complex.exp (-z / 2)‖ ∧
    (1 / 2 : ℝ) * Real.exp (-z.re / 2) ≤ ‖1 + Complex.exp (-z / 2)‖ := by
  have hre_eq : (1 + Complex.exp (-z / 2)).re = 1 + Real.exp (-z.re / 2) * Real.cos (z.im / 2) := by
    have hdiv : (-z / 2).re = -z.re / 2 := by simp
    have hdiv_im : (-z / 2).im = -(z.im / 2) := by simp; ring
    rw [Complex.add_re, Complex.one_re, Complex.exp_re, hdiv, hdiv_im, Real.cos_neg]
  have hcos := cos_half_im_ge_half hz
  have hexp : 0 < Real.exp (-z.re / 2) := Real.exp_pos _
  have hge1 : 1 + (1 / 2 : ℝ) * Real.exp (-z.re / 2) ≤ (1 + Complex.exp (-z / 2)).re := by
    rw [hre_eq]; nlinarith
  have hle_norm : (1 + Complex.exp (-z / 2)).re ≤ ‖1 + Complex.exp (-z / 2)‖ :=
    Complex.re_le_norm _
  exact ⟨by linarith, by linarith⟩

lemma norm_one_add_exp_pos_half_ge {z : ℂ} (hz : z ∈ stripHalf) :
    1 ≤ ‖1 + Complex.exp (z / 2)‖ ∧
    (1 / 2 : ℝ) * Real.exp (z.re / 2) ≤ ‖1 + Complex.exp (z / 2)‖ := by
  have h := norm_one_add_exp_neg_half_ge (neg_mem_stripHalf hz)
  have h1 : -(-z) / 2 = z / 2 := by ring
  have h2 : -(-z).re / 2 = z.re / 2 := by simp
  rwa [h1, h2] at h

lemma norm_splitPlus_bounds (F : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    (0 ≤ z.re → ‖splitPlus F z‖ ≤ F.weightedNorm * Real.exp (alphaWeight * z.re)) ∧
    (z.re ≤ 0 → ‖splitPlus F z‖ ≤ 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * |z.re|)) := by
  have hF := F.norm_le_weightedNorm hz
  have hden := norm_one_add_exp_neg_half_ge hz
  have hden_pos : 0 < ‖1 + Complex.exp (-z / 2)‖ := lt_of_lt_of_le zero_lt_one hden.1
  constructor
  · intro hx
    rw [splitPlus, norm_div]
    calc
      ‖F z‖ / ‖1 + Complex.exp (-z / 2)‖ ≤ ‖F z‖ / 1 := by
        exact div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden.1
      _ = ‖F z‖ := div_one _
      _ ≤ F.weightedNorm * Real.exp (alphaWeight * |z.re|) := hF
      _ = F.weightedNorm * Real.exp (alphaWeight * z.re) := by rw [abs_of_nonneg hx]
  · intro hx
    rw [splitPlus, norm_div]
    have hlb_pos : 0 < (1 / 2 : ℝ) * Real.exp (-z.re / 2) := by positivity
    calc
      ‖F z‖ / ‖1 + Complex.exp (-z / 2)‖
          ≤ (F.weightedNorm * Real.exp (alphaWeight * |z.re|)) / ((1 / 2 : ℝ) * Real.exp (-z.re / 2)) :=
            div_le_div₀ (mul_nonneg F.weightedNorm_nonneg (le_of_lt (Real.exp_pos _))) hF hlb_pos hden.2
      _ = 2 * F.weightedNorm * (Real.exp (alphaWeight * |z.re|) * Real.exp (z.re / 2)) := by
            have : (Real.exp (-z.re / 2))⁻¹ = Real.exp (z.re / 2) := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [div_eq_mul_inv, mul_inv, this]
            ring
      _ = 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * |z.re|) := by
            rw [← Real.exp_add, abs_of_nonpos hx]
            congr 2; unfold alphaWeight; ring

lemma norm_splitMinus_bounds (F : HInftyAlpha) {z : ℂ} (hz : z ∈ stripHalf) :
    (z.re ≤ 0 → ‖splitMinus F z‖ ≤ F.weightedNorm * Real.exp (alphaWeight * |z.re|)) ∧
    (0 ≤ z.re → ‖splitMinus F z‖ ≤ 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * z.re)) := by
  have hF := F.norm_le_weightedNorm hz
  have hden := norm_one_add_exp_pos_half_ge hz
  constructor
  · intro hx
    rw [splitMinus, norm_div]
    calc
      ‖F z‖ / ‖1 + Complex.exp (z / 2)‖ ≤ ‖F z‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden.1
      _ = ‖F z‖ := div_one _
      _ ≤ F.weightedNorm * Real.exp (alphaWeight * |z.re|) := hF
  · intro hx
    rw [splitMinus, norm_div]
    have hlb_pos : 0 < (1 / 2 : ℝ) * Real.exp (z.re / 2) := by positivity
    calc
      ‖F z‖ / ‖1 + Complex.exp (z / 2)‖
          ≤ (F.weightedNorm * Real.exp (alphaWeight * |z.re|)) / ((1 / 2 : ℝ) * Real.exp (z.re / 2)) :=
            div_le_div₀ (mul_nonneg F.weightedNorm_nonneg (le_of_lt (Real.exp_pos _))) hF hlb_pos hden.2
      _ = 2 * F.weightedNorm * (Real.exp (alphaWeight * |z.re|) * Real.exp (-(z.re / 2))) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]; ring
      _ = 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * z.re) := by
            rw [← Real.exp_add, abs_of_nonneg hx]
            congr 2; unfold alphaWeight; ring

/-- Uniform geometric Weierstrass bound for `splitPlus F (w - (k+1)T)` on `boundedStrip M`. -/
lemma norm_splitPlus_uniform_on_boundedStrip (F : HInftyAlpha) {T M : ℝ} (_hT : 0 < T) (hM : 0 ≤ M)
    (k : ℕ) {w : ℂ} (hw : w ∈ boundedStrip M) :
    ‖splitPlus F (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤
      2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k + 1) := by
  have hw_sh : w - ((k + 1 : ℕ) : ℂ) * (T : ℂ) ∈ stripHalf := by
    have heq : w - ((k + 1 : ℕ) : ℂ) * (T : ℂ) = w - ((((k + 1 : ℕ) : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
    rw [heq]; exact sub_real_mem_stripHalf hw.1 _
  have hre : (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)).re = w.re - ((k + 1 : ℕ) : ℝ) * T := by
    simp
  have hpow : (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k + 1) =
      Real.exp (-(2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow_mul : Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k + 1) =
      Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := by
    rw [hpow, ← Real.exp_add]; congr 1; ring
  have hFnn : 0 ≤ F.weightedNorm := F.weightedNorm_nonneg
  have hbd := norm_splitPlus_bounds F hw_sh
  rcases le_or_gt 0 (w.re - ((k + 1 : ℕ) : ℝ) * T) with hge | hlt
  · have h1 := hbd.1 (hre ▸ hge)
    rw [hre] at h1
    have hw_lt : w.re < M := (abs_lt.mp hw.2).2
    have hkt_le : ((k + 1 : ℕ) : ℝ) * T ≤ M := by linarith
    have hexp_le : Real.exp (alphaWeight * (w.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
        Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := by
      apply Real.exp_le_exp.mpr
      unfold alphaWeight
      nlinarith
    rw [mul_assoc, hpow_mul]
    have h2 : F.weightedNorm * Real.exp (alphaWeight * (w.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
        2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := by
      have : 0 < Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := Real.exp_pos _
      nlinarith
    exact le_trans h1 h2
  · have h1 := hbd.2 (hre ▸ le_of_lt hlt)
    rw [hre, abs_of_neg hlt] at h1
    have hw_lt : w.re < M := (abs_lt.mp hw.2).2
    have hexp_le : Real.exp (-(2 / 5 : ℝ) * -(w.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
        Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := by
      apply Real.exp_le_exp.mpr
      linarith
    rw [mul_assoc, hpow_mul]
    have : 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * -(w.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
        2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) * T)) := by
      gcongr
    exact le_trans h1 this

/-- Uniform geometric Weierstrass bound for `splitMinus F (w + kT)` on `boundedStrip M`. -/
lemma norm_splitMinus_uniform_on_boundedStrip (F : HInftyAlpha) {T M : ℝ} (_hT : 0 < T) (hM : 0 ≤ M)
    (k : ℕ) {w : ℂ} (hw : w ∈ boundedStrip M) :
    ‖splitMinus F (w + (k : ℂ) * (T : ℂ))‖ ≤
      2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k := by
  have hw_sh : w + (k : ℂ) * (T : ℂ) ∈ stripHalf := by
    have heq : w + (k : ℂ) * (T : ℂ) = w + (((k : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
    rw [heq]; exact add_real_mem_stripHalf hw.1 _
  have hre : (w + (k : ℂ) * (T : ℂ)).re = w.re + (k : ℝ) * T := by simp
  have hpow : (Real.exp (-(2 / 5 : ℝ) * T)) ^ k =
      Real.exp (-(2 / 5 : ℝ) * ((k : ℝ) * T)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow_mul : Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k =
      Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * ((k : ℝ) * T)) := by
    rw [hpow, ← Real.exp_add]; congr 1; ring
  have hFnn : 0 ≤ F.weightedNorm := F.weightedNorm_nonneg
  have hbd := norm_splitMinus_bounds F hw_sh
  rcases le_or_gt (w.re + (k : ℝ) * T) 0 with hle | hgt
  · have h1 := hbd.1 (hre ▸ hle)
    rw [hre, abs_of_nonpos hle] at h1
    have hw_gt : -M < w.re := (abs_lt.mp hw.2).1
    have hkt_le : (k : ℝ) * T ≤ M := by linarith
    have hexp_le : Real.exp (alphaWeight * -(w.re + (k : ℝ) * T)) ≤
        Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * ((k : ℝ) * T)) := by
      apply Real.exp_le_exp.mpr
      unfold alphaWeight
      nlinarith
    rw [mul_assoc, hpow_mul]
    have : F.weightedNorm * Real.exp (alphaWeight * -(w.re + (k : ℝ) * T)) ≤
        2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * ((k : ℝ) * T)) := by
      have : 0 < Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * ((k : ℝ) * T)) := Real.exp_pos _
      nlinarith
    exact le_trans h1 this
  · have h1 := hbd.2 (hre ▸ le_of_lt hgt)
    rw [hre] at h1
    have hw_gt : -M < w.re := (abs_lt.mp hw.2).1
    have hexp_le : Real.exp (-(2 / 5 : ℝ) * (w.re + (k : ℝ) * T)) ≤
        Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * ((k : ℝ) * T)) := by
      apply Real.exp_le_exp.mpr
      linarith
    rw [mul_assoc, hpow_mul]
    have : 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * (w.re + (k : ℝ) * T)) ≤
        2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M - (2 / 5 : ℝ) * ((k : ℝ) * T)) := by
      gcongr
    exact le_trans h1 this

lemma summable_splitPlus (F : HInftyAlpha) {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ∈ stripHalf) :
    Summable (fun k : ℕ => splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) := by
  let M : ℝ := |z.re| + 1
  have hzM : z ∈ boundedStrip M := ⟨hz, by dsimp [M]; linarith⟩
  have hlt1 : Real.exp (-(2 / 5 : ℝ) * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum : Summable (fun k : ℕ =>
      2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k + 1)) := by
    have h0 : Summable (fun k : ℕ => (Real.exp (-(2 / 5 : ℝ) * T)) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt1
    have h1 : Summable (fun k : ℕ => (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr h0
    exact h1.mul_left _
  exact Summable.of_norm_bounded hsum (fun k =>
    norm_splitPlus_uniform_on_boundedStrip F hT (by dsimp [M]; positivity) k hzM)

lemma summable_splitMinus (F : HInftyAlpha) {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ∈ stripHalf) :
    Summable (fun k : ℕ => splitMinus F (z + (k : ℂ) * (T : ℂ))) := by
  let M : ℝ := |z.re| + 1
  have hzM : z ∈ boundedStrip M := ⟨hz, by dsimp [M]; linarith⟩
  have hlt1 : Real.exp (-(2 / 5 : ℝ) * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum : Summable (fun k : ℕ =>
      2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k) :=
    (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt1).mul_left _
  exact Summable.of_norm_bounded hsum (fun k =>
    norm_splitMinus_uniform_on_boundedStrip F hT (by dsimp [M]; positivity) k hzM)

/-- Sharp operator-norm constant `C(T) = 1/(1 - e^{-αT}) + 4/(1 - e^{-2T/5})` for `I^{(T)}`. -/
noncomputable def diffInverseConst (T : ℝ) : ℝ :=
  1 / (1 - Real.exp (-alphaWeight * T)) + 4 / (1 - Real.exp (-(2 / 5 : ℝ) * T))

/-- Pointwise exponential bound `‖(I^{(T)} F)(z)‖ ≤ diffInverseConst T * ‖F‖_α * e^{α|Re z|}`. -/
lemma norm_diffInverseOp_le (F : HInftyAlpha) {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ∈ stripHalf) :
    ‖diffInverseOp T F z‖ ≤ diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
  have hFnn : 0 ≤ F.weightedNorm := F.weightedNorm_nonneg
  have hqa_lt : Real.exp (-alphaWeight * T) < 1 := Real.exp_lt_one_iff.mpr (by unfold alphaWeight; nlinarith)
  have hqb_lt : Real.exp (-(2 / 5 : ℝ) * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hqa_pos : 0 < Real.exp (-alphaWeight * T) := Real.exp_pos _
  have hqb_pos : 0 < Real.exp (-(2 / 5 : ℝ) * T) := Real.exp_pos _
  have hsum_qa : Summable (fun k : ℕ => (Real.exp (-alphaWeight * T)) ^ k) :=
    summable_geometric_of_lt_one (le_of_lt hqa_pos) hqa_lt
  have hsum_qb : Summable (fun k : ℕ => (Real.exp (-(2 / 5 : ℝ) * T)) ^ k) :=
    summable_geometric_of_lt_one (le_of_lt hqb_pos) hqb_lt
  have htsum_qa : ∑' k : ℕ, (Real.exp (-alphaWeight * T)) ^ k = (1 - Real.exp (-alphaWeight * T))⁻¹ :=
    tsum_geometric_of_lt_one (le_of_lt hqa_pos) hqa_lt
  have htsum_qb : ∑' k : ℕ, (Real.exp (-(2 / 5 : ℝ) * T)) ^ k = (1 - Real.exp (-(2 / 5 : ℝ) * T))⁻¹ :=
    tsum_geometric_of_lt_one (le_of_lt hqb_pos) hqb_lt
  -- Bound both sums simultaneously using the clean split:
  -- For any `x ∈ ℝ`, split `k` into `x - (k+1)T ≥ 0` and `< 0`:
  have hplus : ‖∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤
      ((if 0 ≤ z.re then 1 / (1 - Real.exp (-alphaWeight * T)) else 0) +
        2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
    have hsp := summable_splitPlus F hT hz
    have hnorm_le : ‖∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤
        ∑' k : ℕ, ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ :=
      norm_tsum_le_tsum_norm hsp.norm
    rcases le_or_gt 0 z.re with hx | hx
    · rw [if_pos hx, abs_of_nonneg hx]
      -- Let `K = ⌊z.re / T⌋₊`. For `k < K`, `z.re - (k+1)T ≥ 0`; for `k ≥ K`, `z.re - (k+1)T < 0`.
      let K : ℕ := Nat.floor (z.re / T)
      have hterm : ∀ k : ℕ, ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤
          (if k < K then F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-alphaWeight * T)) ^ k
           else 2 * F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K)) := by
        intro k
        have hzk : z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) ∈ stripHalf := by
          have heq : z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) = z - ((((k + 1 : ℕ) : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
          rw [heq]; exact sub_real_mem_stripHalf hz _
        have hre : (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)).re = z.re - ((k + 1 : ℕ) : ℝ) * T := by simp
        have hbd := norm_splitPlus_bounds F hzk
        by_cases hk : k < K
        · rw [if_pos hk]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
          have hK_le : (K : ℝ) ≤ z.re / T := Nat.floor_le (div_nonneg hx (le_of_lt hT))
          have hge0 : 0 ≤ z.re - ((k + 1 : ℕ) : ℝ) * T := by
            have : ((k + 1 : ℕ) : ℝ) * T ≤ z.re := (le_div_iff₀ hT).mp (le_trans hk1 hK_le)
            linarith
          have h1 := hbd.1 (hre ▸ hge0)
          rw [hre] at h1
          have h2 : Real.exp (alphaWeight * (z.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
              Real.exp (alphaWeight * z.re) * (Real.exp (-alphaWeight * T)) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            unfold alphaWeight; push_cast; nlinarith
          calc
            ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖
                ≤ F.weightedNorm * Real.exp (alphaWeight * (z.re - ((k + 1 : ℕ) : ℝ) * T)) := h1
            _ ≤ F.weightedNorm * (Real.exp (alphaWeight * z.re) * (Real.exp (-alphaWeight * T)) ^ k) := by gcongr
            _ = F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-alphaWeight * T)) ^ k := by ring
        · rw [if_neg hk]
          have hK_le_k : K ≤ k := not_lt.mp hk
          have hltK : z.re / T < (K : ℝ) + 1 := Nat.lt_floor_add_one (z.re / T)
          have hlt0 : z.re - ((k + 1 : ℕ) : ℝ) * T < 0 := by
            have h1 : z.re < ((K : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hltK
            have h2 : ((K : ℝ) + 1) * T ≤ ((k + 1 : ℕ) : ℝ) * T := by
              have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK_le_k
              push_cast; nlinarith
            linarith
          have h1 := hbd.2 (hre ▸ le_of_lt hlt0)
          rw [hre, abs_of_neg hlt0] at h1
          have hge_diff : ((k - K : ℕ) : ℝ) * T ≤ -(z.re - ((k + 1 : ℕ) : ℝ) * T) := by
            have h1' : z.re < ((K : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hltK
            have hsub : ((k - K : ℕ) : ℝ) = (k : ℝ) - (K : ℝ) := Nat.cast_sub hK_le_k
            rw [hsub]; push_cast; nlinarith
          have hexp1 : Real.exp (-(2 / 5 : ℝ) * -(z.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
              (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            nlinarith
          have hexp2 : 1 ≤ Real.exp (alphaWeight * z.re) :=
            Real.one_le_exp (by unfold alphaWeight; positivity)
          calc
            ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖
                ≤ 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * -(z.re - ((k + 1 : ℕ) : ℝ) * T)) := h1
            _ ≤ 2 * F.weightedNorm * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by gcongr
            _ ≤ 2 * F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by
                have hmul1 : 2 * F.weightedNorm * 1 ≤ 2 * F.weightedNorm * Real.exp (alphaWeight * z.re) :=
                  mul_le_mul_of_nonneg_left hexp2 (by positivity)
                have hpos1 : 0 ≤ (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by positivity
                simpa [mul_one] using mul_le_mul_of_nonneg_right hmul1 hpos1
      -- Bound `∑' k, if k < K then a k else b (k - K)` by `∑' k, a k + ∑' j, b j`
      let a : ℕ → ℝ := fun k => F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-alphaWeight * T)) ^ k
      let b : ℕ → ℝ := fun j => 2 * F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ j
      have ha_sum : Summable a := hsum_qa.mul_left _
      have hb_sum : Summable b := hsum_qb.mul_left _
      have hterm2 : ∀ k : ℕ, ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤
          a k + (if K ≤ k then b (k - K) else 0) := by
        intro k
        have h1 := hterm k
        by_cases hk : k < K
        · rw [ite_eq_left hk] at h1
          rw [ite_eq_right (not_le.mpr hk), add_zero]
          exact h1
        · rw [ite_eq_right hk] at h1
          rw [ite_eq_left (not_lt.mp hk)]
          have ha_nn : 0 ≤ a k := by dsimp [a]; positivity
          linarith
      have hshift_sum : Summable (fun k : ℕ => if K ≤ k then b (k - K) else 0) := by
        rw [← summable_nat_add_iff K]
        convert hb_sum using 1
        ext j; simp
      have htsum_shift : ∑' k : ℕ, (if K ≤ k then b (k - K) else 0) = ∑' j : ℕ, b j := by
        rw [← hshift_sum.sum_add_tsum_nat_add K]
        have hfin : ∑ i ∈ Finset.range K, (if K ≤ i then b (i - K) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))]
        rw [hfin, zero_add]
        congr 1; ext j; simp
      have hle_sum : ∑' k : ℕ, ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤
          (∑' k : ℕ, a k) + (∑' j : ℕ, b j) := by
        calc
          ∑' k : ℕ, ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖
              ≤ ∑' k : ℕ, (a k + if K ≤ k then b (k - K) else 0) :=
                hsp.norm.tsum_le_tsum hterm2 (ha_sum.add hshift_sum)
          _ = (∑' k : ℕ, a k) + ∑' k : ℕ, (if K ≤ k then b (k - K) else 0) :=
                ha_sum.tsum_add hshift_sum
          _ = (∑' k : ℕ, a k) + (∑' j : ℕ, b j) := by rw [htsum_shift]
      have ha_val : ∑' k : ℕ, a k =
          (1 / (1 - Real.exp (-alphaWeight * T))) * F.weightedNorm * Real.exp (alphaWeight * z.re) := by
        dsimp [a]
        rw [tsum_mul_left, htsum_qa]; ring
      have hb_val : ∑' j : ℕ, b j =
          (2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * z.re) := by
        dsimp [b]
        rw [tsum_mul_left, htsum_qb]; ring
      calc
        ‖∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖
            ≤ (∑' k : ℕ, a k) + (∑' j : ℕ, b j) := le_trans hnorm_le hle_sum
        _ = (1 / (1 - Real.exp (-alphaWeight * T)) + 2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) *
              F.weightedNorm * Real.exp (alphaWeight * z.re) := by rw [ha_val, hb_val]; ring
    · -- Case `z.re < 0`: every term has `(z - (k+1)T).re < 0`
      rw [if_neg (not_le.mpr hx), zero_add, abs_of_neg hx]
      let b : ℕ → ℝ := fun k => 2 * F.weightedNorm * Real.exp (alphaWeight * (-z.re)) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k
      have hb_sum : Summable b := hsum_qb.mul_left _
      have hterm : ∀ k : ℕ, ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ ≤ b k := by
        intro k
        have hzk : z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) ∈ stripHalf := by
          have heq : z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) = z - ((((k + 1 : ℕ) : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
          rw [heq]; exact sub_real_mem_stripHalf hz _
        have hre : (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)).re = z.re - ((k + 1 : ℕ) : ℝ) * T := by simp
        have hlt0 : z.re - ((k + 1 : ℕ) : ℝ) * T < 0 := by nlinarith
        have h1 := (norm_splitPlus_bounds F hzk).2 (hre ▸ le_of_lt hlt0)
        rw [hre, abs_of_neg hlt0] at h1
        have hexp : Real.exp (-(2 / 5 : ℝ) * -(z.re - ((k + 1 : ℕ) : ℝ) * T)) ≤
            Real.exp (alphaWeight * (-z.re)) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          unfold alphaWeight; push_cast; nlinarith
        calc
          ‖splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖
              ≤ 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * -(z.re - ((k + 1 : ℕ) : ℝ) * T)) := h1
          _ ≤ 2 * F.weightedNorm * (Real.exp (alphaWeight * (-z.re)) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k) := by gcongr
          _ = b k := by dsimp [b]; ring
      have hle_sum := hsp.norm.tsum_le_tsum hterm hb_sum
      have hb_val : ∑' k : ℕ, b k =
          (2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * (-z.re)) := by
        dsimp [b]; rw [tsum_mul_left, htsum_qb]; ring
      exact le_trans (le_trans hnorm_le hle_sum) hb_val.le
  -- Symmetrically bound `∑' k, splitMinus F (z + kT)`
  have hminus : ‖∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ))‖ ≤
      ((if z.re < 0 then 1 / (1 - Real.exp (-alphaWeight * T)) else 0) +
        2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
    have hsm := summable_splitMinus F hT hz
    have hnorm_le : ‖∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ))‖ ≤
        ∑' k : ℕ, ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖ :=
      norm_tsum_le_tsum_norm hsm.norm
    rcases lt_or_ge z.re 0 with hx | hx
    · rw [if_pos hx, abs_of_neg hx]
      let K : ℕ := Nat.floor (-z.re / T) + 1
      let a : ℕ → ℝ := fun k => F.weightedNorm * Real.exp (alphaWeight * (-z.re)) * (Real.exp (-alphaWeight * T)) ^ k
      let b : ℕ → ℝ := fun j => 2 * F.weightedNorm * Real.exp (alphaWeight * (-z.re)) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ j
      have ha_sum : Summable a := hsum_qa.mul_left _
      have hb_sum : Summable b := hsum_qb.mul_left _
      have hterm : ∀ k : ℕ, ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖ ≤
          a k + (if K ≤ k then b (k - K) else 0) := by
        intro k
        have hzk : z + (k : ℂ) * (T : ℂ) ∈ stripHalf := by
          have heq : z + (k : ℂ) * (T : ℂ) = z + (((k : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
          rw [heq]; exact add_real_mem_stripHalf hz _
        have hre : (z + (k : ℂ) * (T : ℂ)).re = z.re + (k : ℝ) * T := by simp
        have hbd := norm_splitMinus_bounds F hzk
        by_cases hk : k < K
        · rw [if_neg (not_le.mpr hk), add_zero]
          have hk_le : (k : ℝ) ≤ (Nat.floor (-z.re / T) : ℝ) := by
            have : k ≤ Nat.floor (-z.re / T) := Nat.lt_succ_iff.mp hk
            exact_mod_cast this
          have hfl_le : (Nat.floor (-z.re / T) : ℝ) ≤ -z.re / T :=
            Nat.floor_le (div_nonneg (by linarith) (le_of_lt hT))
          have hle0 : z.re + (k : ℝ) * T ≤ 0 := by
            have : (k : ℝ) * T ≤ -z.re := (le_div_iff₀ hT).mp (le_trans hk_le hfl_le)
            linarith
          have h1 := hbd.1 (hre ▸ hle0)
          rw [hre, abs_of_nonpos hle0] at h1
          have hexp : Real.exp (alphaWeight * -(z.re + (k : ℝ) * T)) =
              Real.exp (alphaWeight * (-z.re)) * (Real.exp (-alphaWeight * T)) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [hexp] at h1
          linarith [show a k = F.weightedNorm * Real.exp (alphaWeight * (-z.re)) * (Real.exp (-alphaWeight * T)) ^ k from rfl]
        · rw [if_pos (not_lt.mp hk)]
          have hK_le_k : K ≤ k := not_lt.mp hk
          have hltfl : -z.re / T < (K : ℝ) := by
            dsimp [K]; push_cast; exact Nat.lt_floor_add_one (-z.re / T)
          have hgt0 : 0 < z.re + (k : ℝ) * T := by
            have h1 : -z.re < (K : ℝ) * T := (div_lt_iff₀ hT).mp hltfl
            have h2 : (K : ℝ) * T ≤ (k : ℝ) * T := by
              have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK_le_k
              nlinarith
            linarith
          have h1 := hbd.2 (hre ▸ le_of_lt hgt0)
          rw [hre] at h1
          have hge_diff : ((k - K : ℕ) : ℝ) * T ≤ z.re + (k : ℝ) * T := by
            have h1' : -z.re < (K : ℝ) * T := (div_lt_iff₀ hT).mp hltfl
            have hsub : ((k - K : ℕ) : ℝ) = (k : ℝ) - (K : ℝ) := Nat.cast_sub hK_le_k
            rw [hsub]; nlinarith
          have hexp1 : Real.exp (-(2 / 5 : ℝ) * (z.re + (k : ℝ) * T)) ≤
              (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr; nlinarith
          have hexp2 : 1 ≤ Real.exp (alphaWeight * (-z.re)) :=
            Real.one_le_exp (by unfold alphaWeight; linarith)
          have ha_nn : 0 ≤ a k := by dsimp [a]; positivity
          have hb_ge : ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖ ≤ b (k - K) := by
            calc
              ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖
                  ≤ 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * (z.re + (k : ℝ) * T)) := h1
              _ ≤ 2 * F.weightedNorm * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by gcongr
              _ ≤ b (k - K) := by
                  dsimp [b]
                  have hmul1 : 2 * F.weightedNorm * 1 ≤ 2 * F.weightedNorm * Real.exp (alphaWeight * -z.re) :=
                    mul_le_mul_of_nonneg_left hexp2 (by positivity)
                  have hpos1 : 0 ≤ (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k - K) := by positivity
                  simpa [mul_one] using mul_le_mul_of_nonneg_right hmul1 hpos1
          linarith
      have hshift_sum : Summable (fun k : ℕ => if K ≤ k then b (k - K) else 0) := by
        rw [← summable_nat_add_iff K]
        convert hb_sum using 1; ext j; simp
      have htsum_shift : ∑' k : ℕ, (if K ≤ k then b (k - K) else 0) = ∑' j : ℕ, b j := by
        rw [← hshift_sum.sum_add_tsum_nat_add K]
        have hfin : ∑ i ∈ Finset.range K, (if K ≤ i then b (i - K) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i hi; rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))]
        rw [hfin, zero_add]; congr 1; ext j; simp
      have hle_sum : ∑' k : ℕ, ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖ ≤
          (∑' k : ℕ, a k) + (∑' j : ℕ, b j) := by
        calc
          ∑' k : ℕ, ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖
              ≤ ∑' k : ℕ, (a k + if K ≤ k then b (k - K) else 0) :=
                hsm.norm.tsum_le_tsum hterm (ha_sum.add hshift_sum)
          _ = (∑' k : ℕ, a k) + (∑' j : ℕ, b j) := by rw [ha_sum.tsum_add hshift_sum, htsum_shift]
      have ha_val : ∑' k : ℕ, a k =
          (1 / (1 - Real.exp (-alphaWeight * T))) * F.weightedNorm * Real.exp (alphaWeight * (-z.re)) := by
        dsimp [a]; rw [tsum_mul_left, htsum_qa]; ring
      have hb_val : ∑' j : ℕ, b j =
          (2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * (-z.re)) := by
        dsimp [b]; rw [tsum_mul_left, htsum_qb]; ring
      calc
        ‖∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ))‖
            ≤ (∑' k : ℕ, a k) + (∑' j : ℕ, b j) := le_trans hnorm_le hle_sum
        _ = (1 / (1 - Real.exp (-alphaWeight * T)) + 2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) *
              F.weightedNorm * Real.exp (alphaWeight * (-z.re)) := by rw [ha_val, hb_val]; ring
    · -- Case `0 ≤ z.re`: every term has `(z + kT).re ≥ 0`
      rw [if_neg (not_lt.mpr hx), zero_add, abs_of_nonneg hx]
      let b : ℕ → ℝ := fun k => 2 * F.weightedNorm * Real.exp (alphaWeight * z.re) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k
      have hb_sum : Summable b := hsum_qb.mul_left _
      have hterm : ∀ k : ℕ, ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖ ≤ b k := by
        intro k
        have hzk : z + (k : ℂ) * (T : ℂ) ∈ stripHalf := by
          have heq : z + (k : ℂ) * (T : ℂ) = z + (((k : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
          rw [heq]; exact add_real_mem_stripHalf hz _
        have hre : (z + (k : ℂ) * (T : ℂ)).re = z.re + (k : ℝ) * T := by simp
        have hge0 : 0 ≤ z.re + (k : ℝ) * T := by positivity
        have h1 := (norm_splitMinus_bounds F hzk).2 (hre ▸ hge0)
        rw [hre] at h1
        have hexp : Real.exp (-(2 / 5 : ℝ) * (z.re + (k : ℝ) * T)) ≤
            Real.exp (alphaWeight * z.re) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          unfold alphaWeight; nlinarith
        calc
          ‖splitMinus F (z + (k : ℂ) * (T : ℂ))‖
              ≤ 2 * F.weightedNorm * Real.exp (-(2 / 5 : ℝ) * (z.re + (k : ℝ) * T)) := h1
          _ ≤ 2 * F.weightedNorm * (Real.exp (alphaWeight * z.re) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k) := by gcongr
          _ = b k := by dsimp [b]; ring
      have hle_sum := hsm.norm.tsum_le_tsum hterm hb_sum
      have hb_val : ∑' k : ℕ, b k =
          (2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * z.re) := by
        dsimp [b]; rw [tsum_mul_left, htsum_qb]; ring
      exact le_trans (le_trans hnorm_le hle_sum) hb_val.le
  -- Combine `hplus` and `hminus` via triangle inequality
  have hsum_ind :
      (if 0 ≤ z.re then 1 / (1 - Real.exp (-alphaWeight * T)) else 0) +
      (if z.re < 0 then 1 / (1 - Real.exp (-alphaWeight * T)) else 0) =
      1 / (1 - Real.exp (-alphaWeight * T)) := by
    by_cases h : 0 ≤ z.re
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  unfold diffInverseOp diffInverseConst
  calc
    ‖(∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) -
        (∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ)))‖
        ≤ ‖∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))‖ +
          ‖∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ))‖ := norm_sub_le _ _
    _ ≤ ((if 0 ≤ z.re then 1 / (1 - Real.exp (-alphaWeight * T)) else 0) +
          2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * |z.re|) +
        ((if z.re < 0 then 1 / (1 - Real.exp (-alphaWeight * T)) else 0) +
          2 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) * F.weightedNorm * Real.exp (alphaWeight * |z.re|) :=
          add_le_add hplus hminus
    _ = (1 / (1 - Real.exp (-alphaWeight * T)) + 4 / (1 - Real.exp (-(2 / 5 : ℝ) * T))) *
          F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
          have := hsum_ind
          linear_combination (F.weightedNorm * Real.exp (alphaWeight * |z.re|)) * this

/-! ### 5. Elementary numerical bounds `diffInverseConst T ≤ 8, 10, 12` -/

lemma inv_exp_le_of_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hpos h1

lemma diffInverseConst_anti {T₁ T₂ : ℝ} (h1 : 0 < T₁) (hle : T₁ ≤ T₂) :
    diffInverseConst T₂ ≤ diffInverseConst T₁ := by
  unfold diffInverseConst
  have ha1 : 0 < 1 - Real.exp (-alphaWeight * T₁) := by
    have : Real.exp (-alphaWeight * T₁) < 1 := Real.exp_lt_one_iff.mpr (by unfold alphaWeight; nlinarith)
    linarith
  have ha2 : 1 - Real.exp (-alphaWeight * T₁) ≤ 1 - Real.exp (-alphaWeight * T₂) := by
    have : Real.exp (-alphaWeight * T₂) ≤ Real.exp (-alphaWeight * T₁) :=
      Real.exp_le_exp.mpr (by unfold alphaWeight; nlinarith)
    linarith
  have hb1 : 0 < 1 - Real.exp (-(2 / 5 : ℝ) * T₁) := by
    have : Real.exp (-(2 / 5 : ℝ) * T₁) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hb2 : 1 - Real.exp (-(2 / 5 : ℝ) * T₁) ≤ 1 - Real.exp (-(2 / 5 : ℝ) * T₂) := by
    have : Real.exp (-(2 / 5 : ℝ) * T₂) ≤ Real.exp (-(2 / 5 : ℝ) * T₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  exact add_le_add (div_le_div_of_nonneg_left zero_le_one ha1 ha2)
    (div_le_div_of_nonneg_left (by norm_num) hb1 hb2)

lemma diffInverseConst_le_of_lower {T t0 B : ℝ} (ht0 : 0 < t0) (hT : t0 ≤ T)
    (hB : 1 / (1 - 1 / (1 + alphaWeight * t0 + (alphaWeight * t0) ^ 2 / 2)) +
          4 / (1 - 1 / (1 + (2 / 5 : ℝ) * t0 + ((2 / 5 : ℝ) * t0) ^ 2 / 2)) ≤ B) :
    diffInverseConst T ≤ B := by
  refine le_trans (diffInverseConst_anti ht0 hT) ?_
  unfold diffInverseConst
  have ha_exp : Real.exp (-alphaWeight * t0) ≤ 1 / (1 + alphaWeight * t0 + (alphaWeight * t0) ^ 2 / 2) := by
    have h := inv_exp_le_of_quad (x := alphaWeight * t0) (by unfold alphaWeight; positivity)
    simpa [neg_mul] using h
  have hb_exp : Real.exp (-(2 / 5 : ℝ) * t0) ≤ 1 / (1 + (2 / 5 : ℝ) * t0 + ((2 / 5 : ℝ) * t0) ^ 2 / 2) := by
    have h := inv_exp_le_of_quad (x := (2 / 5 : ℝ) * t0) (by positivity)
    simpa [neg_mul] using h
  have hda : 0 < 1 - 1 / (1 + alphaWeight * t0 + (alphaWeight * t0) ^ 2 / 2) := by
    have hgt1 : 1 < 1 + alphaWeight * t0 + (alphaWeight * t0) ^ 2 / 2 := by unfold alphaWeight; nlinarith
    have : 1 / (1 + alphaWeight * t0 + (alphaWeight * t0) ^ 2 / 2) < 1 := (div_lt_one (by linarith)).mpr hgt1
    linarith
  have hdb : 0 < 1 - 1 / (1 + (2 / 5 : ℝ) * t0 + ((2 / 5 : ℝ) * t0) ^ 2 / 2) := by
    have hgt1 : 1 < 1 + (2 / 5 : ℝ) * t0 + ((2 / 5 : ℝ) * t0) ^ 2 / 2 := by nlinarith
    have : 1 / (1 + (2 / 5 : ℝ) * t0 + ((2 / 5 : ℝ) * t0) ^ 2 / 2) < 1 := (div_lt_one (by linarith)).mpr hgt1
    linarith
  have hle1 : 1 / (1 - Real.exp (-alphaWeight * t0)) ≤
      1 / (1 - 1 / (1 + alphaWeight * t0 + (alphaWeight * t0) ^ 2 / 2)) :=
    div_le_div_of_nonneg_left zero_le_one hda (by linarith)
  have hle2 : 4 / (1 - Real.exp (-(2 / 5 : ℝ) * t0)) ≤
      4 / (1 - 1 / (1 + (2 / 5 : ℝ) * t0 + ((2 / 5 : ℝ) * t0) ^ 2 / 2)) :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hdb (by linarith)
  linarith

lemma diffInverseConst_le_8 : diffInverseConst (2 * Real.pi) ≤ 8 := by
  apply diffInverseConst_le_of_lower (t0 := 6.28) (by norm_num)
  · linarith [Real.pi_gt_d4]
  · unfold alphaWeight; norm_num

lemma diffInverseConst_le_10 : diffInverseConst (Real.sqrt 2 * Real.pi) ≤ 10 := by
  apply diffInverseConst_le_of_lower (t0 := 4.44) (by norm_num)
  · have h2 : (1.414 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    nlinarith
  · unfold alphaWeight; norm_num

lemma diffInverseConst_le_12 {T : ℝ} (hT : 2 * Real.pi / Real.sqrt 3 ≤ T) :
    diffInverseConst T ≤ 12 := by
  apply diffInverseConst_le_of_lower (t0 := 3.62) (by norm_num)
  · have h3 : Real.sqrt 3 < (1.733 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hfrac : (3.62 : ℝ) ≤ 2 * Real.pi / Real.sqrt 3 := by
      rw [le_div_iff₀ h3pos]; nlinarith
    linarith
  · unfold alphaWeight; norm_num

/-! ### 6. Holomorphicity, reality symmetry, linearity, and telescoping of `I^{(T)}` and `I_{odd}^{(T)}` -/

lemma differentiableOn_diffInverseOp (F : HInftyAlpha) {T : ℝ} (hT : 0 < T) :
    DifferentiableOn ℂ (diffInverseOp T F) stripHalf := by
  intro z hz
  let M : ℝ := |z.re| + 1
  have hzM : z ∈ boundedStrip M := ⟨hz, by dsimp [M]; linarith⟩
  have hMnn : 0 ≤ M := by dsimp [M]; positivity
  have hlt1 : Real.exp (-(2 / 5 : ℝ) * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum_p : Summable (fun k : ℕ =>
      2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ (k + 1)) :=
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt1))).mul_left _
  have hsum_m : Summable (fun k : ℕ =>
      2 * F.weightedNorm * Real.exp ((4 / 5 : ℝ) * M) * (Real.exp (-(2 / 5 : ℝ) * T)) ^ k) :=
    (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt1).mul_left _
  have hdiff_p : DifferentiableOn ℂ
      (fun w => ∑' k : ℕ, splitPlus F (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) (boundedStrip M) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum_p _ (isOpen_boundedStrip M)
    · intro k w hw
      exact norm_splitPlus_uniform_on_boundedStrip F hT hMnn k hw
    · intro k
      have hsub : DifferentiableOn ℂ (fun w : ℂ => w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) (boundedStrip M) :=
        differentiableOn_id.sub (differentiableOn_const _)
      have hmaps : Set.MapsTo (fun w : ℂ => w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) (boundedStrip M) stripHalf := by
        intro w hw
        dsimp only
        have heq : w - ((k + 1 : ℕ) : ℂ) * (T : ℂ) = w - ((((k + 1 : ℕ) : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
        rw [heq]; exact sub_real_mem_stripHalf hw.1 _
      have hnum : DifferentiableOn ℂ (fun w => F (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) (boundedStrip M) :=
        F.holo.comp hsub hmaps
      have hden : DifferentiableOn ℂ (fun w => 1 + Complex.exp (-(w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) / 2)) (boundedStrip M) := by
        fun_prop
      exact hnum.div hden (fun w hw =>
        (logistic_ne_zero_of_abs_im_lt (by
          have hsh : |(w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)).im| < 1 / 2 := hmaps hw
          linarith [Real.pi_gt_three])).1)
  have hdiff_m : DifferentiableOn ℂ
      (fun w => ∑' k : ℕ, splitMinus F (w + (k : ℂ) * (T : ℂ))) (boundedStrip M) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum_m _ (isOpen_boundedStrip M)
    · intro k w hw
      exact norm_splitMinus_uniform_on_boundedStrip F hT hMnn k hw
    · intro k
      have hadd : DifferentiableOn ℂ (fun w : ℂ => w + (k : ℂ) * (T : ℂ)) (boundedStrip M) :=
        differentiableOn_id.add (differentiableOn_const _)
      have hmaps : Set.MapsTo (fun w : ℂ => w + (k : ℂ) * (T : ℂ)) (boundedStrip M) stripHalf := by
        intro w hw
        dsimp only
        have heq : w + (k : ℂ) * (T : ℂ) = w + (((k : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
        rw [heq]; exact add_real_mem_stripHalf hw.1 _
      have hnum : DifferentiableOn ℂ (fun w => F (w + (k : ℂ) * (T : ℂ))) (boundedStrip M) :=
        F.holo.comp hadd hmaps
      have hden : DifferentiableOn ℂ (fun w => 1 + Complex.exp ((w + (k : ℂ) * (T : ℂ)) / 2)) (boundedStrip M) := by
        fun_prop
      exact hnum.div hden (fun w hw =>
        (logistic_ne_zero_of_abs_im_lt (by
          have hsh : |(w + (k : ℂ) * (T : ℂ)).im| < 1 / 2 := hmaps hw
          linarith [Real.pi_gt_three])).2)
  exact ((hdiff_p.sub hdiff_m).differentiableAt ((isOpen_boundedStrip M).mem_nhds hzM)).differentiableWithinAt

lemma real_sym_diffInverseOp (F : HInftyAlpha) {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ∈ stripHalf) :
    starRingEnd ℂ (diffInverseOp T F (starRingEnd ℂ z)) = diffInverseOp T F z := by
  unfold diffInverseOp
  rw [map_sub]
  have hp : starRingEnd ℂ (∑' k : ℕ, splitPlus F (starRingEnd ℂ z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) =
      ∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) := by
    have hconj : starRingEnd ℂ (∑' k : ℕ, splitPlus F (starRingEnd ℂ z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) =
        ∑' k : ℕ, starRingEnd ℂ (splitPlus F (starRingEnd ℂ z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) :=
      ContinuousLinearMap.map_tsum Complex.conjCLE.toContinuousLinearMap
        (summable_splitPlus F hT (conj_mem_stripHalf hz))
    rw [hconj]
    congr 1; ext k
    dsimp [splitPlus]
    rw [map_div₀, map_add, map_one, ← Complex.exp_conj]
    have harg : starRingEnd ℂ z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) =
        starRingEnd ℂ (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) := by simp
    have hzk : z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) ∈ stripHalf := by
      have heq : z - ((k + 1 : ℕ) : ℂ) * (T : ℂ) = z - ((((k + 1 : ℕ) : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
      rw [heq]; exact sub_real_mem_stripHalf hz _
    rw [harg, F.real_sym _ hzk]
    congr 2; simp [map_ofNat]
  have hm : starRingEnd ℂ (∑' k : ℕ, splitMinus F (starRingEnd ℂ z + (k : ℂ) * (T : ℂ))) =
      ∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ)) := by
    have hconj : starRingEnd ℂ (∑' k : ℕ, splitMinus F (starRingEnd ℂ z + (k : ℂ) * (T : ℂ))) =
        ∑' k : ℕ, starRingEnd ℂ (splitMinus F (starRingEnd ℂ z + (k : ℂ) * (T : ℂ))) :=
      ContinuousLinearMap.map_tsum Complex.conjCLE.toContinuousLinearMap
        (summable_splitMinus F hT (conj_mem_stripHalf hz))
    rw [hconj]
    congr 1; ext k
    dsimp [splitMinus]
    rw [map_div₀, map_add, map_one, ← Complex.exp_conj]
    have harg : starRingEnd ℂ z + (k : ℂ) * (T : ℂ) =
        starRingEnd ℂ (z + (k : ℂ) * (T : ℂ)) := by simp
    have hzk : z + (k : ℂ) * (T : ℂ) ∈ stripHalf := by
      have heq : z + (k : ℂ) * (T : ℂ) = z + (((k : ℝ) * T : ℝ) : ℂ) := by push_cast; rfl
      rw [heq]; exact add_real_mem_stripHalf hz _
    rw [harg, F.real_sym _ hzk]
    congr 2; simp [map_ofNat]
  rw [hp, hm]

lemma splitPlus_add_splitMinus (F : ℂ → ℂ) {z : ℂ} (hz : z ∈ stripHalf) :
    splitPlus F z + splitMinus F z = F z := by
  unfold splitPlus splitMinus
  have hlt : |z.im| < 2 * Real.pi := by
    have : |z.im| < 1 / 2 := hz
    linarith [Real.pi_gt_three]
  have hne := logistic_ne_zero_of_abs_im_lt hlt
  have hmul : Complex.exp (-z / 2) * Complex.exp (z / 2) = 1 := by
    rw [← Complex.exp_add]
    have : -z / 2 + z / 2 = 0 := by ring
    rw [this, Complex.exp_zero]
  have h1 : 1 + Complex.exp (-z / 2) ≠ 0 := hne.1
  have h2 : 1 + Complex.exp (z / 2) ≠ 0 := hne.2
  rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
  linear_combination -(F z) * hmul

lemma diffInverseOp_telescope (F : HInftyAlpha) {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ∈ stripHalf) :
    diffInverseOp T F (z + (T : ℂ)) - diffInverseOp T F z = F z := by
  unfold diffInverseOp
  have hzT : z + (T : ℂ) ∈ stripHalf := add_real_mem_stripHalf hz T
  have hsp_shift : (fun k : ℕ => splitPlus F ((z + (T : ℂ)) - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) =
      fun k : ℕ => splitPlus F (z - (k : ℂ) * (T : ℂ)) := by
    ext k; congr 1; push_cast; ring
  have hsm_shift : (fun k : ℕ => splitMinus F ((z + (T : ℂ)) + (k : ℂ) * (T : ℂ))) =
      fun k : ℕ => splitMinus F (z + ((k + 1 : ℕ) : ℂ) * (T : ℂ)) := by
    ext k; congr 1; push_cast; ring
  have hsum_p0 : Summable (fun k : ℕ => splitPlus F (z - (k : ℂ) * (T : ℂ))) := by
    rw [← hsp_shift]; exact summable_splitPlus F hT hzT
  have hsum_m0 : Summable (fun k : ℕ => splitMinus F (z + (k : ℂ) * (T : ℂ))) :=
    summable_splitMinus F hT hz
  have hp_eq : ∑' k : ℕ, splitPlus F ((z + (T : ℂ)) - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) =
      splitPlus F z + ∑' k : ℕ, splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) := by
    rw [hsp_shift, hsum_p0.tsum_eq_zero_add]
    simp
  have hm_eq : ∑' k : ℕ, splitMinus F (z + (k : ℂ) * (T : ℂ)) =
      splitMinus F z + ∑' k : ℕ, splitMinus F ((z + (T : ℂ)) + (k : ℂ) * (T : ℂ)) := by
    rw [hsum_m0.tsum_eq_zero_add, ← hsm_shift]
    simp
  rw [hp_eq, hm_eq]
  have hsum := splitPlus_add_splitMinus F hz
  linear_combination hsum

lemma diffInverseOp_linear {T : ℝ} (hT : 0 < T) (F G : HInftyAlpha) (a b : ℝ)
    {z : ℂ} (hz : z ∈ stripHalf) :
    diffInverseOp T (fun w => (a : ℂ) * F w + (b : ℂ) * G w) z =
      (a : ℂ) * diffInverseOp T F z + (b : ℂ) * diffInverseOp T G z := by
  unfold diffInverseOp
  have hspF := summable_splitPlus F hT hz
  have hspG := summable_splitPlus G hT hz
  have hsmF := summable_splitMinus F hT hz
  have hsmG := summable_splitMinus G hT hz
  have hp : (fun k : ℕ => splitPlus (fun w => (a : ℂ) * F w + (b : ℂ) * G w) (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) =
      fun k : ℕ => (a : ℂ) * splitPlus F (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) +
                   (b : ℂ) * splitPlus G (z - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) := by
    ext k; unfold splitPlus; ring
  have hm : (fun k : ℕ => splitMinus (fun w => (a : ℂ) * F w + (b : ℂ) * G w) (z + (k : ℂ) * (T : ℂ))) =
      fun k : ℕ => (a : ℂ) * splitMinus F (z + (k : ℂ) * (T : ℂ)) +
                   (b : ℂ) * splitMinus G (z + (k : ℂ) * (T : ℂ)) := by
    ext k; unfold splitMinus; ring
  rw [hp, hm, (hspF.mul_left _).tsum_add (hspG.mul_left _),
      (hsmF.mul_left _).tsum_add (hsmG.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  ring

/-- Packaged `HInftyAlpha` operator `I^{(T)} : H^∞_{1/10} → H^∞_{1/10}`. -/
noncomputable def diffInverseHInfty (T : ℝ) (hT : 0 < T) (F : HInftyAlpha) : HInftyAlpha :=
  mkHInftyAlpha (diffInverseOp T F)
    (differentiableOn_diffInverseOp F hT)
    (fun z hz => real_sym_diffInverseOp F hT hz)
    ⟨diffInverseConst T * F.weightedNorm, fun z hz => by
      have h := norm_diffInverseOp_le F hT hz
      have hpos := Real.exp_pos (-alphaWeight * |z.re|)
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
      have hcancel : Real.exp (-alphaWeight * |z.re|) *
          (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|)) =
          diffInverseConst T * F.weightedNorm := by
        have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          Real.exp (-alphaWeight * |z.re|) *
              (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|))
              = diffInverseConst T * F.weightedNorm *
                  (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
          _ = diffInverseConst T * F.weightedNorm := by rw [this, mul_one]
      exact hmul.trans_eq hcancel⟩

/-- Packaged `HInftyAlpha` odd operator `I_{odd}^{(T)} : H^∞_{1/10} → H^{∞,odd}_{1/10}`. -/
noncomputable def diffInverseOddHInfty (T : ℝ) (hT : 0 < T) (F : HInftyAlpha) : HInftyAlpha :=
  mkHInftyAlpha (diffInverseOddOp T F)
    (by
      unfold diffInverseOddOp
      have h1 := differentiableOn_diffInverseOp F hT
      have h2 : DifferentiableOn ℂ (fun z => diffInverseOp T F (-z)) stripHalf :=
        h1.comp (differentiableOn_neg stripHalf) (fun z hz => neg_mem_stripHalf hz)
      exact (differentiableOn_const _).mul (h1.sub h2))
    (fun z hz => by
      unfold diffInverseOddOp
      rw [map_mul, map_sub]
      have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        rw [map_div₀, map_one, map_ofNat]
      have hneg : -(starRingEnd ℂ z) = starRingEnd ℂ (-z) := by simp
      rw [hhalf, hneg, real_sym_diffInverseOp F hT hz, real_sym_diffInverseOp F hT (neg_mem_stripHalf hz)])
    ⟨diffInverseConst T * F.weightedNorm, fun z hz => by
      unfold diffInverseOddOp
      have h1 := norm_diffInverseOp_le F hT hz
      have h2 := norm_diffInverseOp_le F hT (neg_mem_stripHalf hz)
      have hre : |(-z).re| = |z.re| := by simp
      rw [hre] at h2
      have hsub : ‖(1 / 2 : ℂ) * (diffInverseOp T F z - diffInverseOp T F (-z))‖ ≤
          diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
        rw [norm_mul]
        have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        rw [hhalf]
        have htri : ‖diffInverseOp T F z - diffInverseOp T F (-z)‖ ≤
            ‖diffInverseOp T F z‖ + ‖diffInverseOp T F (-z)‖ := norm_sub_le _ _
        linarith
      have hpos := Real.exp_pos (-alphaWeight * |z.re|)
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hpos)
      have hcancel : Real.exp (-alphaWeight * |z.re|) *
          (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|)) =
          diffInverseConst T * F.weightedNorm := by
        have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          Real.exp (-alphaWeight * |z.re|) *
              (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|))
              = diffInverseConst T * F.weightedNorm *
                  (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
          _ = diffInverseConst T * F.weightedNorm := by rw [this, mul_one]
      exact hmul.trans_eq hcancel⟩

lemma diffInverseHInfty_weightedNorm_le {T : ℝ} (hT : 0 < T) (F : HInftyAlpha) :
    (diffInverseHInfty T hT F).weightedNorm ≤ diffInverseConst T * F.weightedNorm := by
  apply HInftyAlpha.weightedNorm_le
  intro z hz
  rw [diffInverseHInfty, mkHInftyAlpha_apply hz]
  have h := norm_diffInverseOp_le F hT hz
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos (-alphaWeight * |z.re|)))
  have hcancel : Real.exp (-alphaWeight * |z.re|) *
      (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|)) =
      diffInverseConst T * F.weightedNorm := by
    have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-alphaWeight * |z.re|) *
          (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|))
          = diffInverseConst T * F.weightedNorm *
              (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
      _ = diffInverseConst T * F.weightedNorm := by rw [this, mul_one]
  exact hmul.trans_eq hcancel

lemma diffInverseOddHInfty_weightedNorm_le {T : ℝ} (hT : 0 < T) (F : HInftyAlpha) :
    (diffInverseOddHInfty T hT F).weightedNorm ≤ diffInverseConst T * F.weightedNorm := by
  apply HInftyAlpha.weightedNorm_le
  intro z hz
  rw [diffInverseOddHInfty, mkHInftyAlpha_apply hz]
  unfold diffInverseOddOp
  have h1 := norm_diffInverseOp_le F hT hz
  have h2 := norm_diffInverseOp_le F hT (neg_mem_stripHalf hz)
  have hre : |(-z).re| = |z.re| := by simp
  rw [hre] at h2
  have hsub : ‖(1 / 2 : ℂ) * (diffInverseOp T F z - diffInverseOp T F (-z))‖ ≤
      diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|) := by
    rw [norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    linarith [norm_sub_le (diffInverseOp T F z) (diffInverseOp T F (-z))]
  have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt (Real.exp_pos (-alphaWeight * |z.re|)))
  have hcancel : Real.exp (-alphaWeight * |z.re|) *
      (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|)) =
      diffInverseConst T * F.weightedNorm := by
    have : Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-alphaWeight * |z.re|) *
          (diffInverseConst T * F.weightedNorm * Real.exp (alphaWeight * |z.re|))
          = diffInverseConst T * F.weightedNorm *
              (Real.exp (-alphaWeight * |z.re|) * Real.exp (alphaWeight * |z.re|)) := by ring
      _ = diffInverseConst T * F.weightedNorm := by rw [this, mul_one]
  exact hmul.trans_eq hcancel

/-- **Lemma 3.1** (proved completely from Lean's standard foundations). -/
theorem lemma_3_1_difference_inverse_proved
    (T : ℝ) (hT : 2 * Real.pi / Real.sqrt 3 ≤ T ∧ T ≤ 2 * Real.pi) :
    ((∀ z : ℂ, |z.im| < 2 * Real.pi →
        1 + Complex.exp (-z / 2) ≠ 0 ∧ 1 + Complex.exp (z / 2) ≠ 0) ∧
     1 + Complex.exp (-(2 * Real.pi * Complex.I) / 2) = 0 ∧
     1 + Complex.exp ((2 * Real.pi * Complex.I) / 2) = 0) ∧
    (∀ F G : HInftyAlpha, ∀ a b : ℝ, ∀ z ∈ stripHalf,
      diffInverseOp T (fun w => (a : ℂ) * F w + (b : ℂ) * G w) z =
        (a : ℂ) * diffInverseOp T F z + (b : ℂ) * diffInverseOp T G z ∧
      diffInverseOddOp T (fun w => (a : ℂ) * F w + (b : ℂ) * G w) z =
        (a : ℂ) * diffInverseOddOp T F z + (b : ℂ) * diffInverseOddOp T G z) ∧
    (∀ F : HInftyAlpha,
      ∃ IF IoddF : HInftyAlpha,
        (∀ z ∈ stripHalf, IF z = diffInverseOp T F z) ∧
        (∀ z ∈ stripHalf, IoddF z = diffInverseOddOp T F z) ∧
        IsOddOnStrip IoddF ∧
        IF.weightedNorm ≤ 12 * F.weightedNorm ∧
        IoddF.weightedNorm ≤ 12 * F.weightedNorm ∧
        (T = 2 * Real.pi →
          IF.weightedNorm ≤ 8 * F.weightedNorm ∧ IoddF.weightedNorm ≤ 8 * F.weightedNorm) ∧
        (T = Real.sqrt 2 * Real.pi →
          IF.weightedNorm ≤ 10 * F.weightedNorm ∧ IoddF.weightedNorm ≤ 10 * F.weightedNorm) ∧
        (T = 2 * Real.pi / Real.sqrt 3 →
          IF.weightedNorm ≤ 12 * F.weightedNorm ∧ IoddF.weightedNorm ≤ 12 * F.weightedNorm) ∧
        (∀ z ∈ stripHalf, IF (z + (T : ℂ)) - IF z = F z) ∧
        ((∀ z ∈ stripHalf, F (-z - (T : ℂ)) = F z) →
          ∀ z ∈ stripHalf, IoddF (z + (T : ℂ)) - IoddF z = F z)) := by
  have hTpos : 0 < T := lt_of_lt_of_le (div_pos (by linarith [Real.pi_pos]) (Real.sqrt_pos.mpr (by norm_num))) hT.1
  refine ⟨⟨fun _ hz => logistic_ne_zero_of_abs_im_lt hz, logistic_poles_at_two_pi_I.1,
           logistic_poles_at_two_pi_I.2⟩, ?_, ?_⟩
  · intro F G a b z hz
    refine ⟨diffInverseOp_linear hTpos F G a b hz, ?_⟩
    unfold diffInverseOddOp
    rw [diffInverseOp_linear hTpos F G a b hz, diffInverseOp_linear hTpos F G a b (neg_mem_stripHalf hz)]
    ring
  · intro F
    let IF := diffInverseHInfty T hTpos F
    let IoddF := diffInverseOddHInfty T hTpos F
    have hFnn : 0 ≤ F.weightedNorm := F.weightedNorm_nonneg
    have h12 := diffInverseConst_le_12 hT.1
    refine ⟨IF, IoddF, fun z hz => mkHInftyAlpha_apply hz, fun z hz => mkHInftyAlpha_apply hz, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      dsimp only [IoddF, diffInverseOddHInfty]
      rw [mkHInftyAlpha_apply (neg_mem_stripHalf hz), mkHInftyAlpha_apply hz]
      unfold diffInverseOddOp; simp; ring
    · exact le_trans (diffInverseHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right h12 hFnn)
    · exact le_trans (diffInverseOddHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right h12 hFnn)
    · rintro rfl
      exact ⟨le_trans (diffInverseHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right diffInverseConst_le_8 hFnn),
             le_trans (diffInverseOddHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right diffInverseConst_le_8 hFnn)⟩
    · rintro rfl
      exact ⟨le_trans (diffInverseHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right diffInverseConst_le_10 hFnn),
             le_trans (diffInverseOddHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right diffInverseConst_le_10 hFnn)⟩
    · rintro rfl
      exact ⟨le_trans (diffInverseHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right h12 hFnn),
             le_trans (diffInverseOddHInfty_weightedNorm_le hTpos F) (mul_le_mul_of_nonneg_right h12 hFnn)⟩
    · intro z hz
      dsimp only [IF, diffInverseHInfty]
      rw [mkHInftyAlpha_apply (add_real_mem_stripHalf hz T), mkHInftyAlpha_apply hz]
      exact diffInverseOp_telescope F hTpos hz
    · intro hsym z hz
      dsimp only [IoddF, diffInverseOddHInfty]
      rw [mkHInftyAlpha_apply (add_real_mem_stripHalf hz T), mkHInftyAlpha_apply hz]
      unfold diffInverseOddOp
      have h1 := diffInverseOp_telescope F hTpos hz
      have hmzT : -z - (T : ℂ) ∈ stripHalf := sub_real_mem_stripHalf (neg_mem_stripHalf hz) T
      have h2 := diffInverseOp_telescope F hTpos hmzT
      have hsimp : (-z - (T : ℂ)) + (T : ℂ) = -z := by ring
      have hsimp2 : -(z + (T : ℂ)) = -z - (T : ℂ) := by ring
      rw [hsimp] at h2
      rw [hsimp2]
      have h3 := hsym z hz
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * h3

end BKFTorus.Proofs
