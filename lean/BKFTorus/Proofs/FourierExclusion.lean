module

/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.RiemannInvariant
public import BKFTorus.Defs.TorusMetric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.ComputeDegree
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Harmonic.Liouville
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace BKFTorus.Proofs
open scoped ContDiff Topology
open MeasureTheory Set
noncomputable section

private abbrev Coord := Fin 2 → ℝ

private def coordCLM (Γ : Lattice2D) : Coord →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ).smulRight Γ.e1 +
    (ContinuousLinearMap.proj 1 : Coord →L[ℝ] ℝ).smulRight Γ.e2

private theorem coordCLM_apply (Γ : Lattice2D) (t : Coord) : coordCLM Γ t = Γ.coordMap t := rfl

private def cell : Set Coord := {t | ∀ i, t i ∈ Ioc 0 1}

private theorem cell_ae : cell =ᵐ[volume] Icc (0 : Coord) 1 := by
  rw [volume_pi]
  simpa [cell, Set.pi] using (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ)) (f := (0:Coord)) (g := (1:Coord)))

private def torusMean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) (f : ℂ → E) : E := ∫ t in cell, f (Γ.coordMap t)

private theorem mean_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    torusMean Γ (fun z => f z + g z) = torusMean Γ f + torusMean Γ g := by
  unfold torusMean
  simp_rw [setIntegral_congr_set cell_ae]
  exact integral_add ((hf.comp Γ.continuous_coordMap).integrableOn_Icc) ((hg.comp Γ.continuous_coordMap).integrableOn_Icc)

private theorem torus_bounded {E : Type} [PseudoMetricSpace E] (Γ : Lattice2D)
    {f : ℂ → E} (hf : Continuous f) (hp : IsLatticePeriodic Γ f) : Bornology.IsBounded (range f) := by
  have hc := isCompact_Icc (α := Coord) (a := 0) (b := 1)
  apply (hc.image (hf.comp Γ.continuous_coordMap)).isBounded.subset
  rintro _ ⟨z,rfl⟩
  obtain ⟨t,ht,m,n,eq⟩ := Γ.exists_unit_shift z
  exact ⟨t, ⟨fun i => (ht i).1, fun i => (ht i).2⟩, by rw [eq, hp]; rfl⟩

private theorem mean_deriv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) (f : ℂ → E) (hf : ContDiff ℝ 1 f) (hp : IsLatticePeriodic Γ f) (v : ℂ) :
    torusMean Γ (fun z => fderiv ℝ f z v) = 0 := by
  let F := fun i : Fin 2 => fun t : Coord => (Γ.coordInv v i) • f (coordCLM Γ t)
  let D := fun i : Fin 2 => fun t : Coord =>
    (Γ.coordInv v i) • (fderiv ℝ f (coordCLM Γ t) ∘L coordCLM Γ)
  have df (i t) : HasFDerivAt (F i) (D i t) t :=
    ((hf.differentiable (by norm_num) _).hasFDerivAt.comp t (coordCLM Γ).hasFDerivAt).const_smul _
  have sumD (t : Coord) : (∑ i, D i t (Pi.single i 1)) = fderiv ℝ f (Γ.coordMap t) v := by
    simp only [Fin.sum_univ_two, D, smul_apply, ContinuousLinearMap.comp_apply]
    have h (i : Fin 2) : coordCLM Γ (Pi.single i 1) = ![Γ.e1,Γ.e2] i := by
      fin_cases i <;> simp [coordCLM]
    rw [h,h]
    change Γ.coordInv v 0 • fderiv ℝ f (Γ.coordMap t) Γ.e1 +
      Γ.coordInv v 1 • fderiv ℝ f (Γ.coordMap t) Γ.e2 = _
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Γ.coordMap_coordInv v)
  have hc (i) : Continuous (F i) :=
    (hf.continuous.comp (coordCLM Γ).continuous).const_smul _
  have hder : Continuous (fun t : Coord => fderiv ℝ f (Γ.coordMap t) v) :=
    (hf.continuous_fderiv (by norm_num)).comp Γ.continuous_coordMap |>.clm_apply continuous_const
  have hint : IntegrableOn (fun t : Coord => ∑ i, D i t (Pi.single i 1)) (Icc 0 1) := by
    simp_rw [sumD]
    exact hder.integrableOn_Icc
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (n := 1) (0:Coord) 1
    (by intro i; norm_num) F D ∅ countable_empty (fun i => (hc i).continuousOn)
    (fun t _ i => df i t) hint
  have face (i : Fin 2) (x : Fin 1 → ℝ) :
      F i (i.insertNth 1 x) = F i (i.insertNth 0 x) := by
    unfold F
    congr 1
    have diff : (i.insertNth 1 x : Coord) = i.insertNth 0 x + Pi.single i 1 := by
      ext j
      by_cases hij : i = j
      · subst j; simp
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        simp
    rw [diff, map_add]
    fin_cases i
    · simpa [coordCLM, Lattice2D.coordMap] using hp (coordCLM Γ (Fin.insertNth 0 0 x)) 1 0
    · simpa [coordCLM, Lattice2D.coordMap] using hp (coordCLM Γ (Fin.insertNth 1 0 x)) 0 1
  simp_rw [sumD] at hdiv
  unfold torusMean
  rw [setIntegral_congr_set cell_ae, hdiv]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  exact face i x


private theorem periodic_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) (f : ℂ → E) (hp : IsLatticePeriodic Γ f) (v : ℂ) :
    IsLatticePeriodic Γ (fun z => fderiv ℝ f z v) := by
  intro z m n
  let a := (m:ℝ) • Γ.e1 + (n:ℝ) • Γ.e2
  have hh : (fun z => f (z+a)) = f := funext (fun w => by simpa [a,add_assoc] using hp w m n)
  change fderiv ℝ f (z + (m:ℝ) • Γ.e1 + (n:ℝ) • Γ.e2) v = _
  rw [add_assoc, ← fderiv_comp_add_right a, hh]

private def innerCLM (k : ℂ) : ℂ →L[ℝ] ℝ := k.re • Complex.reCLM + k.im • Complex.imCLM

private def phase (k z : ℂ) := Complex.exp (-Complex.I * (rInner k z : ℂ))
private theorem phase_diff (k : ℂ) : ContDiff ℝ 1 (phase k) := by
  change ContDiff ℝ 1 (fun z => Complex.exp (-Complex.I * Complex.ofRealCLM (innerCLM k z)))
  fun_prop

private theorem phase_period (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k) :
    IsLatticePeriodic Γ (phase k) := by
  intro z m n
  let a := (m:ℝ) • Γ.e1 + (n:ℝ) • Γ.e2
  obtain ⟨l,hl⟩ := hk a ⟨m,n,rfl⟩
  have hadd : rInner k (z + a) = rInner k z + rInner k a := (innerCLM k).map_add z a
  change phase k (z + (m:ℝ) • Γ.e1 + (n:ℝ) • Γ.e2) = _
  rw [add_assoc]
  change phase k (z+a) = _
  simp only [phase,hadd,hl,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [show -Complex.I * ((2*Real.pi*(l:ℝ):ℝ):ℂ) = ((-l:ℤ):ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

private theorem phase_deriv (k z v : ℂ) :
    fderiv ℝ (phase k) z v = (-Complex.I * (rInner k v : ℂ)) * phase k z := by
  let L := (-Complex.I) • (Complex.ofRealCLM ∘L innerCLM k)
  have ha : HasFDerivAt (phase k) _ z :=
    ((Complex.hasDerivAt_exp (L z)).hasFDerivAt.restrictScalars ℝ).comp z L.hasFDerivAt
  rw [ha.fderiv]
  simp [L,innerCLM,phase,rInner,Lattice2D.rInner,smul_eq_mul]
  ring_nf

private theorem continuous_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiff ℝ 1 f) (v : ℂ) :
    Continuous (fun z => fderiv ℝ f z v) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Differentiation on a periodic fundamental parallelogram multiplies each Fourier coefficient
by the corresponding directional frequency. -/
private theorem fourier_D (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k)
    (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hp : IsLatticePeriodic Γ f) (v : ℂ) :
    torusFourierCoeff Γ (fun z => fderiv ℝ f z v) k =
      (Complex.I * (rInner k v : ℂ)) * torusFourierCoeff Γ f k := by
  let c := -Complex.I * (rInner k v : ℂ)
  let g := fun z => phase k z * f z
  have hg : ContDiff ℝ 1 g := (phase_diff k).mul hf
  have hgp : IsLatticePeriodic Γ g := fun z m n => by simp only [g,hp z m n,phase_period Γ hk z m n]
  have h := mean_deriv_zero Γ g hg hgp v
  have he (z) : fderiv ℝ g z v =
      (phase k z * fderiv ℝ f z v) + c * (phase k z * f z) := by
    have dl := ((phase_diff k).differentiable (by norm_num) z).hasFDerivAt
    have dr := (hf.differentiable (by norm_num) z).hasFDerivAt
    erw [(dl.mul dr).fderiv]
    simp [phase_deriv,smul_eq_mul,c]
    ring
  simp_rw [he] at h
  rw [mean_add Γ (f := fun z => phase k z * fderiv ℝ f z v) (g := fun z => c * (phase k z * f z)) ((phase_diff k).continuous.mul (continuous_dir hf v))
    (continuous_const.mul hg.continuous)] at h
  change torusFourierCoeff Γ (fun z => fderiv ℝ f z v) k +
      (∫ t in cell, c * (phase k (Γ.coordMap t) * f (Γ.coordMap t))) = 0 at h
  rw [integral_const_mul] at h
  change _ + c * torusFourierCoeff Γ f k = 0 at h
  dsimp [c] at h
  linear_combination h


private theorem nonconstant_of_mode (Γ : Lattice2D) (Λ : ℂ → ℝ) {k : ℂ}
    (hk : Γ.dualMem k) (hk0 : k ≠ 0) (hm : torusFourierCoeffR Γ Λ k ≠ 0) :
    ¬ ∀ z, Λ z = Λ 0 := by
  intro hc
  have hh : Λ = fun _ => Λ 0 := funext hc
  let f := fun _ : ℂ => ((Λ 0 : ℝ) : ℂ)
  have h := fourier_D Γ hk f contDiff_const (fun _ _ _ => rfl) k
  have hl : torusFourierCoeff Γ (fun z => fderiv ℝ f z k) k = 0 := by simp [f, torusFourierCoeff]
  rw [hl] at h
  have hi : rInner k k ≠ 0 := by
    change k.re*k.re + k.im*k.im ≠ 0
    exact fun ht => hk0 (Complex.normSq_eq_zero.mp ht)
  have ha := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hi))
  apply hm
  change torusFourierCoeff Γ (fun z => (Λ z:ℂ)) k = 0
  have eq : (fun z => (Λ z:ℂ)) = f := funext (fun z => congrArg Complex.ofReal (hc z))
  rwa [eq]

private theorem nonneg_mean_zero (Γ : Lattice2D) (g : ℂ → ℝ)
    (hg : Continuous g) (hp : IsLatticePeriodic Γ g) (hn : ∀ z, 0 ≤ g z)
    (hm : torusMean Γ g = 0) : ∀ z, g z = 0 := by
  let K := Icc (0:Coord) 1
  have hgc := hg.comp Γ.continuous_coordMap
  have hcl : K ⊆ closure (interior K) := by
    change Icc _ _ ⊆ _
    dsimp only [K]
    rw [← pi_univ_Icc, interior_pi_set finite_univ, closure_pi_set]
    simp [interior_Icc, closure_Ioo]
  unfold torusMean at hm
  rw [setIntegral_congr_set cell_ae] at hm
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => hn (Γ.coordMap x))
    (hgc.integrableOn_Icc (a := (0:Coord)) (b := 1))).mp hm
  have he := Measure.eqOn_of_ae_eq hae hgc.continuousOn continuousOn_const hcl
  intro z
  obtain ⟨t,ht,m,n,eq⟩ := Γ.exists_unit_shift z
  rw [eq,hp]
  exact he ⟨fun i => (ht i).1,fun i => (ht i).2⟩

private theorem constant_if_laplacian_nonneg (Γ : Lattice2D) (u : ℂ → ℝ)
    (hu : ContDiff ℝ 2 u) (hp : IsLatticePeriodic Γ u) (hn : ∀ z, 0 ≤ laplacian u z) :
    ∀ z, u z = u 0 := by
  have hd (v : ℂ) : ContDiff ℝ 1 (fun z => fderiv ℝ u z v) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hper := periodic_deriv Γ u hp
  have hx := mean_deriv_zero Γ (partialX u) (hd 1) (hper 1) 1
  have hy := mean_deriv_zero Γ (partialY u) (hd Complex.I) (hper Complex.I) Complex.I
  have hdx := continuous_dir (hd 1) 1
  have hdy := continuous_dir (hd Complex.I) Complex.I
  have hc : Continuous (laplacian u) := hdx.add hdy
  have hmean : torusMean Γ (laplacian u) = 0 := by
    change torusMean Γ (fun z => partialX (partialX u) z + partialY (partialY u) z) = 0
    exact (mean_add Γ hdx hdy).trans ((congrArg₂ (·+·) hx hy).trans (zero_add 0))
  have hper2 : IsLatticePeriodic Γ (laplacian u) := by
    intro z m n
    exact congrArg₂ (·+·) (periodic_deriv Γ _ (hper 1) 1 z m n)
      (periodic_deriv Γ _ (hper Complex.I) Complex.I z m n)
  have hzero := nonneg_mean_zero Γ _ hc hper2 hn hmean
  have hdfu : Differentiable ℝ (fderiv ℝ u) := (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have harmonic : InnerProductSpace.HarmonicOnNhd u univ := by
    intro z _
    refine ⟨hu.contDiffAt, Filter.Eventually.of_forall (fun w => ?_)⟩
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    have hz := hzero w
    unfold laplacian partialX partialY at hz
    simp only [fderiv_clm_apply (hdfu w) (differentiableAt_const _)] at hz
    simpa [iteratedFDeriv_two_apply] using hz
  exact fun z => InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant u harmonic
    (torus_bounded Γ hu.continuous hp) z 0

theorem theorem_2_3_part1_curvature_signs_proved
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0) :
    (∀ z, gaussianCurvature Λ z = -laplacian (fun w => Real.log (Λ w)) z / (2 * Λ z)) ∧
    (∃ zpos : ℂ, 0 < gaussianCurvature Λ zpos) ∧
    (∃ zneg : ℂ, gaussianCurvature Λ zneg < 0) := by
  let u := fun w => Real.log (Λ w)
  have hu : ContDiff ℝ 2 u := hΛ_c2.log (fun z => (hΛ_pos z).ne')
  have hp : IsLatticePeriodic Γ u := fun z m n => congrArg Real.log (hΛ_per z m n)
  have hc := nonconstant_of_mode Γ Λ hk_dual.1 hk_lines.1 hk_nz.1
  have hK := gaussianCurvature_eq_proved Λ hΛ_c2 hΛ_pos
  have hnon : ¬ ∀ z, u z = u 0 := fun he => hc (fun z => Real.log_injOn_pos (hΛ_pos z) (hΛ_pos 0) (he z))
  refine ⟨hK, ?_, ?_⟩
  · by_contra! h
    apply hnon
    apply constant_if_laplacian_nonneg Γ u hu hp
    intro z
    have hh := h z
    rw [hK] at hh
    have := (div_le_iff₀ (mul_pos (by norm_num) (hΛ_pos z))).mp hh
    change 0 ≤ BKFTorus.laplacian (fun w => Real.log (Λ w)) z
    linarith
  · by_contra! h
    have hn (z) : 0 ≤ laplacian (fun w => -u w) z := by
      have hh := h z
      rw [hK] at hh
      have := (le_div_iff₀ (mul_pos (by norm_num) (hΛ_pos z))).mp hh
      change 0 ≤ fderiv ℝ (fun y => fderiv ℝ (fun w => -u w) y 1) z 1 +
        fderiv ℝ (fun y => fderiv ℝ (fun w => -u w) y Complex.I) z Complex.I
      simp only [fderiv_fun_neg, neg_apply]
      change 0 * (2 * Λ z) ≤ -(partialX (partialX u) z + partialY (partialY u) z) at this
      unfold partialX partialY at this
      linarith only [this]
    have he := constant_if_laplacian_nonneg Γ _ hu.neg (fun z m n => congrArg Neg.neg (hp z m n)) hn
    exact hnon fun z => neg_injective (he z)


private theorem spectral_line {x y : ℂ} (hy : y ≠ 0)
    (h : x.re*y.im = x.im*y.re) : ∃ t : ℝ, x = (t : ℂ)*y := by
  by_cases hn : y.re = 0
  · have hi : y.im ≠ 0 := fun hz => hy (Complex.ext hn hz)
    refine ⟨x.im/y.im, Complex.ext ?_ ?_⟩
    · simp [hn] at h ⊢
      exact h.resolve_right hi
    · simp [hi]
  · refine ⟨x.re/y.re, Complex.ext ?_ ?_⟩
    · simp [hn]
    · simp
      field_simp [hn]
      linarith

private theorem coeff_D_real (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k)
    (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f) (hp : IsLatticePeriodic Γ f) (v : ℂ) :
    torusFourierCoeffR Γ (fun z => fderiv ℝ f z v) k =
      (Complex.I * (rInner k v : ℂ)) * torusFourierCoeffR Γ f k := by
  have hd (z : ℂ) : fderiv ℝ (fun z => (f z:ℂ)) z v = (fderiv ℝ f z v : ℂ) :=
    congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (Complex.ofRealCLM.hasFDerivAt.comp z
      (hf.differentiable (by norm_num) z).hasFDerivAt).fderiv
  simpa only [torusFourierCoeffR, hd] using fourier_D Γ hk (fun z => (f z:ℂ))
    (Complex.ofRealCLM.contDiff.comp hf) (fun z m n => congrArg Complex.ofReal (hp z m n)) v

private theorem CLM_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : ℂ →L[ℝ] E) (v : ℂ) :
    D v = v.re • D 1 + v.im • D Complex.I := by
  conv_lhs => rw [show v = v.re • (1:ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]

private theorem constant_CR (Γ : Lattice2D) (a b : ℂ → ℝ)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hpa : IsLatticePeriodic Γ a) (hpb : IsLatticePeriodic Γ b)
    (h₁ : ∀ z, partialX a z = partialY b z) (h₂ : ∀ z, partialY a z = -partialX b z) :
    (∀ z, a z = a 0) ∧ (∀ z, b z = b 0) := by
  let f := fun z => (a z : ℂ) + (b z : ℂ)*Complex.I
  have hf : ContDiff ℝ 1 f := (Complex.ofRealCLM.contDiff.comp ha).add
    ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)
  have hpf : IsLatticePeriodic Γ f := by intro z m n; simp only [f,hpa z m n,hpb z m n]
  have d (z v : ℂ) : fderiv ℝ f z v =
      (fderiv ℝ a z v : ℂ) + (fderiv ℝ b z v : ℂ)*Complex.I := by
    have da := Complex.ofRealCLM.hasFDerivAt.comp z (ha.differentiable (by norm_num) z).hasFDerivAt
    have db := Complex.ofRealCLM.hasFDerivAt.comp z (hb.differentiable (by norm_num) z).hasFDerivAt
    erw [(da.add (db.mul_const Complex.I)).fderiv]
    simp [mul_comm]
  have holo : Differentiable ℂ f := by
    intro z
    apply (differentiableAt_complex_iff_differentiableAt_real).mpr
    refine ⟨hf.differentiable (by norm_num) z,?_⟩
    rw [d,d]
    change ((partialY a z : ℝ):ℂ) + ((partialY b z:ℝ):ℂ)*Complex.I =
      Complex.I * (((partialX a z:ℝ):ℂ)+((partialX b z:ℝ):ℂ)*Complex.I)
    rw [h₂,h₁]; push_cast
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have he (z) := holo.apply_eq_apply_of_bounded (torus_bounded Γ hf.continuous hpf) z 0
  exact ⟨fun z => by simpa [f] using congrArg Complex.re (he z),
         fun z => by simpa [f] using congrArg Complex.im (he z)⟩

private theorem linear_jets (Λ a b : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ) (hpos : ∀ z, 0 < Λ z)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hInt : IsFirstIntegral Λ (fun q => a q.1 * q.2.re + b q.1 * q.2.im)) :
    (∀ z, partialX a z = partialY b z) ∧ (∀ z, partialY a z = -partialX b z) ∧
    (∀ z, 2*Λ z*partialX a z + partialX Λ z * a z + partialY Λ z * b z = 0) := by
  let f := fun q : ℂ × ℂ => a q.1 * q.2.re + b q.1 * q.2.im
  have hf : ContDiff ℝ 1 f :=
    ((ha.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_snd)).add
      ((hb.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd))
  have df (z p u v : ℂ) : fderiv ℝ f (z,p) (u,v) =
      (fderiv ℝ a z u)*p.re + a z*v.re + ((fderiv ℝ b z u)*p.im+b z*v.im) := by
    have da := (ha.differentiable (by norm_num) z).hasFDerivAt.comp (z,p) (hasFDerivAt_fst (𝕜 := ℝ))
    have db := (hb.differentiable (by norm_num) z).hasFDerivAt.comp (z,p) (hasFDerivAt_fst (𝕜 := ℝ))
    have du := Complex.reCLM.hasFDerivAt.comp (z,p) (hasFDerivAt_snd (𝕜 := ℝ))
    have dv := Complex.imCLM.hasFDerivAt.comp (z,p) (hasFDerivAt_snd (𝕜 := ℝ))
    erw [((da.mul du).add (db.mul dv)).fderiv]
    simp [smul_eq_mul]; ring
  have he (z p : ℂ) := scaled_poisson Λ f z p hL (hpos z).ne' hf
  have h (z : ℂ) :
      partialX a z = partialY b z ∧ partialY a z = -partialX b z ∧
      2*Λ z*partialX a z + partialX Λ z*a z + partialY Λ z*b z = 0 := by
    have h0 := he z 1
    have h1 := he z Complex.I
    have h2 := he z ⟨1,1⟩
    have hi (p : ℂ) : PoissonBracket (Hamiltonian Λ) f (z,p) = 0 := hInt z p
    simp only [hi, mul_zero,df, map_zero,Complex.one_re,Complex.one_im,Complex.zero_re,
      Complex.zero_im,Complex.I_re,Complex.I_im] at h0 h1 h2
    unfold partialX partialY at *
    refine ⟨?_,?_,?_⟩
    · apply mul_left_cancel₀ (hpos z).ne'; linarith only [h0,h1]
    · apply mul_left_cancel₀ (hpos z).ne'; linarith only [h0,h1,h2]
    · linarith only [h0]
  exact ⟨fun z => (h z).1,fun z => (h z).2.1, fun z => (h z).2.2⟩

theorem theorem_2_3_part2_no_linear_integral_proved
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0)
    (a b : ℂ → ℝ) (ha_c1 : ContDiff ℝ 1 a) (hb_c1 : ContDiff ℝ 1 b)
    (ha_per : IsLatticePeriodic Γ a) (hb_per : IsLatticePeriodic Γ b)
    (hInt : IsFirstIntegral Λ (fun q => a q.1 * q.2.re + b q.1 * q.2.im)) :
    (∀ z, a z = 0) ∧ (∀ z, b z = 0) := by
  have hL : ContDiff ℝ 1 Λ := hΛ_c2.of_le (by norm_num)
  obtain ⟨hcr1,hcr2,hj⟩ := linear_jets Λ a b hL hΛ_pos ha_c1 hb_c1 hInt
  obtain ⟨ca,cb⟩ := constant_CR Γ a b ha_c1 hb_c1 ha_per hb_per hcr1 hcr2
  let v : ℂ := ⟨a 0,b 0⟩
  have hd (z : ℂ) : fderiv ℝ Λ z v = 0 := by
    have h := hj z
    have da : partialX a z = 0 := by
      unfold partialX
      rw [show a = (fun _ => a 0) from funext ca]
      simp
    rw [da, ca z, cb z] at h
    rw [CLM_parts]
    change a 0 * partialX Λ z + b 0 * partialY Λ z = 0
    linarith
  have mode (k : ℂ) (hk : Γ.dualMem k) (hm : torusFourierCoeffR Γ Λ k ≠ 0) : rInner k v = 0 := by
    have h := coeff_D_real Γ hk Λ hL hΛ_per v
    simp only [hd] at h
    have hzero : torusFourierCoeffR Γ (fun _ => 0) k = 0 := by simp [torusFourierCoeffR,torusFourierCoeff]
    rw [hzero] at h
    exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hm)).resolve_left Complex.I_ne_zero
  have h1 := mode k₁ hk_dual.1 hk_nz.1
  have h2 := mode k₂ hk_dual.2.1 hk_nz.2.1
  change k₁.re*v.re + k₁.im*v.im = 0 at h1
  change k₂.re*v.re + k₂.im*v.im = 0 at h2
  have hv : v = 0 := by
    by_contra hv
    have zeroDet : k₁.re*k₂.im = k₁.im*k₂.re := by
      by_cases h : v.re = 0
      · have hi : v.im ≠ 0 := fun hz => hv (Complex.ext h hz)
        apply mul_left_cancel₀ hi
        linear_combination k₁.re*h2 - k₂.re*h1
      · apply mul_left_cancel₀ h
        linear_combination k₂.im*h1 - k₁.im*h2
    obtain ⟨t,ht⟩ := spectral_line hk_lines.2.1 zeroDet
    exact hk_lines.2.2.2.1 t ht
  exact ⟨fun z => (ca z).trans (congrArg Complex.re hv),fun z => (cb z).trans (congrArg Complex.im hv)⟩


private def part {d : ℕ} {Γ : Lattice2D} (P : C1MomPoly d Γ) (k : Fin (d+1)) : ℂ × ℂ → ℝ :=
  evalHomogMom k (P.coeff k)

private theorem part_smooth {d : ℕ} {Γ : Lattice2D} (P : C1MomPoly d Γ) (k : Fin (d+1)) :
    ContDiff ℝ 1 (part P k) := by
  change ContDiff ℝ 1 (fun q : ℂ × ℂ => ∑ j, P.coeff k j q.1 * (Complex.reCLM q.2)^(j:ℕ) *
    (Complex.imCLM q.2)^((k:ℕ)-j))
  apply ContDiff.sum
  intro j _
  have hcoeff := P.c1 k j
  fun_prop

private theorem part_scale {d : ℕ} {Γ : Lattice2D} (P : C1MomPoly d Γ) (k : Fin (d+1))
    (z p : ℂ) (t : ℝ) : part P k (z,t • p) = t^(k:ℕ) * part P k (z,p) := by
  unfold part evalHomogMom
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_pow]
  have e : t^(k:ℕ) = t^(j:ℕ)*t^((k:ℕ)-j) := by rw [← pow_add]; congr 1; omega
  rw [e]; ring

private theorem derivative_scaling {f : ℂ × ℂ → ℝ} {k : ℕ} (hf : ContDiff ℝ 1 f)
    (hs : ∀ z p (t : ℝ), f (z,t • p) = t^k * f (z,p)) (z p u v : ℂ) (t : ℝ) :
    fderiv ℝ f (z,t • p) (u,t • v) = t^k * fderiv ℝ f (z,p) (u,v) := by
  let T : (ℂ × ℂ) →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (t • ContinuousLinearMap.snd ℝ ℂ ℂ)
  have ht := (hf.differentiable (by norm_num) (T (z,p))).hasFDerivAt.comp (z,p) T.hasFDerivAt
  have hbase := ((hf.differentiable (by norm_num) (z,p)).hasFDerivAt).const_mul (t^k)
  have he : f ∘ T = fun q => t^k*f q := funext (fun q => hs q.1 q.2 t)
  rw [he] at ht
  exact congrArg (fun A : (ℂ × ℂ) →L[ℝ] ℝ => A (u,v)) (ht.unique hbase)

private theorem bracket_scaling {f : ℂ × ℂ → ℝ} {k : ℕ} (hf : ContDiff ℝ 1 f)
    (hs : ∀ z p (t : ℝ), f (z,t • p) = t^k * f (z,p)) (Λ : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ)
    (hp : ∀ z, 0 < Λ z) (z p : ℂ) (t : ℝ) :
    PoissonBracket (Hamiltonian Λ) f (z,t • p) = t^(k+1) * PoissonBracket (Hamiltonian Λ) f (z,p) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (hp z).ne')
  rw [mul_left_comm ((Λ z)^2) (t^(k+1)),
    scaled_poisson Λ f z p hL (hp z).ne' hf, scaled_poisson Λ f z _ hL (hp z).ne' hf]
  have hdx (u : ℂ) : fderiv ℝ f (z,t • p) (u,0) = t^k * fderiv ℝ f (z,p) (u,0) := by
    simpa only [smul_zero] using derivative_scaling hf hs z p u 0 t
  have hdp (v : ℂ) : t * fderiv ℝ f (z,t • p) (0,v) = t^k * fderiv ℝ f (z,p) (0,v) := by
    have h := derivative_scaling hf hs z p 0 v t
    rw [show ((0:ℂ),t • v) = t • ((0:ℂ),v) by simp, map_smul] at h
    exact h
  simp only [hdx, pow_succ t k]
  have er : (t • p).re = t*p.re := by simp
  have ei : (t • p).im = t*p.im := by simp
  rw [er,ei]
  linear_combination (t*(p.re^2+p.im^2)/2) * (partialX Λ z*hdp 1 + partialY Λ z*hdp Complex.I)

private theorem firstIntegral_part {d : ℕ} {Γ : Lattice2D} (P : C1MomPoly d Γ)
    (Λ : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ) (hp : ∀ z, 0 < Λ z) (hInt : IsFirstIntegral Λ P.eval)
    (k : Fin (d+1)) : IsFirstIntegral Λ (part P k) := by
  classical
  intro z p
  let c := fun j : Fin (d+1) => PoissonBracket (Hamiltonian Λ) (part P j) (z,p)
  let Q := ∑ j : Fin (d+1), Polynomial.monomial ((j:ℕ)+1) (c j)
  have he (q : ℂ × ℂ) : PoissonBracket (Hamiltonian Λ) P.eval q =
      ∑ j, PoissonBracket (Hamiltonian Λ) (part P j) q := by
    change PoissonBracket _ (fun y => ∑ j, part P j y) q = _
    unfold PoissonBracket
    rw [fderiv_fun_sum (fun j _ => (part_smooth P j).differentiable (by norm_num) q)]
    simp [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hzero : Q = 0 := by
    apply Polynomial.funext
    intro t
    have h := hInt z (t • p)
    rw [he] at h
    simp only [bracket_scaling (part_smooth P _) (part_scale P _) Λ hL hp] at h
    simpa [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm, c] using h
  have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff ((k:ℕ)+1)) hzero
  simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, c, Fin.val_inj] using hc


private def quadF (A B C : ℂ → ℝ) (q : ℂ × ℂ) : ℝ :=
  A q.1*q.2.re^2 + B q.1*q.2.re*q.2.im + C q.1*q.2.im^2

private theorem quadratic_jets (Λ A B C : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ) (hpos : ∀ z, 0 < Λ z)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hC : ContDiff ℝ 1 C)
    (hi : IsFirstIntegral Λ (quadF A B C)) (z : ℂ) :
    partialX A z - partialX C z = partialY B z ∧
    partialY A z - partialY C z = -partialX B z ∧
    2*Λ z*partialX A z + 2*A z*partialX Λ z + B z*partialY Λ z = 0 ∧
    2*Λ z*partialY C z + B z*partialX Λ z + 2*C z*partialY Λ z = 0 := by
  have hf : ContDiff ℝ 1 (quadF A B C) := by
    change ContDiff ℝ 1 (fun q : ℂ × ℂ => A q.1*(Complex.reCLM q.2)^2+
      B q.1*Complex.reCLM q.2*Complex.imCLM q.2 + C q.1*(Complex.imCLM q.2)^2)
    fun_prop
  have df (p u v : ℂ) : fderiv ℝ (quadF A B C) (z,p) (u,v) =
      fderiv ℝ A z u * p.re^2 + fderiv ℝ B z u * p.re*p.im + fderiv ℝ C z u * p.im^2 +
      (2*A z*p.re*v.re + B z*(p.re*v.im+p.im*v.re) + 2*C z*p.im*v.im) := by
    have fstD : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ) (z,p) := hasFDerivAt_fst
    have da := (hA.differentiable (by norm_num) z).hasFDerivAt.comp (z,p) fstD
    have db := (hB.differentiable (by norm_num) z).hasFDerivAt.comp (z,p) fstD
    have dc := (hC.differentiable (by norm_num) z).hasFDerivAt.comp (z,p) fstD
    have du := Complex.reCLM.hasFDerivAt.comp (z,p) (hasFDerivAt_snd (𝕜 := ℝ))
    have dv := Complex.imCLM.hasFDerivAt.comp (z,p) (hasFDerivAt_snd (𝕜 := ℝ))
    erw [(((da.mul (du.pow 2)).add ((db.mul du).mul dv)).add (dc.mul (dv.pow 2))).fderiv]
    simp [smul_eq_mul]; ring
  have he (p : ℂ) := scaled_poisson Λ (quadF A B C) z p hL (hpos z).ne' hf
  have h0 := he 1
  have h1 := he Complex.I
  have h2 := he ⟨1,1⟩
  have h3 := he ⟨1,-1⟩
  have hzero (p : ℂ) := hi z p
  simp only [hzero, mul_zero, df, map_zero, Complex.zero_re,Complex.zero_im,Complex.one_re,
    Complex.one_im,Complex.I_re,Complex.I_im] at h0 h1 h2 h3
  unfold partialX partialY at *
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (hpos z).ne'; linarith only [h0,h1,h2,h3]
  · apply mul_left_cancel₀ (hpos z).ne'; linarith only [h0,h1,h2,h3]
  · linarith only [h0]
  · linarith only [h1]

private theorem three_modes_quad (k₁ k₂ k₃ : ℂ) (kl : OnThreeDistinctLines k₁ k₂ k₃) (U V : ℝ)
    (hm : ∀ k ∈ ({k₁,k₂,k₃} : Finset ℂ), 2*U*k.re*k.im + V*(k.im^2-k.re^2) = 0) :
    U = 0 ∧ V = 0 := by
  classical
  obtain ⟨_,hp₂,hp₃,h₁₂,h₁₃,h₂₃⟩ := kl
  have detn (a b : ℂ) (hb : b ≠ 0) (hd : ∀ t : ℝ, a ≠ (t:ℂ)*b) :
      a.re*b.im-a.im*b.re ≠ 0 := by
    intro he
    obtain ⟨t,ht⟩ := spectral_line hb (sub_eq_zero.mp he)
    exact hd t ht
  let row := fun k : ℂ => ![k.re^2,k.re*k.im,k.im^2]
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![row k₁,row k₂,row k₃]
  have hinj : Function.Injective M.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det M).mpr
    apply isUnit_iff_ne_zero.mpr
    have he : M.det = (k₁.re*k₂.im-k₁.im*k₂.re)*(k₁.re*k₃.im-k₁.im*k₃.re)*
        (k₂.re*k₃.im-k₂.im*k₃.re) := by rw [Matrix.det_fin_three]; simp [M,row]; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (detn _ _ hp₂ h₁₂) (detn _ _ hp₃ h₁₃)) (detn _ _ hp₃ h₂₃)
  have hsol : M.mulVec ![-V,2*U,V] = 0 := by
    ext i
    fin_cases i <;> simp [M,row,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
      linarith only [hm k₁ (by simp), hm k₂ (by simp), hm k₃ (by simp)]
  rw [← Matrix.mulVec_zero M] at hsol
  have he := hinj hsol
  have hu := congrFun he 1
  have hv := congrFun he 2
  simp at hu hv
  exact ⟨by linarith, hv⟩


private theorem const_of_zero_xy (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f)
    (hx : ∀ z, partialX f z = 0) (hy : ∀ z, partialY f z = 0) (z : ℂ) : f z = f 0 := by
  apply congrFun (g := fun _ => f 0) _ z
  apply eq_of_fderiv_eq (hf.differentiable (by norm_num)) (differentiable_const _) _ 0 rfl
  intro w
  ext v
  rw [CLM_parts (fderiv ℝ f w) v]
  simp [show fderiv ℝ f w 1 = 0 from hx w, show fderiv ℝ f w Complex.I = 0 from hy w]

private theorem quadratic_reduction (Γ : Lattice2D) (Λ A B C : ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hpos : ∀ z, 0 < Λ z) (hLp : IsLatticePeriodic Γ Λ)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hC : ContDiff ℝ 1 C)
    (hAp : IsLatticePeriodic Γ A) (hBp : IsLatticePeriodic Γ B) (hCp : IsLatticePeriodic Γ C)
    (hi : IsFirstIntegral Λ (quadF A B C)) (k₁ k₂ k₃ : ℂ) (kl : OnThreeDistinctLines k₁ k₂ k₃)
    (kd : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (kn : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0) :
    ∃ c : ℝ, ∀ z p : ℂ, quadF A B C (z,p) = c * Hamiltonian Λ (z,p) := by
  classical
  let U := A 0-C 0
  let V := B 0
  let ψ := fun z => Λ z*(A z+C z)
  have hj := quadratic_jets Λ A B C hL hpos hA hB hC hi
  have ds (z v : ℂ) : fderiv ℝ (fun w => A w-C w) z v = fderiv ℝ A z v-fderiv ℝ C z v :=
    congrArg (fun D : ℂ →L[ℝ] ℝ => D v) (((hA.differentiable (by norm_num) z).hasFDerivAt.sub
      (hC.differentiable (by norm_num) z).hasFDerivAt).fderiv)
  have psub : IsLatticePeriodic Γ (fun w => A w-C w) := by intro z m n; simp only [hAp z m n,hCp z m n]
  obtain ⟨hU,hV⟩ := constant_CR Γ _ B (hA.sub hC) hB psub hBp
    (fun z => by simpa only [partialX, ds] using (hj z).1)
    (fun z => by simpa only [partialY, ds] using (hj z).2.1)
  change ∀ z, A z-C z=U at hU
  change ∀ z, B z=V at hV
  have dEq (z v : ℂ) : fderiv ℝ A z v = fderiv ℝ C z v := by
    apply sub_eq_zero.mp
    rw [← ds,funext hU]; simp
  have dψ (z v : ℂ) : fderiv ℝ ψ z v =
      Λ z*(fderiv ℝ A z v+fderiv ℝ C z v) + (A z+C z)*fderiv ℝ Λ z v := by
    have da := (hA.differentiable (by norm_num) z).hasFDerivAt
    have dc := (hC.differentiable (by norm_num) z).hasFDerivAt
    erw [(((hL.differentiable (by norm_num) z).hasFDerivAt).mul (da.add dc)).fderiv]
    simp [smul_eq_mul,mul_add]
  let X : ℂ := ⟨-U,-V⟩
  let Y : ℂ := ⟨-V,U⟩
  have dx (z) : fderiv ℝ ψ z 1 = fderiv ℝ Λ z X := by
    rw [dψ,CLM_parts _ X]
    change _ = -U*fderiv ℝ Λ z 1 + -V*fderiv ℝ Λ z Complex.I
    rw [← hU z, ← hV z,← dEq z 1]
    have hh := (hj z).2.2.1
    unfold partialX partialY at hh
    linear_combination hh
  have dy (z) : fderiv ℝ ψ z Complex.I = fderiv ℝ Λ z Y := by
    rw [dψ,CLM_parts _ Y]
    change _ = -V*fderiv ℝ Λ z 1 + U*fderiv ℝ Λ z Complex.I
    rw [← hU z, ← hV z,dEq z Complex.I]
    have hh := (hj z).2.2.2
    unfold partialX partialY at hh
    linear_combination hh
  have hψ : ContDiff ℝ 1 ψ := hL.mul (hA.add hC)
  have hpψ : IsLatticePeriodic Γ ψ := by intro z m n; simp only [ψ,hLp z m n,hAp z m n,hCp z m n]
  have mode (k : ℂ) (hk : Γ.dualMem k) (hnz : torusFourierCoeffR Γ Λ k ≠ 0) :
      2*U*k.re*k.im + V*(k.im^2-k.re^2) = 0 := by
    have compare (v w : ℂ) (eq : ∀ z, fderiv ℝ ψ z v = fderiv ℝ Λ z w) :
        (rInner k v:ℂ) * torusFourierCoeffR Γ ψ k = (rInner k w:ℂ) * torusFourierCoeffR Γ Λ k := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [← mul_assoc,← mul_assoc,← coeff_D_real Γ hk ψ hψ hpψ v,← coeff_D_real Γ hk Λ hL hLp w,funext eq]
    have e1 := compare 1 X dx
    have e2 := compare Complex.I Y dy
    let L := torusFourierCoeffR Γ Λ k
    let S := torusFourierCoeffR Γ ψ k
    have e : ((2*U*k.re*k.im + V*(k.im^2-k.re^2) : ℝ):ℂ)*L=0 := by
      dsimp [L]
      simp [X,Y,rInner,Lattice2D.rInner] at e1 e2
      push_cast
      linear_combination (k.im:ℂ)*e1 - (k.re:ℂ)*e2
    exact_mod_cast (mul_eq_zero.mp e).resolve_right hnz
  obtain ⟨hu,hv⟩ := three_modes_quad k₁ k₂ k₃ kl U V (fun k hk => by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    exacts [mode _ kd.1 kn.1,mode _ kd.2.1 kn.2.1,mode _ kd.2.2 kn.2.2])
  have hX : X = 0 := by apply Complex.ext <;> simp [X,hu,hv]
  have hY : Y = 0 := by apply Complex.ext <;> simp [Y,hu,hv]
  have hc := const_of_zero_xy ψ hψ (fun z => by simpa [partialX,hX] using dx z) (fun z => by simpa [partialY,hY] using dy z)
  refine ⟨ψ 0,fun z p => ?_⟩
  rw [← hc z]
  have hac : A z = C z := sub_eq_zero.mp ((hU z).trans hu)
  simp [quadF,Hamiltonian,ψ,hac,(hV z).trans hv]
  field_simp [(hpos z).ne']; ring


private theorem constant_integral (Λ f : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ) (hp : ∀ z, 0 < Λ z)
    (hf : ContDiff ℝ 1 f) (hi : IsFirstIntegral Λ (fun q => f q.1)) : ∀ z, f z = f 0 := by
  have hd (z p u v : ℂ) : fderiv ℝ (fun q : ℂ × ℂ => f q.1) (z,p) (u,v) = fderiv ℝ f z u :=
    congrArg (fun D : ℂ × ℂ →L[ℝ] ℝ => D (u,v))
      ((hf.differentiable (by norm_num) z).hasFDerivAt.comp (z,p) (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
  have h (z p : ℂ) := scaled_poisson Λ _ z p hL (hp z).ne' (hf.comp contDiff_fst)
  apply const_of_zero_xy f hf <;> intro z
  · have he := h z 1
    simp only [Function.comp_def] at he
    rw [hi z 1] at he
    simpa [hd,(hp z).ne',partialX,eq_comm] using he
  · have he := h z Complex.I
    simp only [Function.comp_def] at he
    rw [hi z Complex.I] at he
    simpa [hd,(hp z).ne',partialY,eq_comm] using he
theorem theorem_2_3_part3_deg_le_2_reduction_proved
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0)
    (F : C1MomPoly 2 Γ) (hInt : IsFirstIntegral Λ F.eval) :
    ∃ c2 c0 : ℝ, ∀ z p : ℂ, F.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0 := by
  let L := F.coeff 0 0
  let a := F.coeff 1 1
  let b := F.coeff 1 0
  let A := F.coeff 2 2
  let B := F.coeff 2 1
  let C := F.coeff 2 0
  have hL := hΛ_c2.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have he0 : part F 0 = fun q => L q.1 := by funext q; simp [part,evalHomogMom,L]
  have he1 : part F 1 = fun q => a q.1*q.2.re+b q.1*q.2.im := by
    funext q; simp [part,evalHomogMom,a,b,Fin.sum_univ_succ]; ring
  have he2 : part F 2 = quadF A B C := by
    funext q; simp [part,evalHomogMom,quadF,A,B,C,Fin.sum_univ_succ]; ring
  have hf0 := firstIntegral_part F Λ hL hΛ_pos hInt 0
  rw [he0] at hf0
  have h0 := constant_integral Λ L hL hΛ_pos (F.c1 0 0) hf0
  have hf1 := firstIntegral_part F Λ hL hΛ_pos hInt 1
  rw [he1] at hf1
  obtain ⟨ha,hb⟩ := theorem_2_3_part2_no_linear_integral_proved Γ Λ hΛ_c2 hΛ_per hΛ_pos
    k₁ k₂ k₃ hk_dual hk_lines hk_nz a b (F.c1 1 1) (F.c1 1 0) (F.periodic 1 1) (F.periodic 1 0) hf1
  have hf2 := firstIntegral_part F Λ hL hΛ_pos hInt 2
  rw [he2] at hf2
  obtain ⟨c,hc⟩ := quadratic_reduction Γ Λ A B C hL hΛ_pos hΛ_per (F.c1 2 2) (F.c1 2 1) (F.c1 2 0)
    (F.periodic 2 2) (F.periodic 2 1) (F.periodic 2 0) hf2 k₁ k₂ k₃ hk_lines hk_dual hk_nz
  refine ⟨c,L 0,fun z p => ?_⟩
  change (∑ j : Fin 3, part F j (z,p)) = _
  rw [Fin.sum_univ_three,he0,he1,he2]
  simp [hc,ha,hb,h0,add_comm]


private def normalF {n : ℕ} (c : ℂ) (Q : Fin (n-2+1) → ℂ → ℝ) (q : ℂ × ℂ) : ℝ :=
  (c*q.2^n).re + (q.2.re^2+q.2.im^2)*evalHomogMom (n-2) Q q

private theorem normalF_smooth {n : ℕ} (c : ℂ) (Q : Fin (n-2+1) → ℂ → ℝ)
    (hQ : ∀ j, ContDiff ℝ 1 (Q j)) : ContDiff ℝ 1 (normalF c Q) := by
  change ContDiff ℝ 1 (fun q : ℂ × ℂ => Complex.reCLM (c*q.2^n) +
    (Complex.reCLM q.2^2+Complex.imCLM q.2^2)*
    ∑ j, Q j q.1 * (Complex.reCLM q.2)^(j:ℕ)*(Complex.imCLM q.2)^(n-2-j))
  fun_prop

private def rawArc (p : ℂ) (t : ℝ) : ℂ := p * (1+ Complex.I * (t:ℂ))
private def normArc (p : ℂ) (t : ℝ) : ℂ := (Real.sqrt (1+t^2))⁻¹ • rawArc p t

private theorem arc_sq (p : ℂ) (t : ℝ) :
    (rawArc p t).re^2 + (rawArc p t).im^2 = (p.re^2+p.im^2)*(1+t^2) := by
  simp [rawArc,Complex.mul_re,Complex.mul_im]; ring

private theorem normArc_sq (p : ℂ) (t : ℝ) :
    (normArc p t).re^2+(normArc p t).im^2 = p.re^2+p.im^2 := by
  simp [normArc,mul_pow, ← mul_add, arc_sq, Real.sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  field_simp

private theorem arc_smooth (p : ℂ) : Differentiable ℝ (normArc p) := by
  unfold normArc rawArc
  intro t
  fun_prop (disch := positivity)

private theorem arc0 (p : ℂ) : normArc p 0 = p := by simp [normArc,rawArc]

private theorem normalF_scale {n : ℕ} (hn : 2 ≤ n) (c : ℂ) (Q : Fin (n-2+1) → ℂ → ℝ)
    (z p : ℂ) (r : ℝ) : normalF c Q (z,r • p) = r^n * normalF c Q (z,p) := by
  have he : evalHomogMom (n-2) Q (z,r • p) = r^(n-2)*evalHomogMom (n-2) Q (z,p) := by
    unfold evalHomogMom; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_pow]
    rw [show r^(n-2) = r^(j:ℕ)*r^(n-2-j) by rw [← pow_add]; congr 1; omega]; ring
  unfold normalF
  rw [he]
  have ht : c*(r • p)^n = (r^n:ℝ) • (c*p^n) := by simp [mul_pow]; ring
  rw [ht,show ((r^n:ℝ) • (c*p^n)).re = r^n*(c*p^n).re by rw [Complex.smul_re]; rfl]
  simp [mul_pow]
  have e : r^n = r^2*r^(n-2) := by rw [← pow_add]; congr 1; omega
  rw [e]; ring

/-- A nonzero top harmonic cannot be constant on a fiber arc. Clearing the square root
from the energy normalization produces a polynomial identity. At the complex argument
`I`, the radial term vanishes while the conjugate top harmonic survives. -/
private theorem fiber_nonconstant {n : ℕ} (hn : 3 ≤ n) {c : ℂ} (hc : c ≠ 0)
    (Q : Fin (n-2+1) → ℂ → ℝ) (z p : ℂ) (hp : p ≠ 0) {a b C₀ : ℝ} (hab : a < b)
    (hconst : ∀ t ∈ Ioo a b, normalF c Q (z,normArc p t) = C₀) : False := by
  classical
  let W : Polynomial ℂ := Polynomial.C p * (1 + Polynomial.C Complex.I * Polynomial.X)
  let V : Polynomial ℂ := Polynomial.C (starRingEnd ℂ p) * (1 - Polynomial.C Complex.I * Polynomial.X)
  let A : Polynomial ℂ := Polynomial.C (p.re:ℂ) - Polynomial.C (p.im:ℂ)*Polynomial.X
  let B : Polynomial ℂ := Polynomial.C (p.im:ℂ) + Polynomial.C (p.re:ℂ)*Polynomial.X
  let N : Polynomial ℂ := 1 + Polynomial.X^2
  let P : Polynomial ℂ := (Polynomial.C c * W^n + Polynomial.C (starRingEnd ℂ c) * V^n) *
      Polynomial.C (1/2:ℂ) + Polynomial.C ((p.re^2+p.im^2:ℝ):ℂ) * N *
        ∑ j : Fin (n-2+1), Polynomial.C ((Q j z:ℝ):ℂ) * A^(j:ℕ)*B^(n-2-j)
  have pr (t : ℝ) : A.eval (t:ℂ) = ((rawArc p t).re : ℂ) := by
    simp [A,rawArc,Complex.mul_re,Complex.mul_im]
  have pi' (t : ℝ) : B.eval (t:ℂ) = ((rawArc p t).im : ℂ) := by
    simp [B,rawArc,Complex.mul_re,Complex.mul_im]; ring
  have pv (t : ℝ) : V.eval (t:ℂ) = starRingEnd ℂ (rawArc p t) := by
    simp [V,rawArc,sub_eq_add_neg]
  have ev (t : ℝ) : P.eval (t:ℂ) = (normalF c Q (z,rawArc p t):ℂ) := by
    have hre := Complex.add_conj (c*(rawArc p t)^n)
    simp only [map_mul,map_pow] at hre
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_finsetSum,pr,pi',pv]
    change (c*(W.eval (t:ℂ))^n + _) * _ + _ = _
    have pw : W.eval (t:ℂ) = rawArc p t := by simp [W,rawArc]
    rw [pw,hre]
    simp [normalF,evalHomogMom,arc_sq,N]
    ring
  let H := P^2 - Polynomial.C ((C₀^2:ℝ):ℂ) * N^n
  have root (t : ℝ) (ht : t ∈ Ioo a b) : H.IsRoot (t:ℂ) := by
    have hs : 0 < Real.sqrt (1+t^2) := by positivity
    have hres : normalF c Q (z,rawArc p t) = Real.sqrt (1+t^2)^n * C₀ := by
      rw [← hconst t ht,← normalF_scale (by omega : 2 ≤ n)]
      simp [normArc,hs.ne']
    change H.eval (t:ℂ) = 0
    have hs2 : ((Real.sqrt (1+t^2) : ℝ):ℂ)^2 = 1+(t:ℂ)^2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1+t^2)
    simp [H,ev,hres,N,mul_pow,← pow_mul, Nat.mul_comm n 2]
    rw [pow_mul,hs2]; ring
  have hz : H = 0 := Polynomial.eq_zero_of_infinite_isRoot H
    (((Set.Ioo_infinite hab).image Complex.ofReal_injective.injOn).mono
      (by rintro _ ⟨t,ht,rfl⟩; exact root t ht))
  have hi := congrArg (Polynomial.eval Complex.I) hz
  have zN : N.eval Complex.I = 0 := by simp [N,Complex.I_sq]
  have zW : W.eval Complex.I = 0 := by simp [W]
  have zV : V.eval Complex.I = (starRingEnd ℂ p)*2 := by norm_num [V,hp]
  simp [H,P,zN,zW,zV,zero_pow (by omega : n ≠ 0), hc,hp] at hi


private theorem hamiltonian_differential_ne (Λ : ℂ → ℝ) (z p : ℂ)
    (hH : ContDiff ℝ 1 (Hamiltonian Λ)) {E : ℝ} (hE : 0 < E) (hEp : Hamiltonian Λ (z,p) = E) :
    fderiv ℝ (Hamiltonian Λ) (z,p) ≠ 0 := by
  let γ := fun t : ℝ => (z,t • p)
  have hg : HasDerivAt γ (0,p) 1 := by
    simpa [γ] using (hasDerivAt_const (1:ℝ) z).prodMk ((hasDerivAt_id (1:ℝ)).smul_const p)
  have hg1 : γ 1 = (z,p) := by simp [γ]
  have h := (hH.differentiable (by norm_num) (z,p)).hasFDerivAt.comp_hasDerivAt_of_eq 1 hg hg1.symm
  have he : Hamiltonian Λ ∘ γ = fun t => t^2 * E := by
    funext t
    rw [← hEp]
    simp [Hamiltonian,γ,mul_pow]; ring
  rw [he] at h
  intro hzero
  have e := h.unique (((hasDerivAt_pow 2 (1:ℝ)).mul_const E))
  simp [hzero] at e
  linarith
theorem theorem_2_3_part4_functional_independence_proved
    {n : ℕ} (hn : 3 ≤ n) (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c1 : ContDiff ℝ 1 Λ) (_hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (c : ℂ) (hc : c ≠ 0)
    (Q : Fin (n - 2 + 1) → ℂ → ℝ) (hQ_c1 : ∀ j, ContDiff ℝ 1 (Q j)) (_hQ_per : ∀ j, IsLatticePeriodic Γ (Q j))
    (E : ℝ) (hE : 0 < E) :
    let Fn : ℂ × ℂ → ℝ := fun q =>
      (c * q.2 ^ n).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom (n - 2) Q q
    FunctionallyIndependentOnEnergy Λ Fn E := by
  let F := normalF c Q
  let H := Hamiltonian Λ
  have hH : ContDiff ℝ 1 H := by
    change ContDiff ℝ 1 (fun q : ℂ × ℂ => (Complex.reCLM q.2^2 + Complex.imCLM q.2^2)/(2*Λ q.1))
    apply ContDiff.div
    · fun_prop
    · fun_prop
    · intro q
      exact mul_ne_zero two_ne_zero (hΛ_pos _).ne'
  have hF : ContDiff ℝ 1 F := normalF_smooth _ _ hQ_c1
  let Surf := {q : ℂ × ℂ // H q = E}
  let V := fun q : Surf => ![fderiv ℝ H q.val, fderiv ℝ F q.val]
  change IsOpen {q : Surf | LinearIndependent ℝ (V q)} ∧ Dense {q : Surf | LinearIndependent ℝ (V q)}
  constructor
  · apply isOpen_setOfPred_linearIndependent.preimage
    apply continuous_pi
    intro i
    fin_cases i
    · exact (hH.continuous_fderiv (by norm_num)).comp continuous_subtype_val
    · exact (hF.continuous_fderiv (by norm_num)).comp continuous_subtype_val
  · apply dense_iff_inter_open.mpr
    intro U hU
    rintro ⟨q,hq⟩
    let z := q.val.1
    let p := q.val.2
    have H0 : H (z,p) = E := q.property
    have hp : p ≠ 0 := by
      intro h
      change (p.re^2+p.im^2)/(2*Λ z)=E at H0
      simp [h] at H0; linarith
    let γ := fun t : ℝ => (z,normArc p t)
    have dγ : Differentiable ℝ γ := differentiable_const _ |>.prodMk (arc_smooth p)
    have Hγ (t : ℝ) : H (γ t) = E := by
      change ((normArc p t).re^2 + (normArc p t).im^2)/(2*Λ z)=E
      rw [normArc_sq]; exact H0
    let σ := fun t : ℝ => (⟨γ t,Hγ t⟩ : Surf)
    have hs : Continuous σ := dγ.continuous.subtype_mk _
    have hstart : σ 0 = q := Subtype.ext (by change (z,normArc p 0) = q.val; rw [arc0])
    obtain ⟨a,b,hab,sub⟩ := (hU.preimage hs).exists_Ioo_subset (show (σ ⁻¹' U).Nonempty from
      ⟨0,by simpa [hstart] using hq⟩)
    by_contra hnone
    have dF := (hF.differentiable (by norm_num)).comp dγ
    have hder (t) (ht : t ∈ Ioo a b) : deriv (F ∘ γ) t = 0 := by
      by_contra hval
      have hd := ((hF.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (dγ t).hasDerivAt).deriv
      have hD : fderiv ℝ F (γ t) (deriv γ t) ≠ 0 := hd ▸ hval
      have hHtan : fderiv ℝ H (γ t) (deriv γ t) = 0 := by
        rw [← ((hH.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (dγ t).hasDerivAt).deriv,
          show H ∘ γ = fun _ => E from funext Hγ]
        simp
      have hHnz : fderiv ℝ H (γ t) ≠ 0 := hamiltonian_differential_ne Λ z _ hH hE (Hγ t)
      apply hnone
      refine ⟨σ t,sub ht,linearIndependent_fin2.mpr ⟨?_,?_⟩⟩
      · intro he
        exact hD (congrArg (fun d : (ℂ × ℂ) →L[ℝ] ℝ => d (deriv γ t)) he)
      · intro l hrel
        change l • fderiv ℝ F (γ t) = fderiv ℝ H (γ t) at hrel
        have ht' := congrArg (fun d : (ℂ × ℂ) →L[ℝ] ℝ => d (deriv γ t)) hrel
        change l * fderiv ℝ F (γ t) (deriv γ t) = _ at ht'
        rw [hHtan] at ht'
        have hl := (mul_eq_zero.mp ht').resolve_right hD
        rw [hl,zero_smul] at hrel
        exact hHnz hrel.symm
    obtain ⟨C,hcst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo dF.differentiableOn
      (fun t ht => hder t ht)
    exact fiber_nonconstant hn hc Q z p hp hab hcst


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev Tor2 := UnitAddTorus (Fin 2)
private def torProj (t : Coord) : Tor2 := fun i => (t i : UnitAddCircle)

private def torLift {E : Type} (Γ : Lattice2D) (f : ℂ → E) (x : Tor2) : E :=
  f (Γ.coordMap (fun i => (AddCircle.equivIoc 1 0 (x i)).val))

private theorem torLift_proj {E : Type} (Γ : Lattice2D) (f : ℂ → E) (hp : IsLatticePeriodic Γ f) (t : Coord) :
    torLift Γ f (torProj t) = f (Γ.coordMap t) := by
  let s : Coord := fun i => (AddCircle.equivIoc 1 0 ((t i : ℝ):UnitAddCircle)).val
  have hi (i : Fin 2) : ∃ m : ℤ, s i = t i + m := by
    have h : (t i : UnitAddCircle) = ((s i:ℝ):UnitAddCircle) := (AddCircle.coe_equivIoc (p := (1:ℝ)) (a := 0)).symm
    obtain ⟨m,hm⟩ := QuotientAddGroup.eq.mp h
    exact ⟨m, by simp [zsmul_eq_mul] at hm; linarith⟩
  obtain ⟨m,hm⟩ := hi 0
  obtain ⟨n,hn⟩ := hi 1
  change f (Γ.coordMap s) = _
  have he : Γ.coordMap s = Γ.coordMap t + (m:ℝ) • Γ.e1 + (n:ℝ) • Γ.e2 := by
    simp only [Lattice2D.coordMap,hm,hn,add_smul]; abel
  rw [he,hp]

private theorem torMean_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) (f : ℂ → E) (hp : IsLatticePeriodic Γ f) :
    torusMean Γ f = ∫ x : Tor2, torLift Γ f x := by
  rw [UnitAddTorus.integral_preimage _ (0:Coord)]
  unfold torusMean
  simp only [Pi.zero_apply,zero_add]
  exact setIntegral_congr_fun (by simpa [cell,Set.pi] using
    (MeasurableSet.univ_pi' fun _ : Fin 2 => measurableSet_Ioc (a := (0:ℝ)) (b := 1)))
    (fun t _ => (torLift_proj Γ f hp t).symm)

private theorem mean_translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) (f : ℂ → E) (hp : IsLatticePeriodic Γ f) (w : ℂ) :
    torusMean Γ (fun z => f (z+w)) = torusMean Γ f := by
  have h : torusMean Γ (fun z => f (z+w)) =
      ∫ x : Tor2, torLift Γ f (x + torProj (Γ.coordInv w)) := by
    rw [UnitAddTorus.integral_preimage _ (0:Coord)]
    unfold torusMean
    simp only [Pi.zero_apply,zero_add]
    apply setIntegral_congr_fun
    · simpa [cell,Set.pi] using (MeasurableSet.univ_pi' fun _ : Fin 2 => measurableSet_Ioc (a := (0:ℝ)) (b := 1))
    intro t _
    have ha : torProj t + torProj (Γ.coordInv w) = torProj (t+Γ.coordInv w) := rfl
    change f _ = torLift Γ f (torProj t + torProj (Γ.coordInv w))
    rw [ha, torLift_proj Γ f hp]
    change f _ = f (coordCLM Γ (t+Γ.coordInv w))
    rw [map_add,coordCLM_apply,coordCLM_apply,Γ.coordMap_coordInv]
  rw [h,integral_add_right_eq_self, ← torMean_eq Γ f hp]

private theorem fourier_translate (Γ : Lattice2D) (f : ℂ → ℝ) (hp : IsLatticePeriodic Γ f)
    {k : ℂ} (hk : Γ.dualMem k) (w : ℂ) :
    ‖torusFourierCoeffR Γ (fun z => f (z+w)) k‖ = ‖torusFourierCoeffR Γ f k‖ := by
  let g := fun z => phase k z * (f z : ℂ)
  have hgp : IsLatticePeriodic Γ g := by intro z m n; simp only [g,phase_period Γ hk z m n,hp z m n]
  have h := mean_translate Γ g hgp w
  have he (z) : g (z+w) = phase k w * (phase k z * (f (z+w):ℂ)) := by
    have ha := (innerCLM k).map_add z w
    change rInner k (z+w) = rInner k z + rInner k w at ha
    simp only [g,phase,ha,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  simp_rw [he] at h
  unfold torusMean at h
  rw [integral_const_mul] at h
  change phase k w * torusFourierCoeffR Γ (fun z => f (z+w)) k = torusFourierCoeffR Γ f k at h
  have hnorm : ‖phase k w‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  rw [← h,norm_mul,hnorm,one_mul]



private theorem inner_coord (u v : ℂ) : inner ℝ u v = rInner u v := by
  rw [real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply,rInner,Lattice2D.rInner]
  ring

private theorem affine_if_conformal (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f)
    (hconf : ∀ z, IsConformalMap (fderiv ℝ f z)) (hbound : Bornology.IsBounded (range (fun z => fderiv ℝ f z 1))) :
    ∀ z, f z = fderiv ℝ f 0 z + f 0 := by
  let A := fun z => fderiv ℝ f z 1
  let B := fun z => fderiv ℝ f z Complex.I
  have ha : Continuous A := continuous_dir hf 1
  have hb : Continuous B := continuous_dir hf Complex.I
  have hA (z) : A z ≠ 0 := by
    obtain ⟨c,hc,h⟩ := (isConformalMap_iff _).mp (hconf z)
    intro hz
    have he := h (1:ℂ) 1
    change inner ℝ (A z) (A z) = _ at he
    simp [hz] at he
    linarith
  have alternatives (z) : B z = Complex.I * A z ∨ B z = -(Complex.I * A z) := by
    rcases (hconf z).is_complex_or_conj_linear with ⟨g,he⟩|⟨g,he⟩
    · left
      have e := g.map_smul Complex.I (1:ℂ)
      change g (Complex.I * 1) = Complex.I*g 1 at e
      dsimp only [A,B]
      rw [← he]
      change g Complex.I = Complex.I * g 1
      simpa only [mul_one] using e
    · right
      have h1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) he
      have hi := congrArg (fun T : ℂ →L[ℝ] ℂ => T Complex.I) he
      have e := g.map_smul Complex.I (1:ℂ)
      change g (Complex.I * 1) = Complex.I*g 1 at e
      simp at h1 hi e
      dsimp [A,B]
      rw [← h1,← e,hi]; simp
  let S := {z | B z = Complex.I*A z}
  let T := {z | B z = -(Complex.I*A z)}
  have disj : (univ : Set ℂ) ∩ (S ∩ T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨_,hs,ht⟩
    change B z = Complex.I*A z at hs
    change B z = -(Complex.I*A z) at ht
    have hz : Complex.I*A z = 0 := by linear_combination (ht-hs)/2
    exact (mul_ne_zero Complex.I_ne_zero (hA z)) hz
  have orient := isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_univ (α := ℂ)) S T
    (isClosed_eq hb (continuous_const.mul ha)) (isClosed_eq hb (continuous_const.mul ha).neg)
    (fun z _ => alternatives z) disj
  have holA (g : ℂ → ℂ) (hg : Differentiable ℂ g)
      (hbg : Bornology.IsBounded (range (fun z => fderiv ℝ g z 1))) :
      ∀ z, fderiv ℝ g z 1 = fderiv ℝ g 0 1 := by
    have eq (z : ℂ) : deriv g z = fderiv ℝ g z 1 := by
      rw [(hg z).fderiv_restrictScalars ℝ]
      rfl
    have hbd : Bornology.IsBounded (range (deriv g)) := by simpa only [funext eq] using hbg
    exact fun z => by simpa only [eq] using hg.deriv.apply_eq_apply_of_bounded hbd z 0
  have equal : (∀ z, A z = A 0) ∧ (∀ z, B z = B 0) := by
    rcases orient with ho|ho
    · have cr (z) : B z = Complex.I*A z := ho (mem_univ z)
      have hol : Differentiable ℂ f := fun z => differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨hf.differentiable (by norm_num) z, cr z⟩
      have eq := holA f hol hbound
      exact ⟨eq,fun z => by rw [cr,cr 0,show A z=A 0 from eq z]⟩
    · have cr (z) : B z = -(Complex.I*A z) := ho (mem_univ z)
      let g := fun z => starRingEnd ℂ (f z)
      have gd (z v : ℂ) : fderiv ℝ g z v = starRingEnd ℂ (fderiv ℝ f z v) :=
        congrArg (fun T : ℂ →L[ℝ] ℂ => T v)
          (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hf.differentiable (by norm_num) z).hasFDerivAt).fderiv
      have gc : ContDiff ℝ 1 g := Complex.conjCLE.contDiff.comp hf
      have gh : Differentiable ℂ g := by
        intro z
        apply differentiableAt_complex_iff_differentiableAt_real.mpr
        refine ⟨gc.differentiable (by norm_num) z, ?_⟩
        rw [gd,gd]
        change starRingEnd ℂ (B z) = Complex.I * starRingEnd ℂ (A z)
        simp [cr]
      have ghb : Bornology.IsBounded (range (fun z => fderiv ℝ g z 1)) := by
        rw [isBounded_iff_forall_norm_le] at hbound ⊢
        obtain ⟨M,hM⟩ := hbound
        refine ⟨M,?_⟩
        rintro _ ⟨z,rfl⟩
        simpa [gd] using hM (A z) ⟨z,rfl⟩
      have eq (z) : A z = A 0 := (starRingEnd ℂ).injective (by simpa only [gd] using holA g gh ghb z)
      exact ⟨eq,fun z => by rw [cr,cr 0,eq z]⟩
  have eD (z) : fderiv ℝ f z = fderiv ℝ f 0 := by
    ext v
    rw [CLM_parts (fderiv ℝ f z),CLM_parts (fderiv ℝ f 0)]
    change v.re • A z + v.im • B z = v.re • A 0 + v.im • B 0
    rw [equal.1,equal.2]
  let D := fderiv ℝ f 0
  apply congrFun (g := fun z => D z + f 0)
  refine eq_of_fderiv_eq (hf.differentiable (by norm_num)) (D.differentiable.add_const _) ?_ 0 (by simp)
  intro z
  rw [fderiv_add_const,D.fderiv]
  exact eD z

private theorem shortest_exists (Γ : Lattice2D) (hΓ : Γ = GammaHex ∨ Γ = GammaSq) :
    ∃ γ, Γ.mem γ ∧ γ ≠ 0 ∧ ∀ w, Γ.mem w → w ≠ 0 → ‖γ‖ ≤ ‖w‖ := by
  obtain ⟨_,_,_,_,ha,⟨x,hx,hn⟩,_,_,hb,_⟩ := sec2_1_lattice_duality_hex_sq_proved
  rcases hΓ with rfl|rfl
  · have hp : 0 < 4*Real.pi/Real.sqrt 3 := by positivity
    exact ⟨x,hx,norm_ne_zero_iff.mp (hn.trans_ne hp.ne'),fun w hw hnz => hn ▸ ha w hw hnz⟩
  · refine ⟨GammaSq.e1,⟨1,0,by simp⟩, ?_, fun w hw hnz => ?_⟩
    · intro hz
      have := congrArg Complex.re hz
      simp [GammaSq,Real.pi_ne_zero] at this
    · have hn : ‖GammaSq.e1‖ = 2*Real.pi := by
        change ‖((2*Real.pi:ℝ):ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hn]; exact hb w hw hnz

theorem theorem_2_3_part5_isometry_fourier_invariant_proved
    (Γ : Lattice2D) (hΓ : Γ = GammaHex ∨ Γ = GammaSq)
    (Λ₁ Λ₂ : ℂ → ℝ)
    (hΛ₁_c2 : ContDiff ℝ 2 Λ₁) (hΛ₁_per : IsLatticePeriodic Γ Λ₁) (hΛ₁_pos : ∀ z, 0 < Λ₁ z)
    (hΛ₂_c2 : ContDiff ℝ 2 Λ₂) (hΛ₂_per : IsLatticePeriodic Γ Λ₂) (hΛ₂_pos : ∀ z, 0 < Λ₂ z)
    (_hΛ₁_aut : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, Λ₁ (A z) = Λ₁ z)
    (hΛ₂_aut : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, Λ₂ (A z) = Λ₂ z)
    (φ : C1RiemannianIsometry Γ Λ₁ Λ₂) :
    ∀ k : ℂ, Γ.dualMem k → ‖torusFourierCoeffR Γ Λ₁ k‖ = ‖torusFourierCoeffR Γ Λ₂ k‖ := by
  let f := φ.toFun
  let D := fderiv ℝ f 0
  have hf := φ.c1_to
  have hscale (z u v : ℂ) : inner ℝ (fderiv ℝ f z u) (fderiv ℝ f z v) =
      (Λ₁ z / Λ₂ (f z))*inner ℝ u v := by
    rw [inner_coord,inner_coord]
    field_simp [(hΛ₂_pos (f z)).ne']
    linear_combination φ.preserves_metric z u v
  have hconf (z) := (isConformalMap_iff _).mpr
    ⟨Λ₁ z/Λ₂ (f z), div_pos (hΛ₁_pos z) (hΛ₂_pos _), hscale z⟩
  have hn (z v : ℂ) : ‖fderiv ℝ f z v‖^2 = (Λ₁ z/Λ₂ (f z))*‖v‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using hscale z v v
  let L₁ : ConformalFactor Γ := ⟨Λ₁,hΛ₁_c2.continuous,hΛ₁_per,hΛ₁_pos⟩
  let L₂ : ConformalFactor Γ := ⟨Λ₂,hΛ₂_c2.continuous,hΛ₂_per,hΛ₂_pos⟩
  obtain ⟨m,M,_,hmM⟩ := L₁.exists_pos_bounds
  obtain ⟨l,u,hl,hlu⟩ := L₂.exists_pos_bounds
  have hbd : Bornology.IsBounded (range fun z => fderiv ℝ f z 1) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt (M/l),?_⟩
    rintro _ ⟨z,rfl⟩
    rw [← Real.sqrt_sq (norm_nonneg _), hn, norm_one, one_pow, mul_one]
    apply Real.sqrt_le_sqrt
    exact div_le_div₀ ((hΛ₁_pos z).le.trans (hmM z).2) (hmM z).2 hl (hlu (f z)).1
  have aff := affine_if_conformal f hf hconf hbd
  have onto : Function.Surjective D := by
    intro w
    refine ⟨φ.invFun (w+f 0),?_⟩
    have h := aff (φ.invFun (w+f 0))
    change φ.toFun (φ.invFun _) = _ at h
    rw [φ.right_inv] at h
    exact add_right_cancel h.symm
  have aut (w : ℂ) : Γ.mem w ↔ Γ.mem (D w) := by
    constructor
    · intro hm
      have h := φ.equivar_to 0 w hm
      change Γ.mem (f (0+w)-f 0) at h
      simpa only [zero_add,aff w,add_sub_cancel_right] using h
    · intro hm
      have h := φ.equivar_inv (f 0) (D w) hm
      rw [add_comm (f 0), ← aff, φ.left_inv, φ.left_inv,sub_zero] at h
      exact h
  let s := Real.sqrt (Λ₁ 0/Λ₂ (f 0))
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (hΛ₁_pos _) (hΛ₂_pos _))
  have scaling (w : ℂ) : ‖D w‖ = s*‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _))).mp
    rw [mul_pow,show s^2 = _ from Real.sq_sqrt (div_pos (hΛ₁_pos 0) (hΛ₂_pos (f 0))).le]
    exact hn 0 w
  obtain ⟨x,hx,hx0,hmin⟩ := shortest_exists Γ hΓ
  obtain ⟨y,hy⟩ := onto x
  have ho : s=1 := by
    have hx' : D x ≠ 0 := by
      rw [← norm_ne_zero_iff,scaling]
      exact mul_ne_zero hs.ne' (norm_ne_zero_iff.mpr hx0)
    have hy0 : y ≠ 0 := fun he => hx0 (by rw [← hy, he,map_zero])
    have hyle := hmin y ((aut y).mpr (hy ▸ hx)) hy0
    have hdle := hmin (D x) ((aut x).mp hx) hx'
    rw [scaling] at hdle
    have hyl := scaling y
    rw [hy] at hyl
    have hxpos := norm_pos_iff.mpr hx0
    have hypos := norm_pos_iff.mpr hy0
    apply le_antisymm
    · apply (mul_le_mul_iff_left₀ hypos).mp
      linarith only [hyle,hyl]
    · apply (mul_le_mul_iff_left₀ hxpos).mp
      linarith only [hdle]
  let A : ℂ →ₗᵢ[ℝ] ℂ := ⟨D.toLinearMap, fun x => by simpa [ho] using scaling x⟩
  let e := LinearIsometryEquiv.ofSurjective A onto
  have heaut : IsAutGamma Γ e := aut
  have df (z) : fderiv ℝ f z = D := by
    rw [funext aff]
    exact (D.hasFDerivAt.add_const _).fderiv
  have hsame (z) : Λ₁ z = Λ₂ (f z) := by
    have he := φ.preserves_metric z 1 1
    change Λ₂ (f z) * rInner (fderiv ℝ f z 1) (fderiv ℝ f z 1) = _ at he
    rw [df, ← inner_coord, real_inner_self_eq_norm_sq, scaling,ho,norm_one] at he
    simpa [rInner,Lattice2D.rInner] using he.symm
  let w := e.symm (f 0)
  have htrans (z) : Λ₁ z = Λ₂ (z+w) := by
    rw [hsame,aff]
    have he : e (z+w) = D z + f 0 := by rw [map_add,e.apply_symm_apply]; rfl
    rw [← he,hΛ₂_aut e heaut]
  intro k hk
  rw [funext htrans]
  exact fourier_translate Γ Λ₂ hΛ₂_per hk w


private def freq (Γ : Lattice2D) (n : Fin 2 → ℤ) : ℂ :=
  ⟨2*Real.pi*((n 0:ℝ)*Γ.e2.im - (n 1:ℝ)*Γ.e1.im)/Γ.det,
    2*Real.pi*(Γ.e1.re*(n 1:ℝ) - Γ.e2.re*(n 0:ℝ))/Γ.det⟩

private theorem freq_dot (Γ : Lattice2D) (n : Fin 2 → ℤ) (t : Coord) :
    rInner (freq Γ n) (Γ.coordMap t) = 2*Real.pi*((n 0:ℝ)*t 0+(n 1:ℝ)*t 1) := by
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  simp [freq,rInner,Lattice2D.rInner,Lattice2D.coordMap]
  field_simp [hd]
  dsimp [Lattice2D.det]
  ring

private theorem freq_dual (Γ : Lattice2D) (n : Fin 2 → ℤ) : Γ.dualMem (freq Γ n) := by
  rintro _ ⟨a,b,rfl⟩
  refine ⟨n 0*a+n 1*b,?_⟩
  simpa [Lattice2D.coordMap] using freq_dot Γ n ![(a:ℝ),(b:ℝ)]

private theorem freq_zero_iff (Γ : Lattice2D) (n : Fin 2 → ℤ) : freq Γ n = 0 ↔ n=0 := by
  constructor
  · intro h
    funext i
    have e := freq_dot Γ n (Pi.single i 1)
    rw [h] at e
    fin_cases i <;> simp [rInner,Lattice2D.rInner,Real.pi_ne_zero] at e <;> exact_mod_cast e
  · rintro rfl
    apply Complex.ext <;> simp [freq]

private theorem represented_frequency (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k) :
    ∃ n, freq Γ n = k := by
  obtain ⟨a,ha⟩ := hk Γ.e1 ⟨1,0,by simp⟩
  obtain ⟨b,hb⟩ := hk Γ.e2 ⟨0,1,by simp⟩
  refine ⟨![a,b],?_⟩
  have hd : Γ.det ≠ 0 := Γ.det_ne_zero
  change k.re*Γ.e1.re+k.im*Γ.e1.im = _ at ha
  change k.re*Γ.e2.re+k.im*Γ.e2.im = _ at hb
  apply Complex.ext <;> simp [freq] <;> field_simp [hd] <;> dsimp [Lattice2D.det]
  · linear_combination -Γ.e2.im*ha + Γ.e1.im*hb
  · linear_combination Γ.e2.re*ha - Γ.e1.re*hb

private theorem coord_toHaar {E : Type} [TopologicalSpace E] (Γ : Lattice2D) (f : ℂ → E)
    (hf : Continuous f) (hp : IsLatticePeriodic Γ f) : Continuous (torLift Γ f) := by
  have h : IsOpenQuotientMap torProj :=
    IsOpenQuotientMap.piMap (fun _ : Fin 2 => QuotientAddGroup.isOpenQuotientMap_mk)
  apply h.continuous_comp_iff.mp
  simpa only [Function.comp_def,torLift_proj Γ f hp] using hf.comp Γ.continuous_coordMap

private theorem coeff_eq_multi (Γ : Lattice2D) (f : ℂ → ℂ) (hp : IsLatticePeriodic Γ f)
    (n : Fin 2 → ℤ) :
    torusFourierCoeff Γ f (freq Γ n) = UnitAddTorus.mFourierCoeff (torLift Γ f) n := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (0:Coord)]
  unfold torusFourierCoeff
  simp only [Pi.zero_apply,zero_add]
  apply setIntegral_congr_fun
  · simpa [cell,Set.pi] using (MeasurableSet.univ_pi' fun _ : Fin 2 => measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  intro t _
  change _ = UnitAddTorus.mFourier (-n) (torProj t) * torLift Γ f (torProj t)
  rw [torLift_proj Γ f hp]
  apply congrArg (· * f (Γ.coordMap t))
  change Complex.exp _ = ∏ i, fourier ((-n) i) ((t i:ℝ): UnitAddCircle)
  rw [Fin.prod_univ_two, fourier_coe_apply, fourier_coe_apply,← Complex.exp_add, freq_dot]
  congr 1
  simp only [Pi.neg_apply,Int.cast_neg,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_intCast,Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  ring

private def energy (Γ : Lattice2D) (f : ℂ → ℂ) : ℝ := torusMean Γ (fun z => ‖f z‖^2)

private theorem parseval (Γ : Lattice2D) (f : ℂ → ℂ) (hf : Continuous f) (hp : IsLatticePeriodic Γ f) :
    HasSum (fun n : Fin 2 → ℤ => ‖torusFourierCoeff Γ f (freq Γ n)‖^2) (energy Γ f) := by
  let F : C(Tor2,ℂ) := ⟨_,coord_toHaar Γ f hf hp⟩
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (F.toLp 2 volume ℂ)
  simp only [UnitAddTorus.mFourierCoeff_toLp] at h
  have hi : ∫ x, ‖F.toLp 2 volume ℂ x‖ ^ 2 = energy Γ f := by
    unfold energy
    rw [torMean_eq Γ (fun z => ‖f z‖^2) (fun z m n => by simp only [hp z m n])]
    apply integral_congr_ae
    filter_upwards [F.coeFn_toAEEqFun volume] with x hx
    change ‖(F.toAEEqFun volume) x‖^2 = ‖F x‖^2
    rw [hx]
  simp_rw [coeff_eq_multi Γ f hp]
  exact hi ▸ h

private theorem coeff_sq_le (Γ : Lattice2D) (f : ℂ → ℂ) (hf : Continuous f) (hp : IsLatticePeriodic Γ f)
    {k : ℂ} (hk : Γ.dualMem k) : ‖torusFourierCoeff Γ f k‖^2 ≤ energy Γ f := by
  obtain ⟨n,rfl⟩ := represented_frequency Γ hk
  have h := parseval Γ f hf hp
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n (fun _ _ => sq_nonneg _)


private theorem volume_cell : volume cell = 1 := by
  rw [measure_congr cell_ae,Real.volume_Icc_pi]
  simp

private theorem cell_measurable : MeasurableSet cell := by
  simpa [cell,Set.pi] using (MeasurableSet.univ_pi' fun _ : Fin 2 => measurableSet_Ioc (a := (0:ℝ)) (b := 1))

private theorem cell_integrable {E : Type} [NormedAddCommGroup E] (Γ : Lattice2D)
    {f : ℂ → E} (hf : Continuous f) :
    IntegrableOn (fun t => f (Γ.coordMap t)) cell := by
  rw [integrableOn_congr_set_ae cell_ae]
  exact (hf.comp Γ.continuous_coordMap).integrableOn_Icc

private theorem mean_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Γ : Lattice2D) (c : E) : torusMean Γ (fun _ => c) = c := by
  simp [torusMean,Measure.real,volume_cell]

private theorem mean_norm_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) (f : ℂ → E) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) : ‖torusMean Γ f‖ ≤ M := by
  simpa [torusMean,Measure.real,volume_cell] using norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure Coord)) (f := fun t => f (Γ.coordMap t)) (s := cell)
    (by simp [volume_cell]) (fun x _ => hb (Γ.coordMap x))

private theorem coeff_cmul (Γ : Lattice2D) (f : ℂ → ℂ) (k c : ℂ) :
    torusFourierCoeff Γ (fun z => c*f z) k = c*torusFourierCoeff Γ f k := by
  unfold torusFourierCoeff
  simp_rw [mul_left_comm _ c, integral_const_mul]

private theorem coeff_add (Γ : Lattice2D) (k : ℂ) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    torusFourierCoeff Γ (fun z => f z+g z) k = torusFourierCoeff Γ f k + torusFourierCoeff Γ g k := by
  unfold torusFourierCoeff
  simp_rw [mul_add]
  exact integral_add (cell_integrable Γ ((phase_diff k).continuous.mul hf))
    (cell_integrable Γ ((phase_diff k).continuous.mul hg))

private theorem coeff_sub (Γ : Lattice2D) (k : ℂ) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    torusFourierCoeff Γ (fun z => f z-g z) k = torusFourierCoeff Γ f k - torusFourierCoeff Γ g k := by
  unfold torusFourierCoeff
  simp_rw [mul_sub]
  exact integral_sub (cell_integrable Γ ((phase_diff k).continuous.mul hf))
    (cell_integrable Γ ((phase_diff k).continuous.mul hg))

private theorem coeff_const (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k) (c : ℂ) :
    torusFourierCoeff Γ (fun _ => c) k = if k = 0 then c else 0 := by
  classical
  split_ifs with hz
  · subst k
    simpa [torusFourierCoeff,torusMean,cell,rInner,Lattice2D.rInner] using mean_const Γ c
  · have h := fourier_D Γ hk (fun _ => c) contDiff_const (fun _ _ _ => rfl) k
    simp only [fderiv_fun_const,Pi.zero_apply,zero_apply] at h
    have hzero : torusFourierCoeff Γ (fun _ => 0) k = 0 := by simp [torusFourierCoeff]
    rw [hzero] at h
    have hn : rInner k k ≠ 0 := fun he => hz (Complex.normSq_eq_zero.mp he)
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn))

private theorem coeff_zero (Γ : Lattice2D) (f : ℂ → ℂ) : torusFourierCoeff Γ f 0 = torusMean Γ f := by
  simp [torusFourierCoeff,torusMean,cell,rInner,Lattice2D.rInner]

private theorem dual_neg (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k) : Γ.dualMem (-k) := by
  intro x hx
  obtain ⟨m,hm⟩ := hk x hx
  refine ⟨-m,?_⟩
  change k.re*x.re+k.im*x.im=_ at hm
  simp [Lattice2D.rInner]; linarith only [hm]

private theorem coeff_conj (Γ : Lattice2D) (f : ℂ → ℂ) (k : ℂ) :
    torusFourierCoeff Γ (fun z => starRingEnd ℂ (f z)) k =
      starRingEnd ℂ (torusFourierCoeff Γ f (-k)) := by
  unfold torusFourierCoeff
  rw [← integral_conj]
  apply setIntegral_congr_fun cell_measurable
  intro t _
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.conj_I,Complex.conj_ofReal]
  have h : rInner (-k) (Γ.coordMap t) = -rInner k (Γ.coordMap t) := by simp [rInner,Lattice2D.rInner]; ring
  rw [h]; simp

private def oscillation (Γ : Lattice2D) (f : ℂ → ℂ) (z : ℂ) := f z - torusMean Γ f

private theorem oscill_coeff (Γ : Lattice2D) {f : ℂ → ℂ} (hc : Continuous f) {k : ℂ} (hk : Γ.dualMem k) :
    torusFourierCoeff Γ (oscillation Γ f) k = if k=0 then 0 else torusFourierCoeff Γ f k := by
  change torusFourierCoeff Γ (fun z => f z - torusMean Γ f) k = _
  rw [coeff_sub Γ k hc continuous_const,coeff_const Γ hk]
  split_ifs with he
  · subst k; rw [coeff_zero,sub_self]
  · simp

private theorem energy_le_of_pointwise (Γ : Lattice2D) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M) (h : ∀ z, ‖f z‖ ≤ M*‖g z‖) :
    energy Γ f ≤ M^2 * energy Γ g := by
  unfold energy torusMean
  rw [← integral_const_mul]
  apply integral_mono
  · exact cell_integrable Γ (hf.norm.pow 2)
  · exact cell_integrable Γ (continuous_const.mul (hg.norm.pow 2))
  · intro t; simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr (h (Γ.coordMap t))

private theorem energy_le_of_modes (Γ : Lattice2D) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (pf : IsLatticePeriodic Γ f) (pg : IsLatticePeriodic Γ g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k, Γ.dualMem k → ‖torusFourierCoeff Γ f k‖ ≤ M*‖torusFourierCoeff Γ g k‖) :
    energy Γ f ≤ M^2 * energy Γ g :=
  hasSum_le (fun n => by simpa [mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr (h _ (freq_dual Γ n)))
    (parseval Γ f hf pf) ((parseval Γ g hg pg).mul_left (M^2))


private theorem energy_sup (Γ : Lattice2D) {f : ℂ → ℂ} (hf : Continuous f) {M : ℝ}
    (h : ∀ z, ‖f z‖ ≤ M) : energy Γ f ≤ M^2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  have he := energy_le_of_pointwise Γ hf (continuous_const (y := (1:ℂ))) hM (fun z => by simpa using h z)
  have e1 : energy Γ (fun _ => (1:ℂ))=1 := by simpa only [energy,norm_one,one_pow] using mean_const Γ (1:ℝ)
  simpa [e1] using he

private theorem isPeriodic_osc (Γ : Lattice2D) (f : ℂ → ℂ) (hp : IsLatticePeriodic Γ f) :
    IsLatticePeriodic Γ (oscillation Γ f) := by intro z m n; simp only [oscillation,hp z m n]

private theorem evalHomog_smooth {d : ℕ} (f : Fin (d+1) → ℂ → ℝ) (h : ∀ j, ContDiff ℝ 1 (f j)) :
    ContDiff ℝ 1 (evalHomogMom d f) := by
  change ContDiff ℝ 1 (fun q : ℂ × ℂ => ∑ j, f j q.1 * (Complex.reCLM q.2)^(j:ℕ) *
    (Complex.imCLM q.2)^(d-j))
  apply ContDiff.sum
  intro j _
  have hj := h j
  fun_prop

private theorem evalHomog_D {d : ℕ} (f : Fin (d+1) → ℂ → ℝ) (h : ∀ j, ContDiff ℝ 1 (f j))
    (z p u v : ℂ) :
    fderiv ℝ (evalHomogMom d f) (z,p) (u,v) =
      ∑ j : Fin (d+1), ((fderiv ℝ (f j) z u)*p.re^(j:ℕ)*p.im^(d-j) +
        f j z * (((j:ℕ):ℝ)*p.re^((j:ℕ)-1)*v.re*p.im^(d-j) +
           ((d-j:ℕ):ℝ)*p.re^(j:ℕ)*p.im^(d-j-1)*v.im)) := by
  let x := (z,p)
  have dx := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ))
  have dy := Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ))
  have fstD : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ) x := hasFDerivAt_fst
  have dc (j) := (h j |>.differentiable (by norm_num) z).hasFDerivAt.comp x fstD
  have ht := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => ((dc j).mul (dx.pow (j:ℕ))).mul (dy.pow (d-j)))
  erw [ht.fderiv]
  simp [x, smul_eq_mul, mul_add]
  apply Finset.sum_congr rfl; intro j _; ring

/-- The homogeneous bracket evaluated at the real slope `(t,1)`. -/
private theorem bracket_slope {d : ℕ} (f : Fin (d+1) → ℂ → ℝ) (h : ∀ j, ContDiff ℝ 1 (f j))
    (Λ : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ) (hp : ∀ z, 0 < Λ z)
    (hi : IsFirstIntegral Λ (evalHomogMom d f)) (z : ℂ) (t : ℝ) :
    2*Λ z * (t*(∑ j : Fin (d+1), partialX (f j) z * t^(j:ℕ)) +
      ∑ j : Fin (d+1), partialY (f j) z * t^(j:ℕ)) +
      (t^2+1)*(partialX Λ z*(∑ j : Fin (d+1), f j z * ((j:ℕ):ℝ) * t^((j:ℕ)-1)) +
        partialY Λ z*(∑ j : Fin (d+1), f j z * ((d-j:ℕ):ℝ) * t^(j:ℕ))) = 0 := by
  have he := scaled_poisson Λ _ z ⟨t,1⟩ hL (hp z).ne' (evalHomog_smooth f h)
  rw [hi, mul_zero] at he
  simp only [evalHomog_D f h, Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,map_zero,one_pow,mul_one,mul_zero,zero_mul,add_zero,zero_add,
    ← mul_assoc] at he
  unfold partialX partialY at *
  linear_combination -2*he


private def pairFun (u v : ℂ → ℝ) (z : ℂ) : ℂ := (u z : ℂ) + (v z : ℂ)*Complex.I

private theorem pairD (u v : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (z a : ℂ) :
    fderiv ℝ (pairFun u v) z a = (fderiv ℝ u z a : ℂ) + (fderiv ℝ v z a : ℂ)*Complex.I := by
  have dx := Complex.ofRealCLM.hasFDerivAt.comp z (hu.differentiable (by norm_num) z).hasFDerivAt
  have dy := Complex.ofRealCLM.hasFDerivAt.comp z (hv.differentiable (by norm_num) z).hasFDerivAt
  erw [(dx.add (dy.mul_const Complex.I)).fderiv]
  simp [mul_comm]

private theorem cubic_fields (Γ : Lattice2D) (f : Fin 4 → ℂ → ℝ) (h : ∀ j, ContDiff ℝ 1 (f j))
    (per : ∀ j, IsLatticePeriodic Γ (f j)) (Λ : ℂ → ℝ) (hL : ContDiff ℝ 1 Λ)
    (hp : ∀ z, 0 < Λ z) (lp : IsLatticePeriodic Γ Λ) (hi : IsFirstIntegral Λ (evalHomogMom 3 f)) :
    ∃ (c : ℂ) (W : ℂ → ℂ), ContDiff ℝ 1 W ∧ IsLatticePeriodic Γ W ∧
      (∀ z, partialX W z + Complex.I*partialY W z =
        -3*(starRingEnd ℂ c)*((partialX Λ z : ℝ) - Complex.I*(partialY Λ z:ℝ))) ∧
      (∀ z, (partialX (fun w => (Λ w:ℂ)*W w) z).re +
        (partialY (fun w => (Λ w:ℂ)*W w) z).im = 0) ∧
      (∀ z p, evalHomogMom 3 f (z,p) = (c*p^3).re +
         (p.re^2+p.im^2) * (W z * starRingEnd ℂ p).re / Λ z) := by
  let aa := fun z => (f 3 z - f 1 z)/4
  let bb := fun z => (f 0 z - f 2 z)/4
  let u := fun z => (3*f 3 z + f 1 z)/4
  let v := fun z => (3*f 0 z + f 2 z)/4
  have ca : ContDiff ℝ 1 aa := ((h 3).sub (h 1)).div_const _
  have cb : ContDiff ℝ 1 bb := ((h 0).sub (h 2)).div_const _
  have cu : ContDiff ℝ 1 u := ((contDiff_const.mul (h 3)).add (h 1)).div_const _
  have cv : ContDiff ℝ 1 v := ((contDiff_const.mul (h 0)).add (h 2)).div_const _
  have dsub (i j : Fin 4) (z w : ℂ) : fderiv ℝ (fun a => (f i a - f j a)/4) z w =
      (fderiv ℝ (f i) z w-fderiv ℝ (f j) z w)/4 := by
    have hh := (((h i |>.differentiable (by norm_num) z).hasFDerivAt.sub
      (h j |>.differentiable (by norm_num) z).hasFDerivAt).mul_const (4:ℝ)⁻¹).fderiv
    simpa only [div_eq_mul_inv,smul_apply,smul_eq_mul,sub_apply,Pi.sub_apply,mul_comm] using congrArg (fun D : ℂ →L[ℝ] ℝ => D w) hh
  have dadd (i j : Fin 4) (z w : ℂ) : fderiv ℝ (fun a => (3*f i a + f j a)/4) z w =
      (3*fderiv ℝ (f i) z w+fderiv ℝ (f j) z w)/4 := by
    have hh := ((((h i |>.differentiable (by norm_num) z).hasFDerivAt.const_mul (3:ℝ)).add
      (h j |>.differentiable (by norm_num) z).hasFDerivAt).mul_const (4:ℝ)⁻¹).fderiv
    simpa only [div_eq_mul_inv,smul_apply,smul_eq_mul,add_apply,Pi.add_apply,mul_comm] using congrArg (fun D : ℂ →L[ℝ] ℝ => D w) hh
  have J (z : ℂ) :
      partialX aa z = -partialY bb z ∧ partialY aa z = partialX bb z ∧
      Λ z*(partialX u z-partialY v z)+(u z+3*aa z)*partialX Λ z-(v z+3*bb z)*partialY Λ z +
        Λ z*(partialX aa z - partialY bb z) = 0 ∧
      Λ z*(partialX v z+partialY u z)+(v z-3*bb z)*partialX Λ z+(u z-3*aa z)*partialY Λ z +
        Λ z*(-partialY aa z - partialX bb z) = 0 ∧
      Λ z*(partialX u z+partialY v z)+2*(u z*partialX Λ z+v z*partialY Λ z)=0 := by
    have J0 := bracket_slope f h Λ hL hp hi z 0
    have J1 := bracket_slope f h Λ hL hp hi z 1
    have J2 := bracket_slope f h Λ hL hp hi z (-1)
    have J3 := bracket_slope f h Λ hL hp hi z 2
    have J4 := bracket_slope f h Λ hL hp hi z (-2)
    norm_num [Fin.sum_univ_succ] at J0 J1 J2 J3 J4
    simp only [aa,bb,u,v,partialX,partialY,dsub,dadd] at *
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply mul_left_cancel₀ (hp z).ne'
      linarith only [J0,J1,J2,J3,J4]
    · apply mul_left_cancel₀ (hp z).ne'
      linarith only [J0,J1,J2,J3,J4]
    all_goals linarith only [J0,J1,J2,J3,J4]
  have pA : IsLatticePeriodic Γ aa := by intro z m n; simp only [aa,per _ z m n]
  have pB : IsLatticePeriodic Γ bb := by intro z m n; simp only [bb,per _ z m n]
  have negD (z w : ℂ) : fderiv ℝ (fun x => -bb x) z w = -fderiv ℝ bb z w := by
    simp only [fderiv_fun_neg, neg_apply]
  obtain ⟨ha,hb'⟩ := constant_CR Γ aa (fun z => -bb z) ca cb.neg pA
    (fun z m n => congrArg Neg.neg (pB z m n))
    (fun z => by simpa only [partialY,negD] using (J z).1)
    (fun z => by simpa only [partialX,negD,neg_neg] using (J z).2.1)
  have hb (z) : bb z = bb 0 := neg_injective (hb' z)
  let c := pairFun aa bb 0
  let R := fun z => Λ z*u z
  let S := fun z => Λ z*v z
  let W := pairFun R S
  have cr := hL.mul cu
  have cs := hL.mul cv
  have dR (z w) : fderiv ℝ R z w = Λ z*fderiv ℝ u z w + u z*fderiv ℝ Λ z w :=
    congrArg (fun D : ℂ →L[ℝ] ℝ => D w) (((hL.differentiable (by norm_num) z).hasFDerivAt).mul
      (cu.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have dS (z w) : fderiv ℝ S z w = Λ z*fderiv ℝ v z w + v z*fderiv ℝ Λ z w :=
    congrArg (fun D : ℂ →L[ℝ] ℝ => D w) (((hL.differentiable (by norm_num) z).hasFDerivAt).mul
      (cv.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hW : ContDiff ℝ 1 W := (Complex.ofRealCLM.contDiff.comp cr).add
    ((Complex.ofRealCLM.contDiff.comp cs).mul contDiff_const)
  have hdW := pairD R S cr cs
  change ∀ z w, fderiv ℝ W z w = _ at hdW
  refine ⟨c,W,hW,?_,?_,?_,?_⟩
  · intro z m n; simp only [W,pairFun,R,S,u,v,lp z m n,per _ z m n]
  · intro z
    have h1 := (J z).2.2.1
    have h2 := (J z).2.2.2.1
    have hda (w) : fderiv ℝ aa z w = 0 := by rw [funext ha]; simp
    have hdb (w) : fderiv ℝ bb z w = 0 := by rw [funext hb]; simp
    simp only [partialX,partialY,hda,hdb,ha z,hb z] at h1 h2 ⊢
    apply Complex.ext <;> simp [hdW,dR,dS,c,pairFun,Complex.mul_re,Complex.mul_im] <;>
      linarith only [h1,h2]
  · intro z
    have hd (w : ℂ) : fderiv ℝ (fun w => (Λ w:ℂ)*W w) z w =
        (Λ z:ℂ)*fderiv ℝ W z w + W z*(fderiv ℝ Λ z w:ℂ) := by
      have dl := Complex.ofRealCLM.hasFDerivAt.comp z (hL.differentiable (by norm_num) z).hasFDerivAt
      erw [(dl.mul (hW.differentiable (by norm_num) z).hasFDerivAt).fderiv]
      simp [smul_eq_mul]
    have hj := (J z).2.2.2.2
    unfold partialX partialY at *
    rw [hd,hd,hdW,hdW,dR,dR,dS,dS]
    simp [W,pairFun,R,S,Complex.mul_re,Complex.mul_im]
    linear_combination (Λ z)*hj
  · intro z p
    change _ = (pairFun aa bb 0 * p^3).re + _
    dsimp only [pairFun]
    rw [← ha z,← hb z]
    simp [evalHomogMom,Fin.sum_univ_succ,W,pairFun,R,S,aa,bb,u,v,
      Complex.mul_re,Complex.mul_im,pow_succ]
    field_simp [(hp z).ne']; ring


private def Dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := partialX f z + Complex.I*partialY f z
private def Dz (f : ℂ → ℂ) (z : ℂ) : ℂ := partialX f z - Complex.I*partialY f z

private theorem coeff_wirtinger (Γ : Lattice2D) {k : ℂ} (hk : Γ.dualMem k)
    (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hp : IsLatticePeriodic Γ f) :
    torusFourierCoeff Γ (Dbar f) k = Complex.I*k*torusFourierCoeff Γ f k ∧
    torusFourierCoeff Γ (Dz f) k = Complex.I*starRingEnd ℂ k*torusFourierCoeff Γ f k := by
  have h1 : rInner k 1 = k.re := by simp [rInner,Lattice2D.rInner]
  have h2 : rInner k Complex.I = k.im := by simp [rInner,Lattice2D.rInner]
  have ca := continuous_dir hf 1
  have cb := continuous_dir hf Complex.I
  have x := fourier_D Γ hk f hf hp 1
  have y := fourier_D Γ hk f hf hp Complex.I
  change torusFourierCoeff Γ (partialX f) k = _ at x
  change torusFourierCoeff Γ (partialY f) k = _ at y
  rw [h1] at x; rw [h2] at y
  have ixs : Complex.I*(k.re:ℂ) + Complex.I*(Complex.I*(k.im:ℂ)) = Complex.I*k := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have ixm : Complex.I*(k.re:ℂ) - Complex.I*(Complex.I*(k.im:ℂ)) = Complex.I*starRingEnd ℂ k := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  constructor
  · change torusFourierCoeff Γ (fun z => partialX f z + Complex.I*partialY f z) k = _
    rw [coeff_add Γ k (f := partialX f) (g := fun z => Complex.I*partialY f z) ca (continuous_const.mul cb),
      coeff_cmul,x,y,← ixs]; ring
  · change torusFourierCoeff Γ (fun z => partialX f z - Complex.I*partialY f z) k = _
    rw [coeff_sub Γ k (f := partialX f) (g := fun z => Complex.I*partialY f z) ca (continuous_const.mul cb),
      coeff_cmul,x,y,← ixm]; ring

private theorem realCastD (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f) (z v : ℂ) :
    fderiv ℝ (fun w => (f w:ℂ)) z v = (fderiv ℝ f z v:ℂ) :=
  congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (Complex.ofRealCLM.hasFDerivAt.comp z
    (hf.differentiable (by norm_num) z).hasFDerivAt).fderiv

private theorem divfree_mode (Γ : Lattice2D) (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hp : IsLatticePeriodic Γ f)
    (hdiv : ∀ z, (partialX f z).re + (partialY f z).im = 0) (k : ℂ) (hk : Γ.dualMem k) :
    starRingEnd ℂ k * torusFourierCoeff Γ f k + k*starRingEnd ℂ (torusFourierCoeff Γ f (-k)) = 0 := by
  let g := fun z => starRingEnd ℂ (f z)
  have hg : ContDiff ℝ 1 g := Complex.conjCLE.contDiff.comp hf
  have gper : IsLatticePeriodic Γ g := by intro z m n; simp only [g,hp z m n]
  have gd (z v : ℂ) : fderiv ℝ g z v = starRingEnd ℂ (fderiv ℝ f z v) :=
    congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (hf.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have he : (fun z => Dz f z + Dbar g z) = fun _ => 0 := by
    funext z
    unfold Dz Dbar partialX partialY
    rw [gd,gd]
    have h := hdiv z
    unfold partialX partialY at h
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    linarith
  have c1 : Continuous (Dz f) := (continuous_dir hf 1).sub (continuous_const.mul (continuous_dir hf Complex.I))
  have c2 : Continuous (Dbar g) := (continuous_dir hg 1).add (continuous_const.mul (continuous_dir hg Complex.I))
  have hh := coeff_add Γ k c1 c2
  rw [he,(coeff_wirtinger Γ hk f hf hp).2,(coeff_wirtinger Γ hk g hg gper).1] at hh
  change _ = _ + Complex.I*k*torusFourierCoeff Γ (fun z => starRingEnd ℂ (f z)) k at hh
  rw [coeff_conj] at hh
  have hzero : torusFourierCoeff Γ (fun _ => 0) k = 0 := by simp [torusFourierCoeff]
  rw [hzero] at hh
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -hh

private theorem cubic_symbol (Γ : Lattice2D) (Λ : ℂ → ℝ) (W : ℂ → ℂ) (c : ℂ)
    (hL : ContDiff ℝ 1 Λ) (hW : ContDiff ℝ 1 W)
    (lp : IsLatticePeriodic Γ Λ) (wp : IsLatticePeriodic Γ W)
    (he : ∀ z, Dbar W z = -3*(starRingEnd ℂ c)*((partialX Λ z:ℝ)-Complex.I*(partialY Λ z:ℝ)))
    {k : ℂ} (hk : Γ.dualMem k) (hn : k ≠ 0) :
    torusFourierCoeff Γ W k = (-3*starRingEnd ℂ c*(starRingEnd ℂ k/k))*torusFourierCoeffR Γ Λ k := by
  let L := fun z => (Λ z:ℂ)
  have hΓL : IsLatticePeriodic Γ L := fun z m n => congrArg Complex.ofReal (lp z m n)
  have eq : Dbar W = fun z => (-3*starRingEnd ℂ c)*Dz L z := by
    funext z
    simpa only [L,Dz,partialX,partialY,realCastD Λ hL] using he z
  have h := (coeff_wirtinger Γ hk W hW wp).1
  rw [eq,coeff_cmul,(coeff_wirtinger Γ hk L (Complex.ofRealCLM.contDiff.comp hL) hΓL).2] at h
  change -3 * starRingEnd ℂ c * (Complex.I * starRingEnd ℂ k * torusFourierCoeffR Γ Λ k) = _ at h
  field_simp [hn]
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -h


private theorem cubic_mode_estimate (Γ : Lattice2D) (Λ : ℂ → ℝ) (W : ℂ → ℂ) (c : ℂ)
    (hL : ContDiff ℝ 1 Λ) (hW : ContDiff ℝ 1 W) (lp : IsLatticePeriodic Γ Λ) (wp : IsLatticePeriodic Γ W)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : ∀ z, |Λ z-1| ≤ a)
    (hD : ∀ z, Dbar W z = -3*(starRingEnd ℂ c)*((partialX Λ z:ℝ) - Complex.I*(partialY Λ z:ℝ)))
    (hdiv : ∀ z, (partialX (fun w => (Λ w:ℂ)*W w) z).re +
        (partialY (fun w => (Λ w:ℂ)*W w) z).im = 0) :
    (∀ k : ℂ, Γ.dualMem k → k ≠ 0 →
      |((starRingEnd ℂ k)*(torusMean Γ W - 3*(starRingEnd ℂ c)*(starRingEnd ℂ k/k))).re| *
        ‖torusFourierCoeffR Γ Λ k‖ ≤ ‖k‖*(3*‖c‖*a^2)) ∧
    (c = 0 → ∀ z, W z = torusMean Γ W) := by
  classical
  let L := fun z => (Λ z:ℂ)
  let δ := fun z => L z-1
  let U := oscillation Γ W
  let M := torusMean Γ W
  let G := fun z => L z*W z
  let R := fun z => δ z*U z
  let μ := fun k : ℂ => -3*(starRingEnd ℂ c)*(starRingEnd ℂ k/k)
  have hLc : ContDiff ℝ 1 L := Complex.ofRealCLM.contDiff.comp hL
  have hLp : IsLatticePeriodic Γ L := fun z m n => congrArg Complex.ofReal (lp z m n)
  have dC : Continuous δ := hLc.continuous.sub continuous_const
  have uC : Continuous U := hW.continuous.sub continuous_const
  have uP : IsLatticePeriodic Γ U := isPeriodic_osc Γ W wp
  have dP : IsLatticePeriodic Γ δ := fun z m n => by simp only [δ,hLp z m n]
  have rP : IsLatticePeriodic Γ R := fun z m n => by simp only [R,dP z m n,uP z m n]
  have gP : IsLatticePeriodic Γ G := fun z m n => by simp only [G,hLp z m n,wp z m n]
  have dbd (z) : ‖δ z‖ ≤ a := by
    change ‖(Λ z:ℂ)-1‖ ≤ a
    simpa only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hsmall z
  have symb {k : ℂ} (hk : Γ.dualMem k) (hn : k ≠ 0) := cubic_symbol Γ Λ W c hL hW lp wp hD hk hn
  have coeffδ (k : ℂ) (hk : Γ.dualMem k) (hn : k≠0) :
      torusFourierCoeff Γ δ k = torusFourierCoeffR Γ Λ k := by
    change torusFourierCoeff Γ (fun z => L z - (1:ℂ)) k = _
    rw [coeff_sub Γ k hLc.continuous continuous_const,coeff_const Γ hk,ite_eq_right hn,sub_zero]; rfl
  have hμ (k : ℂ) (hn : k ≠ 0) : ‖μ k‖ = 3*‖c‖ := by
    simp [μ,hn]
  have eU : energy Γ U ≤ (3*‖c‖)^2*energy Γ δ := by
    refine energy_le_of_modes Γ uC dC uP dP (by positivity) (fun k hk => ?_)
    change ‖torusFourierCoeff Γ (oscillation Γ W) k‖ ≤ _
    rw [oscill_coeff Γ hW.continuous hk]
    split_ifs with hn
    · rw [norm_zero]; positivity
    · rw [symb hk hn,coeffδ k hk hn]
      change ‖μ k * torusFourierCoeffR Γ Λ k‖ ≤ _
      rw [norm_mul,hμ k hn]

  have eδ := energy_sup Γ dC dbd
  have ubd : energy Γ U ≤ (3*‖c‖*a)^2 := by
    calc _ ≤ _ := eU
         _ ≤ (3*‖c‖)^2 * a^2 := mul_le_mul_of_nonneg_left eδ (sq_nonneg _)
         _ = _ := by ring
  have er := energy_le_of_pointwise Γ (f := R) (dC.mul uC) uC ha
    (fun z => by change ‖δ z*U z‖ ≤ _; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (dbd z) (norm_nonneg _))
  have boundR (k : ℂ) (hk : Γ.dualMem k) : ‖torusFourierCoeff Γ R k‖ ≤ 3*‖c‖*a^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ _ := coeff_sq_le Γ R (dC.mul uC) rP hk
      _ ≤ _ := er
      _ ≤ a^2 * (3*‖c‖*a)^2 := mul_le_mul_of_nonneg_left ubd (sq_nonneg _)
      _ = _ := by ring
  have product (k : ℂ) (hk : Γ.dualMem k) (hn : k≠0) :
      torusFourierCoeff Γ G k = (M+μ k)*torusFourierCoeffR Γ Λ k + torusFourierCoeff Γ R k := by
    have eq : G = fun z => (M*L z + U z) + R z := by
      funext z; dsimp [G,U,R,δ,oscillation,M]; ring
    rw [eq,coeff_add Γ k (f := fun z => M*L z+U z) (g := R) ((continuous_const.mul hLc.continuous).add uC) (dC.mul uC),
      coeff_add Γ k (f := fun z => M*L z) (g := U) (continuous_const.mul hLc.continuous) uC,
      coeff_cmul,oscill_coeff Γ hW.continuous hk,ite_eq_right hn,symb hk hn]
    change M * torusFourierCoeffR Γ Λ k + μ k * torusFourierCoeffR Γ Λ k + _ = _
    ring
  constructor
  · intro k hk hn
    let B := M+μ k
    let Y := torusFourierCoeffR Γ Λ k
    let y1 := torusFourierCoeff Γ R k
    let y2 := torusFourierCoeff Γ R (-k)
    have h := divfree_mode Γ G (hLc.mul hW) gP hdiv k hk
    rw [product _ hk hn,product _ (dual_neg Γ hk) (neg_ne_zero.mpr hn)] at h
    have hr : starRingEnd ℂ (torusFourierCoeffR Γ Λ (-k)) = Y := by
      simpa [Y,L,torusFourierCoeffR] using (coeff_conj Γ L k).symm
    have hneg : μ (-k) = μ k := by simp [μ]
    rw [hneg,map_add,map_mul,hr] at h
    change starRingEnd ℂ k*(B*Y+y1) + k*((starRingEnd ℂ B)*Y + starRingEnd ℂ y2)=0 at h
    have exactEq : ((2:ℂ)*(((starRingEnd ℂ k)*B).re:ℂ))*Y =
        -((starRingEnd ℂ k)*y1 + k*starRingEnd ℂ y2) := by
      rw [Complex.re_eq_add_conj]; simp only [map_mul,starRingEnd_self_apply]
      linear_combination h
    have hnorm := congrArg norm exactEq
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,norm_neg] at hnorm
    have htot := norm_add_le ((starRingEnd ℂ k)*y1) (k*starRingEnd ℂ y2)
    simp only [norm_mul,Complex.norm_conj] at htot
    have h1 := mul_le_mul_of_nonneg_left (boundR k hk) (norm_nonneg k)
    have h2 := mul_le_mul_of_nonneg_left (boundR (-k) (dual_neg Γ hk)) (norm_nonneg k)
    have heB : M-3*(starRingEnd ℂ c)*(starRingEnd ℂ k/k) = B := by dsimp [B,μ]; ring
    change |((starRingEnd ℂ k)*(M-3*(starRingEnd ℂ c)*(starRingEnd ℂ k/k))).re| * ‖Y‖ ≤ _
    rw [heB]
    change ‖k‖*‖y1‖ ≤ _ at h1
    change ‖k‖*‖y2‖ ≤ _ at h2
    linarith only [hnorm, htot,h1,h2]
  · intro hz
    have e0 : energy Γ U = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
      simpa [hz] using ubd
    have he := nonneg_mean_zero Γ (fun z => ‖U z‖^2) (uC.norm.pow 2)
      (fun z m n => by simp only [uP z m n]) (fun _ => sq_nonneg _) e0
    intro z
    apply sub_eq_zero.mp
    simpa [U,oscillation] using he z


private def squareModes : Fin 4 → ℂ := ![1,Complex.I,1+Complex.I,1-Complex.I]

private theorem squareModes_facts (i : Fin 4) :
    GammaSq.dualMem (squareModes i) ∧ squareModes i ≠ 0 ∧ ‖squareModes i‖ ≤ 2 := by
  have hs := sec2_1_lattice_duality_hex_sq_proved.2.1
  rw [hs]
  fin_cases i
  · exact ⟨⟨1,0,by apply Complex.ext <;> norm_num [squareModes]⟩,one_ne_zero,by norm_num [squareModes]⟩
  · exact ⟨⟨0,1,by apply Complex.ext <;> norm_num [squareModes]⟩,Complex.I_ne_zero,by norm_num [squareModes]⟩
  · refine ⟨⟨1,1,by apply Complex.ext <;> norm_num [squareModes]⟩,?_,?_⟩
    · intro h; have := congrArg Complex.re h; norm_num [squareModes] at this
    · change ‖(1:ℂ)+Complex.I‖ ≤ 2
      have hh := norm_add_le (1:ℂ) Complex.I
      norm_num at hh; exact hh
  · refine ⟨⟨1,-1,by apply Complex.ext <;> norm_num [squareModes]⟩,?_,?_⟩
    · intro h; have := congrArg Complex.re h; norm_num [squareModes] at this
    · change ‖(1:ℂ)-Complex.I‖ ≤ 2
      have hh := norm_sub_le (1:ℂ) Complex.I
      norm_num at hh; exact hh

private theorem square_three : OnThreeDistinctLines 1 Complex.I (1+Complex.I) := by
  refine ⟨one_ne_zero,Complex.I_ne_zero,(squareModes_facts 2).2.1, ?_,?_,?_⟩ <;>
    intro t eq <;>
    have r := congrArg Complex.re eq <;> have s := congrArg Complex.im eq <;>
    simp [Complex.mul_re,Complex.mul_im] at r s <;> linarith

private theorem cubic_square_zero (Λ : ℂ → ℝ) (f : Fin 4 → ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hpos : ∀ z, 0 < Λ z) (lp : IsLatticePeriodic GammaSq Λ)
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (pf : ∀ j, IsLatticePeriodic GammaSq (f j))
    (hi : IsFirstIntegral Λ (evalHomogMom 3 f))
    (C b ε : ℝ) (hC : 0 < C) (hb : 0 < b) (hε : 0 < ε) (hsmall : ε ≤ b/(12*C^2))
    (hclose : ∀ z, |Λ z-1| ≤ C*ε) (hmodes : ∀ j, b*ε ≤ ‖torusFourierCoeffR GammaSq Λ (squareModes j)‖) :
    ∀ z p : ℂ, evalHomogMom 3 f (z,p) = 0 := by
  obtain ⟨c,W,hW,wp,hD,hdiv,repr⟩ := cubic_fields GammaSq f hf pf Λ hL hpos lp hi
  obtain ⟨bound,zero⟩ := cubic_mode_estimate GammaSq Λ W c hL hW lp wp (mul_pos hC hε).le hclose hD hdiv
  let M := torusMean GammaSq W
  let P := fun k : ℂ => ((starRingEnd ℂ k)*(M-3*(starRingEnd ℂ c)*(starRingEnd ℂ k/k))).re
  let B := (6*C^2*ε/b)*‖c‖
  have test (i : Fin 4) : |P (squareModes i)| ≤ B := by
    let k := squareModes i
    obtain ⟨hd,hn,hk⟩ := squareModes_facts i
    have h := bound k hd hn
    change |P k| * ‖torusFourierCoeffR GammaSq Λ k‖ ≤ _ at h
    have he : |P k| *(b*ε) ≤ 2*(3*‖c‖*(C*ε)^2) := calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmodes i) (abs_nonneg (P k))
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
    have he' : |P k| *b ≤ 6*C^2*ε*‖c‖ := (mul_le_mul_iff_left₀ hε).mp (by linarith only [he])
    calc |P (squareModes i)| ≤ (6*C^2*ε*‖c‖)/b := (le_div_iff₀ hb).mpr he'
         _ = _ := by dsimp [B]; ring
  have e0 : P (squareModes 0) = M.re - 3*c.re := by simp [P,squareModes]
  have e1 : P (squareModes 1) = M.im - 3*c.im := by simp [P,squareModes,Complex.div_re,Complex.div_im,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have e2 : P (squareModes 2) = M.re+M.im+3*c.re+3*c.im := by
    norm_num [P,squareModes,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have e3 : P (squareModes 3) = M.re-M.im+3*c.re-3*c.im := by
    norm_num [P,squareModes,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have h0 := abs_le.mp (test 0); rw [e0] at h0
  have h1 := abs_le.mp (test 1); rw [e1] at h1
  have h2 := abs_le.mp (test 2); rw [e2] at h2
  have h3 := abs_le.mp (test 3); rw [e3] at h3
  have cr : |c.re| ≤ B/3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ci : |c.im| ≤ B/3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have heps := (le_div_iff₀ (by positivity : 0 < 12*C^2)).mp hsmall
  have hB : B ≤ (1/2)*‖c‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (div_le_iff₀ hb).mpr
    linarith only [heps]
  have cn := Complex.norm_le_abs_re_add_abs_im c
  have hz : c=0 := norm_eq_zero.mp (by linarith [norm_nonneg c])
  have B0 : B = 0 := by simp [B,hz]
  have M0 : M = 0 := by
    apply Complex.ext <;> simp [hz,B0] at h0 h1 ⊢ <;> linarith
  intro z p
  rw [repr,hz,zero hz z]
  change _ + _*(M*starRingEnd ℂ p).re / Λ z = 0
  simp [M0]

theorem theorem_5_1_minimal_deg4_exclusion_proved
    (Cstar cstar : ℝ) (hC : 0 < Cstar) (hc : 0 < cstar) :
    ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
      ∀ Λ : ℂ → ℝ,
        ContDiff ℝ 2 Λ → IsLatticePeriodic GammaSq Λ → (∀ z, 0 < Λ z) →
        (∀ z, |Λ z - 1| ≤ Cstar * ε) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ 1‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ Complex.I‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ (1 + Complex.I)‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaSq Λ (1 - Complex.I)‖) →
        (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧
        (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
        (∀ P : C1MomPoly 3 GammaSq, IsFirstIntegral Λ P.eval →
          ∃ c2 c0 : ℝ, ∀ z p, P.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0) := by
  refine ⟨cstar/(12*Cstar^2),by positivity,?_⟩
  intro ε he Λ h2 lp hpos hb h1 hi hp hm
  have modes (j : Fin 4) : cstar*ε ≤ ‖torusFourierCoeffR GammaSq Λ (squareModes j)‖ := by
    fin_cases j
    exacts [h1,hi,hp,hm]
  have kd : GammaSq.dualMem 1 ∧ GammaSq.dualMem Complex.I ∧ GammaSq.dualMem (1+Complex.I) :=
    ⟨(squareModes_facts 0).1,(squareModes_facts 1).1,(squareModes_facts 2).1⟩
  have kn : torusFourierCoeffR GammaSq Λ 1 ≠ 0 ∧ torusFourierCoeffR GammaSq Λ Complex.I ≠ 0 ∧
      torusFourierCoeffR GammaSq Λ (1+Complex.I) ≠ 0 :=
    ⟨norm_ne_zero_iff.mp ((mul_pos hc he.1).trans_le h1).ne',
     norm_ne_zero_iff.mp ((mul_pos hc he.1).trans_le hi).ne',
     norm_ne_zero_iff.mp ((mul_pos hc he.1).trans_le hp).ne'⟩
  have hK := theorem_2_3_part1_curvature_signs_proved GammaSq Λ h2 lp hpos 1 Complex.I _ kd square_three kn
  refine ⟨hK.2.1,hK.2.2,?_⟩
  intro P hP
  let R : C1MomPoly 2 GammaSq := {
    coeff := fun j => P.coeff (j.castLE (by decide))
    c1 := fun j => P.c1 (j.castLE (by decide))
    periodic := fun j => P.periodic (j.castLE (by decide)) }
  have hL : ContDiff ℝ 1 Λ := h2.of_le (by norm_num)
  have h3 := cubic_square_zero Λ (P.coeff 3) hL hpos lp (P.c1 3) (P.periodic 3)
    (firstIntegral_part P Λ hL hpos hP 3) Cstar cstar ε hC hc he.1 he.2 hb modes
  have eq : P.eval = R.eval := by
    funext q
    have h := h3 q.1 q.2
    change (∑ j : Fin 4, part P j q) = ∑ j : Fin 3, part R j q
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change _ + evalHomogMom 3 (P.coeff 3) q = _
    rw [h,add_zero]; rfl
  rw [eq] at hP ⊢
  exact theorem_2_3_part3_deg_le_2_reduction_proved GammaSq Λ h2 lp hpos 1 Complex.I _ kd square_three kn R hP

/-! For the hexagonal lattice, transport along fixed momenta bounds the nonconstant
Fourier modes of the coefficient fields. At six perpendicular momenta the transport
symbol vanishes. The resulting six angular conditions control the means once the
radial quartic component is subtracted. -/

private abbrev Coefs (d : ℕ) := Fin (d+1) → ℂ

private def evalAtSlope (d : ℕ) (b : Coefs d) (t : ℝ) : ℂ :=
  ∑ j, b j * (t:ℂ)^(j:ℕ)

private def gridMap (d : ℕ) (k : ℂ) (b : Coefs d) (i : Fin (d+2)) : ℂ :=
  ((k.re*(i:ℝ) + k.im : ℝ):ℂ) * evalAtSlope d b i

private theorem grid_nonzero (d : ℕ) {k : ℂ} (hk : k ≠ 0) {b : Coefs d} (hb : b ≠ 0) :
    gridMap d k b ≠ 0 := by
  classical
  let q : Polynomial ℂ := ∑ j : Fin (d+1), Polynomial.monomial j (b j)
  let u : Polynomial ℂ := Polynomial.C (k.re:ℂ)*Polynomial.X + Polynomial.C (k.im:ℂ)
  have hq (x : ℂ) : q.eval x = ∑ j, b j * x^(j:ℕ) := by simp [q,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  have hdeg : q.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_monomial_le _).trans (by omega)
  intro hg
  have wp : u*q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (u*q)
      (f := fun i : Fin (d+2) => ((i:ℕ):ℂ)) (by intro i j e; change ((i:ℕ):ℂ) = ((j:ℕ):ℂ) at e; exact Fin.ext (by exact_mod_cast e))
    · intro i
      have h := congrFun hg i
      simpa [gridMap,u,Polynomial.eval_mul,hq,evalAtSlope] using h
    · have hu : u.natDegree ≤ 1 := by unfold u; compute_degree
      have h := Polynomial.natDegree_mul_le_of_le hu hdeg
      simp only [Fintype.card_fin]
      omega
  rcases mul_eq_zero.mp wp with hu|hq
  · apply hk
    have e0 := congrArg (Polynomial.eval 0) hu
    have e1 := congrArg (Polynomial.eval 1) hu
    simp [u] at e0 e1
    apply Complex.ext
    · exact_mod_cast (show (k.re:ℂ)=0 by simpa [e0] using e1)
    · simpa using e0
  · apply hb
    funext i
    have e := congrArg (fun P : Polynomial ℂ => P.coeff i) hq
    simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj] using e

/-- Uniform division estimate for multiplication by a nonzero linear form, using `d+2`
distinct sample slopes. The unit spheres are compact in these finite-dimensional spaces. -/
private theorem grid_bound (d : ℕ) :
    ∃ C > (0:ℝ), ∀ (k : ℂ) (b : Coefs d), ‖k‖*‖b‖ ≤ C*‖gridMap d k b‖ := by
  classical
  let K := Metric.sphere (0:ℂ) 1 ×ˢ Metric.sphere (0:Coefs d) 1
  have oneB : ‖(1:Coefs d)‖=1 := norm_one
  have non : K.Nonempty := ⟨(1,1),by simp [K,oneB]⟩
  have compact : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hcont : Continuous (fun x : ℂ × Coefs d => ‖gridMap d x.1 x.2‖) := by
    unfold gridMap evalAtSlope
    fun_prop
  obtain ⟨⟨k₀,b₀⟩,hmem,hmin⟩ := compact.exists_isMinOn non hcont.continuousOn
  obtain ⟨h₁,h₂⟩ := hmem
  have n₁ : ‖k₀‖=1 := by simpa [Metric.mem_sphere] using h₁
  have n₂ : ‖b₀‖=1 := by simpa [Metric.mem_sphere] using h₂
  have pos : 0 < ‖gridMap d k₀ b₀‖ := norm_pos_iff.mpr (grid_nonzero d (norm_ne_zero_iff.mp (n₁.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (n₂.trans_ne one_ne_zero)))
  refine ⟨‖gridMap d k₀ b₀‖⁻¹, inv_pos.mpr pos, fun k b => ?_⟩
  by_cases hk : k = 0
  · subst k; simp; positivity
  by_cases hb : b = 0
  · subst b; simp; positivity
  have nk := norm_pos_iff.mpr hk
  have nb := norm_pos_iff.mpr hb
  have normal : ((‖k‖⁻¹ : ℝ) • k, (‖b‖⁻¹ : ℝ) • b) ∈ K := by
    simp [K,norm_smul,nk.ne',nb.ne']
  have scale (a s : ℝ) : gridMap d (a • k) (s • b) = (a*s) • gridMap d k b := by
    funext i
    change _ = (a*s) • gridMap d k b i
    simp [gridMap,evalAtSlope,Finset.mul_sum]
    ring_nf
  have h := hmin normal
  change ‖gridMap d k₀ b₀‖ ≤ ‖gridMap d _ _‖ at h
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos (inv_pos.mpr nk) (inv_pos.mpr nb))] at h
  field_simp [nk.ne',nb.ne',pos.ne'] at h ⊢
  linarith


private def hexModes : Fin 6 → ℂ := ![1, omegaHex, omegaHex^2,⟨0,Real.sqrt 3⟩,1+omegaHex,omegaHex-2]

private theorem hex_freq_gap {k : ℂ} (hk : GammaHex.dualMem k) (hn : k ≠ 0) : 1 ≤ ‖k‖ := by
  obtain ⟨a,b,rfl⟩ := (sec2_1_lattice_duality_hex_sq_proved.1 k).mp hk
  let w : ℂ := a + (b:ℂ)*omegaHex
  have e : ‖w‖^2 = (a:ℝ)^2 + a*b + b^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [w,omegaHex, Complex.mul_re,Complex.mul_im]
    nlinarith only [show (Real.sqrt 3)^2=3 from Real.sq_sqrt (by norm_num),
      congrArg (fun x : ℝ => x*(b:ℝ)^2) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))]
  have positive : 0 < (a:ℝ)^2+a*b+b^2 := e ▸ sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hw : (0:ℤ) < a^2+a*b+b^2 := by exact_mod_cast positive
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change 1^2 ≤ ‖w‖^2
  rw [one_pow,e]
  exact_mod_cast (show (1:ℤ)≤a^2+a*b+b^2 from hw)

private theorem hex_modes_mem (i : Fin 6) : GammaHex.dualMem (hexModes i) ∧ hexModes i ≠ 0 := by
  have h := sec2_1_lattice_duality_hex_sq_proved.1
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hp : 0<Real.sqrt 3 := by positivity
  let m : Fin 6 → ℤ := ![1,0,-1,-1,1,-2]
  let n : Fin 6 → ℤ := ![0,1,1,2,1,1]
  constructor
  · apply (h _).mpr
    refine ⟨m i,n i,?_⟩
    fin_cases i <;> apply Complex.ext <;> norm_num [m,n,hexModes,omegaHex,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [hs]
  · intro eq
    have r := congrArg Complex.re eq
    have s := congrArg Complex.im eq
    fin_cases i
    all_goals norm_num [hexModes,omegaHex,pow_two,Complex.mul_re,Complex.mul_im] at r
    all_goals norm_num [hexModes,omegaHex,pow_two,Complex.mul_re,Complex.mul_im] at s
    all_goals nlinarith


private def monVal (d : ℕ) (p : ℂ) (j : Fin (d+1)) : ℝ := p.re^(j:ℕ)*p.im^(d-j)
private def monDX (d : ℕ) (p : ℂ) (j : Fin (d+1)) : ℝ := ((j:ℕ):ℝ)*p.re^((j:ℕ)-1)*p.im^(d-j)
private def monDY (d : ℕ) (p : ℂ) (j : Fin (d+1)) : ℝ := ((d-j:ℕ):ℝ)*p.re^(j:ℕ)*p.im^(d-j-1)

private def rationalAngular (d : ℕ) (b : Fin (d+1) → ℝ) (i : Fin 6) : ℝ :=
  let x := (![0,-1/2,-1/2,-1,-1/2,-1/2] : Fin 6 → ℝ) i
  let y := (![1,1/2,-1/2,0,3/2,-3/2] : Fin 6 → ℝ) i
  ∑ j, b j * (y*monDX d ⟨x,y⟩ j - 3*x*monDY d ⟨x,y⟩ j)

private theorem rationalAngular_injective {d : ℕ} (hd : d=3 ∨ d=4 ∨ d=5)
    (b : Fin (d+1) → ℝ) (hz : ∀ i, rationalAngular d b i = 0) (h4 : d=4 → b (Fin.last d)=0) :
    b=0 := by
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
  have h4' := hz 4; have h5 := hz 5
  rcases hd with rfl|rfl|rfl
  all_goals
    norm_num [rationalAngular,monDX,monDY,Fin.sum_univ_succ] at h0 h1 h2 h3 h4' h5 h4
    funext j
    fin_cases j <;> norm_num at * <;> linarith

private def angularData (d : ℕ) (b : Fin (d+1) → ℝ) (i : Fin 7) : ℝ :=
  Fin.cases (if d=4 then b (Fin.last d) else 0) (rationalAngular d b) i

private theorem angular_bound {d : ℕ} (hd : d=3 ∨ d=4 ∨ d=5) :
    ∃ C > (0:ℝ), ∀ b, ‖b‖ ≤ C*‖angularData d b‖ := by
  let T : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := {
    toFun := angularData d
    map_add' := by intro x y; funext i; cases i using Fin.cases <;> by_cases hh : d=4 <;>
      simp [angularData,rationalAngular,add_mul,Finset.sum_add_distrib,hh]
    map_smul' := by intro a x; funext i; cases i using Fin.cases <;> by_cases hh : d=4 <;>
      simp [angularData,rationalAngular,smul_eq_mul,mul_assoc,Finset.mul_sum,hh] }
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    apply rationalAngular_injective hd b
    · intro i; exact congrFun hb i.succ
    · intro e; simpa [T,angularData,e] using congrFun hb 0
  obtain ⟨C,hC,h⟩ := T.injective_iff_antilipschitz.mp inj
  refine ⟨C,by exact_mod_cast hC, fun b => ?_⟩
  have h' := h.le_mul_dist b 0
  rw [dist_zero_right,T.map_zero,dist_zero_right] at h'
  exact h'

private theorem angular_scaled (d : ℕ) (b : Fin (d+1) → ℝ) (i : Fin 6) :
    rationalAngular d (fun j => (Real.sqrt 3)^(j:ℕ)*b j) i =
      Real.sqrt 3 * ∑ j, b j*((hexModes i).re*monDX d (Complex.I*hexModes i) j +
        (hexModes i).im*monDY d (Complex.I*hexModes i) j) := by
  let X : Fin 6 → ℝ := ![0,-1/2,-1/2,-1,-1/2,-1/2]
  let Y : Fin 6 → ℝ := ![1,1/2,-1/2,0,3/2,-3/2]
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hx : (hexModes i).im = -Real.sqrt 3*X i := by
    fin_cases i <;> norm_num [X,hexModes,omegaHex,pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  have hy : (hexModes i).re = Y i := by
    fin_cases i <;> norm_num [Y,hexModes,omegaHex,pow_two,Complex.mul_re,Complex.mul_im]
    nlinarith
  unfold rationalAngular
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  change (Real.sqrt 3)^(j:ℕ)*b j*(Y i*monDX d ⟨X i,Y i⟩ j-3*X i*monDY d ⟨X i,Y i⟩ j) = _
  simp only [monDX,monDY,Complex.I_mul_re,Complex.I_mul_im,hx,hy]
  obtain ⟨j,hj⟩ := j
  cases j with
  | zero => simp; ring_nf; rw [hs]
  | succ j =>
    simp only [Nat.add_one_sub_one,pow_succ]
    linear_combination ((Real.sqrt 3)^j*Real.sqrt 3*b ⟨j+1,hj⟩*↑(d-(j+1))*
      (X i)^j*(X i)^2*(Y i)^(d-(j+1)-1))*hs


private def weightX (d : ℕ) (p : ℂ) (j : Fin (d+1)) : ℝ :=
  p.re * monVal d p j - (p.re^2+p.im^2)/2 * monDX d p j
private def weightY (d : ℕ) (p : ℂ) (j : Fin (d+1)) : ℝ :=
  p.im * monVal d p j - (p.re^2+p.im^2)/2 * monDY d p j

private def reaction {d : ℕ} (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ) (p z : ℂ) : ℝ :=
  partialX Λ z * (∑ j, weightX d p j * f j z) + partialY Λ z * ∑ j, weightY d p j * f j z

private def fieldEnergy {d : ℕ} (Γ : Lattice2D) (f : Fin (d+1) → ℂ → ℝ) :=
  ∑ j, energy Γ (fun z => (f j z : ℂ))

private def rowWeight (d : ℕ) (p : ℂ) := ∑ j : Fin (d+1), (|weightX d p j|+|weightY d p j|)

private theorem weight_pos (d : ℕ) (p : ℂ) : 0 ≤ rowWeight d p :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem reaction_bound {d : ℕ} {a : ℝ} (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ)
    (h : ∀ z, Real.sqrt ((partialX Λ z)^2 + (partialY Λ z)^2) ≤ a) (p z : ℂ) :
    |reaction Λ f p z| ≤ a*rowWeight d p*(∑ j, |f j z|) := by
  have hx : |partialX Λ z| ≤ a := (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (partialY Λ z)])).trans (h z)
  have hy : |partialY Λ z| ≤ a := (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg (partialX Λ z)])).trans (h z)
  let M := ∑ j, |f j z|
  have hM (j) : |f j z| ≤ M := Finset.single_le_sum (f := fun i => |f i z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hr (w : Fin (d+1) → ℝ) : |∑ j, w j*f j z| ≤ (∑ j, |w j|)*M := by
    calc _ ≤ ∑ j, |w j*f j z| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ j, |w j| *M := Finset.sum_le_sum (fun i _ => by rw [abs_mul]; gcongr; exact hM i)
         _ = _ := by rw [Finset.sum_mul]
  unfold reaction
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ a*((∑ j, |weightX d p j|)*M)+a*((∑ j, |weightY d p j|)*M) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hx (hr _) (abs_nonneg _) (le_trans (abs_nonneg _) hx))
        (mul_le_mul hy (hr _) (abs_nonneg _) (le_trans (abs_nonneg _) hy))
    _ = _ := by simp only [rowWeight, Finset.sum_add_distrib,M]; ring

private theorem reaction_cont {d : ℕ} {Λ : ℂ → ℝ} {f : Fin (d+1) → ℂ → ℝ}
    (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, Continuous (f j)) (p : ℂ) : Continuous (reaction Λ f p) :=
  ((continuous_dir hL 1).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hf j))).add
    ((continuous_dir hL Complex.I).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)))

private theorem reaction_period {d : ℕ} (Γ : Lattice2D) {Λ : ℂ → ℝ} {f : Fin (d+1) → ℂ → ℝ}
    (hL : IsLatticePeriodic Γ Λ) (hf : ∀ j, IsLatticePeriodic Γ (f j)) (p : ℂ) :
    IsLatticePeriodic Γ (reaction Λ f p) := by
  intro z m n
  simp only [reaction, partialX, partialY,periodic_deriv Γ Λ hL 1 z m n,
    periodic_deriv Γ Λ hL Complex.I z m n,hf _ z m n]

private theorem reaction_energy {d : ℕ} {a : ℝ} (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (f : Fin (d+1) → ℂ → ℝ) (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, Continuous (f j)) (ha : 0 ≤ a)
    (hg : ∀ z, Real.sqrt ((partialX Λ z)^2 + (partialY Λ z)^2) ≤ a) (p : ℂ) :
    energy Γ (fun z => (reaction Λ f p z : ℂ)) ≤ (a * rowWeight d p)^2*(d+1)*fieldEnergy Γ f := by
  have h (z) : |reaction Λ f p z|^2 ≤ (a*rowWeight d p)^2*(d+1)*(∑ j, |f j z|^2) := by
    have hM := reaction_bound Λ f hg p z
    calc _ ≤ _ := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg ha (weight_pos d p)) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).mpr hM
         _ ≤ _ := by
          rw [mul_pow,mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |f j z|))
  unfold fieldEnergy energy torusMean
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [← integral_finsetSum (μ := volume.restrict cell) Finset.univ (f := fun j t => |f j (Γ.coordMap t)|^2) (fun j _ => cell_integrable Γ (f := fun z => |f j z|^2) ((hf j).abs.pow 2)), ← integral_const_mul]
  exact integral_mono (cell_integrable Γ ((reaction_cont hL hf p).abs.pow 2))
    (cell_integrable Γ (continuous_const.mul (continuous_finsetSum _ fun j _ => (hf j).abs.pow 2))) (fun t => h _)


private theorem transport_identity {d : ℕ} (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, ContDiff ℝ 1 (f j)) (hpos : ∀ z, 0 < Λ z)
    (hi : IsFirstIntegral Λ (evalHomogMom d f)) (p z : ℂ) :
    fderiv ℝ (fun z => Λ z * evalHomogMom d f (z,p)) z p = reaction Λ f p z := by
  let F := evalHomogMom d f
  let A := fun w => F (w,p)
  let X := ∑ j, f j z*monDX d p j
  let Y := ∑ j, f j z*monDY d p j
  have hF := evalHomog_smooth f hf
  have hd : HasFDerivAt F (fderiv ℝ F (z,p)) (z,p) := (hF.differentiable (by norm_num) _).hasFDerivAt
  have dA := hd.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z p)
  have dx (u : ℂ) : fderiv ℝ F (z,p) (u,0) = fderiv ℝ A z u :=
    congrArg (fun T : ℂ →L[ℝ] ℝ => T u) dA.fderiv.symm
  have dpX : fderiv ℝ F (z,p) (0,1)=X := by
    rw [show F = evalHomogMom d f from rfl,evalHomog_D f hf]
    simp only [X,monDX,map_zero,zero_mul,zero_add,mul_zero,mul_one,Complex.one_re,Complex.one_im,add_zero]
  have dpY : fderiv ℝ F (z,p) (0,Complex.I)=Y := by
    rw [show F = evalHomogMom d f from rfl,evalHomog_D f hf]
    simp only [Y,monDY,map_zero,zero_mul,zero_add,mul_zero,mul_one,Complex.I_re,Complex.I_im]
  have ht := scaled_poisson Λ F z p hL (hpos z).ne' hF
  rw [hi,mul_zero,dx,dx,dpX,dpY] at ht
  have hμ : HasFDerivAt A _ z := dA
  have hu : fderiv ℝ (fun w => Λ w * A w) z p =
      Λ z * fderiv ℝ A z p + A z * fderiv ℝ Λ z p :=
    congrArg (fun T : ℂ →L[ℝ] ℝ => T p)
      (((hL.differentiable (by norm_num) z).hasFDerivAt.mul hμ.differentiableAt.hasFDerivAt).fderiv)
  rw [hu,CLM_parts (fderiv ℝ A z),CLM_parts (fderiv ℝ Λ z)]
  have hr : reaction Λ f p z =
      (p.re*partialX Λ z+p.im*partialY Λ z)*A z -
      (p.re^2+p.im^2)/2*(partialX Λ z*X+partialY Λ z*Y) := by
    change partialX Λ z*(∑ j, weightX d p j*f j z) + partialY Λ z*(∑ j, weightY d p j*f j z) = _
    have hx : (∑ j, weightX d p j*f j z) = p.re*A z - (p.re^2+p.im^2)/2*X := by
      simp only [A,F,evalHomogMom,X,weightX,monVal,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hy : (∑ j, weightY d p j*f j z) = p.im*A z - (p.re^2+p.im^2)/2*Y := by
      simp only [A,F,evalHomogMom,Y,weightY,monVal,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hx,hy]; ring
  rw [hr]
  unfold partialX partialY at *
  simp only [smul_eq_mul]
  linear_combination -ht

private theorem coeff_row {d : ℕ} (Γ : Lattice2D) (k : ℂ) (a : Fin (d+1) → ℝ)
    (b : Fin (d+1) → ℂ → ℝ) (hb : ∀ j, Continuous (b j)) :
    torusFourierCoeffR Γ (fun z => ∑ j, a j * b j z) k =
      ∑ j, (a j:ℂ)*torusFourierCoeffR Γ (b j) k := by
  unfold torusFourierCoeffR torusFourierCoeff
  simp_rw [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_left_comm _ (a _:ℂ)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro j _
    exact cell_integrable Γ (continuous_const.mul ((phase_diff k).continuous.mul
      (Complex.continuous_ofReal.comp (hb j))))

private theorem transport_mode {d : ℕ} (Γ : Lattice2D) (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, ContDiff ℝ 1 (f j)) (hpos : ∀ z, 0 < Λ z)
    (lp : IsLatticePeriodic Γ Λ) (fp : ∀ j, IsLatticePeriodic Γ (f j))
    (hi : IsFirstIntegral Λ (evalHomogMom d f)) (p : ℂ) {k : ℂ} (hk : Γ.dualMem k) :
    Complex.I * (rInner k p : ℂ) *
      (∑ j, (monVal d p j : ℂ) * torusFourierCoeffR Γ (fun z => Λ z*f j z) k) =
      torusFourierCoeffR Γ (reaction Λ f p) k := by
  let A := fun z => Λ z * evalHomogMom d f (z,p)
  have ha : ContDiff ℝ 1 A := hL.mul ((evalHomog_smooth f hf).comp (contDiff_id.prodMk contDiff_const))
  have hp : IsLatticePeriodic Γ A := by intro z m n; simp only [A,evalHomogMom,lp z m n,fp _ z m n]
  have h := coeff_D_real Γ hk A ha hp p
  rw [funext (transport_identity Λ f hL hf hpos hi p)] at h
  have he : A = fun z => ∑ j, monVal d p j*(Λ z*f j z) := by
    funext z; simp only [A,evalHomogMom,Finset.mul_sum,monVal]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [he,coeff_row Γ k (monVal d p) (fun j z => Λ z*f j z) (fun j => hL.continuous.mul (hf j).continuous)] at h
  exact h.symm


private theorem norm_vec_sq_le_sum {ι : Type} [Fintype ι] (u : ι → ℂ) :
    ‖u‖^2 ≤ ∑ i, ‖u i‖^2 := by
  have hn : 0 ≤ ∑ i, ‖u i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖u‖ ≤ Real.sqrt (∑ i, ‖u i‖^2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  simpa [Real.sq_sqrt hn] using (sq_le_sq₀ (norm_nonneg u) (Real.sqrt_nonneg _)).mpr h

private theorem energy_sub_le (Γ : Lattice2D) (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    energy Γ (fun z => f z-g z) ≤ 2 * (energy Γ f + energy Γ g) := by
  unfold energy
  rw [← mean_add Γ (f := fun z => ‖f z‖^2) (g := fun z => ‖g z‖^2) (hf.norm.pow 2) (hg.norm.pow 2)]
  unfold torusMean
  rw [← integral_const_mul]
  refine integral_mono (cell_integrable Γ ((hf.sub hg).norm.pow 2)) (cell_integrable Γ
    (continuous_const.mul ((hf.norm.pow 2).add (hg.norm.pow 2)))) (fun t => ?_)
  have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_sub_le (f (Γ.coordMap t)) (g (Γ.coordMap t)))
  nlinarith [sq_nonneg (‖f (Γ.coordMap t)‖-‖g (Γ.coordMap t)‖)]

private theorem energy_osc_le (Γ : Lattice2D) (f : ℂ → ℂ) (hf : Continuous f) (hp : IsLatticePeriodic Γ f) :
    energy Γ (oscillation Γ f) ≤ energy Γ f := by
  have h := energy_le_of_modes Γ (f := oscillation Γ f) (hf.sub continuous_const) hf (isPeriodic_osc Γ f hp) hp zero_le_one
    (fun k hk => by rw [oscill_coeff Γ hf hk]; split_ifs <;> simp)
  simpa using h

private theorem grid_reaction_energy {d : ℕ} (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, ContDiff ℝ 1 (f j)) (hpos : ∀ z, 0 < Λ z)
    (lp : IsLatticePeriodic GammaHex Λ) (fp : ∀ j, IsLatticePeriodic GammaHex (f j))
    (hi : IsFirstIntegral Λ (evalHomogMom d f)) {K : ℝ} (hK : 0 ≤ K)
    (grid : ∀ (k : ℂ) (b : Coefs d), ‖k‖*‖b‖ ≤ K*‖gridMap d k b‖)
    (j : Fin (d+1)) :
    let A := fun z => ((Λ z*f j z : ℝ):ℂ)
    energy GammaHex (oscillation GammaHex A) ≤ K^2 * ∑ i : Fin (d+2),
      energy GammaHex (fun z => (reaction Λ f ⟨(i:ℝ),1⟩ z:ℂ)) := by
  let A := fun i z => ((Λ z*f i z : ℝ):ℂ)
  let R := fun i : Fin (d+2) => fun z => (reaction Λ f ⟨(i:ℝ),1⟩ z:ℂ)
  have ac (i) : Continuous (A i) := Complex.continuous_ofReal.comp (hL.continuous.mul (hf i).continuous)
  have ap (i) : IsLatticePeriodic GammaHex (A i) := by
    intro z m n; simp only [A,lp z m n,fp _ z m n]
  have rc (i) : Continuous (R i) := Complex.continuous_ofReal.comp (reaction_cont hL (fun i => (hf i).continuous) _)
  have rp (i) : IsLatticePeriodic GammaHex (R i) := fun z m n => congrArg Complex.ofReal
    (reaction_period GammaHex lp fp _ z m n)
  have spec (k : ℂ) (hk : GammaHex.dualMem k) (hn : k ≠ 0) :
      ‖torusFourierCoeff GammaHex (A j) k‖^2 ≤ K^2 * ∑ i, ‖torusFourierCoeff GammaHex (R i) k‖^2 := by
    let b : Coefs d := fun l => torusFourierCoeff GammaHex (A l) k
    have ht (i : Fin (d+2)) : Complex.I * gridMap d k b i = torusFourierCoeff GammaHex (R i) k := by
      have h := transport_mode GammaHex Λ f hL hf hpos lp fp hi ⟨(i:ℝ),1⟩ hk
      simpa [gridMap,evalAtSlope,rInner,Lattice2D.rInner,monVal,b,A,R,torusFourierCoeffR,mul_comm,
        mul_assoc,mul_left_comm] using h
    have en (i : Fin (d+2)) : ‖gridMap d k b i‖ = ‖torusFourierCoeff GammaHex (R i) k‖ := by
      simpa [norm_mul] using congrArg norm (ht i)
    have hs : ‖b j‖ ≤ K*‖gridMap d k b‖ :=
      (norm_le_pi_norm b j).trans ((le_mul_of_one_le_left (norm_nonneg _) (hex_freq_gap hk hn)).trans (grid k b))
    calc ‖b j‖^2 ≤ (K*‖gridMap d k b‖)^2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr hs
         _ ≤ _ := by rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
                     simpa [en] using norm_vec_sq_le_sum (gridMap d k b)
  have hs := hasSum_sum (s := Finset.univ) (fun i _ => parseval GammaHex (R i) (rc i) (rp i))
  apply hasSum_le _ (parseval GammaHex (oscillation GammaHex (A j))
    ((ac j).sub continuous_const) (isPeriodic_osc GammaHex _ (ap j))) (hs.mul_left (K^2))
  intro n
  rw [oscill_coeff GammaHex (ac j) (freq_dual GammaHex n)]
  split_ifs with hn
  · simp only [norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg K) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact spec _ (freq_dual GammaHex n) hn


private def centeredField {d : ℕ} (f : Fin (d+1) → ℂ → ℝ) (j : Fin (d+1)) (z : ℂ) :=
  f j z - torusMean GammaHex (f j)

private theorem mean_cast (Γ : Lattice2D) (f : ℂ → ℝ) (hf : Continuous f) :
    torusMean Γ (fun z => (f z:ℂ)) = ((torusMean Γ f:ℝ):ℂ) :=
  Complex.ofRealCLM.integral_comp_comm (cell_integrable Γ hf)

private theorem mean_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Lattice2D) {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) :
    torusMean Γ (fun z => f z-g z) = torusMean Γ f - torusMean Γ g :=
  integral_sub (cell_integrable Γ hf) (cell_integrable Γ hg)

private theorem oscillation_bound (d : ℕ) :
    ∃ K > (0:ℝ), ∀ (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ),
    ContDiff ℝ 1 Λ → (∀ j, ContDiff ℝ 1 (f j)) → (∀ z, 0 < Λ z) →
    IsLatticePeriodic GammaHex Λ → (∀ j, IsLatticePeriodic GammaHex (f j)) →
    IsFirstIntegral Λ (evalHomogMom d f) →
    ∀ a : ℝ, 0 ≤ a → (∀ z, |Λ z-1| ≤ a) →
    (∀ z, Real.sqrt ((partialX Λ z)^2+(partialY Λ z)^2) ≤ a) →
    fieldEnergy GammaHex (centeredField f) ≤ K*a^2*fieldEnergy GammaHex f := by
  obtain ⟨B,hB,hgrid⟩ := grid_bound d
  let N : ℝ := d+1
  let J : ℝ := d+2
  let p := fun i : Fin (d+2) => (⟨(i:ℝ),1⟩ : ℂ)
  let w := 1 + ∑ i, rowWeight d (p i)
  have hw (i) : rowWeight d (p i) ≤ w := by
    have h := Finset.single_le_sum (fun j _ => weight_pos d (p j)) (Finset.mem_univ i)
    dsimp [w]; linarith
  have hwpos : 0<w := by dsimp [w]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => weight_pos d (p i))]
  let K := N*2*(B^2*J*w^2*N+1)
  refine ⟨K,by dsimp [K,N,J]; positivity,?_⟩
  intro Λ f hL hf hp lp fp hi a ha hδ hgrad
  let S := fieldEnergy GammaHex f
  have Spos : 0 ≤ S := Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _))
  have eS (j : Fin (d+1)) : energy GammaHex (fun z => (f j z:ℂ)) ≤ S :=
    Finset.single_le_sum (f := fun l => energy GammaHex (fun z => (f l z:ℂ))) (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
  have est (j : Fin (d+1)) :
      energy GammaHex (fun z => (centeredField f j z:ℂ)) ≤
        2*(B^2*J*w^2*N+1)*a^2*S := by
    let A := fun z => ((Λ z*f j z:ℝ):ℂ)
    let G := fun z => ((Λ z-1:ℝ):ℂ)*(f j z:ℂ)
    let F := fun z => (f j z:ℂ)
    have ca : Continuous A := Complex.continuous_ofReal.comp (hL.continuous.mul (hf j).continuous)
    have cf : Continuous F := Complex.continuous_ofReal.comp (hf j).continuous
    have cg : Continuous G := (Complex.continuous_ofReal.comp (hL.continuous.sub continuous_const)).mul cf
    have pg : IsLatticePeriodic GammaHex G := by intro z m n; simp only [G,lp z m n,fp j z m n]
    have er (i : Fin (d+2)) : energy GammaHex (fun z => (reaction Λ f (p i) z:ℂ)) ≤
        (a*w)^2*N*S := by
      apply (reaction_energy GammaHex Λ f hL (fun j => (hf j).continuous) ha hgrad (p i)).trans
      change (a * rowWeight d (p i))^2 * N * S ≤ _
      have hN : 0 ≤ N := by dsimp [N]; positivity
      gcongr <;> first | exact hw i | exact mul_nonneg ha (weight_pos d (p i))
    have eg := grid_reaction_energy Λ f hL hf hp lp fp hi hB.le hgrid j
    have eA : energy GammaHex (oscillation GammaHex A) ≤ B^2*J*w^2*N*a^2*S := calc
      _ ≤ _ := eg
      _ ≤ B^2*(∑ _i : Fin (d+2), (a*w)^2*N*S) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => er i)) (sq_nonneg _)
      _ = _ := by simp [J]; ring
    have eG : energy GammaHex (oscillation GammaHex G) ≤ a^2*S := calc
      _ ≤ energy GammaHex G := energy_osc_le GammaHex G cg pg
      _ ≤ a^2*energy GammaHex F := energy_le_of_pointwise GammaHex cg cf ha (fun z => by
        change ‖((Λ z-1:ℝ):ℂ)*(f j z:ℂ)‖ ≤ _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hδ z) (norm_nonneg _))
      _ ≤ a^2*S := mul_le_mul_of_nonneg_left (eS j) (sq_nonneg _)
    have eq : F = fun z => A z-G z := by funext z; simp [F,A,G]; ring
    have cent : (fun z => (centeredField f j z:ℂ)) =
        fun z => oscillation GammaHex A z - oscillation GammaHex G z := by
      funext z
      unfold centeredField oscillation
      rw [Complex.ofReal_sub,← mean_cast GammaHex (f j) (hf j).continuous]
      change F z - torusMean GammaHex F = _
      rw [eq,mean_sub GammaHex ca cg]; ring
    rw [cent]
    apply (energy_sub_le GammaHex (oscillation GammaHex A) (oscillation GammaHex G) (ca.sub continuous_const) (cg.sub continuous_const)).trans
    linarith only [eA,eG]
  change (∑ j, energy GammaHex (fun z => (centeredField f j z:ℂ))) ≤ _
  calc _ ≤ _ := Finset.sum_le_sum (fun j _ => est j)
       _ = _ := by simp [K,N,S]; ring


private theorem mean_angular_mode {d : ℕ} (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, ContDiff ℝ 1 (f j)) (hpos : ∀ z, 0 < Λ z)
    (lp : IsLatticePeriodic GammaHex Λ) (fp : ∀ j, IsLatticePeriodic GammaHex (f j))
    (hi : IsFirstIntegral Λ (evalHomogMom d f)) {k : ℂ} (hk : GammaHex.dualMem k) (hn : k ≠ 0)
    {s : ℝ} (_hs : 0 ≤ s) (hm : s ≤ ‖torusFourierCoeffR GammaHex Λ k‖) :
    let p := Complex.I*k
    let m := fun j => torusMean GammaHex (f j)
    |∑ j, m j*(k.re*monDX d p j + k.im*monDY d p j)| * s ≤
      2 * ‖torusFourierCoeffR GammaHex (reaction Λ (centeredField f) p) k‖ := by
  let p := Complex.I*k
  let m := fun j => torusMean GammaHex (f j)
  let U := centeredField f
  let R := reaction Λ U p
  let A := ∑ j, weightX d p j*m j
  let B := ∑ j, weightY d p j*m j
  let V := ∑ j, m j*(k.re*monDX d p j+k.im*monDY d p j)
  have perp : rInner k p = 0 := by simp [rInner,Lattice2D.rInner,p]; ring
  have eq := transport_mode GammaHex Λ f hL hf hpos lp fp hi p hk
  rw [perp] at eq
  simp only [Complex.ofReal_zero,mul_zero,zero_mul] at eq
  have he : reaction Λ f p = fun z => R z + (A*partialX Λ z+B*partialY Λ z) := by
    funext z
    simp only [R,U,centeredField,reaction,A,B,m,mul_sub,Finset.sum_sub_distrib]
    ring
  have hform : k.re*A + k.im*B = -(‖k‖^2/2)*V := by
    have hsq : p.re^2+p.im^2=‖k‖^2 := by simp [p,Complex.sq_norm,Complex.normSq_apply]; ring
    dsimp [A,B,V]
    simp only [weightX,weightY,hsq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    change k.re*p.re+k.im*p.im=0 at perp
    linear_combination (monVal d p j*m j)*perp
  have hcU (j) : Continuous (U j) := (hf j).continuous.sub continuous_const
  have spec := congrArg (fun g => torusFourierCoeffR GammaHex g k) he
  change torusFourierCoeffR GammaHex (reaction Λ f p) k =
    torusFourierCoeff GammaHex (fun z => ((R z + (A*partialX Λ z+B*partialY Λ z):ℝ):ℂ)) k at spec
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at spec
  let DX := fun z => ((partialX Λ z : ℝ):ℂ)
  let DY := fun z => ((partialY Λ z : ℝ):ℂ)
  have cx : Continuous DX := Complex.continuous_ofReal.comp (continuous_dir hL 1)
  have cy : Continuous DY := Complex.continuous_ofReal.comp (continuous_dir hL Complex.I)
  have cr := Complex.continuous_ofReal.comp (reaction_cont hL hcU p)
  rw [coeff_add GammaHex k (f := fun z => (R z:ℂ)) (g := fun z => (A:ℂ)*DX z + (B:ℂ)*DY z)
      cr ((continuous_const.mul cx).add (continuous_const.mul cy)),
      coeff_add GammaHex k (f := fun z => (A:ℂ)*DX z) (g := fun z => (B:ℂ)*DY z)
        (continuous_const.mul cx) (continuous_const.mul cy),coeff_cmul,coeff_cmul] at spec
  have ex := coeff_D_real GammaHex hk Λ hL lp 1
  have ey := coeff_D_real GammaHex hk Λ hL lp Complex.I
  change torusFourierCoeff GammaHex DX k = _ at ex
  change torusFourierCoeff GammaHex DY k = _ at ey
  rw [ex,ey,← eq] at spec
  simp only [show rInner k 1 = k.re by simp [rInner,Lattice2D.rInner],
    show rInner k Complex.I = k.im by simp [rInner,Lattice2D.rInner]] at spec
  have id : torusFourierCoeffR GammaHex R k =
      Complex.I*((‖k‖^2/2*V:ℝ):ℂ)*torusFourierCoeffR GammaHex Λ k := by
    have hc := congrArg Complex.ofReal hform
    push_cast at hc ⊢
    change 0 = torusFourierCoeffR GammaHex R k + _ at spec
    linear_combination -spec - Complex.I * torusFourierCoeffR GammaHex Λ k * hc
  have hnrm := congrArg norm id
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖k‖^2/2)] at hnrm
  have hhalf : 1 ≤ ‖k‖^2 := by nlinarith [hex_freq_gap hk hn,sq_nonneg (‖k‖-1)]
  change |V| * s ≤ 2 * ‖torusFourierCoeffR GammaHex R k‖
  calc _ ≤ |V| * ‖torusFourierCoeffR GammaHex Λ k‖ := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
       _ ≤ _ := by nlinarith only [hnrm,mul_le_mul_of_nonneg_right hhalf
                         (mul_nonneg (abs_nonneg V) (norm_nonneg (torusFourierCoeffR GammaHex Λ k)))]


private theorem amplitude_bound {d : ℕ} (hd : d=3 ∨ d=4 ∨ d=5) {C b : ℝ} (hC : 0<C) (hb : 0<b) :
    ∃ K > (0:ℝ), ∀ (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ),
    ContDiff ℝ 1 Λ → (∀ j, ContDiff ℝ 1 (f j)) → (∀ z, 0 < Λ z) →
    IsLatticePeriodic GammaHex Λ → (∀ j, IsLatticePeriodic GammaHex (f j)) →
    IsFirstIntegral Λ (evalHomogMom d f) → (d=4 → torusMean GammaHex (f (Fin.last d))=0) →
    ∀ ε > (0:ℝ), (∀ z, Real.sqrt ((partialX Λ z)^2+(partialY Λ z)^2) ≤ C*ε) →
    (∀ i, b*ε ≤ ‖torusFourierCoeffR GammaHex Λ (hexModes i)‖) →
    fieldEnergy GammaHex f ≤ K*fieldEnergy GammaHex (centeredField f) := by
  obtain ⟨B,hB,hang⟩ := angular_bound hd
  let N : ℝ := d+1
  let P := fun i => Complex.I*hexModes i
  let w := 1+∑ i, rowWeight d (P i)
  have hw i : rowWeight d (P i) ≤ w := by
    have h := Finset.single_le_sum (fun j _ => weight_pos d (P j)) (Finset.mem_univ i)
    dsimp [w]; linarith
  have hwp : 0 < w := by dsimp [w]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => weight_pos d (P i))]
  let M := 2*Real.sqrt 3*C*w/b
  let K := 2*(1+N^2*(B*M)^2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro Λ f hL hf hp lp fp hi radial ε he hgrad modes
  let m := fun j => torusMean GammaHex (f j)
  let U := centeredField f
  let O := fieldEnergy GammaHex U
  let t := Real.sqrt (N*O)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hO : 0 ≤ O := Finset.sum_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg _)
  have ht : t^2 = N*O := Real.sq_sqrt (mul_nonneg hN hO)
  have htpos : 0 ≤ t := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have center_c (j) : Continuous (U j) := (hf j).continuous.sub continuous_const
  have center_p (j) : IsLatticePeriodic GammaHex (U j) := fun z m n => congrArg
    (fun a => a - torusMean GammaHex (f j)) (fp j z m n)
  let v := fun j : Fin (d+1) => Real.sqrt 3^(j:ℕ)*m j
  have test (i : Fin 6) : |rationalAngular d v i| ≤ M*t := by
    obtain ⟨kd,kn⟩ := hex_modes_mem i
    let p := P i
    let R := reaction Λ U p
    have rc := reaction_cont hL center_c p
    have rp := reaction_period GammaHex lp center_p p
    have hc := coeff_sq_le GammaHex (fun z => (R z : ℂ)) (Complex.continuous_ofReal.comp rc)
      (fun z m n => congrArg Complex.ofReal (rp z m n)) kd
    have er := reaction_energy GammaHex Λ U hL center_c (mul_pos hC he).le hgrad p
    have upper : ‖torusFourierCoeffR GammaHex R (hexModes i)‖ ≤ C*ε*w*t := by
      apply le_of_sq_le_sq _ (by positivity)
      calc
        _ ≤ _ := hc
        _ ≤ _ := er
        _ ≤ (C*ε*w)^2*(N*O) := by
          rw [← mul_assoc]; gcongr <;> first | exact hw i | exact mul_nonneg (mul_nonneg hC.le he.le) (weight_pos d p)
        _ = _ := by rw [← ht]; ring
    have low := mean_angular_mode Λ f hL hf hp lp fp hi kd kn (mul_pos hb he).le (modes i)
    let V := ∑ j, m j*((hexModes i).re*monDX d p j + (hexModes i).im*monDY d p j)
    change |V| * (b*ε) ≤ 2*‖torusFourierCoeffR GammaHex R (hexModes i)‖ at low
    have hV : |V| * b ≤ 2*C*w*t := (mul_le_mul_iff_left₀ he).mp (by linarith only [low,upper])
    change |rationalAngular d (fun j => Real.sqrt 3^(j:ℕ)*m j) i| ≤ _
    rw [angular_scaled,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt 3 * |V| ≤ M*t
    have hV' := mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg 3)
    dsimp [M]
    field_simp [hb.ne']
    linarith only [hV,hV']
  have hvec : ‖angularData d v‖ ≤ M*t := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM htpos)).mpr
    intro i
    cases i using Fin.cases with
    | zero => by_cases h4 : d=4
              · simp [angularData,v,m,h4,radial h4,mul_nonneg hM htpos]
              · simp [angularData,h4,mul_nonneg hM htpos]
    | succ i => exact test i
  have hm (j : Fin (d+1)) : |m j| ≤ B*M*t := by
    have hh : 1 ≤ (Real.sqrt 3)^(j:ℕ) := one_le_pow₀ (show 1 ≤ Real.sqrt 3 by norm_num)
    have e : |m j| ≤ ‖v j‖ := by
      simp only [Real.norm_eq_abs,v,abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt 3^(j:ℕ))]
      exact le_mul_of_one_le_left (abs_nonneg _) hh
    calc _ ≤ _ := e
         _ ≤ _ := norm_le_pi_norm v j
         _ ≤ _ := hang v
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hvec hB.le
  have ej (j : Fin (d+1)) :
      energy GammaHex (fun z => (f j z : ℂ)) ≤
        2*(energy GammaHex (fun z => (U j z:ℂ))+(B*M)^2*(N*O)) := by
    have eq : (fun z => (f j z:ℂ)) = (fun z => (U j z:ℂ) - (-(m j):ℝ)) := by
      funext z; simp [U,m,centeredField]
    rw [eq]
    apply (energy_sub_le GammaHex (fun z => (U j z:ℂ)) (fun _ => ((-(m j):ℝ):ℂ)) (Complex.continuous_ofReal.comp (center_c j)) continuous_const).trans
    have ec : energy GammaHex (fun _ => ((-(m j):ℝ):ℂ)) = |m j|^2 := by
      simpa only [energy, Complex.norm_real,Real.norm_eq_abs,abs_neg] using mean_const GammaHex (|m j|^2)
    rw [ec,← ht,← mul_pow]
    have hbnd := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg hB.le hM) htpos)).mpr (hm j)
    linarith
  change (∑ j, energy GammaHex (fun z => (f j z:ℂ))) ≤ _
  calc _ ≤ _ := Finset.sum_le_sum (fun j _ => ej j)
       _ = _ := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        change 2*O + 2*((B*M)^2*(N*((d+1)*O))) = _
        dsimp only [K,N]; ring

private theorem normalized_vanishing {d : ℕ} (hd : d=3 ∨ d=4 ∨ d=5)
    (C b : ℝ) (hC : 0<C) (hb : 0<b) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ (Λ : ℂ → ℝ) (f : Fin (d+1) → ℂ → ℝ),
    ContDiff ℝ 1 Λ → (∀ j, ContDiff ℝ 1 (f j)) → (∀ z, 0 < Λ z) →
    IsLatticePeriodic GammaHex Λ → (∀ j, IsLatticePeriodic GammaHex (f j)) →
    IsFirstIntegral Λ (evalHomogMom d f) → (d=4 → torusMean GammaHex (f (Fin.last d))=0) →
    (∀ z, |Λ z-1|≤C*ε) → (∀ z, Real.sqrt ((partialX Λ z)^2+(partialY Λ z)^2) ≤ C*ε) →
    (∀ i, b*ε ≤ ‖torusFourierCoeffR GammaHex Λ (hexModes i)‖) → ∀ j z, f j z=0 := by
  obtain ⟨K,hK,osc⟩ := oscillation_bound d
  obtain ⟨M,hM,amp⟩ := amplitude_bound hd hC hb
  let c := M*K*C^2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨min 1 (1/(2*c)),lt_min zero_lt_one (by positivity),?_⟩
  intro ε he Λ f hL hf hp lp fp hi radial hδ hgrad modes
  let S := fieldEnergy GammaHex f
  have ea := amp Λ f hL hf hp lp fp hi radial ε he.1 hgrad modes
  have eb := osc Λ f hL hf hp lp fp hi (C*ε) (mul_pos hC he.1).le hδ hgrad
  have hs : S ≤ (c*ε^2)*S := by
    apply ea.trans
    exact (mul_le_mul_of_nonneg_left eb hM.le).trans_eq (by dsimp [c,S]; ring)
  have e1 := he.2.trans (min_le_left ..)
  have e2 := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hc)).mp (he.2.trans (min_le_right ..))
  have e3 : c*ε^2 < 1 := by nlinarith [mul_le_mul_of_nonneg_left e1 (mul_nonneg hc.le he.1.le)]
  have s0 : S ≤ 0 := by by_contra! h; exact (not_lt_of_ge hs) (mul_lt_of_lt_one_left h e3)
  intro j
  have each : energy GammaHex (fun z => (f j z:ℂ)) ≤ S := Finset.single_le_sum
    (f := fun l => energy GammaHex (fun z => (f l z:ℂ))) (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
  have ez := le_antisymm (each.trans s0) (integral_nonneg fun _ => sq_nonneg _)
  have h := nonneg_mean_zero GammaHex (fun z => ‖(f j z:ℂ)‖^2)
    ((Complex.continuous_ofReal.comp (hf j).continuous).norm.pow 2)
    (fun z m n => by simp only [fp j z m n]) (fun _ => sq_nonneg _) ez
  intro z; simpa using h z


private theorem quartic_radial (Λ : ℂ → ℝ) (f : Fin 5 → ℂ → ℝ)
    (hL : ContDiff ℝ 1 Λ) (hf : ∀ j, ContDiff ℝ 1 (f j)) (hp : ∀ z, 0<Λ z)
    (lp : IsLatticePeriodic GammaHex Λ) (fp : ∀ j, IsLatticePeriodic GammaHex (f j))
    (hi : IsFirstIntegral Λ (evalHomogMom 4 f))
    (vanish : ∀ g : Fin 5 → ℂ → ℝ, (∀ j, ContDiff ℝ 1 (g j)) →
      (∀ j, IsLatticePeriodic GammaHex (g j)) → IsFirstIntegral Λ (evalHomogMom 4 g) →
      torusMean GammaHex (g 4)=0 → ∀ j z, g j z=0) :
    ∃ c : ℝ, ∀ z p : ℂ, evalHomogMom 4 f (z,p) = c*(Hamiltonian Λ (z,p))^2 := by
  let L := fun z => (4*(Λ z)^2)⁻¹
  have lpos (z) : 0 < L z := by dsimp [L]; have := hp z; positivity
  have lc : ContDiff ℝ 1 L := ((contDiff_const.mul (hL.pow 2)).inv fun z => (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hp z).ne')))
  have pp : IsLatticePeriodic GammaHex L := by intro z m n; simp only [L,lp z m n]
  have lm : torusMean GammaHex L ≠ 0 := by
    intro h
    exact (lpos 0).ne' (nonneg_mean_zero GammaHex L lc.continuous pp (fun z => (lpos z).le) h 0)
  let c := torusMean GammaHex (f 4) / torusMean GammaHex L
  let w : Fin 5 → ℝ := ![1,0,2,0,1]
  let g := fun j z => f j z - c*w j * L z
  have gc (j) : ContDiff ℝ 1 (g j) := (hf j).sub (contDiff_const.mul lc)
  have gp (j) : IsLatticePeriodic GammaHex (g j) := by intro z m n; simp only [g,fp j z m n,pp z m n]
  have avg : torusMean GammaHex (g 4) = 0 := by
    change torusMean GammaHex (fun z => f 4 z - c*1*L z) = 0
    rw [mul_one, mean_sub GammaHex (f := f 4) (g := fun z => c*L z) (hf 4).continuous (continuous_const.mul lc.continuous)]
    unfold torusMean
    rw [integral_const_mul]
    change torusMean GammaHex (f 4) - c * torusMean GammaHex L = 0
    simp [c,lm]
  have eq : evalHomogMom 4 g = fun q => evalHomogMom 4 f q - c * (Hamiltonian Λ q)^2 := by
    funext q
    simp [evalHomogMom,g,w,L,Hamiltonian,Fin.sum_univ_succ]
    field_simp [(hp _).ne']; ring
  have hcH : ContDiff ℝ 1 (Hamiltonian Λ) := by
    change ContDiff ℝ 1 (fun q : ℂ × ℂ => ((Complex.reCLM q.2)^2+(Complex.imCLM q.2)^2)/(2*Λ q.1))
    apply ContDiff.div <;> first | fun_prop | exact fun q => mul_ne_zero two_ne_zero (hp _).ne'
  have hg : IsFirstIntegral Λ (evalHomogMom 4 g) := by
    rw [eq]
    intro z p
    let q := (z,p)
    let H := Hamiltonian Λ
    let F := evalHomogMom 4 f
    have dh := (hcH.differentiable (by norm_num) q).hasFDerivAt
    have df := ((evalHomog_smooth f hf).differentiable (by norm_num) q).hasFDerivAt
    have hder := df.sub ((dh.pow 2).const_mul c)
    have h0 := hi z p
    unfold PoissonBracket at *
    erw [hder.fderiv]
    simp [smul_eq_mul]
    linear_combination h0
  have hzero := vanish g gc gp hg avg
  refine ⟨c,fun z p => ?_⟩
  have he := congrFun eq (z,p)
  have : evalHomogMom 4 g (z,p)=0 := by simp [evalHomogMom,hzero]
  rw [this] at he
  linarith

private theorem hex_three : OnThreeDistinctLines 1 omegaHex (omegaHex^2) := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have ht : 0<Real.sqrt 3 := by positivity
  refine ⟨one_ne_zero,(hex_modes_mem 1).2,(hex_modes_mem 2).2,?_,?_,?_⟩ <;> intro t eq
  all_goals
    have hr := congrArg Complex.re eq
    have hi := congrArg Complex.im eq
    norm_num [omegaHex,Complex.mul_re,Complex.mul_im,pow_two] at hr hi
    first | nlinarith | (rcases hi with h|h <;> nlinarith)
theorem theorem_6_1_minimal_deg6_exclusion_proved
    (Cstar cstar : ℝ) (hC : 0 < Cstar) (hc : 0 < cstar) :
    ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
      ∀ Λ : ℂ → ℝ,
        ContDiff ℝ 2 Λ → IsLatticePeriodic GammaHex Λ → (∀ z, 0 < Λ z) →
        (∀ z, |Λ z - 1| ≤ Cstar * ε) →
        (∀ z, Real.sqrt (partialX Λ z ^ 2 + partialY Λ z ^ 2) ≤ Cstar * ε) →
        let k1 : ℂ := 1
        let k2 : ℂ := omegaHex
        let k3 : ℂ := omegaHex ^ 2
        let k4 : ℂ := ⟨0, Real.sqrt 3⟩
        let k5 : ℂ := 1 + omegaHex
        let k6 : ℂ := omegaHex - 2
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k1‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k2‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k3‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k4‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k5‖) →
        (cstar * ε ≤ ‖torusFourierCoeffR GammaHex Λ k6‖) →
        (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧
        (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
        (∀ P : C1MomPoly 5 GammaHex, IsFirstIntegral Λ P.eval →
          ∃ c4 c2 c0 : ℝ, ∀ z p,
            P.eval (z, p) = c4 * (Hamiltonian Λ (z, p)) ^ 2 + c2 * Hamiltonian Λ (z, p) + c0) := by
  obtain ⟨e3,h3,t3⟩ := normalized_vanishing (d:=3) (by simp) Cstar cstar hC hc
  obtain ⟨e4,h4,t4⟩ := normalized_vanishing (d:=4) (by simp) Cstar cstar hC hc
  obtain ⟨e5,h5,t5⟩ := normalized_vanishing (d:=5) (by simp) Cstar cstar hC hc
  refine ⟨min e3 (min e4 e5),lt_min h3 (lt_min h4 h5),?_⟩
  intro ε hε Λ hΛ per pos small grad
  dsimp only
  intro hm0 hm1 hm2 hm3 hm4 hm5
  have modes (i : Fin 6) : cstar*ε ≤ ‖torusFourierCoeffR GammaHex Λ (hexModes i)‖ := by
    fin_cases i
    exacts [hm0,hm1,hm2,hm3,hm4,hm5]
  have kn (i) := norm_ne_zero_iff.mp ((mul_pos hc hε.1).trans_le (modes i)).ne'
  have kd := fun i => (hex_modes_mem i).1
  have hcurv := theorem_2_3_part1_curvature_signs_proved GammaHex Λ hΛ per pos 1 omegaHex _
    ⟨kd 0,kd 1,kd 2⟩ hex_three ⟨kn 0,kn 1,kn 2⟩
  refine ⟨hcurv.2.1,hcurv.2.2,?_⟩
  intro P hInt
  have hL : ContDiff ℝ 1 Λ := hΛ.of_le (by norm_num)
  have partInt := firstIntegral_part P Λ hL pos hInt
  have kill3 := t3 ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩ Λ (P.coeff 3) hL (P.c1 3) pos per
    (P.periodic 3) (partInt 3) (fun h => by omega) small grad modes
  have kill5 := t5 ε ⟨hε.1,hε.2.trans ((min_le_right ..).trans (min_le_right ..))⟩ Λ (P.coeff 5)
    hL (P.c1 5) pos per (P.periodic 5) (partInt 5) (fun h => by omega) small grad modes
  obtain ⟨C,hC4⟩ := quartic_radial Λ (P.coeff 4) hL (P.c1 4) pos per (P.periodic 4) (partInt 4)
    (fun g hg pg ig cg => t4 ε ⟨hε.1,hε.2.trans ((min_le_right ..).trans (min_le_left ..))⟩
       Λ g hL hg pos per pg ig (fun _ => cg) small grad modes)
  let R : C1MomPoly 2 GammaHex := {
    coeff := fun j => P.coeff (j.castLE (by decide))
    c1 := fun j => P.c1 (j.castLE (by decide))
    periodic := fun j => P.periodic (j.castLE (by decide)) }
  have ri : IsFirstIntegral Λ R.eval := by
    intro z p
    change PoissonBracket _ (fun q => ∑ j : Fin 3, part R j q) (z,p) = 0
    have he (j : Fin 3) : PoissonBracket (Hamiltonian Λ) (part R j) (z,p) = 0 :=
      partInt (j.castLE (by decide)) z p
    unfold PoissonBracket at *
    rw [fderiv_fun_sum (fun j _ => (part_smooth R j).differentiable (by norm_num) (z,p))]
    simpa [PoissonBracket,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib] using
      (show (∑ j : Fin 3, PoissonBracket (Hamiltonian Λ) (part R j) (z,p)) = 0 from
         Finset.sum_eq_zero fun j _ => he j)
  obtain ⟨c2,c0,hr⟩ := theorem_2_3_part3_deg_le_2_reduction_proved GammaHex Λ hΛ per pos 1 omegaHex _
    ⟨kd 0,kd 1,kd 2⟩ hex_three ⟨kn 0,kn 1,kn 2⟩ R ri
  refine ⟨C,c2,c0,fun z p => ?_⟩
  have p3 : part P 3 (z,p)=0 := by simp [part,evalHomogMom,kill3]
  have p5 : part P 5 (z,p)=0 := by simp [part,evalHomogMom,kill5]
  have peq : P.eval (z,p) = R.eval (z,p) + part P 3 (z,p) + part P 4 (z,p) + part P 5 (z,p) := by
    change (∑ j : Fin 6, part P j (z,p)) = (∑ j : Fin 3, part R j (z,p)) + _ + _ + _
    simp [Fin.sum_univ_succ, R,part,add_assoc]
  rw [peq,p3,p5,hr]
  change _ + 0 + evalHomogMom 4 (P.coeff 4) (z,p) + 0 = _
  rw [hC4]
  ring


end
end BKFTorus.Proofs
