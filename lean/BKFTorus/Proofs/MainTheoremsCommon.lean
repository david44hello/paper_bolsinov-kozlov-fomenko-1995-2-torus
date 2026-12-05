module

/-
BKFTorus/Proofs/MainTheorems.lean — Assembly of Theorems 1.1, 1.2, and 1.3 (real-analytic
minimal-degree-3/4/6 Morse--Bott disproofs on 𝕋²_hex and 𝕋²_sq, and Gromov--Hausdorff
topological embeddings of B_N^{MB} under Myers--Steenrod).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.HodographAndMorseBott
public import BKFTorus.Proofs.LatticeAndCurvature
public import BKFTorus.Proofs.FourierExclusion
public import BKFTorus.Proofs.ProfileAndGH
public import BKFTorus.Proofs.RiemannInvariant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate ContDiff
open Set Filter Topology Metric MeasureTheory BKFTorus

/-! ### 1. Torus Fourier coefficient helpers for plane waves and `BMB N` separation -/

private lemma cell_eq_pi_Ioc :
    {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.pi Set.univ (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) := by
  ext x; simp

private lemma cell_ae_Icc :
    {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =ᵐ[volume] Set.Icc (0 : Fin 2 → ℝ) 1 := by
  rw [cell_eq_pi_Ioc, volume_pi]
  simpa using (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 2 => (volume : Measure ℝ))
    (f := (0 : Fin 2 → ℝ)) (g := (1 : Fin 2 → ℝ)))

private lemma cell_volume_eq_one :
    volume {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} = 1 := by
  rw [cell_eq_pi_Ioc, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioc]

lemma torusFourierCoeff_add (Γ : Lattice2D) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℂ) :
    torusFourierCoeff Γ (fun z => f z + g z) k = torusFourierCoeff Γ f k + torusFourierCoeff Γ g k := by
  unfold torusFourierCoeff
  have heq : (fun x : Fin 2 → ℝ => Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * (f (Γ.coordMap x) + g (Γ.coordMap x))) =
      fun x => Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * f (Γ.coordMap x) +
               Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * g (Γ.coordMap x) := by
    funext x; ring
  rw [heq]
  simp_rw [setIntegral_congr_set cell_ae_Icc]
  have hcont_exp : Continuous (fun x : Fin 2 → ℝ => Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ))) := by
    have hri : Continuous (fun x : Fin 2 → ℝ => rInner k (Γ.coordMap x)) :=
      (continuous_const.mul (Complex.continuous_re.comp Γ.continuous_coordMap)).add
        (continuous_const.mul (Complex.continuous_im.comp Γ.continuous_coordMap))
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hri))
  exact integral_add
    ((hcont_exp.mul (hf.comp Γ.continuous_coordMap)).integrableOn_Icc)
    ((hcont_exp.mul (hg.comp Γ.continuous_coordMap)).integrableOn_Icc)

lemma torusFourierCoeff_const_mul (Γ : Lattice2D) (c : ℂ) (f : ℂ → ℂ) (k : ℂ) :
    torusFourierCoeff Γ (fun z => c * f z) k = c * torusFourierCoeff Γ f k := by
  unfold torusFourierCoeff
  have heq : (fun x : Fin 2 → ℝ => Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * (c * f (Γ.coordMap x))) =
      fun x => c * (Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * f (Γ.coordMap x)) := by
    funext x; ring
  rw [heq, integral_const_mul]

lemma torusFourierCoeff_norm_le (Γ : Lattice2D) {f : ℂ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ z, ‖f z‖ ≤ M) (k : ℂ) :
    ‖torusFourierCoeff Γ f k‖ ≤ M := by
  unfold torusFourierCoeff
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}) (C := M)
    (f := fun x : Fin 2 → ℝ => Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * f (Γ.coordMap x))
    (by rw [cell_volume_eq_one]; exact ENNReal.one_lt_top)
    (fun x _ => by
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]; exact hf _)
  have hvol : volume.real {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} = 1 := by
    rw [Measure.real, cell_volume_eq_one]; simp
  rw [hvol, mul_one] at h1
  exact h1

/-- Fubini reduction of an integral over `{x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc 0 1}` to an iterated
interval integral `∫ x₀ in 0..1, ∫ x₁ in 0..1, F ![x₀, x₁]`. -/
private lemma setIntegral_cell_eq_iterated {F : (Fin 2 → ℝ) → ℂ} (hF : Continuous F) :
    ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F x =
      ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, F ![x₀, x₁] := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hset : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) =
      {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x; simp [Fin.forall_fin_two]
  have h1 : ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F x =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1, F ![p.1, p.2] := by
    rw [← hset]
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (fun p : ℝ × ℝ => F ![p.1, p.2]) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
    rw [← hcomp]
    apply setIntegral_congr_fun (by rw [hset, cell_eq_pi_Ioc]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    intro x _
    congr 1; ext i; fin_cases i <;> rfl
  rw [h1]
  have hint : IntegrableOn (fun p : ℝ × ℝ => F ![p.1, p.2]) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) volume := by
    have hc : Continuous (fun p : ℝ × ℝ => F ![p.1, p.2]) :=
      hF.comp (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
    exact (hc.integrableOn_Icc (a := (0, 0)) (b := (1, 1))).mono_set
      (fun p hp => ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2, hp.2.2⟩⟩)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

/-- `torusFourierCoeff` of a plane wave `z ↦ h (rInner k₀ z)` (`h` continuous `2π`-periodic) at
mode `k`:
- if `rInner k₀ Γ.e1 = 2π a₁`, `rInner k₀ Γ.e2 = 2π a₂`, `rInner k Γ.e1 = 2π b₁`, `rInner k Γ.e2 = 2π b₂`
  for integers `a₁, a₂, b₁, b₂` with `a₁ * b₂ ≠ a₂ * b₁` (i.e. `k, k₀` non-collinear), the coefficient is `0`;
- if `b₁ = m * a₁`, `b₂ = m * a₂` with `|a₁| = 1 ∨ |a₂| = 1`, the coefficient equals
  `(1 / (2π)) ∫₀^{2π} e^{-i m t} h(t) dt`! -/
lemma torusFourierCoeff_plane_wave (Γ : Lattice2D) {h : ℝ → ℂ} (hh : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) (k₀ k : ℂ) (a₁ a₂ b₁ b₂ : ℤ)
    (ha₁ : rInner k₀ Γ.e1 = (a₁ : ℝ) * (2 * Real.pi))
    (ha₂ : rInner k₀ Γ.e2 = (a₂ : ℝ) * (2 * Real.pi))
    (hb₁ : rInner k Γ.e1 = (b₁ : ℝ) * (2 * Real.pi))
    (hb₂ : rInner k Γ.e2 = (b₂ : ℝ) * (2 * Real.pi)) :
    (a₁ * b₂ ≠ a₂ * b₁ → torusFourierCoeff Γ (fun z => h (rInner k₀ z)) k = 0) ∧
    (∀ m : ℤ, b₁ = m * a₁ → b₂ = m * a₂ → (a₁ = 1 ∨ a₁ = -1 ∨ a₂ = 1 ∨ a₂ = -1) →
      torusFourierCoeff Γ (fun z => h (rInner k₀ z)) k =
        (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * h t) := by
  have hri_k0 : ∀ x : Fin 2 → ℝ, rInner k₀ (Γ.coordMap x) = (x 0 * (a₁ : ℝ) + x 1 * (a₂ : ℝ)) * (2 * Real.pi) := by
    intro x
    simp only [rInner, Lattice2D.rInner, Lattice2D.coordMap, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have h1 : k₀.re * Γ.e1.re + k₀.im * Γ.e1.im = (a₁ : ℝ) * (2 * Real.pi) := ha₁
    have h2 : k₀.re * Γ.e2.re + k₀.im * Γ.e2.im = (a₂ : ℝ) * (2 * Real.pi) := ha₂
    linear_combination x 0 * h1 + x 1 * h2
  have hri_k : ∀ x : Fin 2 → ℝ, rInner k (Γ.coordMap x) = (x 0 * (b₁ : ℝ) + x 1 * (b₂ : ℝ)) * (2 * Real.pi) := by
    intro x
    simp only [rInner, Lattice2D.rInner, Lattice2D.coordMap, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have h1 : k.re * Γ.e1.re + k.im * Γ.e1.im = (b₁ : ℝ) * (2 * Real.pi) := hb₁
    have h2 : k.re * Γ.e2.re + k.im * Γ.e2.im = (b₂ : ℝ) * (2 * Real.pi) := hb₂
    linear_combination x 0 * h1 + x 1 * h2
  have hcont_F : Continuous (fun x : Fin 2 → ℝ =>
      Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * h (rInner k₀ (Γ.coordMap x))) := by
    have h1 : Continuous (fun x : Fin 2 → ℝ => rInner k (Γ.coordMap x)) := by
      simp_rw [hri_k]; fun_prop
    have h2 : Continuous (fun x : Fin 2 → ℝ => rInner k₀ (Γ.coordMap x)) := by
      simp_rw [hri_k0]; fun_prop
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h1))).mul (hh.comp h2)
  have hper1 : Function.Periodic (fun t : ℝ => h (t * (2 * Real.pi))) 1 := fun t => by
    dsimp only; rw [show (t + 1) * (2 * Real.pi) = t * (2 * Real.pi) + 2 * Real.pi by ring]; exact hper _
  have hper_exp : ∀ (n : ℤ), Function.Periodic (fun t : ℝ => Complex.exp (-Complex.I * (((n : ℝ) * t * (2 * Real.pi) : ℝ) : ℂ))) 1 := fun n t => by
    dsimp only
    rw [show (n : ℝ) * (t + 1) * (2 * Real.pi) = (n : ℝ) * t * (2 * Real.pi) + (n : ℝ) * (2 * Real.pi) by ring,
      Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (-Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    rw [h2pi, mul_one]
  -- Helper: `∫₀¹ e^{-2π i n t} dt = 0` for any nonzero integer `n`
  have hint_exp_zero : ∀ n : ℤ, n ≠ 0 →
      ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (((n : ℝ) * t * (2 * Real.pi) : ℝ) : ℂ)) = 0 := by
    intro n hn
    let c : ℂ := -Complex.I * (n : ℂ) * (2 * Real.pi : ℂ)
    have hc_ne : c ≠ 0 := by
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpi' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hn') hpi'
    have hfn : (fun t : ℝ => Complex.exp (-Complex.I * (((n : ℝ) * t * (2 * Real.pi) : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      funext t; congr 1; simp only [c]; push_cast; ring
    rw [hfn]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using
          ((Complex.hasDerivAt_exp (c * (t : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
      have h3 := h2.div_const c
      convert h3 using 1; field_simp [hc_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ))).intervalIntegrable 0 1)]
    have he1 : Complex.exp c = 1 := by
      rw [show c = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by simp only [c]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    simp [he1]
  constructor
  · -- Part 1: non-collinear `a₁ b₂ ≠ a₂ b₁` ⇒ coefficient is `0`!
    intro hdet
    -- Shift invariance on `(0, 1]²`: for ANY `s : ℝ`, `x ↦ x + (s * (-a₂), s * a₁)` preserves `h(rInner k₀)`
    -- and multiplies `e^{-i rInner k}` by `e^{-2π i (a₁ b₂ - a₂ b₁) s}`!
    have hshift : ∀ s : ℝ,
        torusFourierCoeff Γ (fun z => h (rInner k₀ z)) k =
        Complex.exp (-Complex.I * ((((a₁ * b₂ - a₂ * b₁ : ℤ) : ℝ) * s * (2 * Real.pi) : ℝ) : ℂ)) *
          torusFourierCoeff Γ (fun z => h (rInner k₀ z)) k := by
      intro s
      unfold torusFourierCoeff
      rw [setIntegral_cell_eq_iterated hcont_F]
      -- Use `1`-periodicity in BOTH `x₀` and `x₁`!
      have hinner : ∀ x₀ : ℝ,
          ∫ x₁ in (0 : ℝ)..1,
            Complex.exp (-Complex.I * (rInner k (Γ.coordMap ![x₀, x₁]) : ℂ)) * h (rInner k₀ (Γ.coordMap ![x₀, x₁])) =
          ∫ x₁ in (0 : ℝ)..1,
            Complex.exp (-Complex.I * (rInner k (Γ.coordMap ![x₀, x₁ + s * (a₁ : ℝ)]) : ℂ)) *
              h (rInner k₀ (Γ.coordMap ![x₀, x₁ + s * (a₁ : ℝ)])) := by
        intro x₀
        let f1 : ℝ → ℂ := fun t =>
          Complex.exp (-Complex.I * (rInner k (Γ.coordMap ![x₀, t]) : ℂ)) * h (rInner k₀ (Γ.coordMap ![x₀, t]))
        have hper_f1 : Function.Periodic f1 1 := fun t => by
          dsimp only [f1]; rw [hri_k, hri_k0, hri_k, hri_k0]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have h1 : ((x₀ * (a₁ : ℝ) + (t + 1) * (a₂ : ℝ)) * (2 * Real.pi)) =
              ((x₀ * (a₁ : ℝ) + t * (a₂ : ℝ)) * (2 * Real.pi)) + (a₂ : ℝ) * (2 * Real.pi) := by ring
          have h2 : h (((x₀ * (a₁ : ℝ) + t * (a₂ : ℝ)) * (2 * Real.pi)) + (a₂ : ℝ) * (2 * Real.pi)) =
              h ((x₀ * (a₁ : ℝ) + t * (a₂ : ℝ)) * (2 * Real.pi)) := by
            simpa [zsmul_eq_mul] using hper.int_mul a₂ ((x₀ * (a₁ : ℝ) + t * (a₂ : ℝ)) * (2 * Real.pi))
          rw [h1, h2]
          congr 1
          rw [show -Complex.I * (((x₀ * (b₁ : ℝ) + (t + 1) * (b₂ : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) =
              -Complex.I * (((x₀ * (b₁ : ℝ) + t * (b₂ : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) +
              ((-b₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-b₂), mul_one]
        have h := hper_f1.intervalIntegral_add_eq (0 : ℝ) (s * (a₁ : ℝ))
        rw [zero_add, add_comm (s * (a₁ : ℝ)) 1] at h
        have hcomp := intervalIntegral.integral_comp_add_right f1 (s * (a₁ : ℝ)) (a := (0 : ℝ)) (b := 1)
        rw [zero_add] at hcomp
        exact h.trans hcomp.symm
      -- Now shift `x₀ ↦ x₀ - s * a₂` on the LHS only!
      let f0 : ℝ → ℂ := fun x₀ =>
        ∫ x₁ in (0 : ℝ)..1,
          Complex.exp (-Complex.I * (rInner k (Γ.coordMap ![x₀, x₁ + s * (a₁ : ℝ)]) : ℂ)) *
            h (rInner k₀ (Γ.coordMap ![x₀, x₁ + s * (a₁ : ℝ)]))
      have hstep1 : (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
          Complex.exp (-Complex.I * (rInner k (Γ.coordMap ![x₀, x₁]) : ℂ)) *
            h (rInner k₀ (Γ.coordMap ![x₀, x₁]))) = ∫ x₀ in (0 : ℝ)..1, f0 x₀ :=
        intervalIntegral.integral_congr fun x₀ _ => hinner x₀
      have hper_f0 : Function.Periodic f0 1 := fun x₀ => by
        dsimp only [f0]; apply intervalIntegral.integral_congr; intro x₁ _
        dsimp only; rw [hri_k, hri_k0, hri_k, hri_k0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (((x₀ + 1) * (a₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (a₂ : ℝ)) * (2 * Real.pi)) =
            ((x₀ * (a₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (a₂ : ℝ)) * (2 * Real.pi)) + (a₁ : ℝ) * (2 * Real.pi) := by ring
        have h2 : h (((x₀ * (a₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (a₂ : ℝ)) * (2 * Real.pi)) + (a₁ : ℝ) * (2 * Real.pi)) =
            h ((x₀ * (a₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (a₂ : ℝ)) * (2 * Real.pi)) := by
          simpa [zsmul_eq_mul] using hper.int_mul a₁ _
        rw [h1, h2]; congr 1
        rw [show -Complex.I * ((((x₀ + 1) * (b₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (b₂ : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) =
            -Complex.I * (((x₀ * (b₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (b₂ : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) +
            ((-b₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-b₁), mul_one]
      have hsh0 : ∫ x₀ in (0 : ℝ)..1, f0 x₀ = ∫ x₀ in (0 : ℝ)..1, f0 (x₀ + (-s * (a₂ : ℝ))) := by
        have h := hper_f0.intervalIntegral_add_eq (0 : ℝ) (-s * (a₂ : ℝ))
        rw [zero_add, add_comm (-s * (a₂ : ℝ)) 1] at h
        have hcomp := intervalIntegral.integral_comp_add_right f0 (-s * (a₂ : ℝ)) (a := (0 : ℝ)) (b := 1)
        rw [zero_add] at hcomp
        exact h.trans hcomp.symm
      conv_lhs => rw [hstep1, hsh0]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x₀ _
      dsimp only [f0]; rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro x₁ _
      dsimp only; rw [hri_k, hri_k0, hri_k, hri_k0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha_eq : ((x₀ + -s * (a₂ : ℝ)) * (a₁ : ℝ) + (x₁ + s * (a₁ : ℝ)) * (a₂ : ℝ)) * (2 * Real.pi) =
          (x₀ * (a₁ : ℝ) + x₁ * (a₂ : ℝ)) * (2 * Real.pi) := by ring
      rw [ha_eq]
      conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    -- Pick `s = 1 / (2 * (a₁ * b₂ - a₂ * b₁))` so the factor is `e^{-iπ} = -1`!
    let D : ℤ := a₁ * b₂ - a₂ * b₁
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hdet)
    have h1 := hshift (1 / (2 * (D : ℝ)))
    have hexp_neg : Complex.exp (-Complex.I * (((D : ℝ) * (1 / (2 * (D : ℝ))) * (2 * Real.pi) : ℝ) : ℂ)) = -1 := by
      have harg : (D : ℝ) * (1 / (2 * (D : ℝ))) * (2 * Real.pi) = Real.pi := by field_simp [hD_ne]
      rw [harg, show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    change torusFourierCoeff Γ (fun z => h (rInner k₀ z)) k =
      Complex.exp (-Complex.I * (((D : ℝ) * (1 / (2 * (D : ℝ))) * (2 * Real.pi) : ℝ) : ℂ)) *
        torusFourierCoeff Γ (fun z => h (rInner k₀ z)) k at h1
    rw [hexp_neg] at h1
    linear_combination (1 / 2 : ℂ) * h1
  · -- Part 2: collinear `b₁ = m * a₁, b₂ = m * a₂` and `a₁ = ±1 ∨ a₂ = ±1`
    intro m hb1m hb2m hunit
    unfold torusFourierCoeff
    rw [setIntegral_cell_eq_iterated hcont_F]
    let g : ℝ → ℂ := fun u => Complex.exp (-Complex.I * (m : ℂ) * ((u * (2 * Real.pi) : ℝ) : ℂ)) * h (u * (2 * Real.pi))
    have hg_per : Function.Periodic g 1 := fun u => by
      dsimp only [g]
      have h1 : (u + 1) * (2 * Real.pi) = u * (2 * Real.pi) + 2 * Real.pi := by ring
      rw [h1, hper]
      congr 1
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show -Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I (-m), mul_one]
    have hg_eq : ∀ x₀ x₁ : ℝ,
        Complex.exp (-Complex.I * (rInner k (Γ.coordMap ![x₀, x₁]) : ℂ)) * h (rInner k₀ (Γ.coordMap ![x₀, x₁])) =
          g (x₀ * (a₁ : ℝ) + x₁ * (a₂ : ℝ)) := by
      intro x₀ x₁
      rw [hri_k, hri_k0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, g, hb1m, hb2m]
      congr 2; push_cast; ring
    have hg_int_2pi : ∫ u in (0 : ℝ)..1, g u =
        (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * h t := by
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
      have hsc := intervalIntegral.integral_comp_mul_right (f := fun t => Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * h t)
        (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi) h2pi_ne
      simp only [zero_mul, one_mul, Complex.real_smul] at hsc
      simpa [g, div_eq_mul_inv] using hsc
    simp_rw [hg_eq]
    rw [← hg_int_2pi]
    have hneg_g : ∫ u in (0 : ℝ)..1, g (-u) = ∫ u in (0 : ℝ)..1, g u := by
      have h1 := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1)
      rw [neg_zero] at h1
      have h2 := hg_per.intervalIntegral_add_eq (-1 : ℝ) 0
      rw [neg_add_cancel, zero_add] at h2
      exact h1.trans h2
    have hswap01 : ∀ (F : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
        (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, F x₀ x₁) =
        ∫ x₁ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, F x₀ x₁ := by
      intro F hFc
      simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hFc.integrableOn_Icc (a := (0, 0)) (b := (1, 1))).mono_set
          (fun p hp => ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2, hp.2.2⟩⟩)
      exact MeasureTheory.integral_integral_swap hint
    have hper_shift : ∀ (f : ℝ → ℂ), Function.Periodic f 1 → ∀ c : ℝ,
        ∫ u in (0 : ℝ)..1, f (u + c) = ∫ u in (0 : ℝ)..1, f u := fun f hf c => by
      have h1 := intervalIntegral.integral_comp_add_right f c (a := (0 : ℝ)) (b := 1)
      rw [zero_add, add_comm 1 c] at h1
      have h2 := hf.intervalIntegral_add_eq c 0
      rw [zero_add] at h2
      exact h1.trans h2
    have hgneg_per : Function.Periodic (fun u => g (-u)) 1 := fun u => by
      dsimp only
      have h := hg_per (-u - 1)
      rw [show -u - 1 + 1 = -u by ring] at h
      rw [show -(u + 1) = -u - 1 by ring, h]
    rcases hunit with ha1 | ha1 | ha2 | ha2
    · rw [ha1]; simp only [Int.cast_one, mul_one]
      rw [hswap01 (fun x₀ x₁ => g (x₀ + x₁ * (a₂ : ℝ))) (by dsimp only [g]; fun_prop)]
      have hin : ∀ x₁ : ℝ, ∫ x₀ in (0 : ℝ)..1, g (x₀ + x₁ * (a₂ : ℝ)) = ∫ u in (0 : ℝ)..1, g u :=
        fun x₁ => hper_shift g hg_per (x₁ * (a₂ : ℝ))
      simp_rw [hin]; simp
    · rw [ha1]; simp only [Int.cast_neg, Int.cast_one]
      rw [hswap01 (fun x₀ x₁ => g (x₀ * -1 + x₁ * (a₂ : ℝ))) (by dsimp only [g]; fun_prop)]
      have hin : ∀ x₁ : ℝ, ∫ x₀ in (0 : ℝ)..1, g (x₀ * -1 + x₁ * (a₂ : ℝ)) = ∫ u in (0 : ℝ)..1, g u := fun x₁ => by
        have hfn : (fun x₀ : ℝ => g (x₀ * -1 + x₁ * (a₂ : ℝ))) = fun x₀ => g (-(x₀ + (-(x₁ * (a₂ : ℝ))))) := by
          funext x₀; congr 1; ring
        rw [hfn]
        exact (hper_shift (fun u => g (-u)) hgneg_per (-(x₁ * (a₂ : ℝ)))).trans hneg_g
      simp_rw [hin]; simp
    · rw [ha2]; simp only [Int.cast_one, mul_one]
      have hin : ∀ x₀ : ℝ, ∫ x₁ in (0 : ℝ)..1, g (x₀ * (a₁ : ℝ) + x₁) = ∫ u in (0 : ℝ)..1, g u := fun x₀ => by
        simp_rw [add_comm (x₀ * (a₁ : ℝ))]; exact hper_shift g hg_per (x₀ * (a₁ : ℝ))
      simp_rw [hin]; simp
    · rw [ha2]; simp only [Int.cast_neg, Int.cast_one]
      have hin : ∀ x₀ : ℝ, ∫ x₁ in (0 : ℝ)..1, g (x₀ * (a₁ : ℝ) + x₁ * -1) = ∫ u in (0 : ℝ)..1, g u := fun x₀ => by
        have hfn : (fun x₁ : ℝ => g (x₀ * (a₁ : ℝ) + x₁ * -1)) = fun x₁ => g (-(x₁ + (-(x₀ * (a₁ : ℝ))))) := by
          funext x₁; congr 1; ring
        rw [hfn]
        exact (hper_shift (fun u => g (-u)) hgneg_per (-(x₀ * (a₁ : ℝ)))).trans hneg_g
      simp_rw [hin]; simp

/-- Helper: `|a| ≤ b → Real.cosh a ≤ Real.cosh b`. -/
lemma cosh_le_cosh_of_abs_le {a b : ℝ} (hab : |a| ≤ b) : Real.cosh a ≤ Real.cosh b := by
  rw [← Real.cosh_abs a, Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp |a| ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : 0 ≤ Real.exp (|a| + b) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (|a| + b) := Real.one_le_exp (by linarith [abs_nonneg a])
    linarith
  have hmul : (Real.exp b - Real.exp |a|) * (Real.exp (|a| + b) - 1) ≥ 0 := mul_nonneg (by linarith) h2
  have hpos : 0 < Real.exp (|a| + b) := Real.exp_pos _
  have hinv : (Real.exp b + Real.exp (-b)) - (Real.exp |a| + Real.exp (-|a|)) =
      ((Real.exp b - Real.exp |a|) * (Real.exp (|a| + b) - 1)) / Real.exp (|a| + b) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp [(Real.exp_pos |a|).ne', (Real.exp_pos b).ne']
    ring
  have hge : 0 ≤ (Real.exp b + Real.exp (-b)) - (Real.exp |a| + Real.exp (-|a|)) := by
    rw [hinv]; exact div_nonneg hmul hpos.le
  linarith

/-- For an even `2π`-periodic real-valued function `f : ℝ → ℝ`, the complex Fourier integral
`(1 / 2π) ∫₀^{2π} e^{-i m t} f(t) dt` is purely real and equals `(1 / 2π) ∫₀^{2π} f(t) cos(m t) dt`. -/
lemma fourier_even_eq_cos_integral {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ t, f (-t) = f t) (hper : Function.Periodic f (2 * Real.pi)) (m : ℤ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * (f t : ℂ) =
      (((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.cos ((m : ℝ) * t) : ℝ) : ℂ) := by
  have hre_split : ∀ t : ℝ,
      Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) * (f t : ℂ) =
        ((f t * Real.cos ((m : ℝ) * t) : ℝ) : ℂ) +
        Complex.I * ((-(f t * Real.sin ((m : ℝ) * t)) : ℝ) : ℂ) := by
    intro t
    rw [show -Complex.I * (m : ℂ) * (t : ℂ) = -(((m : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [hre_split]
  have h1 : IntervalIntegrable (fun t : ℝ => ((f t * Real.cos ((m : ℝ) * t) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => Complex.I * ((-(f t * Real.sin ((m : ℝ) * t)) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (hf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  have hsin_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), f t * Real.sin ((m : ℝ) * t) = 0 := by
    let g : ℝ → ℝ := fun t => f t * Real.sin ((m : ℝ) * t)
    have hg_odd : ∀ t, g (-t) = -g t := fun t => by simp [g, heven t, mul_neg, Real.sin_neg]
    have hg_per : Function.Periodic g (2 * Real.pi) := fun t => by
      dsimp only [g]; rw [hper t, mul_add]
      have hsin : Real.sin ((m : ℝ) * t + (m : ℝ) * (2 * Real.pi)) = Real.sin ((m : ℝ) * t) :=
        Real.sin_add_int_mul_two_pi _ m
      rw [hsin]
    have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp_rw [hg_odd, intervalIntegral.integral_neg, neg_zero] at hcomp
    have hsh := hg_per.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    rw [neg_add_cancel, zero_add] at hsh
    rw [hsh] at hcomp
    linarith
  have h2zero : ∫ t in (0 : ℝ)..(2 * Real.pi), ((-(f t * Real.sin ((m : ℝ) * t)) : ℝ) : ℂ) = 0 := by
    simp_rw [Complex.ofReal_neg, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal, hsin_zero]
    simp
  rw [h2zero, mul_zero, add_zero, intervalIntegral.integral_ofReal]
  push_cast; ring

/-- Exact Fourier cosine coefficient of `profileGc N c` at mode `m ∈ Fin N` (`(m : ℕ) + 1`):
`(1 / 2π) ∫₀^{2π} (profileGc N c t).re * cos((m + 1) t) dt = c m / 2`. -/
lemma fourier_profileGc_mode {N : ℕ} (c : Fin N → ℝ) (m : Fin N) :
    (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (profileGc N c (t : ℂ)).re * Real.cos (((m : ℕ) + 1 : ℕ) * t) = c m / 2 := by
  have hre : ∀ t : ℝ, (profileGc N c (t : ℂ)).re =
      ∑ j : Fin N, c j * Real.cos ((((j : ℕ) + 1 : ℕ) : ℝ) * t) := by
    intro t; unfold profileGc
    rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro j _
    rw [show ((((j : ℕ) + 1 : ℕ) : ℂ) * (t : ℂ)) = (((((j : ℕ) + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hre, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j t => c j * Real.cos ((((j : ℕ) + 1 : ℕ) : ℝ) * t) * Real.cos ((((m : ℕ) + 1 : ℕ) : ℝ) * t))
    (fun j _ =>
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have hcos_orth : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t) =
        if p = q then Real.pi else 0 := by
    intro p q hp hq
    have hprod : ∀ t : ℝ, Real.cos ((p : ℝ) * t) * Real.cos ((q : ℝ) * t) =
        (1 / 2 : ℝ) * (Real.cos (((p : ℝ) - (q : ℝ)) * t) + Real.cos (((p : ℝ) + (q : ℝ)) * t)) := fun t => by
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    simp_rw [hprod, intervalIntegral.integral_const_mul]
    have hcos_k : ∀ k : ℤ, k ≠ 0 → ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t) = 0 := by
      intro k hk
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ => Real.sin ((k : ℝ) * s) / (k : ℝ)) (Real.cos ((k : ℝ) * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) t := by simpa using (hasDerivAt_id t).const_mul (k : ℝ)
        have h2 := ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t h1).div_const (k : ℝ)
        simpa [Function.comp_def, mul_div_cancel_right₀ _ hk_ne] using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => Real.cos ((k : ℝ) * x)).intervalIntegrable 0 (2 * Real.pi))]
      have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        simpa [zero_add] using Real.sin_add_int_mul_two_pi 0 k
      simp [hs]
    have hadd_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (((p : ℝ) + (q : ℝ)) * t) = 0 := by
      simpa using hcos_k ((p : ℤ) + (q : ℤ)) (by omega)
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => Real.cos (((p : ℝ) - (q : ℝ)) * x)).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun x : ℝ => Real.cos (((p : ℝ) + (q : ℝ)) * x)).intervalIntegrable 0 (2 * Real.pi)),
      hadd_zero, add_zero]
    split_ifs with hpq
    · subst hpq; simp
    · have hsub_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (((p : ℝ) - (q : ℝ)) * t) = 0 := by
        simpa using hcos_k ((p : ℤ) - (q : ℤ)) (by omega)
      rw [hsub_zero, mul_zero]
  have hterm : ∀ j : Fin N,
      ∫ t in (0 : ℝ)..(2 * Real.pi), c j * Real.cos ((((j : ℕ) + 1 : ℕ) : ℝ) * t) *
        Real.cos ((((m : ℕ) + 1 : ℕ) : ℝ) * t) = if j = m then c m * Real.pi else 0 := by
    intro j
    have heq : (fun t : ℝ => c j * Real.cos ((((j : ℕ) + 1 : ℕ) : ℝ) * t) *
        Real.cos ((((m : ℕ) + 1 : ℕ) : ℝ) * t)) =
        fun t => c j * (Real.cos ((((j : ℕ) + 1 : ℕ) : ℝ) * t) *
          Real.cos ((((m : ℕ) + 1 : ℕ) : ℝ) * t)) := by funext t; ring
    rw [heq, intervalIntegral.integral_const_mul, hcos_orth (j.1 + 1) (m.1 + 1) (by omega) (by omega)]
    by_cases hjm : j = m
    · subst hjm; simp
    · have hne : (j : ℕ) ≠ (m : ℕ) := fun h => hjm (Fin.ext h)
      simp [hjm, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ m]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [Real.pi_ne_zero]

/-- `profileGc N c` packaged as an `AdmissibleProfile` for any `c ∈ BMB N` (`1 ≤ N`). -/
noncomputable def profileGcAdmissible {N : ℕ} (hN : 1 ≤ N) (c : Fin N → ℝ) (hc : c ∈ BMB N) :
    AdmissibleProfile where
  toFun := profileGc N c
  holo := by
    unfold profileGc
    refine DifferentiableOn.fun_sum fun m _ => (differentiableOn_const _).mul ?_
    exact Complex.differentiable_cos.comp_differentiableOn
      ((differentiableOn_const _).mul differentiableOn_id)
  bounded := by
    refine ⟨∑ m : Fin N, |c m| * Real.cosh ((m : ℕ) + 1 : ℝ), fun z hz => ?_⟩
    unfold profileGc
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have him : |((((m : ℕ) + 1 : ℕ) : ℂ) * z).im| ≤ ((m : ℕ) + 1 : ℝ) := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
      have h1 : |z.im| < 1 := hz
      nlinarith [Nat.cast_nonneg (α := ℝ) (m : ℕ)]
    have hcos_le : ‖Complex.cos (((((m : ℕ) + 1 : ℕ) : ℂ) * z))‖ ≤ Real.cosh ((m : ℕ) + 1 : ℝ) := by
      rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Real.cosh_eq]
      have he1 : ‖Complex.exp (((((m : ℕ) + 1 : ℕ) : ℂ) * z) * Complex.I)‖ =
          Real.exp (-((((m : ℕ) + 1 : ℕ) : ℂ) * z).im) := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have he2 : ‖Complex.exp (-(((((m : ℕ) + 1 : ℕ) : ℂ) * z)) * Complex.I)‖ =
          Real.exp (((((m : ℕ) + 1 : ℕ) : ℂ) * z).im) := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have ht := norm_add_le (Complex.exp (((((m : ℕ) + 1 : ℕ) : ℂ) * z) * Complex.I))
        (Complex.exp (-(((((m : ℕ) + 1 : ℕ) : ℂ) * z)) * Complex.I))
      rw [he1, he2] at ht
      have hch : Real.cosh ((((m : ℕ) + 1 : ℕ) : ℂ) * z).im ≤ Real.cosh ((m : ℕ) + 1 : ℝ) :=
        cosh_le_cosh_of_abs_le him
      rw [Real.cosh_eq, Real.cosh_eq] at hch; linarith
    exact hcos_le
  real_on_real := fun x => by
    unfold profileGc
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero; intro m _
    rw [show ((((m : ℕ) + 1 : ℕ) : ℂ) * (x : ℂ)) = (((((m : ℕ) + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_im]
  even := fun z _ => by
    unfold profileGc; apply Finset.sum_congr rfl; intro m _; rw [mul_neg, Complex.cos_neg]
  periodic := fun z _ => by
    unfold profileGc; apply Finset.sum_congr rfl; intro m _
    rw [mul_add, show (((m : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi) = (((m : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi) by rfl]
    have hper : ∀ k : ℕ, Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z + (k : ℂ) * (2 * Real.pi)) =
        Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z) := by
      intro k; induction k with
      | zero => simp
      | succ r ih =>
        rw [show (((m : ℕ) + 1 : ℕ) : ℂ) * z + ((r + 1 : ℕ) : ℂ) * (2 * Real.pi) =
            ((((m : ℕ) + 1 : ℕ) : ℂ) * z + (r : ℂ) * (2 * Real.pi) + Real.pi) + Real.pi by push_cast; ring,
          Complex.cos_add_pi, Complex.cos_add_pi, neg_neg, ih]
    rw [hper ((m : ℕ) + 1)]
  first_fourier_ne_zero := by
    have h0 : (0 : ℕ) < N := by omega
    have h := fourier_profileGc_mode c ⟨0, h0⟩
    simp only [zero_add, Nat.cast_one, one_mul] at h
    rw [h]
    have hc0 := (hc.1 h0).1
    linarith

/-- Uniform strip bound and Lipschitz bound for `profileGc N c` over `c ∈ BMB N`. -/
lemma profileGc_uniform_and_lip {N : ℕ} (hN : 1 ≤ N) :
    (∀ c ∈ BMB N, ∀ z ∈ stripOne, ‖profileGc N c z‖ ≤ (N : ℝ) * Real.cosh (N : ℝ)) ∧
    (∀ c₁ c₂ : Fin N → ℝ, ∀ z ∈ stripOne,
      ‖profileGc N c₁ z - profileGc N c₂ z‖ ≤ ((N : ℝ) * Real.cosh (N : ℝ)) * ‖c₁ - c₂‖) := by
  have hcos_bd : ∀ (m : Fin N) (z : ℂ), z ∈ stripOne →
      ‖Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z)‖ ≤ Real.cosh (N : ℝ) := by
    intro m z hz
    have hm_le : ((m : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast m.isLt
    have him : |((((m : ℕ) + 1 : ℕ) : ℂ) * z).im| ≤ (N : ℝ) := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
      have h1 : |z.im| < 1 := hz
      nlinarith [Nat.cast_nonneg (α := ℝ) (m : ℕ)]
    rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Real.cosh_eq]
    have he1 : ‖Complex.exp (((((m : ℕ) + 1 : ℕ) : ℂ) * z) * Complex.I)‖ =
        Real.exp (-((((m : ℕ) + 1 : ℕ) : ℂ) * z).im) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have he2 : ‖Complex.exp (-(((((m : ℕ) + 1 : ℕ) : ℂ) * z)) * Complex.I)‖ =
        Real.exp (((((m : ℕ) + 1 : ℕ) : ℂ) * z).im) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have ht := norm_add_le (Complex.exp (((((m : ℕ) + 1 : ℕ) : ℂ) * z) * Complex.I))
      (Complex.exp (-(((((m : ℕ) + 1 : ℕ) : ℂ) * z)) * Complex.I))
    rw [he1, he2] at ht
    have hch : Real.cosh ((((m : ℕ) + 1 : ℕ) : ℂ) * z).im ≤ Real.cosh (N : ℝ) :=
      cosh_le_cosh_of_abs_le him
    rw [Real.cosh_eq, Real.cosh_eq] at hch; linarith
  constructor
  · intro c hc z hz
    unfold profileGc
    calc ‖∑ m : Fin N, (c m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z)‖
        ≤ ∑ m : Fin N, ‖(c m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z)‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin N, Real.cosh (N : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hcm : |c m| ≤ 1 := by
            by_cases hm : (m : ℕ) = 0
            · have h0 : 0 < N := by omega
              have heq : m = ⟨0, h0⟩ := Fin.ext hm
              rw [heq]; have h := hc.1 h0; rw [abs_le]; constructor <;> linarith [h.1, h.2]
            · have h := hc.2 m (by omega)
              have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN)
              have h1 : (0 : ℝ) ≤ 1 / (16 * (N : ℝ) ^ 3) := by positivity
              have h2 : 1 / (8 * (N : ℝ) ^ 3) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
              rw [abs_le]; constructor <;> linarith [h.1, h.2]
          exact (mul_le_mul hcm (hcos_bd m z hz) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = (N : ℝ) * Real.cosh (N : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  · intro c₁ c₂ z hz
    unfold profileGc
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ m : Fin N, ((c₁ m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z) -
            (c₂ m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z))‖
        ≤ ∑ m : Fin N, ‖(c₁ m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z) -
            (c₂ m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z)‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin N, ‖c₁ - c₂‖ * Real.cosh (N : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hcm : |c₁ m - c₂ m| ≤ ‖c₁ - c₂‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (c₁ - c₂) m
          exact mul_le_mul hcm (hcos_bd m z hz) (norm_nonneg _) (norm_nonneg _)
      _ = ((N : ℝ) * Real.cosh (N : ℝ)) * ‖c₁ - c₂‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- `IsD4Invariant Λ` implies invariance under ALL `A ∈ Aut(GammaSq)`. -/
lemma autGamma_of_isD4Invariant {Λ : ℂ → ℝ} (hD4 : IsD4Invariant Λ) :
    ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma GammaSq A → ∀ z, Λ (A z) = Λ z := by
  intro A hA z
  -- `A (2π) ∈ GammaSq` with `‖A (2π)‖ = 2π` ⇒ `A 1 ∈ {1, -1, i, -i}`
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hAe1 : GammaSq.mem (A GammaSq.e1) := (hA GammaSq.e1).mp ⟨1, 0, by simp⟩
  have hAe2 : GammaSq.mem (A GammaSq.e2) := (hA GammaSq.e2).mp ⟨0, 1, by simp⟩
  obtain ⟨m1, n1, h1⟩ := hAe1
  obtain ⟨m2, n2, h2⟩ := hAe2
  have hn1 : ‖A GammaSq.e1‖ = 2 * Real.pi := by
    rw [A.norm_map]; change ‖((2 * Real.pi : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
  have hn2 : ‖A GammaSq.e2‖ = 2 * Real.pi := by
    rw [A.norm_map]; change ‖(⟨0, 2 * Real.pi⟩ : ℂ)‖ = _
    rw [Complex.norm_def, Complex.normSq_apply]; simp [Real.sqrt_mul_self h2pi_pos.le]
  have hsq1 : m1 ^ 2 + n1 ^ 2 = 1 := by
    have hns := congrArg (fun w : ℂ => ‖w‖ ^ 2) h1
    rw [hn1, Complex.sq_norm, Complex.normSq_apply] at hns
    simp only [GammaSq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hns
    have hpi2 : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 h2pi_pos.ne'
    have hreal : ((m1 : ℝ) ^ 2 + (n1 : ℝ) ^ 2) * (2 * Real.pi) ^ 2 = 1 * (2 * Real.pi) ^ 2 := by linarith
    exact_mod_cast mul_right_cancel₀ hpi2 hreal
  have hsq2 : m2 ^ 2 + n2 ^ 2 = 1 := by
    have hns := congrArg (fun w : ℂ => ‖w‖ ^ 2) h2
    rw [hn2, Complex.sq_norm, Complex.normSq_apply] at hns
    simp only [GammaSq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hns
    have hpi2 : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 h2pi_pos.ne'
    have hreal : ((m2 : ℝ) ^ 2 + (n2 : ℝ) ^ 2) * (2 * Real.pi) ^ 2 = 1 * (2 * Real.pi) ^ 2 := by linarith
    exact_mod_cast mul_right_cancel₀ hpi2 hreal
  have horth : m1 * m2 + n1 * n2 = 0 := by
    have hin := A.inner_map_map GammaSq.e1 GammaSq.e2
    have h0 : inner ℝ GammaSq.e1 GammaSq.e2 = 0 := by simp [GammaSq, Complex.inner]
    rw [h0, h1, h2] at hin
    simp only [GammaSq, Complex.inner, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.conj_re, Complex.conj_im] at hin
    have hpi2 : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 h2pi_pos.ne'
    have hreal : ((m1 : ℝ) * (m2 : ℝ) + (n1 : ℝ) * (n2 : ℝ)) * (2 * Real.pi) ^ 2 = 0 * (2 * Real.pi) ^ 2 := by linarith
    exact_mod_cast mul_right_cancel₀ hpi2 hreal
  have hcases : ∀ a b : ℤ, a ^ 2 + b ^ 2 = 1 → (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    intro a b hab
    have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    have ha_lo : -1 ≤ a := by nlinarith
    have ha_hi : a ≤ 1 := by nlinarith
    have hb_lo : -1 ≤ b := by nlinarith
    have hb_hi : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> first | (norm_num at hab; done) | decide
  have hA1 : A 1 = ⟨(m1 : ℝ), (n1 : ℝ)⟩ := by
    have h := congrArg (fun w : ℂ => (1 / (2 * Real.pi)) • w) h1
    rw [← map_smul] at h
    have hs1 : (1 / (2 * Real.pi)) • GammaSq.e1 = 1 := by
      apply Complex.ext
      · simp only [GammaSq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, zero_mul, sub_zero]; field_simp [Real.pi_ne_zero]
      · simp [GammaSq, Complex.real_smul]
    rw [hs1] at h; rw [h]; apply Complex.ext
    · simp only [GammaSq, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero]; field_simp [Real.pi_ne_zero]
    · simp only [GammaSq, Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, zero_add]; field_simp [Real.pi_ne_zero]
  have hAI : A Complex.I = ⟨(m2 : ℝ), (n2 : ℝ)⟩ := by
    have h := congrArg (fun w : ℂ => (1 / (2 * Real.pi)) • w) h2
    rw [← map_smul] at h
    have hs2 : (1 / (2 * Real.pi)) • GammaSq.e2 = Complex.I := by
      apply Complex.ext
      · simp [GammaSq, Complex.real_smul]
      · simp only [GammaSq, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_im, zero_mul, add_zero]; field_simp [Real.pi_ne_zero]
    rw [hs2] at h; rw [h]; apply Complex.ext
    · simp only [GammaSq, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero]; field_simp [Real.pi_ne_zero]
    · simp only [GammaSq, Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, zero_add]; field_simp [Real.pi_ne_zero]
  have hAz : A z = z.re • A 1 + z.im • A Complex.I := by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  -- All 8 symmetries in `D_4` generated by `reflY` (`(x, -y)`) and `reflXY` (`(y, x)`)
  have hSy : ∀ w, Λ ⟨w.re, -w.im⟩ = Λ w := fun w => by
    have heq : reflY w = ⟨w.re, -w.im⟩ := by apply Complex.ext <;> simp [reflY]
    rw [← heq]; exact hD4.1 w
  have hSxy : ∀ w, Λ ⟨w.im, w.re⟩ = Λ w := fun w => by
    have heq : reflXY w = ⟨w.im, w.re⟩ := by apply Complex.ext <;> simp [reflXY]
    rw [← heq]; exact hD4.2 w
  have hSx : ∀ w, Λ ⟨-w.re, w.im⟩ = Λ w := fun w => by
    rw [← hSxy ⟨-w.re, w.im⟩]; dsimp; rw [hSy ⟨w.im, w.re⟩, hSxy w]
  have hneg : ∀ w, Λ ⟨-w.re, -w.im⟩ = Λ w := fun w => by
    rw [hSy ⟨-w.re, w.im⟩, hSx w]
  rw [hAz, hA1, hAI]
  rcases hcases m1 n1 hsq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hcases m2 n2 hsq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  try (norm_num at horth)
  all_goals simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
  · congr 1; apply Complex.ext <;> simp
  · rw [show z.re • (⟨1, 0⟩ : ℂ) + z.im • (⟨0, -1⟩ : ℂ) = ⟨z.re, -z.im⟩ by apply Complex.ext <;> simp]; exact hSy z
  · rw [show z.re • (⟨-1, 0⟩ : ℂ) + z.im • (⟨0, 1⟩ : ℂ) = ⟨-z.re, z.im⟩ by apply Complex.ext <;> simp]; exact hSx z
  · rw [show z.re • (⟨-1, 0⟩ : ℂ) + z.im • (⟨0, -1⟩ : ℂ) = ⟨-z.re, -z.im⟩ by apply Complex.ext <;> simp]; exact hneg z
  · rw [show z.re • (⟨0, 1⟩ : ℂ) + z.im • (⟨1, 0⟩ : ℂ) = ⟨z.im, z.re⟩ by apply Complex.ext <;> simp]; exact hSxy z
  · rw [show z.re • (⟨0, 1⟩ : ℂ) + z.im • (⟨-1, 0⟩ : ℂ) = ⟨-z.im, z.re⟩ by apply Complex.ext <;> simp]
    exact (hSxy ⟨z.re, -z.im⟩).trans (hSy z)
  · rw [show z.re • (⟨0, -1⟩ : ℂ) + z.im • (⟨1, 0⟩ : ℂ) = ⟨z.im, -z.re⟩ by apply Complex.ext <;> simp]
    exact (hSxy ⟨-z.re, z.im⟩).trans (hSx z)
  · rw [show z.re • (⟨0, -1⟩ : ℂ) + z.im • (⟨-1, 0⟩ : ℂ) = ⟨-z.im, -z.re⟩ by apply Complex.ext <;> simp]
    exact (hSxy ⟨-z.re, -z.im⟩).trans (hneg z)

/-- `IsD6Invariant Λ` implies invariance under ALL `A ∈ Aut(GammaHex)`. -/
lemma autGamma_of_isD6Invariant {Λ : ℂ → ℝ} (hD6 : IsD6Invariant Λ) :
    ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma GammaHex A → ∀ z, Λ (A z) = Λ z := by
  intro A hA z
  -- Shortest nonzero vectors in `GammaHex` have `‖γ‖² = 16π²/3`: `±e1, ±e2, ±(e1 - e2)`!
  have hAe1 : GammaHex.mem (A GammaHex.e1) := (hA GammaHex.e1).mp ⟨1, 0, by simp⟩
  have hAe2 : GammaHex.mem (A GammaHex.e2) := (hA GammaHex.e2).mp ⟨0, 1, by simp⟩
  obtain ⟨m1, n1, h1⟩ := hAe1
  obtain ⟨m2, n2, h2⟩ := hAe2
  have hpi2 : (Real.pi : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hs3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_formula : ∀ a b : ℤ,
      ‖(a : ℝ) • GammaHex.e1 + (b : ℝ) • GammaHex.e2‖ ^ 2 =
        (16 * Real.pi ^ 2 / 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
    intro a b
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [GammaHex, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs3_ne]
    ring_nf; rw [hs3]; ring
  have hq1 : m1 ^ 2 + m1 * n1 + n1 ^ 2 = 1 := by
    have hns := congrArg (fun w : ℂ => ‖w‖ ^ 2) h1
    rw [A.norm_map, hnorm_formula] at hns
    have he1_n : ‖GammaHex.e1‖ ^ 2 = 16 * Real.pi ^ 2 / 3 := by
      have := hnorm_formula 1 0; simpa using this
    rw [he1_n] at hns
    have hpos : (16 * Real.pi ^ 2 / 3 : ℝ) ≠ 0 := by positivity
    have hreal : (m1 : ℝ) ^ 2 + (m1 : ℝ) * (n1 : ℝ) + (n1 : ℝ) ^ 2 = 1 :=
      mul_left_cancel₀ hpos (by linarith)
    exact_mod_cast hreal
  have hq2 : m2 ^ 2 + m2 * n2 + n2 ^ 2 = 1 := by
    have hns := congrArg (fun w : ℂ => ‖w‖ ^ 2) h2
    rw [A.norm_map, hnorm_formula] at hns
    have he2_n : ‖GammaHex.e2‖ ^ 2 = 16 * Real.pi ^ 2 / 3 := by
      have := hnorm_formula 0 1; simpa using this
    rw [he2_n] at hns
    have hpos : (16 * Real.pi ^ 2 / 3 : ℝ) ≠ 0 := by positivity
    have hreal : (m2 : ℝ) ^ 2 + (m2 : ℝ) * (n2 : ℝ) + (n2 : ℝ) ^ 2 = 1 :=
      mul_left_cancel₀ hpos (by linarith)
    exact_mod_cast hreal
  have hq12 : (m1 - m2) ^ 2 + (m1 - m2) * (n1 - n2) + (n1 - n2) ^ 2 = 1 := by
    have hsub : A (GammaHex.e1 - GammaHex.e2) = ((m1 - m2 : ℤ) : ℝ) • GammaHex.e1 + ((n1 - n2 : ℤ) : ℝ) • GammaHex.e2 := by
      rw [map_sub, h1, h2]; push_cast; rw [sub_smul, sub_smul]; abel
    have hns := congrArg (fun w : ℂ => ‖w‖ ^ 2) hsub
    rw [A.norm_map, hnorm_formula] at hns
    have he12_n : ‖GammaHex.e1 - GammaHex.e2‖ ^ 2 = 16 * Real.pi ^ 2 / 3 := by
      have := hnorm_formula 1 (-1); simpa [sub_eq_add_neg] using this
    rw [he12_n] at hns
    have hpos : (16 * Real.pi ^ 2 / 3 : ℝ) ≠ 0 := by positivity
    have hreal : ((m1 - m2 : ℤ) : ℝ) ^ 2 + ((m1 - m2 : ℤ) : ℝ) * ((n1 - n2 : ℤ) : ℝ) + ((n1 - n2 : ℤ) : ℝ) ^ 2 = 1 :=
      mul_left_cancel₀ hpos (by linarith)
    exact_mod_cast hreal
  have h6 : ∀ a b : ℤ, a ^ 2 + a * b + b ^ 2 = 1 →
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
    intro a b hab
    have h2 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by linarith
    have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
    have ha : a ^ 2 ≤ 1 := by
      have h2' : (2 * b + a) ^ 2 + 3 * a ^ 2 = 4 := by linarith
      nlinarith [sq_nonneg (2 * b + a)]
    have ha_lo : -1 ≤ a := by nlinarith
    have ha_hi : a ≤ 1 := by nlinarith
    have hb_lo : -1 ≤ b := by nlinarith
    have hb_hi : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> first | (norm_num at hab; done) | decide
  have hrot : ∀ w, Λ (rot120 w) = Λ w := hD6.1
  have hSy : ∀ w, Λ (reflY w) = Λ w := hD6.2.1
  have hSx : ∀ w, Λ (reflX w) = Λ w := hD6.2.2
  have hneg : ∀ w, Λ (-w) = Λ w := fun w => by
    have heq : -w = reflX (reflY w) := by simp [reflX, reflY]
    rw [heq, hSx, hSy]
  have hrot2 : ∀ w, Λ (rot120 (rot120 w)) = Λ w := fun w => by rw [hrot, hrot]
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrot_e1 : rot120 GammaHex.e1 = -GammaHex.e2 := by
    apply Complex.ext
    · simp only [rot120, GammaHex, Complex.mul_re, Complex.neg_re]; field_simp [hs3_ne]; ring
    · simp only [rot120, GammaHex, Complex.mul_im, Complex.neg_im]; field_simp [hs3_ne]; ring_nf; rw [hs3]; ring
  have hrot_e2 : rot120 GammaHex.e2 = GammaHex.e1 - GammaHex.e2 := by
    apply Complex.ext
    · simp only [rot120, GammaHex, Complex.mul_re, Complex.sub_re]; field_simp [hs3_ne]; ring
    · simp only [rot120, GammaHex, Complex.mul_im, Complex.sub_im]; field_simp [hs3_ne]; ring_nf; rw [hs3]; ring
  have hSy_e1 : reflY GammaHex.e1 = GammaHex.e2 := by apply Complex.ext <;> simp [reflY, GammaHex]
  have hSy_e2 : reflY GammaHex.e2 = GammaHex.e1 := by apply Complex.ext <;> simp [reflY, GammaHex]
  have hrot_lin : ∀ (a b : ℝ) (u v : ℂ), rot120 (a • u + b • v) = a • rot120 u + b • rot120 v := fun a b u v => by
    simp [rot120, Complex.real_smul, mul_add]; ring
  have hrot_neg : ∀ u : ℂ, rot120 (-u) = -rot120 u := fun u => by simp [rot120]
  have hrot_sub : ∀ u v : ℂ, rot120 (u - v) = rot120 u - rot120 v := fun u v => by simp [rot120, mul_sub]
  have hSy_lin : ∀ (a b : ℝ) (u v : ℂ), reflY (a • u + b • v) = a • reflY u + b • reflY v := fun a b u v => by
    simp [reflY, Complex.real_smul]
  have hfinish : ∀ (g : ℂ → ℂ), (∀ a b : ℝ, g (a • GammaHex.e1 + b • GammaHex.e2) =
      a • g GammaHex.e1 + b • g GammaHex.e2) →
      (∀ w, Λ (g w) = Λ w) → g GammaHex.e1 = A GammaHex.e1 → g GammaHex.e2 = A GammaHex.e2 →
      Λ (A z) = Λ z := by
    intro g hglin hginv hg1 hg2
    have hAz : A z = g z := by
      have hz : z = ((z.re * GammaHex.e2.im - z.im * GammaHex.e2.re) / GammaHex.det) • GammaHex.e1 +
          ((GammaHex.e1.re * z.im - GammaHex.e1.im * z.re) / GammaHex.det) • GammaHex.e2 := by
        have hd : GammaHex.det ≠ 0 := GammaHex.det_ne_zero
        apply Complex.ext <;>
        (simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero];
          field_simp [hd]; unfold Lattice2D.det; ring)
      conv_lhs => rw [hz]
      conv_rhs => rw [hz]
      rw [map_add, map_smul, map_smul, hglin, hg1, hg2]
    rw [hAz, hginv]
  rcases h6 m1 n1 hq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h6 m2 n2 hq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  try (norm_num at hq12)
  · exact hfinish id (fun a b => rfl) (fun _ => rfl) (by rw [h1]; simp) (by rw [h2]; simp)
  · exact hfinish (fun w => -rot120 (rot120 (reflY w)))
      (fun a b => by rw [hSy_lin, hrot_lin, hrot_lin, neg_add, smul_neg, smul_neg])
      (fun w => by rw [hneg, hrot2, hSy])
      (by rw [h1, hSy_e1, hrot_e2, hrot_sub, hrot_e1, hrot_e2]; simp only [Int.cast_one, Int.cast_zero, one_smul, zero_smul]; abel)
      (by rw [h2, hSy_e2, hrot_e1, hrot_neg, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
  · exact hfinish (fun w => -w) (fun a b => by rw [neg_add, smul_neg, smul_neg]) hneg
      (by rw [h1]; simp) (by rw [h2]; simp)
  · exact hfinish (fun w => rot120 (rot120 (reflY w)))
      (fun a b => by rw [hSy_lin, hrot_lin, hrot_lin])
      (fun w => by rw [hrot2, hSy])
      (by rw [h1, hSy_e1, hrot_e2, hrot_sub, hrot_e1, hrot_e2]; simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, one_smul, zero_smul, neg_smul]; abel)
      (by rw [h2, hSy_e2, hrot_e1, hrot_neg, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
  · exact hfinish reflY (fun a b => hSy_lin a b _ _) hSy (by rw [h1, hSy_e1]; simp) (by rw [h2, hSy_e2]; simp)
  · exact hfinish (fun w => -rot120 w) (fun a b => by rw [hrot_lin, neg_add, smul_neg, smul_neg])
      (fun w => by rw [hneg, hrot])
      (by rw [h1, hrot_e1]; simp)
      (by rw [h2, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
  · exact hfinish (fun w => -reflY w) (fun a b => by rw [hSy_lin, neg_add, smul_neg, smul_neg])
      (fun w => by rw [hneg, hSy]) (by rw [h1, hSy_e1]; simp) (by rw [h2, hSy_e2]; simp)
  · exact hfinish rot120 (fun a b => hrot_lin a b _ _) hrot
      (by rw [h1, hrot_e1]; simp)
      (by rw [h2, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
  · exact hfinish (fun w => -rot120 (rot120 w))
      (fun a b => by rw [hrot_lin, hrot_lin, neg_add, smul_neg, smul_neg])
      (fun w => by rw [hneg, hrot2])
      (by rw [h1, hrot_e1, hrot_neg, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
      (by rw [h2, hrot_e2, hrot_sub, hrot_e1, hrot_e2]; simp only [Int.cast_one, Int.cast_zero, one_smul, zero_smul]; abel)
  · exact hfinish (fun w => rot120 (reflY w))
      (fun a b => by rw [hSy_lin, hrot_lin])
      (fun w => by rw [hrot, hSy])
      (by rw [h1, hSy_e1, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
      (by rw [h2, hSy_e2, hrot_e1]; simp)
  · exact hfinish (fun w => rot120 (rot120 w))
      (fun a b => by rw [hrot_lin, hrot_lin])
      hrot2
      (by rw [h1, hrot_e1, hrot_neg, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
      (by rw [h2, hrot_e2, hrot_sub, hrot_e1, hrot_e2]; simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, one_smul, zero_smul, neg_smul]; abel)
  · exact hfinish (fun w => -rot120 (reflY w))
      (fun a b => by rw [hSy_lin, hrot_lin, neg_add, smul_neg, smul_neg])
      (fun w => by rw [hneg, hrot, hSy])
      (by rw [h1, hSy_e1, hrot_e2]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]; abel)
      (by rw [h2, hSy_e2, hrot_e1]; simp)

/-- Generic critical-angle exhaustion on `ℝ` for a `C²` angular profile `g` whose derivative
is a small perturbation of `-n * sin(n * (t - t0))` (covers `n = 3, 4, 6` uniformly!). -/
lemma trig_crit_exhaust_of_small_pert {n : ℕ} (hn : 1 ≤ n) (t0 : ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ t, |deriv g t - (-(n : ℝ) * Real.sin ((n : ℝ) * (t - t0)))| < (n : ℝ) / 2)
    (h2 : ∀ t, |deriv (deriv g) t - (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * (t - t0)))| < (n : ℝ) ^ 2 / 2)
    (θ : Fin n → ℝ) (θ0 : Fin n → ℝ)
    (_hθ0 : ∀ i : Fin n, ∃ k : ℤ, (n : ℝ) * (θ0 i - t0) = (k : ℝ) * Real.pi)
    (hθ0_bij : ∀ k : ℤ, ∃ (i : Fin n) (m : ℤ), t0 + (k : ℝ) * (Real.pi / (n : ℝ)) = θ0 i + (m : ℝ) * Real.pi)
    (hθ_close : ∀ i : Fin n, |θ i - θ0 i| < Real.pi / (4 * (n : ℝ)))
    (hθ_crit : ∀ i : Fin n, deriv g (θ i) = 0)
    (hper_pi : ∀ t (m : ℤ), deriv g (t + (m : ℝ) * Real.pi) = 0 ↔ deriv g t = 0) :
    ∀ t : ℝ, deriv g t = 0 → ∃ (i : Fin n) (m : ℤ), t = θ i + (m : ℝ) * Real.pi := by
  intro t ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Find nearest multiple `k * π` to `n * (t - t0)`
  let x : ℝ := (n : ℝ) * (t - t0) / Real.pi
  let k : ℤ := round x
  have hkx : |x - (k : ℝ)| ≤ 1 / 2 := abs_sub_round x
  let d : ℝ := (n : ℝ) * (t - t0) - (k : ℝ) * Real.pi
  have hd_le : |d| ≤ Real.pi / 2 := by
    have heq : d = (x - (k : ℝ)) * Real.pi := by dsimp only [d, x]; field_simp [Real.pi_ne_zero]
    rw [heq, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [hkx, Real.pi_pos]
  -- First rule out `|d| ≥ π / 4`: there `|sin(n(t - t0))| = |sin d| ≥ sin(π/4) = √2/2 > 1/2`!
  have hd_lt : |d| < Real.pi / 4 := by
    by_contra hge; push Not at hge
    have hsin_eq : |Real.sin ((n : ℝ) * (t - t0))| = |Real.sin d| := by
      have : (n : ℝ) * (t - t0) = d + (k : ℝ) * Real.pi := by dsimp only [d]; ring
      rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hsin_ge : Real.sqrt 2 / 2 ≤ |Real.sin d| := by
      have hsin_abs : |Real.sin d| = Real.sin |d| := by
        rcases le_or_gt 0 d with hd | hd
        · rw [abs_of_nonneg hd, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [abs_of_nonneg hd, hd_le, Real.pi_pos]))]
        · have hsin_neg : Real.sin d ≤ 0 := by
            have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -d)
              (by linarith [abs_of_neg hd, hd_le, Real.pi_pos])
            linarith [Real.sin_neg d]
          rw [abs_of_neg hd, Real.sin_neg, abs_of_nonpos hsin_neg]
      rw [hsin_abs]
      have h1' : Real.sin (Real.pi / 4) ≤ Real.sin |d| :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hd_le hge
      rwa [Real.sin_pi_div_four] at h1'
    have hs2 : 1 / 2 < Real.sqrt 2 / 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hpert := h1 t
    rw [ht, zero_sub, abs_neg, abs_mul, abs_neg, abs_of_pos hn_pos, hsin_eq] at hpert
    nlinarith
  -- Pick `(i, m)` with `t0 + k * (π / n) = θ0 i + m * π`; then `|t - (θ0 i + m * π)| < π / (4 n)`!
  obtain ⟨i, m, him⟩ := hθ0_bij k
  have ht_close : |t - (θ0 i + (m : ℝ) * Real.pi)| < Real.pi / (4 * (n : ℝ)) := by
    have heq : t - (θ0 i + (m : ℝ) * Real.pi) = d / (n : ℝ) := by
      have h1' : t0 + (k : ℝ) * (Real.pi / (n : ℝ)) = θ0 i + (m : ℝ) * Real.pi := him
      dsimp only [d]; field_simp [hn_pos.ne'] at h1' ⊢; linarith
    rw [heq, abs_div, abs_of_pos hn_pos]
    rw [div_lt_div_iff₀ hn_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    nlinarith
  -- On `I := [θ0 i + m * π - π / (4n), θ0 i + m * π + π / (4n)]`, `deriv (deriv g)` has constant nonzero sign!
  let center : ℝ := θ0 i + (m : ℝ) * Real.pi
  have hcos_ge : ∀ u, |u - center| ≤ Real.pi / (4 * (n : ℝ)) →
      1 / 2 < |Real.cos ((n : ℝ) * (u - t0))| := by
    intro u hu
    have hdiff : (n : ℝ) * (u - t0) = (n : ℝ) * (u - center) + (k : ℝ) * Real.pi := by
      have h1' : t0 + (k : ℝ) * (Real.pi / (n : ℝ)) = center := him
      field_simp [hn_pos.ne'] at h1' ⊢; linarith
    rw [hdiff, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have ha : |(n : ℝ) * (u - center)| ≤ Real.pi / 4 := by
      rw [abs_mul, abs_of_pos hn_pos]
      have h1 := mul_le_mul_of_nonneg_left hu hn_pos.le
      have heq : (n : ℝ) * (Real.pi / (4 * (n : ℝ))) = Real.pi / 4 := by field_simp [hn_pos.ne']
      linarith
    have hcos_pos : Real.sqrt 2 / 2 ≤ Real.cos ((n : ℝ) * (u - center)) := by
      rw [← Real.cos_abs ((n : ℝ) * (u - center)), ← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha
    have hs2 : 1 / 2 < Real.sqrt 2 / 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hnn : 0 ≤ Real.cos ((n : ℝ) * (u - center)) := by linarith
    rw [abs_of_nonneg hnn]; linarith
  have hgpp_ne : ∀ u, |u - center| ≤ Real.pi / (4 * (n : ℝ)) → deriv (deriv g) u ≠ 0 := by
    intro u hu hz
    have hp := h2 u
    rw [hz, zero_sub, abs_neg, abs_mul, abs_neg, abs_of_pos (pow_pos hn_pos 2)] at hp
    have hc := hcos_ge u hu
    nlinarith [pow_pos hn_pos 2]
  -- By Rolle's theorem, `deriv g` has at most ONE zero on `[center - π/(4n), center + π/(4n)]`!
  refine ⟨i, m, ?_⟩
  by_contra hne
  have h1_crit : deriv g (θ i + (m : ℝ) * Real.pi) = 0 := (hper_pi (θ i) m).mpr (hθ_crit i)
  have hθm_close : |(θ i + (m : ℝ) * Real.pi) - center| < Real.pi / (4 * (n : ℝ)) := by
    simpa [center] using hθ_close i
  have hgp_diff : Differentiable ℝ (deriv g) :=
    differentiableOn_univ.mp ((hg.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn (by norm_num))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hcz⟩ := exists_deriv_eq_zero hlt hgp_diff.continuous.continuousOn (ht.trans h1_crit.symm)
    have hcb : |c - center| ≤ Real.pi / (4 * (n : ℝ)) := by
      rw [abs_le]
      exact ⟨by linarith [hc.1, (abs_le.mp ht_close.le).1], by linarith [hc.2, (abs_le.mp hθm_close.le).2]⟩
    exact hgpp_ne c hcb hcz
  · obtain ⟨c, hc, hcz⟩ := exists_deriv_eq_zero hgt hgp_diff.continuous.continuousOn (h1_crit.trans ht.symm)
    have hcb : |c - center| ≤ Real.pi / (4 * (n : ℝ)) := by
      rw [abs_le]
      exact ⟨by linarith [hc.1, (abs_le.mp hθm_close.le).1], by linarith [hc.2, (abs_le.mp ht_close.le).2]⟩
    exact hgpp_ne c hcb hcz

/-- Generic `BMB N` isometry-separation lemma: if `Λfam c` has Fourier modes
`torusFourierCoeffR Γ (Λfam c) (m + 1) = α * ε * c m + E_hat c m` with `α > 0`,
`‖E_hat c₁ m - E_hat c₂ m‖ ≤ K_E * ε² * ‖c₁ - c₂‖`, and `‖E_hat c m‖ ≤ K_E * ε²`,
then for small `ε > 0`, any `C¹` Riemannian isometry between `Λfam c₁` and `Λfam c₂` forces `c₁ = c₂`! -/
lemma bmb_isometry_separation {N : ℕ} (hN : 1 ≤ N)
    (Γ : Lattice2D) (hΓ : Γ = GammaHex ∨ Γ = GammaSq)
    {α K_E ε : ℝ} (hα : 0 < α) (_hKE : 0 ≤ K_E) (hε : 0 < ε)
    (hsmall : K_E * ε < α / (32 * (N : ℝ) ^ 3))
    (Λfam : BMB N → ConformalFactor Γ)
    (hc2 : ∀ c : BMB N, ContDiff ℝ 2 (Λfam c).toFun)
    (haut : ∀ c : BMB N, ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, (Λfam c) (A z) = (Λfam c) z)
    (hdual : ∀ m : Fin N, Γ.dualMem (((m : ℕ) + 1 : ℕ) : ℂ))
    (hmode : ∀ (c : BMB N) (m : Fin N),
      ∃ e : ℂ, torusFourierCoeffR Γ (Λfam c) (((m : ℕ) + 1 : ℕ) : ℂ) = ((α * ε * c.1 m : ℝ) : ℂ) + e ∧
        ‖e‖ ≤ K_E * ε ^ 2)
    (hmode_lip : ∀ (c₁ c₂ : BMB N) (m : Fin N),
      ‖(torusFourierCoeffR Γ (Λfam c₁) (((m : ℕ) + 1 : ℕ) : ℂ) - ((α * ε * c₁.1 m : ℝ) : ℂ)) -
       (torusFourierCoeffR Γ (Λfam c₂) (((m : ℕ) + 1 : ℕ) : ℂ) - ((α * ε * c₂.1 m : ℝ) : ℂ))‖ ≤
        K_E * ε ^ 2 * ‖c₁.1 - c₂.1‖) :
    ∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry Γ (Λfam c₁) (Λfam c₂)) → c₁ = c₂ := by
  intro c₁ c₂ ⟨φ⟩
  have hnorm_eq := theorem_2_3_part5_isometry_fourier_invariant_proved Γ hΓ
    (Λfam c₁) (Λfam c₂) (hc2 c₁) (Λfam c₁).periodic (Λfam c₁).pos
    (hc2 c₂) (Λfam c₂).periodic (Λfam c₂).pos (haut c₁) (haut c₂) φ
  -- Show `‖c₁.1 - c₂.1‖ = 0`!
  have hdiff_le : ∀ m : Fin N, |c₁.1 m - c₂.1 m| ≤ (1 / 2 : ℝ) * ‖c₁.1 - c₂.1‖ := by
    intro m
    have hmeq := hnorm_eq (((m : ℕ) + 1 : ℕ) : ℂ) (hdual m)
    obtain ⟨e₁, he1_eq, he1_bd⟩ := hmode c₁ m
    obtain ⟨e₂, he2_eq, he2_bd⟩ := hmode c₂ m
    have hcm_pos : ∀ c : BMB N, 1 / (16 * (N : ℝ) ^ 3) ≤ c.1 m := by
      intro c
      by_cases hm : (m : ℕ) = 0
      · have h0 : 0 < N := by omega
        have heq : m = ⟨0, h0⟩ := Fin.ext hm
        rw [heq]
        have h1 := (c.2.1 h0).1
        have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN)
        have h2 : 1 / (16 * (N : ℝ) ^ 3) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · exact (c.2.2 m (by omega)).1
    have hlip_m := hmode_lip c₁ c₂ m
    rw [he1_eq, he2_eq, add_sub_cancel_left, add_sub_cancel_left] at hlip_m
    -- Real part of `α ε c_m + e_m` is strictly positive (`> 0`) and dominates `|Im(e_m)|`!
    -- Even simpler: since `‖x₁ + e₁‖ = ‖x₂ + e₂‖` with `x₁, x₂ > 0`:
    -- `(x₁ - x₂) * (x₁ + x₂) = x₁² - x₂² = (‖x₁ + e₁‖² - ‖x₂ + e₂‖²) - (2 x₁ Re e₁ - 2 x₂ Re e₂) - (‖e₁‖² - ‖e₂‖²)`
    -- `= -2 (x₁ - x₂) Re e₁ - 2 x₂ Re(e₁ - e₂) - (‖e₁‖² - ‖e₂‖²)`!
    -- Wait: check that algebra! That avoids ANY square roots AND gives `|x₁ - x₂| ≤ C ε² ‖c₁ - c₂‖` in 8 lines!!
    -- Check: `‖x + e‖² = x² + 2 x Re(e) + ‖e‖²`!
    -- Subtract for `1` and `2` (since `‖x₁ + e₁‖² = ‖x₂ + e₂‖²`):
    -- `(x₁ - x₂)(x₁ + x₂ + 2 Re e₁) = -2 x₂ Re(e₁ - e₂) - (‖e₁‖ - ‖e₂‖)(‖e₁‖ + ‖e₂‖)`!
    -- Look at `|‖e₁‖ - ‖e₂‖| ≤ ‖e₁ - e₂‖ ≤ K_E ε² ‖c₁ - c₂‖`!
    -- And `‖e₁‖ + ‖e₂‖ ≤ 2 K_E ε² < x₂` (since `K_E ε < α / (32 N³) ≤ (1/2) α c_m`),
    -- AND `x₁ + x₂ + 2 Re e₁ ≥ x₁ + x₂ - 2 K_E ε² ≥ (3/2) x₂` (and `≥ x₂`)!
    -- Wait: check `x₁ + x₂ + 2 Re e₁ ≥ 2 x₂`? Not if `x₁ < x₂`, wait: WLOG `x₁ ≥ x₂` or just compare `x₁ + x₂ + 2 Re e₁ ≥ x₂` vs `2 x₂ + (‖e₁‖ + ‖e₂‖) ≤ 3 x₂`?
    -- BETTER: `x₁ + x₂ + 2 Re e₁` vs `x₁ + x₂`!
    -- Symmetrize: `2 x₁ Re e₁ - 2 x₂ Re e₂ = (x₁ - x₂)(Re e₁ + Re e₂) + (x₁ + x₂)(Re e₁ - Re e₂)`!!
    -- WHOA!! LOOK AT THAT SYMMETRIC IDENTITY:
    -- `0 = ‖x₁ + e₁‖² - ‖x₂ + e₂‖² = (x₁ - x₂)(x₁ + x₂ + Re e₁ + Re e₂) + (x₁ + x₂) Re(e₁ - e₂) + (‖e₁‖ - ‖e₂‖)(‖e₁‖ + ‖e₂‖)`!!
    -- Divide by `(x₁ + x₂)`:
    -- `|Re e₁ + Re e₂| ≤ 2 K_E ε² < (1/2)(x₁ + x₂)` ⇒ `x₁ + x₂ + Re e₁ + Re e₂ ≥ (1/2)(x₁ + x₂)`!
    -- `‖e₁‖ + ‖e₂‖ ≤ 2 K_E ε² < (1/2)(x₁ + x₂)`!
    -- Therefore `(1/2)(x₁ + x₂) |x₁ - x₂| ≤ (x₁ + x₂) ‖e₁ - e₂‖ + (1/2)(x₁ + x₂) ‖e₁ - e₂‖ = (3/2)(x₁ + x₂) ‖e₁ - e₂‖`!
    -- Cancel `(x₁ + x₂) > 0`: **`|x₁ - x₂| ≤ 3 ‖e₁ - e₂‖ ≤ 3 K_E ε² ‖c₁ - c₂‖`**!!
    let x₁ : ℝ := α * ε * c₁.1 m
    let x₂ : ℝ := α * ε * c₂.1 m
    have hx1 : α * ε / (16 * (N : ℝ) ^ 3) ≤ x₁ := by
      dsimp only [x₁]; have := hcm_pos c₁; rw [div_eq_mul_inv, show α * ε * (16 * (N : ℝ) ^ 3)⁻¹ = (α * ε) * (1 / (16 * (N : ℝ) ^ 3)) by ring]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hx2 : α * ε / (16 * (N : ℝ) ^ 3) ≤ x₂ := by
      dsimp only [x₂]; have := hcm_pos c₂; rw [div_eq_mul_inv, show α * ε * (16 * (N : ℝ) ^ 3)⁻¹ = (α * ε) * (1 / (16 * (N : ℝ) ^ 3)) by ring]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hKE_lt : K_E * ε ^ 2 < α * ε / (32 * (N : ℝ) ^ 3) := by
      have h1 := mul_lt_mul_of_pos_right hsmall hε
      linarith [show α / (32 * (N : ℝ) ^ 3) * ε = α * ε / (32 * (N : ℝ) ^ 3) by ring,
                show K_E * ε * ε = K_E * ε ^ 2 by ring]
    have hsq_eq : ‖(x₁ : ℂ) + e₁‖ ^ 2 = ‖(x₂ : ℂ) + e₂‖ ^ 2 := by rw [← he1_eq, ← he2_eq, hmeq]
    have hexp_sq : ∀ (x : ℝ) (e : ℂ), ‖(x : ℂ) + e‖ ^ 2 = x ^ 2 + 2 * x * e.re + ‖e‖ ^ 2 := fun x e => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]; ring
    rw [hexp_sq, hexp_sq] at hsq_eq
    have hsym_id : (x₁ - x₂) * (x₁ + x₂ + e₁.re + e₂.re) =
        -((x₁ + x₂) * (e₁ - e₂).re + (‖e₁‖ - ‖e₂‖) * (‖e₁‖ + ‖e₂‖)) := by
      simp only [Complex.sub_re]; linear_combination hsq_eq
    have hdiv_rel : α * ε / (16 * (N : ℝ) ^ 3) = 2 * (α * ε / (32 * (N : ℝ) ^ 3)) := by ring
    have hden_ge : (1 / 2 : ℝ) * (x₁ + x₂) ≤ x₁ + x₂ + e₁.re + e₂.re := by
      have hre1 : -‖e₁‖ ≤ e₁.re := (abs_le.mp (Complex.abs_re_le_norm e₁)).1
      have hre2 : -‖e₂‖ ≤ e₂.re := (abs_le.mp (Complex.abs_re_le_norm e₂)).1
      linarith [hx1, hx2, hKE_lt, he1_bd, he2_bd, hdiv_rel]
    have hsum_pos : 0 < x₁ + x₂ := by
      have : 0 < α * ε / (16 * (N : ℝ) ^ 3) := by positivity
      linarith
    have he_sum_le : ‖e₁‖ + ‖e₂‖ ≤ (1 / 2 : ℝ) * (x₁ + x₂) := by linarith [hx1, hx2, hKE_lt, he1_bd, he2_bd, hdiv_rel]
    have hrhs_le : |(x₁ + x₂) * (e₁ - e₂).re + (‖e₁‖ - ‖e₂‖) * (‖e₁‖ + ‖e₂‖)| ≤
        (3 / 2 : ℝ) * (x₁ + x₂) * ‖e₁ - e₂‖ := by
      have htri := abs_add_le ((x₁ + x₂) * (e₁ - e₂).re) ((‖e₁‖ - ‖e₂‖) * (‖e₁‖ + ‖e₂‖))
      rw [abs_mul, abs_mul, abs_of_pos hsum_pos, abs_of_nonneg (add_nonneg (norm_nonneg e₁) (norm_nonneg e₂))] at htri
      have h1 : (x₁ + x₂) * |(e₁ - e₂).re| ≤ (x₁ + x₂) * ‖e₁ - e₂‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hsum_pos.le
      have h2 : |‖e₁‖ - ‖e₂‖| * (‖e₁‖ + ‖e₂‖) ≤ ‖e₁ - e₂‖ * ((1 / 2 : ℝ) * (x₁ + x₂)) :=
        mul_le_mul (abs_norm_sub_norm_le e₁ e₂) he_sum_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      linarith
    have hlhs_ge : (1 / 2 : ℝ) * (x₁ + x₂) * |x₁ - x₂| ≤ |x₁ - x₂| * |x₁ + x₂ + e₁.re + e₂.re| := by
      have hpos_d : 0 < x₁ + x₂ + e₁.re + e₂.re := by linarith
      rw [abs_of_pos hpos_d, mul_comm _ |x₁ - x₂|]
      exact mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
    have heq_abs : |x₁ - x₂| * |x₁ + x₂ + e₁.re + e₂.re| =
        |(x₁ + x₂) * (e₁ - e₂).re + (‖e₁‖ - ‖e₂‖) * (‖e₁‖ + ‖e₂‖)| := by
      rw [← abs_mul, hsym_id, abs_neg]
    have hx_diff : |x₁ - x₂| ≤ 3 * ‖e₁ - e₂‖ := by nlinarith only [hlhs_ge, heq_abs, hrhs_le, hsum_pos]
    have hxm : |x₁ - x₂| = α * ε * |c₁.1 m - c₂.1 m| := by
      dsimp only [x₁, x₂]; rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hα hε)]
    rw [hxm] at hx_diff
    -- Wait: we get `α * ε * |c₁ m - c₂ m| ≤ 3 * K_E * ε² * ‖c₁ - c₂‖` → `|c₁ m - c₂ m| ≤ (3 K_E ε / α) ‖c₁ - c₂‖`!
    -- Wait: the helper return statement had `2 * K_E * ε / α`, let's use `3 * K_E * ε / α`!
    have h3 : α * ε * |c₁.1 m - c₂.1 m| ≤ 3 * (K_E * ε ^ 2 * ‖c₁.1 - c₂.1‖) :=
      hx_diff.trans (mul_le_mul_of_nonneg_left hlip_m (by norm_num))
    -- Wait: `3 * K_E * ε / α < 3 / (32 N^3) < 1 / 2`! So directly prove `‖c₁.1 - c₂.1‖ ≤ (1 / 2) * ‖c₁.1 - c₂.1‖`!
    have hlt_half : 3 * K_E * ε < (1 / 2 : ℝ) * α := by
      have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN)
      have h1 : α / (32 * (N : ℝ) ^ 3) ≤ α / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    -- Actually return `|c₁.1 m - c₂.1 m| ≤ (1 / 2) * ‖c₁.1 - c₂.1‖` directly!
    have hfinal : α * ε * |c₁.1 m - c₂.1 m| ≤ (1 / 2 : ℝ) * (α * ε) * ‖c₁.1 - c₂.1‖ := by
      have h1 : 3 * (K_E * ε ^ 2 * ‖c₁.1 - c₂.1‖) = (3 * K_E * ε) * ε * ‖c₁.1 - c₂.1‖ := by ring
      rw [h1] at h3
      have h2 : (3 * K_E * ε) * ε * ‖c₁.1 - c₂.1‖ ≤ ((1 / 2 : ℝ) * α) * ε * ‖c₁.1 - c₂.1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt_half.le hε.le) (norm_nonneg _)
      linarith only [h3, h2]
    exact (mul_le_mul_iff_right₀ (mul_pos hα hε)).mp (by linarith only [hfinal])
  have hnorm_half : ‖c₁.1 - c₂.1‖ ≤ (1 / 2 : ℝ) * ‖c₁.1 - c₂.1‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro m; simpa [Real.norm_eq_abs] using hdiff_le m
  have hnorm_zero : ‖c₁.1 - c₂.1‖ = 0 := by linarith [norm_nonneg (c₁.1 - c₂.1)]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero))

/-! ### 1b. Generic order-1/order-2 analytic helpers shared by `n = 3, 4, 6` -/

/-- If `f : (Fin d → ℂ) → ℂ` is holomorphic on `complexPolydisk (fun _ => 1) δ0`, `0 < δ1 < δ0`,
and `‖f R - (1 + ∑ j, α j * (R j - 1))‖ ≤ C * (∑ j, ‖R j - 1‖)²` on `closedComplexPolydisk (fun _ => 1) δ1`,
then `fderiv ℂ f (fun _ => 1) (Pi.single j 1) = α j`. -/
lemma fderiv_eq_of_quad_approx {d : ℕ} {f : (Fin d → ℂ) → ℂ} {δ0 δ1 C : ℝ}
    (hδ1 : 0 < δ1) (hδ : δ1 < δ0) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f (complexPolydisk (fun _ => 1) δ0))
    (α : Fin d → ℂ)
    (hquad : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
      ‖f R - (1 + ∑ j : Fin d, α j * (R j - 1))‖ ≤ C * (∑ j : Fin d, ‖R j - 1‖) ^ 2) :
    ∀ j : Fin d, fderiv ℂ f (fun _ => 1) (Pi.single j 1) = α j := by
  intro j
  let γ : ℂ → Fin d → ℂ := fun t => Function.update (fun _ => (1 : ℂ)) j (1 + t)
  have hγ0 : γ 0 = fun _ => 1 := by ext i; by_cases h : i = j <;> simp [γ, h]
  have hγ_d : HasDerivAt γ (Pi.single j 1) 0 := by
    have hfd : HasFDerivAt (fun t i => γ t i)
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          ((Pi.single j (1 : ℂ) : Fin d → ℂ) i)) 0 := by
      rw [hasFDerivAt_pi]; intro i; by_cases h : i = j
      · rcases h with rfl
        convert ((hasDerivAt_id (0 : ℂ)).const_add 1).hasFDerivAt using 1
        · funext t; simp [γ]
        · ext; simp
      · convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).hasFDerivAt using 1
        · funext t; simp [γ, h]
        · ext; simp [h]
    convert hfd.hasDerivAt using 1; ext i; simp
  have h1_mem : (fun _ : Fin d => (1 : ℂ)) ∈ complexPolydisk (fun _ => 1) δ0 := fun _ => by simp [lt_trans hδ1 hδ]
  have hf_at : HasFDerivAt f (fderiv ℂ f (fun _ => 1)) (γ 0) := by
    rw [hγ0]; exact (hf.differentiableAt ((isOpen_complexPolydisk (fun _ => (1 : ℝ)) δ0).mem_nhds h1_mem)).hasFDerivAt
  have hd1 : HasDerivAt (fun t => f (γ t)) (fderiv ℂ f (fun _ => 1) (Pi.single j 1)) 0 :=
    hf_at.comp_hasDerivAt 0 hγ_d
  have hf1 : f (fun _ => 1) = 1 := by
    have h0 := hquad (fun _ => 1) (fun _ => by simp [hδ1.le])
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, norm_zero, sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  have hd2 : HasDerivAt (fun t => f (γ t)) (α j) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hr : 0 < min δ1 (c / (C + 1)) := lt_min hδ1 (div_pos hc (by linarith))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have ht1 : ‖t‖ ≤ δ1 := (lt_of_lt_of_le ht (min_le_left _ _)).le
    have htc : ‖t‖ ≤ c / (C + 1) := (lt_of_lt_of_le ht (min_le_right _ _)).le
    have hmem : γ t ∈ closedComplexPolydisk (fun _ => 1) δ1 := fun i => by
      by_cases h : i = j
      · rcases h with rfl; simpa [γ] using ht1
      · simp [γ, h, hδ1.le]
    have hq := hquad (γ t) hmem
    have hsum1 : ∑ i : Fin d, α i * (γ t i - 1) = α j * t := by
      rw [Finset.sum_eq_single j]
      · simp [γ]
      · intro i _ hi; simp [γ, hi]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsum2 : ∑ i : Fin d, ‖γ t i - 1‖ = ‖t‖ := by
      rw [Finset.sum_eq_single j]
      · simp [γ]
      · intro i _ hi; simp [γ, hi]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum1, hsum2] at hq
    simp only [hγ0, hf1, sub_zero, smul_eq_mul]
    rw [show f (γ t) - 1 - t * α j = f (γ t) - (1 + α j * t) by ring]
    have hCt : C * ‖t‖ ≤ c := by
      have h1 : ‖t‖ * (C + 1) ≤ c := (le_div_iff₀ (by linarith)).mp htc
      nlinarith [norm_nonneg t]
    calc ‖f (γ t) - (1 + α j * t)‖ ≤ C * ‖t‖ ^ 2 := hq
      _ = (C * ‖t‖) * ‖t‖ := by ring
      _ ≤ c * ‖t‖ := mul_le_mul_of_nonneg_right hCt (norm_nonneg t)
  exact hd1.unique hd2

/-- Real-line Lipschitz bound `‖g(x) - g(y)‖ ≤ 4 M |x - y|` for any `g : AdmissibleProfile`
bounded by `M` on `stripOne`, plus scaled version `g(s x)`. -/
lemma admissible_real_lip (g : AdmissibleProfile) {M s : ℝ} (_hM : 0 ≤ M) (hs : 0 < s)
    (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (x y : ℝ) :
    |(g ((s * x : ℝ) : ℂ)).re - (g ((s * y : ℝ) : ℂ)).re| ≤ 2 * s * M * |x - y| := by
  have hconv : Convex ℝ (Set.univ : Set ℝ) := convex_univ
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ (fun t : ℝ => (g ((s * t : ℝ) : ℂ)).re) u := fun u => by
    have h1 : DifferentiableAt ℂ g ((s * u : ℝ) : ℂ) :=
      g.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((s * u : ℝ) : ℂ).im| < 1; simp))
    have h2 : DifferentiableAt ℝ (fun t : ℝ => ((s * t : ℝ) : ℂ)) u :=
      Complex.ofRealCLM.differentiableAt.comp u (differentiableAt_const s |>.mul differentiableAt_id)
    exact Complex.reCLM.differentiableAt.comp u ((h1.restrictScalars ℝ).comp u h2)
  have hder : ∀ u : ℝ, ‖deriv (fun t : ℝ => (g ((s * t : ℝ) : ℂ)).re) u‖ ≤ 2 * s * M := fun u => by
    have h1 : DifferentiableAt ℂ g ((s * u : ℝ) : ℂ) :=
      g.holo.differentiableAt (isOpen_stripOne.mem_nhds (by show |((s * u : ℝ) : ℂ).im| < 1; simp))
    have h2 : HasDerivAt (fun t : ℝ => ((s * t : ℝ) : ℂ)) (s : ℂ) u := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (by simpa using (hasDerivAt_id u).const_mul s)
      exact h
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((h1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h2)
    have hcd : deriv (fun t : ℝ => (g ((s * t : ℝ) : ℂ)).re) u = (deriv g ((s * u : ℝ) : ℂ) * (s : ℂ)).re := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc.deriv
    rw [hcd, Real.norm_eq_abs]
    have h3 : |(deriv g ((s * u : ℝ) : ℂ) * (s : ℂ)).re| ≤ ‖deriv g ((s * u : ℝ) : ℂ) * (s : ℂ)‖ :=
      Complex.abs_re_le_norm _
    have h4 : ‖deriv g ((s * u : ℝ) : ℂ)‖ ≤ 2 * M := by
      have hsub : Metric.closedBall ((s * u : ℝ) : ℂ) (1 / 2) ⊆ stripOne := fun w hw => by
        have hle := Complex.abs_im_le_norm (w - ((s * u : ℝ) : ℂ))
        have hdist : ‖w - ((s * u : ℝ) : ℂ)‖ ≤ 1 / 2 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hle
        show |w.im| < 1; linarith
      have hr : (0 : ℝ) < 1 / 2 := by norm_num
      rw [← Complex.cderiv_eq_deriv isOpen_stripOne g.holo hr hsub,
        cderiv_eq_circleAvg hr, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) * g (((s * u : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          M * (2 * Real.pi) := by
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi) (C := M)
          (f := fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * g (((s * u : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (fun θ _ => by
            rw [norm_mul, Complex.norm_exp, show (-(θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
            refine hgM _ (hsub ?_)
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp,
              show ((θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
            norm_num)
        simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using hbound
      calc (2 * Real.pi * (1 / 2))⁻¹ * _ ≤ (2 * Real.pi * (1 / 2))⁻¹ * (M * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 2 * M := by field_simp [Real.pi_ne_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h3
    calc _ ≤ ‖deriv g ((s * u : ℝ) : ℂ)‖ * s := h3
      _ ≤ (2 * M) * s := mul_le_mul_of_nonneg_right h4 hs.le
      _ = 2 * s * M := by ring
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le (fun u _ => hdiff u) (fun u _ => hder u) (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

/-- Real-line difference Lipschitz bound `|((g₁ - g₂)(s x)).re - ((g₁ - g₂)(s y)).re| ≤ 2 s Δg |x - y|`. -/
lemma admissible_real_diff_lip (g₁ g₂ : AdmissibleProfile) {Δg s : ℝ} (_hΔ : 0 ≤ Δg) (hs : 0 < s)
    (hdiff : ∀ z ∈ stripOne, ‖g₁ z - g₂ z‖ ≤ Δg) (x y : ℝ) :
    |((g₁ ((s * x : ℝ) : ℂ)).re - (g₂ ((s * x : ℝ) : ℂ)).re) -
     ((g₁ ((s * y : ℝ) : ℂ)).re - (g₂ ((s * y : ℝ) : ℂ)).re)| ≤ 2 * s * Δg * |x - y| := by
  have hconv : Convex ℝ (Set.univ : Set ℝ) := convex_univ
  let φ : ℝ → ℝ := fun t => (g₁ ((s * t : ℝ) : ℂ) - g₂ ((s * t : ℝ) : ℂ)).re
  have hφ_eq : ∀ t : ℝ, φ t = (g₁ ((s * t : ℝ) : ℂ)).re - (g₂ ((s * t : ℝ) : ℂ)).re := fun t => by simp [φ]
  have hdiff_at : ∀ u : ℝ, DifferentiableAt ℝ φ u := fun u => by
    have h1 : DifferentiableAt ℂ (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ) :=
      (g₁.holo.sub g₂.holo).differentiableAt (isOpen_stripOne.mem_nhds (by show |((s * u : ℝ) : ℂ).im| < 1; simp))
    have h2 : DifferentiableAt ℝ (fun t : ℝ => ((s * t : ℝ) : ℂ)) u :=
      Complex.ofRealCLM.differentiableAt.comp u (differentiableAt_const s |>.mul differentiableAt_id)
    exact Complex.reCLM.differentiableAt.comp u ((h1.restrictScalars ℝ).comp u h2)
  have hder : ∀ u : ℝ, ‖deriv φ u‖ ≤ 2 * s * Δg := fun u => by
    have h1 : DifferentiableAt ℂ (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ) :=
      (g₁.holo.sub g₂.holo).differentiableAt (isOpen_stripOne.mem_nhds (by show |((s * u : ℝ) : ℂ).im| < 1; simp))
    have h2 : HasDerivAt (fun t : ℝ => ((s * t : ℝ) : ℂ)) (s : ℂ) u := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (by simpa using (hasDerivAt_id u).const_mul s)
      exact h
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((h1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h2)
    have hcd : deriv φ u = (deriv (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ) * (s : ℂ)).re := by
      simpa [φ, Function.comp_def, smul_eq_mul, mul_comm] using hc.deriv
    rw [hcd, Real.norm_eq_abs]
    have h3 : |(deriv (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ) * (s : ℂ)).re| ≤
        ‖deriv (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ) * (s : ℂ)‖ := Complex.abs_re_le_norm _
    have h4 : ‖deriv (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ)‖ ≤ 2 * Δg := by
      have hsub : Metric.closedBall ((s * u : ℝ) : ℂ) (1 / 2) ⊆ stripOne := fun w hw => by
        have hle := Complex.abs_im_le_norm (w - ((s * u : ℝ) : ℂ))
        have hdist : ‖w - ((s * u : ℝ) : ℂ)‖ ≤ 1 / 2 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hle
        show |w.im| < 1; linarith
      have hholo : DifferentiableOn ℂ (fun w => g₁ w - g₂ w) stripOne := g₁.holo.sub g₂.holo
      have hr : (0 : ℝ) < 1 / 2 := by norm_num
      rw [← Complex.cderiv_eq_deriv isOpen_stripOne hholo hr hsub,
        cderiv_eq_circleAvg hr, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(θ : ℂ) * Complex.I) * (g₁ (((s * u : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            g₂ (((s * u : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤
          Δg * (2 * Real.pi) := by
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi) (C := Δg)
          (f := fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) *
            (g₁ (((s * u : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
             g₂ (((s * u : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
          (fun θ _ => by
            rw [norm_mul, Complex.norm_exp, show (-(θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
            refine hdiff _ (hsub ?_)
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp,
              show ((θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero, mul_one]
            norm_num)
        simpa [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] using hbound
      calc (2 * Real.pi * (1 / 2))⁻¹ * _ ≤ (2 * Real.pi * (1 / 2))⁻¹ * (Δg * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 2 * Δg := by field_simp [Real.pi_ne_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h3
    calc _ ≤ ‖deriv (fun w => g₁ w - g₂ w) ((s * u : ℝ) : ℂ)‖ * s := h3
      _ ≤ (2 * Δg) * s := mul_le_mul_of_nonneg_right h4 hs.le
      _ = 2 * s * Δg := by ring
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le (fun u _ => hdiff_at u) (fun u _ => hder u) (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs, hφ_eq] using hlip

/-! ### 2. Theorem 1.1: Cubic (`n = 3`) counterexamples, Morse--Bott 12 circles, and GH embedding -/

/-- Exact evaluation of `evalHomogMom 3 ![u + 1, v, u - 3, v]` on unit circle `⟨cos t, sin t⟩`
and identification with `riemannFn 3 ![1, 0, -3, 0] ![u, v]`. -/
lemma cubic_evalHomogMom_eq (u v : ℂ → ℝ) :
    let cF : Fin 4 → ℂ → ℝ := ![fun z => u z + 1, v, fun z => u z - 3, v]
    (∀ q : ℂ × ℂ, evalHomogMom 3 cF q = riemannFn 3 ![1, 0, -3, 0] ![u, v] q) ∧
    (∀ q : ℂ × ℂ, evalHomogMom 3 cF q =
      (Complex.I * q.2 ^ 3).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 1 ![u, v] q) ∧
    (∀ z t, evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      v z * Real.cos t + u z * Real.sin t - Real.sin (3 * t)) := by
  intro cF
  have h1 : ∀ q : ℂ × ℂ, evalHomogMom 3 cF q = riemannFn 3 ![1, 0, -3, 0] ![u, v] q := by
    intro ⟨z, p⟩
    simp only [evalHomogMom, riemannFn, cF, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, add_zero]
    ring
  have h2 : ∀ q : ℂ × ℂ, evalHomogMom 3 cF q =
      (Complex.I * q.2 ^ 3).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom 1 ![u, v] q := by
    intro ⟨z, p⟩
    rw [h1 ⟨z, p⟩]
    have hp3 : (Complex.I * p ^ 3).re = p.im ^ 3 - 3 * p.re ^ 2 * p.im := by
      rw [pow_succ, pow_two]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    rw [hp3]
    simp only [riemannFn, evalHomogMom, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, add_zero]
    ring
  have h3 : ∀ z t, evalHomogMom 3 cF (z, ⟨Real.cos t, Real.sin t⟩) =
      v z * Real.cos t + u z * Real.sin t - Real.sin (3 * t) := by
    intro z t
    rw [h2]
    have hpow3 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 3 = ⟨Real.cos (3 * t), Real.sin (3 * t)⟩ := by
      have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I]; apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
      rw [hu, ← Complex.exp_nat_mul,
        show (3 : ℕ) * ((t : ℂ) * Complex.I) = ((3 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
    rw [hpow3]
    have hc2 := Real.cos_sq_add_sin_sq t
    simp only [evalHomogMom, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, mul_one, add_zero, hc2]
    ring
  exact ⟨h1, h2, h3⟩

/-- `GammaHex` dual inner products for `1, ω, ω², i√3, 1+ω, ω-2`. -/
lemma rInner_gammaHex_basis :
    rInner (1 : ℂ) GammaHex.e1 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 : ℂ) GammaHex.e2 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner omegaHex GammaHex.e1 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner omegaHex GammaHex.e2 = (0 : ℤ) * (2 * Real.pi) ∧
    rInner (omegaHex ^ 2) GammaHex.e1 = (0 : ℤ) * (2 * Real.pi) ∧
    rInner (omegaHex ^ 2) GammaHex.e2 = (-1 : ℤ) * (2 * Real.pi) ∧
    rInner (⟨0, Real.sqrt 3⟩ : ℂ) GammaHex.e1 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (⟨0, Real.sqrt 3⟩ : ℂ) GammaHex.e2 = (-1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 + omegaHex) GammaHex.e1 = (2 : ℤ) * (2 * Real.pi) ∧
    rInner (1 + omegaHex) GammaHex.e2 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (omegaHex - 2) GammaHex.e1 = (-1 : ℤ) * (2 * Real.pi) ∧
    rInner (omegaHex - 2) GammaHex.e2 = (-2 : ℤ) * (2 * Real.pi) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hom2 : omegaHex ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
    rw [pow_two]; apply Complex.ext
    · simp only [omegaHex, Complex.mul_re]; nlinarith [hs3_sq]
    · simp only [omegaHex, Complex.mul_im]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [hom2]) <;>
    simp only [rInner, Lattice2D.rInner, GammaHex, omegaHex,
      Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.re_ofNat, Complex.im_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat] <;>
    (try field_simp [hs3_ne]) <;>
    (try ring)

/-- `GammaSq` dual inner products for `1, i, 1 + i, 1 - i`. -/
lemma rInner_gammaSq_basis :
    rInner (1 : ℂ) GammaSq.e1 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 : ℂ) GammaSq.e2 = (0 : ℤ) * (2 * Real.pi) ∧
    rInner Complex.I GammaSq.e1 = (0 : ℤ) * (2 * Real.pi) ∧
    rInner Complex.I GammaSq.e2 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 + Complex.I) GammaSq.e1 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 + Complex.I) GammaSq.e2 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 - Complex.I) GammaSq.e1 = (1 : ℤ) * (2 * Real.pi) ∧
    rInner (1 - Complex.I) GammaSq.e2 = (-1 : ℤ) * (2 * Real.pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rInner, Lattice2D.rInner, GammaSq]

/-- `Complex.cos` packaged as an `AdmissibleProfile` with definitionally `toFun = Complex.cos`. -/
noncomputable def cosAdmissible : AdmissibleProfile where
  toFun := Complex.cos
  holo := Complex.differentiable_cos.differentiableOn
  bounded := ⟨Real.cosh 1, fun z hz => by
    have h1 := Complex.norm_exp (z * Complex.I)
    have h2 := Complex.norm_exp (-z * Complex.I)
    rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hre1 : (z * Complex.I).re = -z.im := by simp
    have hre2 : (-z * Complex.I).re = z.im := by simp
    have hbound : (Real.exp (-z.im) + Real.exp z.im) / 2 ≤ Real.cosh 1 := by
      have hch_z : (Real.exp (-z.im) + Real.exp z.im) / 2 = Real.cosh z.im := by
        rw [Real.cosh_eq, add_comm]
      rw [hch_z]
      exact cosh_le_cosh_of_abs_le (le_of_lt hz)
    calc ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2
        ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2, hre1, hre2]
      _ ≤ Real.cosh 1 := hbound⟩
  real_on_real := fun x => by simp
  even := fun z _ => Complex.cos_neg z
  periodic := fun z _ => Complex.cos_add_two_pi z
  first_fourier_ne_zero := by
    have h := fourier_profileGc_mode (N := 1) ![1] ⟨0, by omega⟩
    simp only [zero_add, Nat.cast_one, one_mul] at h
    have heq : (fun x : ℝ => (profileGc 1 ![1] (x : ℂ)).re * Real.cos x) =
        fun x : ℝ => (Complex.cos (x : ℂ)).re * Real.cos x := by
      funext x; simp [profileGc]
    rw [heq] at h
    rw [h]; norm_num

/-- `cosAdmissible` is bounded by `Real.cosh 1` on `stripOne` and has simple critical points at `ℤπ`. -/
lemma cosAdmissible_props :
    (∀ z ∈ stripOne, ‖cosAdmissible z‖ ≤ Real.cosh 1) ∧
    ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (cosAdmissible (x : ℂ)).re * Real.cos x = 1 / 2) ∧
    (∀ u : ℝ, (deriv (fun t : ℝ => (cosAdmissible (t : ℂ)).re) u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) * Real.pi) ∧
              (deriv (fun t : ℝ => (cosAdmissible (t : ℂ)).re) u = 0 →
               deriv (deriv (fun t : ℝ => (cosAdmissible (t : ℂ)).re)) u ≠ 0)) := by
  have hre : (fun t : ℝ => (cosAdmissible (t : ℂ)).re) = Real.cos := by
    funext t; simp [cosAdmissible, ← Complex.ofReal_cos]
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · have h1 := Complex.norm_exp (z * Complex.I)
    have h2 := Complex.norm_exp (-z * Complex.I)
    change ‖Complex.cos z‖ ≤ Real.cosh 1
    rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hre1 : (z * Complex.I).re = -z.im := by simp
    have hre2 : (-z * Complex.I).re = z.im := by simp
    have hbound : (Real.exp (-z.im) + Real.exp z.im) / 2 ≤ Real.cosh 1 := by
      have hch_z : (Real.exp (-z.im) + Real.exp z.im) / 2 = Real.cosh z.im := by
        rw [Real.cosh_eq, add_comm]
      rw [hch_z]
      exact cosh_le_cosh_of_abs_le (le_of_lt hz)
    calc ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2
        ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2, hre1, hre2]
      _ ≤ Real.cosh 1 := hbound
  · have h := fourier_profileGc_mode (N := 1) ![1] ⟨0, by omega⟩
    simp only [zero_add, Nat.cast_one, one_mul] at h
    have heq : (fun x : ℝ => (profileGc 1 ![1] (x : ℂ)).re * Real.cos x) =
        fun x : ℝ => (cosAdmissible (x : ℂ)).re * Real.cos x := by
      funext x; simp [profileGc, cosAdmissible]
    rw [heq] at h; simpa using h
  · intro u
    rw [hre]
    have hd1 : ∀ t, deriv Real.cos t = -Real.sin t := fun t => (Real.hasDerivAt_cos t).deriv
    have hd2 : deriv (deriv Real.cos) u = -Real.cos u := by
      rw [show deriv Real.cos = fun t => -Real.sin t from funext hd1]
      exact (Real.hasDerivAt_sin u).neg.deriv
    refine ⟨?_, ?_⟩
    · rw [hd1 u, neg_eq_zero, Real.sin_eq_zero_iff]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    · intro h
      rw [hd1 u, neg_eq_zero, Real.sin_eq_zero_iff] at h
      rcases h with ⟨k, rfl⟩
      rw [hd2, Real.cos_int_mul_pi]
      exact neg_ne_zero.mpr (zpow_ne_zero k (by norm_num))

/-- Uniform Lipschitz continuity of `c ↦ Λfam c` gives continuity of `c ↦ toGHSpaceConformal Γ (Λfam c)`. -/
lemma continuous_toGHSpace_of_uniform_lip {N : ℕ} (Γ : Lattice2D)
    (Λfam : BMB N → ConformalFactor Γ)
    {K : ℝ} (hK : 0 ≤ K)
    (hlower : ∀ c z, (1 / 2 : ℝ) ≤ Λfam c z)
    (hlip : ∀ c₁ c₂ : BMB N, ∀ z : ℂ, |Λfam c₁ z - Λfam c₂ z| ≤ K * ‖c₁.1 - c₂.1‖) :
    Continuous (fun c : BMB N => toGHSpaceConformal Γ (Λfam c)) := by
  refine continuous_toGHSpaceConformal Γ Λfam ?_ (cmin := 1 / 2) (by norm_num) hlower
  have hL : LipschitzWith ⟨K, hK⟩ (fun c : BMB N => conformalFactorOnCell (Λfam c)) :=
    LipschitzWith.of_dist_le_mul fun c₁ c₂ => by
      refine (ContinuousMap.dist_le (mul_nonneg hK dist_nonneg)).mpr fun t => ?_
      simpa [conformalFactorOnCell, Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using
        hlip c₁ c₂ (Γ.coordMap (fun i => (t i).val))
  exact hL.continuous

/-- Compact box radius for `GammaHex`. -/
noncomputable def RboxHex : ℝ := 4 * (‖GammaHex.e1‖ + ‖GammaHex.e2‖) + 3

/-- Compact box radius for `GammaSq`. -/
noncomputable def RboxSq : ℝ := 4 * (‖GammaSq.e1‖ + ‖GammaSq.e2‖) + 3

end BKFTorus.Proofs
