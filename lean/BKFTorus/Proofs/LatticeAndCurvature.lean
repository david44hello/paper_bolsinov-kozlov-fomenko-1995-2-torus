module

/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace BKFTorus.Proofs
open scoped ContDiff
noncomputable section

theorem sec1_1_smooth_category_refutation_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (hf : AnalyticOnNhd ℝ f Set.univ) : ContDiff ℝ ∞ f :=
  hf.contDiff

theorem nonvacuity_admissible_cos_proved :
    ∃ g : AdmissibleProfile, ∀ z ∈ stripOne, g z = Complex.cos z := by
  refine ⟨{
    toFun := Complex.cos
    holo := Complex.differentiable_cos.differentiableOn
    bounded := ?_
    real_on_real := Complex.cos_ofReal_im
    even := fun z _ => Complex.cos_neg z
    periodic := fun z _ => Complex.cos_add_two_pi z
    first_fourier_ne_zero := ?_ }, fun _ _ => rfl⟩
  · refine ⟨Real.exp 1, fun z hz => ?_⟩
    obtain ⟨hl, hr⟩ := abs_lt.mp (show |z.im| < 1 from hz)
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      _ ≤ ‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖ := norm_add_le _ _
      _ ≤ Real.exp 1 + Real.exp 1 := by
        simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
        exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr hr.le)
      _ = _ := by ring
  · simp only [Complex.cos_ofReal_re, ← sq, integral_cos_sq, Real.cos_two_pi,
      Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    norm_num [Real.pi_ne_zero]

theorem nonvacuity_BMB_proved (N : ℕ) (hN : 1 ≤ N) :
    (BMB N).Nonempty ∧ IsCompact (BMB N) := by
  let lo : Fin N → ℝ := fun m => if m.val = 0 then 1/4 else 1/(16*(N : ℝ)^3)
  let hi : Fin N → ℝ := fun m => if m.val = 0 then 1/2 else 1/(8*(N : ℝ)^3)
  have hbox : BMB N = Set.Icc lo hi := by
    ext c
    constructor
    · rintro ⟨hfirst, hrest⟩
      have hb (m : Fin N) : lo m ≤ c m ∧ c m ≤ hi m := by
        rcases m with ⟨m, hm⟩
        cases m with
        | zero => simpa [lo, hi] using hfirst hm
        | succ m => simpa [lo, hi] using hrest ⟨m+1, hm⟩ (by simp)
      exact ⟨fun m => (hb m).1, fun m => (hb m).2⟩
    · rintro ⟨hl, hh⟩
      constructor
      · intro h
        simpa [lo, hi] using And.intro (hl ⟨0,h⟩) (hh ⟨0,h⟩)
      · intro m hm
        have hne : m.val ≠ 0 := by omega
        simpa [lo, hi, hne] using And.intro (hl m) (hh m)
  rw [hbox]
  refine ⟨Set.nonempty_Icc.mpr ?_, isCompact_Icc⟩
  intro m
  by_cases hz : m.val = 0
  · norm_num [lo, hi, hz]
  · simp only [lo, hi, hz, ite_false]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [show 0 ≤ (N : ℝ)^3 by positivity]


private theorem fderiv_Hamiltonian_apply (Λ : ℂ → ℝ) {z p : ℂ}
    (h : DifferentiableAt ℝ Λ z) (hz : Λ z ≠ 0) (u v : ℂ) :
    fderiv ℝ (Hamiltonian Λ) (z,p) (u,v) =
      (p.re * v.re + p.im * v.im) / Λ z -
      (p.re^2 + p.im^2) * fderiv ℝ Λ z u / (2 * (Λ z)^2) := by
  let q : ℂ × ℂ := (z,p)
  have hnum := ((Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_snd).pow 2).add
    ((Complex.imCLM.hasFDerivAt.comp q hasFDerivAt_snd).pow 2)
  have hf : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ) q := hasFDerivAt_fst
  have hl : HasFDerivAt Λ (fderiv ℝ Λ z) (Prod.fst q) := h.hasFDerivAt
  have hden := (hl.comp q hf).const_mul (2 : ℝ)
  have hinv := (hasDerivAt_inv (mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) hz)).comp_hasFDerivAt q hden
  have hH := hnum.mul hinv
  rw [show Hamiltonian Λ = _ from funext (fun t => div_eq_mul_inv _ _)]
  erw [hH.fderiv]
  simp [q, smul_eq_mul]
  field_simp [hz]
  ring

private theorem fderiv_realCast {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) {x : X} (h : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  exact congrArg (fun D : X →L[ℝ] ℂ => D v) (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).fderiv

theorem eq_PB_complex_poisson_bracket_proved
    (Λ : ℂ → ℝ) (G : ℂ × ℂ → ℝ) (z p : ℂ)
    (hΛ : ContDiff ℝ 1 Λ) (hΛ_ne : Λ z ≠ 0) (hG : ContDiff ℝ 1 G) :
    ((Λ z : ℂ) ^ 2) * (PoissonBracket (Hamiltonian Λ) G (z, p) : ℂ) =
      (Λ z : ℂ) * (p * wirtingerZ2 (fun q => (G q : ℂ)) (z, p) +
        starRingEnd ℂ p * wirtingerZBar2 (fun q => (G q : ℂ)) (z, p)) +
      ((p.re ^ 2 + p.im ^ 2 : ℝ) : ℂ) *
        (wirtingerZBar (fun w => (Λ w : ℂ)) z * wirtingerP (fun q => (G q : ℂ)) (z, p) +
         wirtingerZ (fun w => (Λ w : ℂ)) z * wirtingerPBar (fun q => (G q : ℂ)) (z, p)) := by
  have hL := (hΛ.differentiable (by norm_num)).differentiableAt (x := z)
  have hF := (hG.differentiable (by norm_num)).differentiableAt (x := (z,p))
  unfold PoissonBracket wirtingerZ2 wirtingerZBar2 wirtingerZBar wirtingerZ
    wirtingerP wirtingerPBar partialX partialY
  simp only [fderiv_Hamiltonian_apply Λ hL hΛ_ne, fderiv_realCast Λ hL, fderiv_realCast G hF]
  have hr : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  simp only [hr, pow_two, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im, map_zero, mul_zero, zero_add, add_zero, mul_one,
    zero_div, sub_zero]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] <;>
    field_simp [hΛ_ne] <;> ring


theorem gaussianCurvature_eq_proved (Λ : ℂ → ℝ) (hΛ : ContDiff ℝ 2 Λ)
    (hpos : ∀ z, 0 < Λ z) (z : ℂ) :
    gaussianCurvature Λ z = -laplacian (fun w => Real.log (Λ w)) z / (2 * Λ z) := by
  let u := fun w => Real.log (Λ w)
  have du (w v : ℂ) : fderiv ℝ u w v = (Λ w)⁻¹ * fderiv ℝ Λ w v := by
    have hd := (Real.hasDerivAt_log (hpos w).ne').comp_hasFDerivAt w
      ((hΛ.differentiable (by norm_num)).differentiableAt (x := w)).hasFDerivAt
    exact congrArg (fun D : ℂ →L[ℝ] ℝ => D v) hd.fderiv
  have hx : christoffel Λ 0 1 1 = (-(1/2) : ℝ) • partialX u := by
    funext w
    simp [christoffel, partialX, du, div_eq_mul_inv]
    ring
  have hy : christoffel Λ 0 0 1 = (1/2 : ℝ) • partialY u := by
    funext w
    simp [christoffel, partialY, du, div_eq_mul_inv]
    ring
  have hsum : ∑ m : Fin 2, (christoffel Λ 0 0 m z * christoffel Λ m 1 1 z -
            christoffel Λ 0 1 m z * christoffel Λ m 0 1 z) = 0 := by
    simp [Fin.sum_univ_two, christoffel]
    ring
  change (partialX _ z - partialY _ z + _) / Λ z =
    -(partialX (partialX u) z + partialY (partialY u) z) / (2 * Λ z)
  rw [hsum, hx, hy]
  unfold partialX partialY
  rw [fderiv_const_smul_field, fderiv_const_smul_field]
  simp [smul_eq_mul]
  ring


private theorem dual_basis (Γ : Lattice2D) (k : ℂ) :
    Γ.dualMem k ↔ (∃ m : ℤ, rInner k Γ.e1 = 2 * Real.pi * m) ∧
      (∃ n : ℤ, rInner k Γ.e2 = 2 * Real.pi * n) := by
  constructor
  · intro h
    exact ⟨h _ ⟨1,0,by simp⟩, h _ ⟨0,1,by simp⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ _ ⟨m,n,rfl⟩
    refine ⟨m*a+n*b, ?_⟩
    calc
      _ = m * rInner k Γ.e1 + n * rInner k Γ.e2 := by
        simp [rInner, Lattice2D.rInner, Complex.add_re, Complex.add_im]
        ring
      _ = _ := by rw [ha,hb]; push_cast; ring

private theorem hex_dual (k : ℂ) :
    GammaHex.dualMem k ↔ ∃ a b : ℤ, k = (a : ℂ) + (b : ℂ) * omegaHex := by
  have hh : 0 < Real.sqrt 3 := by positivity
  have hp : 2 * Real.pi ≠ 0 := by positivity
  rw [dual_basis]
  simp only [rInner, Lattice2D.rInner, GammaHex]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    have hm' : k.re + k.im / Real.sqrt 3 = (m : ℝ) := by
      apply mul_left_cancel₀ hp
      convert hm using 1
      ring
    have hn' : k.re - k.im / Real.sqrt 3 = (n : ℝ) := by
      apply mul_left_cancel₀ hp
      convert hn using 1
      ring
    refine ⟨n,m-n,Complex.ext ?_ ?_⟩ <;>
      simp [omegaHex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    · linarith
    · field_simp [hh.ne'] at hm' hn'
      linarith
  · rintro ⟨a,b,rfl⟩
    refine ⟨⟨a+b,?_⟩,⟨a,?_⟩⟩ <;>
      simp [omegaHex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;>
      field_simp [hh.ne'] <;> ring

private theorem square_dual (k : ℂ) :
    GammaSq.dualMem k ↔ ∃ a b : ℤ, k = ⟨(a : ℝ), (b : ℝ)⟩ := by
  rw [dual_basis]
  simp [rInner, Lattice2D.rInner, GammaSq, Complex.ext_iff, mul_comm _ (2 * Real.pi),
    Real.pi_ne_zero]

private theorem hexActions {γ : ℂ} (hγ : GammaHex.mem γ) :
    GammaHex.mem (rot120 γ) ∧ GammaHex.mem (reflX γ) ∧ GammaHex.mem (reflY γ) := by
  obtain ⟨m,n,rfl⟩ := hγ
  have hh : 0 < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨⟨n,-m-n,?_⟩,⟨-n,-m,?_⟩,⟨n,m,?_⟩⟩ <;>
    apply Complex.ext <;> simp [GammaHex, rot120, reflX, reflY, Complex.mul_re, Complex.mul_im] <;>
    field_simp [hh.ne'] <;> ring_nf
  all_goals rw [hs]; ring

private theorem hexDualActions {k : ℂ} (hk : GammaHex.dualMem k) :
    GammaHex.dualMem (rot120 k) ∧ GammaHex.dualMem (reflX k) ∧ GammaHex.dualMem (reflY k) := by
  obtain ⟨a,b,rfl⟩ := (hex_dual k).mp hk
  simp only [hex_dual]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨⟨-a-b,a,?_⟩,⟨-a-b,b,?_⟩,⟨a+b,-b,?_⟩⟩ <;>
    apply Complex.ext <;> simp [rot120,reflX,reflY,omegaHex,Complex.mul_re,Complex.mul_im] <;>
    ring_nf
  all_goals rw [hs]; ring

private theorem squareActions {γ : ℂ} (hγ : GammaSq.mem γ) :
    GammaSq.mem (reflY γ) ∧ GammaSq.mem (reflXY γ) := by
  obtain ⟨m,n,rfl⟩ := hγ
  refine ⟨⟨m,-n,?_⟩,⟨n,m,?_⟩⟩ <;> apply Complex.ext <;>
    simp [GammaSq,reflY,reflXY,Complex.mul_re,Complex.mul_im]

private theorem squareDualActions {k : ℂ} (hk : GammaSq.dualMem k) :
    GammaSq.dualMem (reflY k) ∧ GammaSq.dualMem (reflXY k) := by
  obtain ⟨m,n,rfl⟩ := (square_dual k).mp hk
  simp only [square_dual]
  refine ⟨⟨m,-n,?_⟩,⟨n,m,?_⟩⟩ <;> apply Complex.ext <;> simp [reflY,reflXY]


private theorem hex_norm_sq (m n : ℤ) :
    ‖(m : ℝ) • GammaHex.e1 + (n : ℝ) • GammaHex.e2‖ ^ 2 =
      (4 * Real.pi / Real.sqrt 3)^2 * ((m : ℝ)^2 + m*n + n^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [GammaHex]
  have hh : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hh]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private theorem hex_shortest :
    (∀ γ, GammaHex.mem γ → γ ≠ 0 → 4 * Real.pi / Real.sqrt 3 ≤ ‖γ‖) ∧
    (∃ γ, GammaHex.mem γ ∧ ‖γ‖ = 4 * Real.pi / Real.sqrt 3) := by
  constructor
  · rintro γ ⟨m,n,hmn⟩ hγ
    have hf := hex_norm_sq m n
    rw [← hmn] at hf
    have hnorm := norm_pos_iff.mpr hγ
    have hA : 0 < 4 * Real.pi / Real.sqrt 3 := by positivity
    have hpos : 0 < (m : ℝ)^2 + m*n + n^2 :=
      pos_of_mul_pos_right (hf ▸ sq_pos_of_pos hnorm) (sq_nonneg _)
    have hi : (0 : ℤ) < m^2 + m*n + n^2 := by exact_mod_cast hpos
    have hone : (1 : ℝ) ≤ (m:ℝ)^2 + m*n + n^2 := by exact_mod_cast (show (1:ℤ) ≤ _ from hi)
    nlinarith [mul_le_mul_of_nonneg_left hone (sq_nonneg (4 * Real.pi / Real.sqrt 3))]
  · refine ⟨GammaHex.e1, ⟨1,0, by simp⟩, ?_⟩
    have hh := hex_norm_sq 1 0
    simp at hh
    have := norm_nonneg GammaHex.e1
    have : 0 < 4 * Real.pi / Real.sqrt 3 := by positivity
    nlinarith

private theorem sq_norm_sq (m n : ℤ) :
    ‖(m : ℝ) • GammaSq.e1 + (n : ℝ) • GammaSq.e2‖ ^ 2 =
      (2 * Real.pi)^2 * ((m : ℝ)^2 + n^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [GammaSq]
  ring

private theorem square_shortest :
    (∀ γ, GammaSq.mem γ → γ ≠ 0 → 2 * Real.pi ≤ ‖γ‖) ∧
    (∀ γ, GammaSq.mem γ → (‖γ‖ = 2 * Real.pi ↔
      γ = ⟨2 * Real.pi, 0⟩ ∨ γ = ⟨-(2 * Real.pi), 0⟩ ∨
      γ = ⟨0, 2 * Real.pi⟩ ∨ γ = ⟨0, -(2 * Real.pi)⟩)) := by
  have hA : 0 < 2 * Real.pi := by positivity
  constructor
  · rintro γ ⟨m,n,hmn⟩ hγ
    have hf := sq_norm_sq m n
    rw [← hmn] at hf
    have hpos : 0 < (m : ℝ)^2 + n^2 :=
      pos_of_mul_pos_right (hf ▸ sq_pos_of_pos (norm_pos_iff.mpr hγ)) (sq_nonneg _)
    have hi : (0:ℤ) < m^2+n^2 := by exact_mod_cast hpos
    have hone : (1:ℝ) ≤ (m:ℝ)^2 + n^2 := by exact_mod_cast (show (1:ℤ) ≤ _ from hi)
    apply le_of_sq_le_sq _ (norm_nonneg γ)
    rw [hf]
    simpa using mul_le_mul_of_nonneg_left hone (sq_nonneg (2 * Real.pi))
  · rintro γ ⟨m,n,hmn⟩
    constructor
    · intro hlen
      have hf := sq_norm_sq m n
      rw [← hmn, hlen] at hf
      have hsum : (m : ℝ)^2 + n^2 = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hA.ne')
        simpa using hf.symm
      have hi : m^2+n^2 = (1:ℤ) := by exact_mod_cast hsum
      have bounds (a b : ℤ) (h : a^2+b^2=1) : -1 ≤ a ∧ a ≤ 1 := by
        constructor <;> by_contra! bad <;> nlinarith [sq_nonneg b]
      obtain ⟨hm1,hm2⟩ := bounds m n hi
      obtain ⟨hn1,hn2⟩ := bounds n m (by linarith)
      subst γ
      interval_cases m <;> interval_cases n <;> norm_num [GammaSq, Complex.ext_iff] at *
    · rintro (rfl|rfl|rfl|rfl) <;>
        apply (sq_eq_sq₀ (norm_nonneg _) hA.le).mp <;>
        rw [Complex.sq_norm, Complex.normSq_apply] <;> simp [pow_two]

theorem sec2_1_lattice_duality_hex_sq_proved :
    (∀ k : ℂ, GammaHex.dualMem k ↔ ∃ a b : ℤ, k = (a : ℂ) + (b : ℂ) * omegaHex) ∧
    (∀ k : ℂ, GammaSq.dualMem k ↔ ∃ a b : ℤ, k = ⟨(a : ℝ), (b : ℝ)⟩) ∧
    (∀ γ, GammaHex.mem γ → GammaHex.mem (rot120 γ) ∧ GammaHex.mem (reflX γ) ∧ GammaHex.mem (reflY γ)) ∧
    (∀ k, GammaHex.dualMem k → GammaHex.dualMem (rot120 k) ∧ GammaHex.dualMem (reflX k) ∧ GammaHex.dualMem (reflY k)) ∧
    (∀ γ, GammaHex.mem γ → γ ≠ 0 → 4 * Real.pi / Real.sqrt 3 ≤ ‖γ‖) ∧
    (∃ γ, GammaHex.mem γ ∧ ‖γ‖ = 4 * Real.pi / Real.sqrt 3) ∧
    (∀ γ, GammaSq.mem γ → GammaSq.mem (reflY γ) ∧ GammaSq.mem (reflXY γ)) ∧
    (∀ k, GammaSq.dualMem k → GammaSq.dualMem (reflY k) ∧ GammaSq.dualMem (reflXY k)) ∧
    (∀ γ, GammaSq.mem γ → γ ≠ 0 → 2 * Real.pi ≤ ‖γ‖) ∧
    (∀ γ, GammaSq.mem γ → (‖γ‖ = 2 * Real.pi ↔
      γ = ⟨2 * Real.pi, 0⟩ ∨ γ = ⟨-(2 * Real.pi), 0⟩ ∨
      γ = ⟨0, 2 * Real.pi⟩ ∨ γ = ⟨0, -(2 * Real.pi)⟩)) := by
  exact ⟨hex_dual, square_dual, fun _ => hexActions, fun _ => hexDualActions,
    hex_shortest.1, hex_shortest.2, fun _ => squareActions, fun _ => squareDualActions,
    square_shortest.1, square_shortest.2⟩


private theorem quintic_sin (x : ℝ) :
    g5Flat x = 16 * Real.sin x ^ 5 - (104/3 : ℝ) * Real.sin x ^ 3 + 32 * Real.sin x := by
  unfold g5Flat
  rw [show 5*x = 3*x+2*x by ring, Real.sin_add, Real.sin_three_mul, Real.cos_three_mul,
    Real.cos_two_mul', Real.sin_two_mul]
  linear_combination (Real.sin x * (8 * Real.cos x ^ 2 - 12 * Real.sin x ^ 2 + 5)) *
    (Real.sin_sq_add_cos_sq x)

private theorem quintic_first (x : ℝ) :
    deriv g5Flat x = 8 * Real.cos x * (5 * Real.sin x ^ 2 - 4) * (2 * Real.sin x ^ 2 - 1) := by
  rw [show g5Flat = _ from funext quintic_sin]
  have hs := Real.hasDerivAt_sin x
  convert! ((((hs.pow 5).const_mul 16).sub ((hs.pow 3).const_mul (104/3))).add
    (hs.const_mul 32)).deriv using 1
  simp
  ring

private theorem quintic_second (x : ℝ) :
    deriv (deriv g5Flat) x =
      -8 * Real.sin x * (5 * Real.sin x ^ 2 - 4) * (2 * Real.sin x ^ 2 - 1) +
      16 * Real.cos x ^ 2 * Real.sin x * (20 * Real.sin x ^ 2 - 13) := by
  rw [show deriv g5Flat = _ from funext quintic_first]
  have hs := Real.hasDerivAt_sin x
  convert! (((Real.hasDerivAt_cos x).const_mul 8).mul
    (((hs.pow 2).const_mul 5).sub_const 4) |>.mul (((hs.pow 2).const_mul 2).sub_const 1)).deriv
    using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

private theorem sin_atan_mul (a : ℝ) :
    Real.sin (Real.arctan a) = a * Real.cos (Real.arctan a) := by
  simp [Real.sin_arctan, Real.cos_arctan, div_eq_mul_inv]

private theorem sq_cos_atan (a : ℝ) :
    Real.cos (Real.arctan a) ^ 2 = 1 / (1+a^2) := by
  rw [Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity), one_pow]

private def angles5 : Fin 5 → ℝ :=
  ![Real.pi / 2, Real.arctan 1, Real.arctan (-1), Real.arctan 2, Real.arctan (-2)]

private theorem five_critical (i : Fin 5) :
    deriv g5Flat (angles5 i) = 0 ∧ deriv (deriv g5Flat) (angles5 i) ≠ 0 := by
  rw [quintic_first, quintic_second]
  have hsqrt : (Real.sqrt 2 / 2)^2 = 1/2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases i <;>
    norm_num [angles5, sin_atan_mul, mul_pow, sq_cos_atan, hsqrt, Real.cos_arctan_pos,
      ne_of_gt (Real.cos_arctan_pos _)]

private theorem five_exhaust (x : ℝ) (h : deriv g5Flat x = 0) :
    ∃ i, Real.sin (x - angles5 i) = 0 := by
  rw [quintic_first] at h
  have heq (a : ℝ) (ha : Real.sin x = a * Real.cos x) :
      Real.sin (x - Real.arctan a) = 0 := by rw [Real.sin_sub, sin_atan_mul, ha]; ring
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have hc : Real.cos x = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact ⟨0, by simp [angles5, Real.sin_sub, hc]⟩
    · have hs : (Real.sin x - 2*Real.cos x) * (Real.sin x + 2*Real.cos x) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq x]
      rcases mul_eq_zero.mp hs with hs|hs
      · exact ⟨3, heq (2) (by linarith)⟩
      · exact ⟨4, heq (-2) (by linarith)⟩
  · have hs : (Real.sin x - Real.cos x) * (Real.sin x + Real.cos x) = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq x]
    rcases mul_eq_zero.mp hs with hs|hs
    · exact ⟨1, heq (1) (by linarith)⟩
    · exact ⟨2, heq (-1) (by linarith)⟩

set_option maxHeartbeats 1600000 in
private theorem five_distinct (i j : Fin 5) (hij : i ≠ j) :
    Real.sin (angles5 j - angles5 i) ≠ 0 := by
  have hdiff (a b : ℝ) (hab : a ≠ b) : Real.sin (Real.arctan a - Real.arctan b) ≠ 0 := by
    rw [Real.sin_sub, sin_atan_mul, sin_atan_mul]
    have h : (a-b) * Real.cos (Real.arctan a) * Real.cos (Real.arctan b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (Real.cos_arctan_pos _).ne')
        (Real.cos_arctan_pos _).ne'
    convert h using 1
    ring
  have hv (a : ℝ) : Real.sin (Real.pi/2 - Real.arctan a) ≠ 0 := by
    simpa [Real.sin_sub] using (Real.cos_arctan_pos a).ne'
  have hv' (a : ℝ) : Real.sin (Real.arctan a - Real.pi/2) ≠ 0 := by
    simpa [Real.sin_sub] using (Real.cos_arctan_pos a).ne'
  let b : Fin 4 → ℤ := ![1,-1,2,-2]
  have hθ (k : Fin 4) : angles5 k.succ = Real.arctan (b k : ℝ) := by fin_cases k <;> norm_num [angles5,b]
  have hb : Function.Injective b := by decide
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ k => rw [hθ]; exact hv' _
  | succ k =>
    cases j using Fin.cases with
    | zero => rw [hθ]; exact hv _
    | succ l =>
      rw [hθ,hθ]
      apply hdiff
      intro he
      exact hij (congrArg Fin.succ (hb (by exact_mod_cast he.symm)))

private def jet5 (x : ℝ) : Fin 5 → ℝ :=
  ![Real.cos x, Real.sin x, Real.cos (3*x), Real.sin (3*x), g5Flat x]

private def slopeRow (a : ℝ) : Fin 5 → ℝ :=
  let q := 1/(1+a^2)
  ![1, a, 4*q-3, 3*a-4*a^3*q, 16*a^5*q^2-(104/3)*a^3*q+32*a]

private theorem jet5_arctan (a : ℝ) :
    jet5 (Real.arctan a) = Real.cos (Real.arctan a) • slopeRow a := by
  ext i
  fin_cases i
  · change Real.cos _ = Real.cos _ * 1
    ring
  · change Real.sin _ = Real.cos _ * a
    rw [sin_atan_mul]; ring
  · change Real.cos (3 * Real.arctan a) = Real.cos _ * (4*(1/(1+a^2))-3)
    rw [Real.cos_three_mul, ← sq_cos_atan]; ring
  · change Real.sin (3 * Real.arctan a) = Real.cos _ * (3*a-4*a^3*(1/(1+a^2)))
    rw [Real.sin_three_mul, sin_atan_mul, ← sq_cos_atan]; ring
  · change g5Flat (Real.arctan a) = Real.cos _ * (16*a^5*(1/(1+a^2))^2-(104/3)*a^3*(1/(1+a^2))+32*a)
    rw [quintic_sin, sin_atan_mul, ← sq_cos_atan]; ring

private def scaledRows5 : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(0:ℝ),1,0,-1,40/3], slopeRow 1, slopeRow (-1), slopeRow 2, slopeRow (-2)]

private def scale5 : Fin 5 → ℝ :=
  ![1, Real.cos (Real.arctan 1), Real.cos (Real.arctan (-1)),
    Real.cos (Real.arctan 2), Real.cos (Real.arctan (-2))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private theorem five_det :
    (Matrix.of fun i : Fin 5 => jet5 (angles5 i)).det ≠ 0 := by
  have hscale : (Matrix.of fun i : Fin 5 => jet5 (angles5 i)) =
      Matrix.diagonal scale5 * scaledRows5 := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    fin_cases i
    · fin_cases j <;> norm_num [scale5, scaledRows5, angles5, jet5, Real.cos_three_mul,
        Real.sin_three_mul, quintic_sin]
    all_goals
      change jet5 (Real.arctan _) j = _ * slopeRow _ j
      rw [jet5_arctan]
      rfl
  rw [hscale, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) ?_
  · intro i _
    fin_cases i <;> first | exact one_ne_zero | exact (Real.cos_arctan_pos _).ne'
  · apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    have hr (i : Fin 5) := congrFun h i
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    have h3 := hr 3
    have h4 := hr 4
    norm_num [scaledRows5, slopeRow, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
    funext i
    fin_cases i <;> dsimp <;> linarith only [h0,h1,h2,h3,h4]

theorem sec7_n5_flat_background_rational_slopes_proved :
    let θs : Fin 5 → ℝ :=
      ![Real.pi / 2, Real.arctan 1, Real.arctan (-1), Real.arctan 2, Real.arctan (-2)]
    (∀ i, deriv g5Flat (θs i) = 0 ∧ deriv (deriv g5Flat) (θs i) ≠ 0) ∧
    (∀ θ : ℝ, deriv g5Flat θ = 0 → ∃ i : Fin 5, Real.sin (θ - θs i) = 0) ∧
    (∀ i j, i ≠ j → Real.sin (θs j - θs i) ≠ 0) ∧
    (Matrix.det (Matrix.of fun i : Fin 5 =>
      ![Real.cos (θs i), Real.sin (θs i), Real.cos (3 * θs i), Real.sin (3 * θs i),
        g5Flat (θs i)]) ≠ 0) := by
  exact ⟨five_critical, five_exhaust, five_distinct, five_det⟩

end
end BKFTorus.Proofs
