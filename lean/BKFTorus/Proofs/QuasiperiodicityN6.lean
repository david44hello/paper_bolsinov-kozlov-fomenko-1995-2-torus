module

/-
BKFTorus/Proofs/QuasiperiodicityN6.lean — Section 6.2 & Proposition 6.2:
Sextic (n = 6) unfolded (TS_6) system on S_{1/2}^{(6)}, coupled strict 1/2-contraction
L_6 on (H^{∞,odd}_{1/10})² (6048 A_6 C₀ ε₀ ≤ 1), central-inversion and C_3-cocycle
zero-defect Γ_hex-quasiperiodicity, D_6 symmetries, and uniform Lipschitz stability in (gA, gB).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.NormalForms
public import BKFTorus.Proofs.QuasiperiodicityStability
public import BKFTorus.Proofs.TsarevCompatibility

@[expose] public section

namespace BKFTorus.Proofs

open scoped ComplexConjugate
open BKFTorus

/-! ### 1. Shrunk local `Ψ₆⁻¹` normal-form package (independent of `gA, gB, ε`) -/

/-- Base normal-form angles `(0, 2π/3, 4π/3, π/2, 7π/6, -π/6)` for `n = 6`. -/
noncomputable def phi0Base6 : Fin 6 → ℝ :=
  ![0, 2 * Real.pi / 3, 4 * Real.pi / 3, Real.pi / 2, 7 * Real.pi / 6, -(Real.pi / 6)]

/-- Bundled shrunk normal-form inverse `Ψ₆⁻¹` on `closedComplexPolydisk (fun _ => 1) δ1`
together with all `C¹`/Lipschitz bounds, Tsarev hypotheses, reality, and `D_6` symmetries. -/
structure Psi6BaseData where
  δ0 : ℝ
  δ1 : ℝ
  hδ1_pos : 0 < δ1
  hδ1_lt : δ1 < δ0
  h2δ1_lt : 2 * δ1 < δ0
  hδ0_lt : δ0 < 1 / 4
  w0NF : (Fin 6 → ℂ) → ℂ
  u2NF : (Fin 6 → ℂ) → ℂ
  v2NF : (Fin 6 → ℂ) → ℂ
  u4NF : (Fin 6 → ℂ) → ℂ
  v4NF : (Fin 6 → ℂ) → ℂ
  ΛNF : (Fin 6 → ℂ) → ℂ
  θNF : Fin 6 → (Fin 6 → ℂ) → ℂ
  φNF : Fin 6 → (Fin 6 → ℂ) → ℂ
  Cquad : ℝ
  hCquad_nonneg : 0 ≤ Cquad
  Mφ_der : ℝ
  Kφ : ℝ
  Kφ_der : ℝ
  KΛ : ℝ
  hMφ_der_nonneg : 0 ≤ Mφ_der
  hKφ_nonneg : 0 ≤ Kφ
  hKφ_der_nonneg : 0 ≤ Kφ_der
  hKΛ_nonneg : 0 ≤ KΛ
  w0_holo : DifferentiableOn ℂ w0NF (complexPolydisk (fun _ => 1) δ0)
  u2_holo : DifferentiableOn ℂ u2NF (complexPolydisk (fun _ => 1) δ0)
  v2_holo : DifferentiableOn ℂ v2NF (complexPolydisk (fun _ => 1) δ0)
  u4_holo : DifferentiableOn ℂ u4NF (complexPolydisk (fun _ => 1) δ0)
  v4_holo : DifferentiableOn ℂ v4NF (complexPolydisk (fun _ => 1) δ0)
  Λ_holo : DifferentiableOn ℂ ΛNF (complexPolydisk (fun _ => 1) δ0)
  θ_holo : ∀ i, DifferentiableOn ℂ (θNF i) (complexPolydisk (fun _ => 1) δ0)
  φ_holo : ∀ i, DifferentiableOn ℂ (φNF i) (complexPolydisk (fun _ => 1) δ0)
  base_vals : w0NF (fun _ => 1) = 0 ∧ u2NF (fun _ => 1) = 0 ∧ v2NF (fun _ => 1) = 0 ∧
              u4NF (fun _ => 1) = 0 ∧ v4NF (fun _ => 1) = 0 ∧ ΛNF (fun _ => 1) = 1
  θ_base : θNF 0 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧ θNF 1 (fun _ => 1) = (Real.pi / 6 : ℝ) ∧
           θNF 2 (fun _ => 1) = (5 * Real.pi / 6 : ℝ) ∧ θNF 3 (fun _ => 1) = 0 ∧
           θNF 4 (fun _ => 1) = (2 * Real.pi / 3 : ℝ) ∧ θNF 5 (fun _ => 1) = (Real.pi / 3 : ℝ)
  crit : ∀ R ∈ closedComplexPolydisk (fun _ => 1) (2 * δ1), ∀ i : Fin 6,
    deriv (g6Profile (w0NF R) (u2NF R) (v2NF R) (u4NF R) (v4NF R)) (θNF i R) = 0
  real_eqs : ∀ R : Fin 6 → ℝ, (∀ j, |R j - 1| ≤ 2 * δ1) →
    let rc : Fin 6 → ℂ := fun j => (R j : ℂ)
    let gval (i : Fin 6) : ℝ :=
      (g6Profile (w0NF rc) (u2NF rc) (v2NF rc) (u4NF rc) (v4NF rc) (θNF i rc)).re
    (w0NF rc).im = 0 ∧ (u2NF rc).im = 0 ∧ (v2NF rc).im = 0 ∧
    (u4NF rc).im = 0 ∧ (v4NF rc).im = 0 ∧ (ΛNF rc).im = 0 ∧ 1 / 2 < (ΛNF rc).re ∧
    (∀ i : Fin 6, (θNF i rc).im = 0 ∧ (φNF i rc).im = 0) ∧
    -((ΛNF rc).re) ^ 3 * gval 0 = R 0 ∧
    -((ΛNF rc).re) ^ 3 * gval 1 = R 1 ∧
    -((ΛNF rc).re) ^ 3 * gval 2 = R 2 ∧
    ((ΛNF rc).re) ^ 3 * gval 3 = R 3 ∧
    ((ΛNF rc).re) ^ 3 * gval 4 = R 4 ∧
    ((ΛNF rc).re) ^ 3 * gval 5 = R 5
  φ_eq_θ : ∀ R ∈ closedComplexPolydisk (fun _ => 1) (2 * δ1),
    φNF 0 R = θNF 0 R - (Real.pi / 2 : ℝ) ∧
    φNF 1 R = θNF 1 R + (Real.pi / 2 : ℝ) ∧
    φNF 2 R = θNF 2 R + (Real.pi / 2 : ℝ) ∧
    φNF 3 R = θNF 3 R + (Real.pi / 2 : ℝ) ∧
    φNF 4 R = θNF 4 R + (Real.pi / 2 : ℝ) ∧
    φNF 5 R = θNF 5 R - (Real.pi / 2 : ℝ)
  Λ_quad : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖ΛNF R - (1 + (1 / 18 : ℂ) * ∑ j : Fin 6, (R j - 1))‖ ≤
      Cquad * (∑ j : Fin 6, ‖R j - 1‖) ^ 2
  φ_close : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖φNF i R - (phi0Base6 i : ℂ)‖ < Real.pi / 24
  sin_lower : ∀ i j, i ≠ j → ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    (1 / 4 : ℝ) ≤ ‖Complex.sin (φNF j R - φNF i R)‖
  cos_upper : ∀ i j, i ≠ j → ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖Complex.cos (φNF j R - φNF i R)‖ ≤ 2
  sin_θ_ne : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk (fun _ => 1) (2 * δ1),
    Complex.sin (θNF j R - θNF i R) ≠ 0
  Λ_real_der_ne : ∀ i : Fin 6, ∀ R ∈ realPolydisk (fun _ => 1) (2 * δ1),
    fderiv ℝ (fun X : Fin 6 → ℝ => (ΛNF (fun j => (X j : ℂ))).re) R (Pi.single i 1) ≠ 0
  g6_second_deriv_ne : ∀ i : Fin 6, ∀ R ∈ realPolydisk (fun _ => 1) (2 * δ1),
    let rc : Fin 6 → ℂ := fun j => (R j : ℂ)
    let gR : ℝ → ℝ := tsarevNormalG 6 1 ⟨(u4NF rc).re, -(v4NF rc).re⟩
      ![(w0NF rc).re - (u2NF rc).re, 2 * (v2NF rc).re, (w0NF rc).re + (u2NF rc).re]
    deriv (deriv gR) (θNF i rc).re ≠ 0
  D6_sym : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
    let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
    let R_Sy : Fin 6 → ℂ := ![R 0, R 2, R 1, R 3, R 5, R 4]
    ΛNF R_C = ΛNF R ∧ ΛNF R_Sy = ΛNF R ∧
    θNF 1 R = θNF 0 R_C - (Real.pi / 3 : ℝ) ∧
    θNF 2 R = θNF 0 R_C2 + (Real.pi / 3 : ℝ) ∧
    θNF 4 R = θNF 3 R_C + (2 * Real.pi / 3 : ℝ) ∧
    θNF 5 R = θNF 3 R_C2 + (Real.pi / 3 : ℝ) ∧
    φNF 0 R_Sy = -φNF 0 R ∧ φNF 3 R_Sy = (Real.pi : ℝ) - φNF 3 R
  φ_conj : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    starRingEnd ℂ (φNF i (fun j => starRingEnd ℂ (R j))) = φNF i R
  φ_der_bound : ∀ i j : Fin 6, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖fderiv ℂ (φNF i) R (Pi.single j 1)‖ ≤ Mφ_der
  φ_lip : ∀ i : Fin 6, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1, ‖φNF i R₁ - φNF i R₂‖ ≤ Kφ * ‖R₁ - R₂‖
  φ_der_lip : ∀ i j : Fin 6, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖fderiv ℂ (φNF i) R₁ (Pi.single j 1) - fderiv ℂ (φNF i) R₂ (Pi.single j 1)‖ ≤ Kφ_der * ‖R₁ - R₂‖
  Λ_lip : ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1, ‖ΛNF R₁ - ΛNF R₂‖ ≤ KΛ * ‖R₁ - R₂‖

private lemma tsarevNormalG_eq_g6Profile_re (w0 u2 v2 u4 v4 t : ℝ) :
    tsarevNormalG 6 1 ⟨u4, -v4⟩ ![w0 - u2, 2 * v2, w0 + u2] t =
      (g6Profile (w0 : ℂ) (u2 : ℂ) (v2 : ℂ) (u4 : ℂ) (v4 : ℂ) (t : ℂ)).re := by
  unfold tsarevNormalG tsarevNormalF g6Profile evalHomogMom
  have hcos2 : Complex.cos (2 * (t : ℂ)) = (Real.cos (2 * t) : ℂ) := by
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  have hsin2 : Complex.sin (2 * (t : ℂ)) = (Real.sin (2 * t) : ℂ) := by
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  have hcos4 : Complex.cos (4 * (t : ℂ)) = (Real.cos (4 * t) : ℂ) := by
    rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  have hsin4 : Complex.sin (4 * (t : ℂ)) = (Real.sin (4 * t) : ℂ) := by
    rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  have hcos6 : Complex.cos (6 * (t : ℂ)) = (Real.cos (6 * t) : ℂ) := by
    rw [show (6 : ℂ) * (t : ℂ) = ((6 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  rw [hcos2, hsin2, hcos4, hsin4, hcos6]
  have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
  have hp4 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 4 = ⟨Real.cos (4 * t), Real.sin (4 * t)⟩ := by
    rw [hu, ← Complex.exp_nat_mul,
      show (4 : ℕ) * ((t : ℂ) * Complex.I) = ((4 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    apply Complex.ext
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
  have hcs2 : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
  have hsn2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
  have hc2 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hsum : (∑ x : Fin (6 - 4 + 1), ![w0 - u2, 2 * v2, w0 + u2] x *
      Real.cos t ^ (x : ℕ) * Real.sin t ^ (6 - 4 - (x : ℕ))) =
      (w0 - u2) * Real.sin t ^ 2 + 2 * v2 * Real.cos t * Real.sin t + (w0 + u2) * Real.cos t ^ 2 := by
    simp [Fin.sum_univ_three]
  simp only [hp4, hp6, show 4 ≤ 6 by decide, ↓reduceIte, hsum, Complex.add_re, Complex.mul_re,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hc2]
  rw [hcs2, hsn2]
  linear_combination w0 * hc2

private lemma deriv_g6_real (w0 u2 v2 u4 v4 t : ℝ) :
    HasDerivAt (fun x : ℝ => tsarevNormalG 6 1 ⟨u4, -v4⟩ ![w0 - u2, 2 * v2, w0 + u2] x)
      (-2 * u2 * Real.sin (2 * t) + 2 * v2 * Real.cos (2 * t) -
        4 * u4 * Real.sin (4 * t) + 4 * v4 * Real.cos (4 * t) - 6 * Real.sin (6 * t)) t := by
  have heq : (fun x : ℝ => tsarevNormalG 6 1 ⟨u4, -v4⟩ ![w0 - u2, 2 * v2, w0 + u2] x) =
      (fun x : ℝ => w0 + u2 * Real.cos (2 * x) + v2 * Real.sin (2 * x) +
        u4 * Real.cos (4 * x) + v4 * Real.sin (4 * x) + Real.cos (6 * x)) := by
    funext x
    rw [tsarevNormalG_eq_g6Profile_re]
    unfold g6Profile
    rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
      show (4 : ℂ) * (x : ℂ) = ((4 * x : ℝ) : ℂ) by push_cast; ring,
      show (6 : ℂ) * (x : ℂ) = ((6 * x : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      mul_zero, sub_zero]
  rw [heq]
  have ha2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have ha4 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have ha6 : HasDerivAt (fun x : ℝ => 6 * x) 6 t := by simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
  have h1 := ((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul u2
  have h2 := ((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul v2
  have h3 := ((Real.hasDerivAt_cos (4 * t)).comp t ha4).const_mul u4
  have h4 := ((Real.hasDerivAt_sin (4 * t)).comp t ha4).const_mul v4
  have h5 := (Real.hasDerivAt_cos (6 * t)).comp t ha6
  have h : HasDerivAt (fun x : ℝ => w0 + u2 * Real.cos (2 * x) + v2 * Real.sin (2 * x) +
        u4 * Real.cos (4 * x) + v4 * Real.sin (4 * x) + Real.cos (6 * x))
      (0 + u2 * (-Real.sin (2 * t) * 2) + v2 * (Real.cos (2 * t) * 2) +
        u4 * (-Real.sin (4 * t) * 4) + v4 * (Real.cos (4 * t) * 4) + -Real.sin (6 * t) * 6) t :=
    (((((hasDerivAt_const t w0).add h1).add h2).add h3).add h4).add h5
  convert h using 1; ring

private lemma deriv_g6Profile_complex (w0 u2 v2 u4 v4 θ : ℂ) :
    deriv (g6Profile w0 u2 v2 u4 v4) θ =
      -2 * u2 * Complex.sin (2 * θ) + 2 * v2 * Complex.cos (2 * θ) -
        4 * u4 * Complex.sin (4 * θ) + 4 * v4 * Complex.cos (4 * θ) - 6 * Complex.sin (6 * θ) := by
  have ha2 : HasDerivAt (fun w : ℂ => 2 * w) 2 θ := by simpa using (hasDerivAt_id θ).const_mul (2 : ℂ)
  have ha4 : HasDerivAt (fun w : ℂ => 4 * w) 4 θ := by simpa using (hasDerivAt_id θ).const_mul (4 : ℂ)
  have ha6 : HasDerivAt (fun w : ℂ => 6 * w) 6 θ := by simpa using (hasDerivAt_id θ).const_mul (6 : ℂ)
  have h1 := ((Complex.hasDerivAt_cos (2 * θ)).comp θ ha2).const_mul u2
  have h2 := ((Complex.hasDerivAt_sin (2 * θ)).comp θ ha2).const_mul v2
  have h3 := ((Complex.hasDerivAt_cos (4 * θ)).comp θ ha4).const_mul u4
  have h4 := ((Complex.hasDerivAt_sin (4 * θ)).comp θ ha4).const_mul v4
  have h5 := (Complex.hasDerivAt_cos (6 * θ)).comp θ ha6
  have h : HasDerivAt (g6Profile w0 u2 v2 u4 v4)
      (0 + u2 * (-Complex.sin (2 * θ) * 2) + v2 * (Complex.cos (2 * θ) * 2) +
        u4 * (-Complex.sin (4 * θ) * 4) + v4 * (Complex.cos (4 * θ) * 4) +
        -Complex.sin (6 * θ) * 6) θ :=
    (((((hasDerivAt_const θ w0).add h1).add h2).add h3).add h4).add h5
  rw [h.deriv]; ring

private lemma deriv2_g6_real (w0 u2 v2 u4 v4 t : ℝ) :
    deriv (deriv (fun x : ℝ => tsarevNormalG 6 1 ⟨u4, -v4⟩ ![w0 - u2, 2 * v2, w0 + u2] x)) t =
      -4 * u2 * Real.cos (2 * t) - 4 * v2 * Real.sin (2 * t) -
        16 * u4 * Real.cos (4 * t) - 16 * v4 * Real.sin (4 * t) - 36 * Real.cos (6 * t) := by
  have hd1 : deriv (fun x : ℝ => tsarevNormalG 6 1 ⟨u4, -v4⟩ ![w0 - u2, 2 * v2, w0 + u2] x) =
      (fun x : ℝ => -2 * u2 * Real.sin (2 * x) + 2 * v2 * Real.cos (2 * x) -
        4 * u4 * Real.sin (4 * x) + 4 * v4 * Real.cos (4 * x) - 6 * Real.sin (6 * x)) :=
    funext (fun x => (deriv_g6_real w0 u2 v2 u4 v4 x).deriv)
  rw [hd1]
  have ha2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have ha4 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have ha6 : HasDerivAt (fun x : ℝ => 6 * x) 6 t := by simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
  have h1 := ((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul (-2 * u2)
  have h2 := ((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul (2 * v2)
  have h3 := ((Real.hasDerivAt_sin (4 * t)).comp t ha4).const_mul (4 * u4)
  have h4 := ((Real.hasDerivAt_cos (4 * t)).comp t ha4).const_mul (4 * v4)
  have h5 := ((Real.hasDerivAt_sin (6 * t)).comp t ha6).const_mul (6 : ℝ)
  have h : HasDerivAt (fun x : ℝ => -2 * u2 * Real.sin (2 * x) + 2 * v2 * Real.cos (2 * x) -
        4 * u4 * Real.sin (4 * x) + 4 * v4 * Real.cos (4 * x) - 6 * Real.sin (6 * x))
      (-2 * u2 * (Real.cos (2 * t) * 2) + 2 * v2 * (-Real.sin (2 * t) * 2) -
        4 * u4 * (Real.cos (4 * t) * 4) + 4 * v4 * (-Real.sin (4 * t) * 4) -
        6 * (Real.cos (6 * t) * 6)) t :=
    (((h1.add h2).sub h3).add h4).sub h5
  rw [h.deriv]; ring

/-- Existence of the shrunk `Ψ₆⁻¹` normal-form package `Psi6BaseData`. -/
lemma exists_psi6BaseData : Nonempty Psi6BaseData := by
  obtain ⟨δ0, ⟨hδ0_pos, hδ0_lt⟩, w0Inv, u2Inv, v2Inv, u4Inv, v4Inv, ΛInv, θInv, φInv,
    _hdet, hJ6, hbase, hθbase, hcrit, hreal, hφeq,
    hw0_holo, hu2_holo, hv2_holo, hu4_holo, hv4_holo, hΛ_holo, hθφ_holo, ⟨Cquad, hCquad⟩,
    hsin_lo, hD6⟩ := sec6_1_psi6_inversion_proved
  have hQopen : IsOpen (complexPolydisk (fun _ : Fin 6 => (1 : ℝ)) δ0) :=
    isOpen_complexPolydisk _ _
  have h1_mem : (fun _ : Fin 6 => (1 : ℂ)) ∈ complexPolydisk (fun _ : Fin 6 => (1 : ℝ)) δ0 := by
    intro j; simp [hδ0_pos]
  have h1_closed : (fun _ : Fin 6 => (1 : ℂ)) ∈ {R : Fin 6 → ℂ | ∀ j, ‖R j - 1‖ ≤ δ0} := by
    intro j; simp [hδ0_pos.le]
  have hφ_base : ∀ i : Fin 6, φInv i (fun _ => 1) = (phi0Base6 i : ℂ) := by
    have hpe := hφeq (fun _ => 1) h1_closed
    intro i; fin_cases i <;> dsimp [phi0Base6]
    · rw [hpe.1, hθbase.1]; push_cast; ring
    · rw [hpe.2.1, hθbase.2.1]; push_cast; ring
    · rw [hpe.2.2.1, hθbase.2.2.1]; push_cast; ring
    · rw [hpe.2.2.2.1, hθbase.2.2.2.1]; push_cast; ring
    · rw [hpe.2.2.2.2.1, hθbase.2.2.2.2.1]; push_cast; ring
    · rw [hpe.2.2.2.2.2, hθbase.2.2.2.2.2]; push_cast; ring
  have hφ_cont : ∀ i, ContinuousAt (φInv i) (fun _ => 1) := fun i =>
    ((hθφ_holo i).2.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hθ_cont : ∀ i, ContinuousAt (θInv i) (fun _ => 1) := fun i =>
    ((hθφ_holo i).1.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hu2_cont : ContinuousAt u2Inv (fun _ => 1) :=
    (hu2_holo.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hv2_cont : ContinuousAt v2Inv (fun _ => 1) :=
    (hv2_holo.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hu4_cont : ContinuousAt u4Inv (fun _ => 1) :=
    (hu4_holo.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hv4_cont : ContinuousAt v4Inv (fun _ => 1) :=
    (hv4_holo.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hΛ_an : AnalyticOnNhd ℂ ΛInv (complexPolydisk (fun _ => 1) δ0) :=
    analyticOnNhd_of_differentiableOn_fin hQopen hΛ_holo
  have hΛ_fd_cont : ContinuousAt (fderiv ℂ ΛInv) (fun _ => 1) :=
    (((hΛ_an.contDiffOn hQopen.uniqueDiffOn : ContDiffOn ℂ 2 ΛInv _).fderiv_of_isOpen
      hQopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn).continuousAt
      (hQopen.mem_nhds h1_mem)
  have hΛ_der_base : ∀ i : Fin 6, fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1) = (1 / 18 : ℂ) := by
    intro i
    have hJ := hJ6 (Pi.single i 1)
    let wv : Fin 6 → ℂ :=
      fderiv ℂ (fun R => ![w0Inv R, u2Inv R, v2Inv R, u4Inv R, v4Inv R, ΛInv R]) (fun _ => 1) (Pi.single i 1)
    have hΛw : wv 5 = fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1) := by
      have hproj : HasFDerivAt (fun v : Fin 6 → ℂ => v 5)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 5)
          (![w0Inv (fun _ => 1), u2Inv (fun _ => 1), v2Inv (fun _ => 1),
             u4Inv (fun _ => 1), v4Inv (fun _ => 1), ΛInv (fun _ => 1)]) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 5).hasFDerivAt
      have hvec : DifferentiableAt ℂ
          (fun R => ![w0Inv R, u2Inv R, v2Inv R, u4Inv R, v4Inv R, ΛInv R]) (fun _ => 1) := by
        rw [differentiableAt_pi]
        intro j; fin_cases j
        · exact hw0_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hu2_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hv2_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hu4_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hv4_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hΛ_holo.differentiableAt (hQopen.mem_nhds h1_mem)
      have hcomp := (hproj.comp (fun _ => 1) hvec.hasFDerivAt).fderiv
      have heq : ((fun v : Fin 6 → ℂ => v 5) ∘
          fun R => ![w0Inv R, u2Inv R, v2Inv R, u4Inv R, v4Inv R, ΛInv R]) = ΛInv := by
        funext R; simp
      rw [heq] at hcomp
      exact (congrArg (fun L => L (Pi.single i 1)) hcomp).symm
    have h0 := congrFun hJ 0
    have h1 := congrFun hJ 1
    have h2 := congrFun hJ 2
    have h3 := congrFun hJ 3
    have h4 := congrFun hJ 4
    have h5 := congrFun hJ 5
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map] at h0 h1 h2 h3 h4 h5
    have hsum : ((Pi.single i (1 : ℂ) : Fin 6 → ℂ) 0 + (Pi.single i (1 : ℂ) : Fin 6 → ℂ) 1 +
        (Pi.single i (1 : ℂ) : Fin 6 → ℂ) 2) + ((Pi.single i (1 : ℂ) : Fin 6 → ℂ) 3 +
        (Pi.single i (1 : ℂ) : Fin 6 → ℂ) 4 + (Pi.single i (1 : ℂ) : Fin 6 → ℂ) 5) = 1 := by
      fin_cases i <;> simp
    have hadd : (18 : ℂ) * wv 5 = 1 := by
      have hlin := congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) h3 h4) h5)
      rw [hsum] at hlin
      dsimp only [wv]
      linear_combination hlin
    rw [← hΛw]
    linear_combination (1 / 18 : ℂ) * hadd
  have hcond_open : ∀ᶠ R in nhds (fun _ : Fin 6 => (1 : ℂ)),
      (∀ i : Fin 6, ‖φInv i R - (phi0Base6 i : ℂ)‖ < Real.pi / 24) ∧
      (∀ i j : Fin 6, i ≠ j → ‖Complex.cos (φInv j R - φInv i R)‖ ≤ 2) ∧
      (∀ i : Fin 6, (1 / 36 : ℝ) < (fderiv ℂ ΛInv R (Pi.single i 1)).re) ∧
      (∀ i : Fin 6,
        1 < |-4 * (u2Inv R).re * Real.cos (2 * (θInv i R).re) -
          4 * (v2Inv R).re * Real.sin (2 * (θInv i R).re) -
          16 * (u4Inv R).re * Real.cos (4 * (θInv i R).re) -
          16 * (v4Inv R).re * Real.sin (4 * (θInv i R).re) -
          36 * Real.cos (6 * (θInv i R).re)|) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · rw [Filter.eventually_all]; intro i
      have h : ContinuousAt (fun R => ‖φInv i R - (phi0Base6 i : ℂ)‖) (fun _ => 1) :=
        ((hφ_cont i).sub continuousAt_const).norm
      have h0 : ‖φInv i (fun _ => 1) - (phi0Base6 i : ℂ)‖ < Real.pi / 24 := by
        rw [hφ_base i, sub_self, norm_zero]; positivity
      exact h.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds h0)
    · rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ h => absurd hij h)
      · have h := (Complex.continuous_cos.continuousAt.comp ((hφ_cont j).sub (hφ_cont i))).norm
        have h0 : ‖Complex.cos (φInv j (fun _ => 1) - φInv i (fun _ => 1))‖ < 2 := by
          rw [hφ_base j, hφ_base i, ← Complex.ofReal_sub, ← Complex.ofReal_cos,
            Complex.norm_real, Real.norm_eq_abs]
          exact (Real.abs_cos_le_one _).trans_lt (by norm_num)
        exact (h.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds h0)).mono
          (fun _ hlt _ => hlt.le)
    · rw [Filter.eventually_all]; intro i
      have h := Complex.continuous_re.continuousAt.comp
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).continuous.continuousAt.comp hΛ_fd_cont)
      have h0 : (1 / 36 : ℝ) < (fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1)).re := by
        rw [hΛ_der_base i]; norm_num
      exact h.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
    · rw [Filter.eventually_all]; intro i
      let expr : (Fin 6 → ℂ) → ℝ := fun R =>
        |-4 * (u2Inv R).re * Real.cos (2 * (θInv i R).re) -
          4 * (v2Inv R).re * Real.sin (2 * (θInv i R).re) -
          16 * (u4Inv R).re * Real.cos (4 * (θInv i R).re) -
          16 * (v4Inv R).re * Real.sin (4 * (θInv i R).re) -
          36 * Real.cos (6 * (θInv i R).re)|
      have hcont_e : ContinuousAt expr (fun _ => 1) := by
        have hu2' := Complex.continuous_re.continuousAt.comp hu2_cont
        have hv2' := Complex.continuous_re.continuousAt.comp hv2_cont
        have hu4' := Complex.continuous_re.continuousAt.comp hu4_cont
        have hv4' := Complex.continuous_re.continuousAt.comp hv4_cont
        have hθ' := Complex.continuous_re.continuousAt.comp (hθ_cont i)
        exact ((((((continuousAt_const.mul hu2').mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hθ'))).sub
          ((continuousAt_const.mul hv2').mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hθ')))).sub
          ((continuousAt_const.mul hu4').mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hθ')))).sub
          ((continuousAt_const.mul hv4').mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hθ')))).sub
          (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hθ')))).abs
      have h0 : 1 < expr (fun _ => 1) := by
        dsimp only [expr]
        rw [hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1]
        simp only [Complex.zero_re, mul_zero, zero_mul, sub_zero, zero_sub, abs_neg]
        fin_cases i <;> dsimp
        · rw [hθbase.1]; simp only [Complex.ofReal_re]
          rw [show 6 * (Real.pi / 2) = (Real.pi + Real.pi) + Real.pi by ring,
            Real.cos_add_pi, Real.cos_add_pi, Real.cos_pi]; norm_num
        · rw [hθbase.2.1]; simp only [Complex.ofReal_re]
          rw [show 6 * (Real.pi / 6) = Real.pi by ring, Real.cos_pi]; norm_num
        · rw [hθbase.2.2.1]; simp only [Complex.ofReal_re]
          rw [show 6 * (5 * Real.pi / 6) = (2 * Real.pi + 2 * Real.pi) + Real.pi by ring,
            Real.cos_add_pi, Real.cos_add_two_pi, Real.cos_two_pi]; norm_num
        · rw [hθbase.2.2.2.1]; simp
        · rw [hθbase.2.2.2.2.1]; simp only [Complex.ofReal_re]
          rw [show 6 * (2 * Real.pi / 3) = 2 * Real.pi + 2 * Real.pi by ring,
            Real.cos_add_two_pi, Real.cos_two_pi]; norm_num
        · rw [hθbase.2.2.2.2.2]; simp only [Complex.ofReal_re]
          rw [show 6 * (Real.pi / 3) = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num
      exact hcont_e.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hcond_open
  obtain ⟨ρ, hρ_pos, hρ⟩ := hcond_open
  let δ1 : ℝ := min (δ0 / 4) (ρ / 4)
  have hδ1_pos : 0 < δ1 := lt_min (by linarith) (by linarith)
  have h2δ1_lt : 2 * δ1 < δ0 := by linarith [min_le_left (δ0 / 4) (ρ / 4)]
  have hδ1_lt : δ1 < δ0 := by linarith
  have h2δ1_lt_ρ : 2 * δ1 < ρ := by linarith [min_le_right (δ0 / 4) (ρ / 4)]
  have hsub_ρ : ∀ R ∈ complexPolydisk (fun _ : Fin 6 => (1 : ℝ)) (2 * δ1),
      dist R (fun _ => 1) < ρ := by
    intro R hR; rw [dist_eq_norm, pi_norm_lt_iff hρ_pos]; intro j; exact (hR j).trans h2δ1_lt_ρ
  have hclosed_in_2δ1 : closedComplexPolydisk (fun _ : Fin 6 => (1 : ℝ)) δ1 ⊆
      complexPolydisk (fun _ : Fin 6 => (1 : ℝ)) (2 * δ1) :=
    closedComplexPolydisk_subset_open (by linarith)
  have h2closed_in_QC : ∀ R ∈ closedComplexPolydisk (fun _ : Fin 6 => (1 : ℝ)) (2 * δ1),
      ∀ j, ‖R j - 1‖ ≤ δ0 := fun R hR j => (hR j).trans h2δ1_lt.le
  have hclosed_in_QC : ∀ R ∈ closedComplexPolydisk (fun _ : Fin 6 => (1 : ℝ)) δ1,
      ∀ j, ‖R j - 1‖ ≤ δ0 := fun R hR j => (hR j).trans hδ1_lt.le
  obtain ⟨_, KΛ, _, _, _, hKΛ_nn, _, _, _, hΛ_lip, _, _⟩ :=
    polydisk_holo_bounds_and_lipschitz hδ1_pos hδ1_lt hΛ_holo
  have hφ_bds : ∀ i : Fin 6, ∃ Kφ M1 K1 : ℝ, 0 ≤ Kφ ∧ 0 ≤ M1 ∧ 0 ≤ K1 ∧
      (∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖φInv i R₁ - φInv i R₂‖ ≤ Kφ * ‖R₁ - R₂‖) ∧
      (∀ j : Fin 6, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖fderiv ℂ (φInv i) R (Pi.single j 1)‖ ≤ M1) ∧
      (∀ j : Fin 6, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖fderiv ℂ (φInv i) R₁ (Pi.single j 1) - fderiv ℂ (φInv i) R₂ (Pi.single j 1)‖ ≤ K1 * ‖R₁ - R₂‖) := by
    intro i
    obtain ⟨_, K, M1, K1, _, hK, hM1, hK1, _, hlip, hder, hdlip⟩ :=
      polydisk_holo_bounds_and_lipschitz hδ1_pos hδ1_lt (hθφ_holo i).2
    exact ⟨K, M1, K1, hK, hM1, hK1, hlip, hder, hdlip⟩
  choose Kφ_f M1_f K1_f hKφ_f hM1_f hK1_f hφ_lip_f hφ_der_f hφ_dlip_f using hφ_bds
  let Kφ : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Kφ_f
  let Mφ_der : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ M1_f
  let Kφ_der : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ K1_f
  have hKφ_le : ∀ i, Kφ_f i ≤ Kφ := fun i => Finset.le_sup' Kφ_f (Finset.mem_univ i)
  have hM1_le : ∀ i, M1_f i ≤ Mφ_der := fun i => Finset.le_sup' M1_f (Finset.mem_univ i)
  have hK1_le : ∀ i, K1_f i ≤ Kφ_der := fun i => Finset.le_sup' K1_f (Finset.mem_univ i)
  have hφ_conj : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
      starRingEnd ℂ (φInv i (fun j => starRingEnd ℂ (R j))) = φInv i R := by
    intro i R hR
    refine holo_conj_of_real_on_polydisk hδ0_pos (hθφ_holo i).2 ?_ R
      (closedComplexPolydisk_subset_open hδ1_lt hR)
    intro X hX
    exact ((hreal X (fun j => (hX j).le)).2.2.2.2.2.2.2.1 i).2
  have hΛ_an_re := analyticOnNhd_re_of_holo_realPolydisk hδ0_pos hΛ_holo
    (fun X hX => (hreal X (fun j => (hX j).le)).2.2.2.2.2.1)
  refine ⟨{
    δ0 := δ0
    δ1 := δ1
    hδ1_pos := hδ1_pos
    hδ1_lt := hδ1_lt
    h2δ1_lt := h2δ1_lt
    hδ0_lt := hδ0_lt
    w0NF := w0Inv
    u2NF := u2Inv
    v2NF := v2Inv
    u4NF := u4Inv
    v4NF := v4Inv
    ΛNF := ΛInv
    θNF := θInv
    φNF := φInv
    Cquad := max Cquad 0
    hCquad_nonneg := le_max_right _ _
    Mφ_der := Mφ_der
    Kφ := Kφ
    Kφ_der := Kφ_der
    KΛ := KΛ
    hMφ_der_nonneg := (hM1_f 0).trans (hM1_le 0)
    hKφ_nonneg := (hKφ_f 0).trans (hKφ_le 0)
    hKφ_der_nonneg := (hK1_f 0).trans (hK1_le 0)
    hKΛ_nonneg := hKΛ_nn
    w0_holo := hw0_holo
    u2_holo := hu2_holo
    v2_holo := hv2_holo
    u4_holo := hu4_holo
    v4_holo := hv4_holo
    Λ_holo := hΛ_holo
    θ_holo := fun i => (hθφ_holo i).1
    φ_holo := fun i => (hθφ_holo i).2
    base_vals := hbase
    θ_base := hθbase
    crit := fun R hR i => hcrit R (h2closed_in_QC R hR) i
    real_eqs := fun R hR => hreal R (fun j => (hR j).trans h2δ1_lt.le)
    φ_eq_θ := fun R hR => hφeq R (h2closed_in_QC R hR)
    Λ_quad := fun R hR => (hCquad R (hclosed_in_QC R hR)).trans (by gcongr; exact le_max_left _ _)
    φ_close := fun i R hR => (hρ (hsub_ρ R (hclosed_in_2δ1 hR))).1 i
    sin_lower := fun i j hij R hR => hsin_lo i j hij R (hclosed_in_QC R hR)
    cos_upper := fun i j hij R hR => (hρ (hsub_ρ R (hclosed_in_2δ1 hR))).2.1 i j hij
    sin_θ_ne := by
      intro i j hij R hR
      have hQC : ∀ m, ‖R m - 1‖ ≤ δ0 := fun m => (hR m).le.trans h2δ1_lt.le
      have hsin := hsin_lo i j hij R hQC
      have hφR := hφeq R hQC
      let sn : Fin 6 → ℝ := ![-1, 1, 1, 1, 1, -1]
      have hφsn : ∀ m : Fin 6, φInv m R = θInv m R + (sn m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by
        intro m; fin_cases m <;> dsimp [sn]
        · rw [hφR.1]; push_cast; ring
        · rw [hφR.2.1]; push_cast; ring
        · rw [hφR.2.2.1]; push_cast; ring
        · rw [hφR.2.2.2.1]; push_cast; ring
        · rw [hφR.2.2.2.2.1]; push_cast; ring
        · rw [hφR.2.2.2.2.2]; push_cast; ring
      have hsn_pm : ∀ m : Fin 6, sn m = 1 ∨ sn m = -1 := fun m => by fin_cases m <;> simp [sn]
      have hdiff_sin : ‖Complex.sin (θInv j R - θInv i R)‖ = ‖Complex.sin (φInv j R - φInv i R)‖ := by
        rw [hφsn j, hφsn i]
        rcases hsn_pm i with hi | hi <;> rcases hsn_pm j with hj | hj <;> rw [hi, hj]
        · congr 2; ring
        · rw [show θInv j R + ((-1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) -
              (θInv i R + ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
              (θInv j R - θInv i R) - (Real.pi : ℂ) by push_cast; ring,
            Complex.sin_sub_pi, norm_neg]
        · rw [show θInv j R + ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) -
              (θInv i R + ((-1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
              (θInv j R - θInv i R) + (Real.pi : ℂ) by push_cast; ring,
            Complex.sin_add_pi, norm_neg]
        · congr 2; ring
      intro hz; rw [hz, norm_zero] at hdiff_sin; linarith
    Λ_real_der_ne := by
      intro i R hR
      have hR0 : R ∈ realPolydisk (fun _ => 1) δ0 := fun j => (hR j).trans h2δ1_lt
      rw [hΛ_an_re.2 R hR0 i]
      have hRc : (fun j => (R j : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * δ1) := by
        intro j
        show ‖(R j : ℂ) - ((1 : ℝ) : ℂ)‖ < 2 * δ1
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hR j
      have hpos := (hρ (hsub_ρ _ hRc)).2.2.1 i
      linarith
    g6_second_deriv_ne := by
      intro i R hR
      dsimp only
      rw [deriv2_g6_real]
      have hRc : (fun j => (R j : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * δ1) := by
        intro j
        show ‖(R j : ℂ) - ((1 : ℝ) : ℂ)‖ < 2 * δ1
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hR j
      have hgt := (hρ (hsub_ρ _ hRc)).2.2.2 i
      intro hz; rw [hz, abs_zero] at hgt; linarith
    D6_sym := fun R hR => hD6 R (hclosed_in_QC R hR)
    φ_conj := hφ_conj
    φ_der_bound := fun i j R hR => (hφ_der_f i j R hR).trans (hM1_le i)
    φ_lip := fun i R₁ h1 R₂ h2 =>
      (hφ_lip_f i R₁ h1 R₂ h2).trans (mul_le_mul_of_nonneg_right (hKφ_le i) (norm_nonneg _))
    φ_der_lip := fun i j R₁ h1 R₂ h2 =>
      (hφ_dlip_f i j R₁ h1 R₂ h2).trans (mul_le_mul_of_nonneg_right (hK1_le i) (norm_nonneg _))
    Λ_lip := hΛ_lip
  }⟩

/-! ### 2. Unfolded `(TS_6)` system `mkSys6` -/

/-- Uniform `(TS_6)` constant `C0` depending ONLY on `Psi6BaseData` and profile bound `M`. -/
noncomputable def C0OfN6 (B : Psi6BaseData) (M : ℝ) : ℝ :=
  72 * B.Mφ_der * M + 1

lemma C0OfN6_pos (B : Psi6BaseData) {M : ℝ} (hM : 0 ≤ M) : 0 < C0OfN6 B M := by
  unfold C0OfN6; have := B.hMφ_der_nonneg; positivity

/-- Unfolded Riemann-invariant map for `n = 6`:
`ξ ↦ (1 + ε gA(ξ_0), 1 + ε gA(ξ_1), 1 + ε gA(ξ_2), 1 + ε gB(√3 ξ_3), 1 + ε gB(√3 ξ_4), 1 + ε gB(√3 ξ_5))`. -/
noncomputable def eval6 (gA gB : AdmissibleProfile) (ε : ℝ) (ξ : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun j => if (j : ℕ) < 3 then 1 + (ε : ℂ) * gA (ξ j) else 1 + (ε : ℂ) * gB ((Real.sqrt 3 : ℂ) * ξ j)

private lemma sqrt3_half_add_tenth_lt_one : Real.sqrt 3 * (1 / 2 : ℝ) + (1 / 10 : ℝ) < 1 := by
  have h1 : Real.sqrt 3 < 9 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma eval6_mem_closed (B : Psi6BaseData) {M : ℝ} (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) {ξ : Fin 6 → ℂ} (hξ : ξ ∈ stripD 6) :
    eval6 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
  intro j
  have hM : 0 ≤ M := le_trans (norm_nonneg (gA 0)) (hgA 0 (by simp [stripOne]))
  have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 3) (r := 1 / 10)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt3_half_add_tenth_lt_one
  by_cases hj : (j : ℕ) < 3
  · have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [eval6, ite_eq_left_iff.mpr (fun h => absurd hj h), Complex.ofReal_one,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (hgA _ hj1) hε).trans hεM
  · simp only [eval6, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_one,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (hscB.2.2.1 (ξ j) (hξ j)) hε).trans hεM

lemma eval6_diff_on (gA gB : AdmissibleProfile) (ε : ℝ) :
    DifferentiableOn ℂ (eval6 gA gB ε) (stripD 6) := by
  intro ξ hξ
  rw [differentiableWithinAt_pi]
  intro j
  by_cases hj : (j : ℕ) < 3
  · have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num : (1 / 2 : ℝ) < 1)
    have hg_at : DifferentiableAt ℂ gA (ξ j) := gA.holo.differentiableAt (isOpen_stripOne.mem_nhds hj1)
    have hproj : DifferentiableAt ℂ (fun η : Fin 6 → ℂ => η j) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt
    have heq : (fun η => eval6 gA gB ε η j) = fun η => 1 + (ε : ℂ) * gA (η j) := by
      funext η; simp [eval6, hj]
    rw [heq]
    exact ((differentiableAt_const (1 : ℂ)).add
      ((differentiableAt_const (ε : ℂ)).mul (hg_at.comp ξ hproj))).differentiableWithinAt
  · have hmem : (Real.sqrt 3 : ℂ) * ξ j ∈ stripOne := by
      show |((Real.sqrt 3 : ℂ) * ξ j).im| < 1
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      have h1 : |(ξ j).im| < 1 / 2 := hξ j
      have h2 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [abs_nonneg (ξ j).im]
    have hg_at : DifferentiableAt ℂ gB ((Real.sqrt 3 : ℂ) * ξ j) :=
      gB.holo.differentiableAt (isOpen_stripOne.mem_nhds hmem)
    have hproj : DifferentiableAt ℂ (fun η : Fin 6 → ℂ => (Real.sqrt 3 : ℂ) * η j) ξ :=
      (differentiableAt_const _).mul
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt
    have heq : (fun η => eval6 gA gB ε η j) = fun η => 1 + (ε : ℂ) * gB ((Real.sqrt 3 : ℂ) * η j) := by
      funext η; simp [eval6, hj]
    rw [heq]
    exact ((differentiableAt_const (1 : ℂ)).add
      ((differentiableAt_const (ε : ℂ)).mul (hg_at.comp ξ hproj))).differentiableWithinAt

/-- Coordinate derivative of `eval6`: `ε * gA'(ξ_j)` for `j < 3`, `ε * (gB(√3 ·))'(ξ_j)` for `j ≥ 3`. -/
noncomputable def eval6CoordDeriv (gA gB : AdmissibleProfile) (ε : ℝ) (j : Fin 6) (z : ℂ) : ℂ :=
  if (j : ℕ) < 3 then (ε : ℂ) * deriv gA z else (ε : ℂ) * deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) z

lemma fderiv_comp_eval6 {f : (Fin 6 → ℂ) → ℂ} {δ0 : ℝ}
    (hf : DifferentiableOn ℂ f (complexPolydisk (fun _ => 1) δ0))
    (gA gB : AdmissibleProfile) (ε : ℝ) {ξ : Fin 6 → ℂ} (hξ : ξ ∈ stripD 6)
    (hmaps : eval6 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) δ0) (j : Fin 6) :
    fderiv ℂ (fun η => f (eval6 gA gB ε η)) ξ (Pi.single j 1) =
      fderiv ℂ f (eval6 gA gB ε ξ) (Pi.single j 1) * eval6CoordDeriv gA gB ε j (ξ j) := by
  have hQopen : IsOpen (complexPolydisk (fun _ : Fin 6 => (1 : ℝ)) δ0) := isOpen_complexPolydisk _ _
  have hf_at : DifferentiableAt ℂ f (eval6 gA gB ε ξ) := hf.differentiableAt (hQopen.mem_nhds hmaps)
  have hEv_fderiv : HasFDerivAt (eval6 gA gB ε)
      (ContinuousLinearMap.pi fun m =>
        eval6CoordDeriv gA gB ε m (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m) ξ := by
    rw [hasFDerivAt_pi]
    intro m
    have hproj : HasFDerivAt (fun η : Fin 6 → ℂ => η m)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m).hasFDerivAt
    by_cases hm : (m : ℕ) < 3
    · have hm1 : ξ m ∈ stripOne := lt_trans (hξ m) (by norm_num : (1 / 2 : ℝ) < 1)
      have hg_at : HasDerivAt gA (deriv gA (ξ m)) (ξ m) :=
        (gA.holo.differentiableAt (isOpen_stripOne.mem_nhds hm1)).hasDerivAt
      have h1 : HasFDerivAt (fun η : Fin 6 → ℂ => gA (η m))
          (deriv gA (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m) ξ := by
        have hc : HasFDerivAt (fun η : Fin 6 → ℂ => gA (η m))
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv gA (ξ m))).comp
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m)) ξ :=
          hg_at.hasFDerivAt.comp ξ hproj
        convert hc using 1; ext v; simp [mul_comm]
      have h3 := (h1.const_mul (ε : ℂ)).const_add (1 : ℂ)
      convert h3 using 1
      · funext η; simp [eval6, hm]
      · simp only [eval6CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hm h), mul_smul]
    · have hmem : (Real.sqrt 3 : ℂ) * ξ m ∈ stripOne := by
        show |((Real.sqrt 3 : ℂ) * ξ m).im| < 1
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        have h1 : |(ξ m).im| < 1 / 2 := hξ m
        have h2 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        nlinarith [abs_nonneg (ξ m).im]
      have hg_sc : DifferentiableAt ℂ (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ m) :=
        (gB.holo.differentiableAt (isOpen_stripOne.mem_nhds hmem)).comp (ξ m)
          ((differentiableAt_const _).mul differentiableAt_id)
      have h1 : HasFDerivAt (fun η : Fin 6 → ℂ => gB ((Real.sqrt 3 : ℂ) * η m))
          (deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ m) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m) ξ := by
        have hc : HasFDerivAt (fun η : Fin 6 → ℂ => gB ((Real.sqrt 3 : ℂ) * η m))
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ m))).comp
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m)) ξ :=
          HasFDerivAt.comp (f := fun η : Fin 6 → ℂ => η m)
            (g := fun w : ℂ => gB ((Real.sqrt 3 : ℂ) * w)) ξ hg_sc.hasDerivAt.hasFDerivAt hproj
        convert hc using 1; ext v; simp [mul_comm]
      have h3 := (h1.const_mul (ε : ℂ)).const_add (1 : ℂ)
      convert h3 using 1
      · funext η; simp [eval6, hm]
      · simp only [eval6CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hm), mul_smul]
  have hcomp := (hf_at.hasFDerivAt.comp ξ hEv_fderiv).fderiv
  have hval := congrArg (fun L => L (Pi.single j 1)) hcomp
  rw [show fderiv ℂ (fun η => f (eval6 gA gB ε η)) ξ (Pi.single j 1) =
    (fderiv ℂ f (eval6 gA gB ε ξ) ∘L ContinuousLinearMap.pi fun m =>
      eval6CoordDeriv gA gB ε m (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m)
    (Pi.single j 1) from hval]
  have hvec : (ContinuousLinearMap.pi fun m =>
      eval6CoordDeriv gA gB ε m (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) m)
      (Pi.single j 1) = eval6CoordDeriv gA gB ε j (ξ j) • (Pi.single j (1 : ℂ) : Fin 6 → ℂ) := by
    ext m; by_cases hm : m = j <;> simp [hm]
  simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul]
  ring

lemma mkSys6_tsarev_compat (B : Psi6BaseData) {M : ℝ} (hM : 0 ≤ M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    let φ : Fin 6 → (Fin 6 → ℂ) → ℂ := fun m η => B.φNF m (eval6 gA gB ε η)
    let Γcoef : Fin 6 → Fin 6 → (Fin 6 → ℂ) → ℂ := fun a b η =>
      fderiv ℂ (φ a) η (Pi.single b 1) / Complex.sin (φ b η - φ a η)
    let cCoef : Fin 6 → Fin 6 → (Fin 6 → ℂ) → ℂ := fun a b η =>
      Complex.cos (φ b η - φ a η)
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → ∀ ξ ∈ stripD 6,
      fderiv ℂ (Γcoef i j) ξ (Pi.single k 1) =
        Γcoef i k ξ * Γcoef k j ξ + Γcoef i j ξ * Γcoef j k ξ * cCoef j k ξ -
        Γcoef i j ξ * Γcoef i k ξ * cCoef i k ξ ∧
      fderiv ℂ (fun η => Γcoef i j η * cCoef i j η) ξ (Pi.single k 1) =
        fderiv ℂ (fun η => Γcoef i k η * cCoef i k η) ξ (Pi.single j 1) := by
  intro φ Γcoef cCoef i j k hij hik hjk ξ hξ
  have hUopen : IsOpen (stripD 6) := by
    have heq : stripD 6 = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε hεM hζ
  let R0 : Fin 6 → ℝ := fun _ => 1
  let δ : ℝ := 2 * B.δ1
  have hδ_pos : 0 < δ := by have := B.hδ1_pos; positivity
  have hδ_sub : complexPolydisk R0 δ ⊆ complexPolydisk R0 B.δ0 := fun _ hR m => (hR m).trans B.h2δ1_lt
  have hΛ_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.Λ_holo.mono hδ_sub)
    (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.2.2.2.1)).1
  have hw0_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.w0_holo.mono hδ_sub)
    (fun X hX => (B.real_eqs X (fun m => (hX m).le)).1)).1
  have hu2_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.u2_holo.mono hδ_sub)
    (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.1)).1
  have hv2_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.v2_holo.mono hδ_sub)
    (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.1)).1
  have hu4_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.u4_holo.mono hδ_sub)
    (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.2.1)).1
  have hv4_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.v4_holo.mono hδ_sub)
    (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.2.2.1)).1
  let Ap : (Fin 6 → ℝ) → ℂ := fun R =>
    ⟨(B.u4NF (fun m => (R m : ℂ))).re, -(B.v4NF (fun m => (R m : ℂ))).re⟩
  have hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ) := by
    have heq : Ap = fun R =>
        Complex.ofRealCLM ((B.u4NF (fun m => (R m : ℂ))).re) +
        (Complex.I * Complex.ofRealCLM (-(B.v4NF (fun m => (R m : ℂ))).re)) := by
      funext R; apply Complex.ext <;> simp [Ap]
    rw [heq]
    have h1 : AnalyticOnNhd ℝ (fun R => Complex.ofRealCLM ((B.u4NF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
      fun R hR => (Complex.ofRealCLM.analyticAt _).comp (hu4_an R hR)
    have h2 : AnalyticOnNhd ℝ (fun R => Complex.I * Complex.ofRealCLM (-(B.v4NF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
      fun R hR => analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hv4_an.neg R hR))
    exact h1.add h2
  let Q4p : (Fin 6 → ℝ) → Fin 3 → ℝ := fun R =>
    ![(B.w0NF (fun m => (R m : ℂ))).re - (B.u2NF (fun m => (R m : ℂ))).re,
      2 * (B.v2NF (fun m => (R m : ℂ))).re,
      (B.w0NF (fun m => (R m : ℂ))).re + (B.u2NF (fun m => (R m : ℂ))).re]
  have hQ4p_an : ∀ l : Fin 3, AnalyticOnNhd ℝ (fun R => Q4p R l) (realPolydisk R0 δ) := by
    intro l; fin_cases l <;> dsimp [Q4p]
    · exact hw0_an.sub hu2_an
    · exact analyticOnNhd_const.mul hv2_an
    · exact hw0_an.add hu2_an
  let Runf : Fin 6 → ℂ → ℂ := fun m z =>
    if (m : ℕ) < 3 then 1 + (ε : ℂ) * gA z else 1 + (ε : ℂ) * gB ((Real.sqrt 3 : ℂ) * z)
  have hRunf_holo : ∀ m : Fin 6, DifferentiableOn ℂ (Runf m) stripHalf := by
    intro m; by_cases hm : (m : ℕ) < 3
    · simp only [Runf, ite_eq_left_iff.mpr (fun h => absurd hm h)]
      exact (differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_const (ε : ℂ)).mul
          (gA.holo.mono (fun z (hz : |z.im| < 1 / 2) => show |z.im| < 1 by linarith)))
    · simp only [Runf, ite_eq_right_iff.mpr (fun h => absurd h hm)]
      have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 3) (r := 1 / 10)
        (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt3_half_add_tenth_lt_one
      exact (differentiableOn_const (1 : ℂ)).add ((differentiableOn_const (ε : ℂ)).mul hscB.2.1)
  have hRunf_maps : ∀ ζ ∈ stripD 6, (fun m => Runf m (ζ m)) ∈ complexPolydisk R0 δ := fun ζ hζ m =>
    (hEv_maps ζ hζ m).trans_lt (by linarith [B.hδ1_pos])
  let hsnorm : Fin 6 → ℝ := ![-1, 1, 1, 1, 1, -1]
  have hφ_eq_snorm : ∀ m : Fin 6, ∀ ζ ∈ stripD 6,
      φ m ζ = B.θNF m (fun l => Runf l (ζ l)) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by
    intro m ζ hζ
    have h := B.φ_eq_θ (eval6 gA gB ε ζ) (fun l => (hEv_maps ζ hζ l).trans (by linarith [B.hδ1_pos]))
    have hev : (fun l => Runf l (ζ l)) = eval6 gA gB ε ζ := rfl
    rw [hev]
    fin_cases m <;> dsimp [φ, hsnorm]
    · rw [h.1]; push_cast; ring
    · rw [h.2.1]; push_cast; ring
    · rw [h.2.2.1]; push_cast; ring
    · rw [h.2.2.2.1]; push_cast; ring
    · rw [h.2.2.2.2.1]; push_cast; ring
    · rw [h.2.2.2.2.2]; push_cast; ring
  have hL22 := lemma_2_2_tsarev_compatibility_part2_proved
    (n := 6) (by omega) 1 one_ne_zero R0 δ hδ_pos
    (fun R => (B.ΛNF (fun m => (R m : ℂ))).re) Ap Q4p
    hΛ_an (fun R hR => by linarith [(B.real_eqs R (fun m => (hR m).le)).2.2.2.2.2.2.1])
    B.Λ_real_der_ne hAp_an hQ4p_an
    ![-1, -1, -1, 1, 1, 1] (fun m => by fin_cases m <;> simp)
    B.θNF (fun m => (B.θ_holo m).mono hδ_sub)
    (fun m R hR => ((B.real_eqs R (fun l => (hR l).le)).2.2.2.2.2.2.2.1 m).1)
    B.sin_θ_ne
    (by
      intro R hR m
      have hre := B.real_eqs R (fun l => (hR l).le)
      have hrc_closed : (fun l => (R l : ℂ)) ∈ closedComplexPolydisk R0 δ := fun l => by
        show ‖(R l : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ δ
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hR l).le
      have hw0_eq : B.w0NF (fun l => (R l : ℂ)) = ((B.w0NF (fun l => (R l : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hre.1])
      have hu2_eq : B.u2NF (fun l => (R l : ℂ)) = ((B.u2NF (fun l => (R l : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hre.2.1])
      have hv2_eq : B.v2NF (fun l => (R l : ℂ)) = ((B.v2NF (fun l => (R l : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hre.2.2.1])
      have hu4_eq : B.u4NF (fun l => (R l : ℂ)) = ((B.u4NF (fun l => (R l : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hre.2.2.2.1])
      have hv4_eq : B.v4NF (fun l => (R l : ℂ)) = ((B.v4NF (fun l => (R l : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hre.2.2.2.2.1])
      have hθ_eq : B.θNF m (fun l => (R l : ℂ)) = ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) :=
        Complex.ext (by simp) (by simp [(hre.2.2.2.2.2.2.2.1 m).1])
      refine ⟨?_, B.g6_second_deriv_ne m R hR, ?_⟩
      · have hc := B.crit (fun l => (R l : ℂ)) hrc_closed m
        rw [deriv_g6Profile_complex, hu2_eq, hv2_eq, hu4_eq, hv4_eq, hθ_eq] at hc
        change deriv (fun x => tsarevNormalG 6 1 (Ap R) (Q4p R) x)
          (B.θNF m (fun l => (R l : ℂ))).re = 0
        rw [(deriv_g6_real _ _ _ _ _ _).deriv]
        have hre_zero := congrArg Complex.re hc
        rw [show (2 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
            ((2 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring,
          show (4 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
            ((4 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring,
          show (6 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
            ((6 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring] at hre_zero
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
          mul_zero, sub_zero] at hre_zero
        simpa using hre_zero
      · have hg_eq : tsarevNormalG 6 1 (Ap R) (Q4p R) (B.θNF m (fun l => (R l : ℂ))).re =
            (g6Profile (B.w0NF (fun l => (R l : ℂ))) (B.u2NF (fun l => (R l : ℂ)))
              (B.v2NF (fun l => (R l : ℂ))) (B.u4NF (fun l => (R l : ℂ)))
              (B.v4NF (fun l => (R l : ℂ))) (B.θNF m (fun l => (R l : ℂ)))).re := by
          rw [hw0_eq, hu2_eq, hv2_eq, hu4_eq, hv4_eq, hθ_eq]
          exact tsarevNormalG_eq_g6Profile_re _ _ _ _ _ _
        have hpow3 : (B.ΛNF (fun l => (R l : ℂ))).re ^ ((6 : ℕ) / 2 : ℝ) =
            (B.ΛNF (fun l => (R l : ℂ))).re ^ 3 := by norm_num
        rw [hg_eq, hpow3]; fin_cases m <;> dsimp
        · simpa using hre.2.2.2.2.2.2.2.2.1
        · simpa using hre.2.2.2.2.2.2.2.2.2.1
        · simpa using hre.2.2.2.2.2.2.2.2.2.2.1
        · simpa using hre.2.2.2.2.2.2.2.2.2.2.2.1
        · simpa using hre.2.2.2.2.2.2.2.2.2.2.2.2.1
        · simpa using hre.2.2.2.2.2.2.2.2.2.2.2.2.2)
    hsnorm (fun m => by fin_cases m <;> simp [hsnorm])
    Runf hRunf_holo hRunf_maps
  let φ2 : Fin 6 → (Fin 6 → ℂ) → ℂ := fun m η =>
    B.θNF m (fun l => Runf l (η l)) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
  have hΓ_ev : ∀ a b, Γcoef a b =ᶠ[nhds ξ]
      (fun η => fderiv ℂ (φ2 a) η (Pi.single b 1) / Complex.sin (φ2 b η - φ2 a η)) := by
    intro a b
    filter_upwards [hUopen.mem_nhds hξ] with η hη
    have hfd_eq : fderiv ℂ (φ a) η = fderiv ℂ (φ2 a) η :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨stripD 6, hUopen.mem_nhds hη, fun ζ hζ => hφ_eq_snorm a ζ hζ⟩)
    simp only [Γcoef, hfd_eq, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
  have hc_ev : ∀ a b, cCoef a b =ᶠ[nhds ξ] (fun η => Complex.cos (φ2 b η - φ2 a η)) := by
    intro a b
    filter_upwards [hUopen.mem_nhds hξ] with η hη
    simp only [cCoef, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
  have hres := hL22 i j k hij hik hjk ξ hξ
  refine ⟨?_, ?_⟩
  · rw [(hΓ_ev i j).fderiv_eq, (hΓ_ev i k).eq_of_nhds, (hΓ_ev k j).eq_of_nhds,
      (hΓ_ev i j).eq_of_nhds, (hΓ_ev j k).eq_of_nhds, (hc_ev j k).eq_of_nhds, (hc_ev i k).eq_of_nhds]
    exact hres.1
  · have hprod1 : (fun η => Γcoef i j η * cCoef i j η) =ᶠ[nhds ξ]
        (fun η => (fderiv ℂ (φ2 i) η (Pi.single j 1) / Complex.sin (φ2 j η - φ2 i η)) *
          Complex.cos (φ2 j η - φ2 i η)) := (hΓ_ev i j).mul (hc_ev i j)
    have hprod2 : (fun η => Γcoef i k η * cCoef i k η) =ᶠ[nhds ξ]
        (fun η => (fderiv ℂ (φ2 i) η (Pi.single k 1) / Complex.sin (φ2 k η - φ2 i η)) *
          Complex.cos (φ2 k η - φ2 i η)) := (hΓ_ev i k).mul (hc_ev i k)
    rw [hprod1.fderiv_eq, hprod2.fderiv_eq]
    exact hres.2

/-- Build the `CompatibleTS 6 (C0OfN6 B M) ε` system for any admissible profiles `gA, gB` bounded by `M`. -/
noncomputable def mkSys6 (B : Psi6BaseData) {M : ℝ} (hM : 0 ≤ M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    CompatibleTS 6 (C0OfN6 B M) ε where
  Γcoef := fun i j ξ =>
    fderiv ℂ (fun η => B.φNF i (eval6 gA gB ε η)) ξ (Pi.single j 1) /
      Complex.sin (B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ))
  cCoef := fun i j ξ =>
    Complex.cos (B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ))
  holo_Γ := by
    intro i j hij
    let φ : Fin 6 → (Fin 6 → ℂ) → ℂ := fun m ξ => B.φNF m (eval6 gA gB ε ξ)
    have hUopen : IsOpen (stripD 6) := by
      have heq : stripD 6 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ξ hξ => eval6_mem_closed B gA gB hgA hgB hε hεM hξ
    have hEv_open : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
      fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
    have hφ_holo : ∀ m, DifferentiableOn ℂ (φ m) (stripD 6) := fun m =>
      (B.φ_holo m).comp (eval6_diff_on gA gB ε) hEv_open
    have hAn : AnalyticOnNhd ℂ (φ i) (stripD 6) :=
      analyticOnNhd_of_differentiableOn_fin hUopen (hφ_holo i)
    have hcd1 : ContDiffOn ℂ 1 (fderiv ℂ (φ i)) (stripD 6) :=
      (hAn.contDiffOn hUopen.uniqueDiffOn : ContDiffOn ℂ 2 (φ i) (stripD 6)).fderiv_of_isOpen
        hUopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hnum : DifferentiableOn ℂ (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1)) (stripD 6) := by
      intro ξ hξ
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin 6 → ℂ)).differentiableAt.comp ξ
        ((hcd1.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds hξ))).differentiableWithinAt
    have hden : DifferentiableOn ℂ (fun ξ => Complex.sin (φ j ξ - φ i ξ)) (stripD 6) :=
      Complex.differentiable_sin.comp_differentiableOn ((hφ_holo j).sub (hφ_holo i))
    change DifferentiableOn ℂ (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)) (stripD 6)
    rw [show (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)) =
        (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) * (Complex.sin (φ j ξ - φ i ξ))⁻¹) by
      funext ξ; rw [div_eq_mul_inv]]
    refine hnum.mul (hden.inv (fun ξ hξ hzero => ?_))
    have hlo := B.sin_lower i j hij (eval6 gA gB ε ξ) (hEv_maps ξ hξ)
    rw [show B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ) = φ j ξ - φ i ξ from rfl,
      hzero, norm_zero] at hlo
    linarith
  holo_c := by
    intro i j _
    have hEv_open : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
      fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (eval6_mem_closed B gA gB hgA hgB hε hεM hξ)
    have hφ_holo : ∀ m, DifferentiableOn ℂ (fun ξ => B.φNF m (eval6 gA gB ε ξ)) (stripD 6) := fun m =>
      (B.φ_holo m).comp (eval6_diff_on gA gB ε) hEv_open
    exact Complex.differentiable_cos.comp_differentiableOn ((hφ_holo j).sub (hφ_holo i))
  bound_Γ := by
    intro i j hij ξ hξ
    have hEv_maps := eval6_mem_closed B gA gB hgA hgB hε hεM hξ
    have hEv_open := closedComplexPolydisk_subset_open B.hδ1_lt hEv_maps
    have hscA := admissible_scaled_bounds gA hM hgA (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 3) (r := 1 / 10)
      (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt3_half_add_tenth_lt_one
    have hfd := fderiv_comp_eval6 (B.φ_holo i) gA gB ε hξ hEv_open j
    have hcd_le : ‖eval6CoordDeriv gA gB ε j (ξ j)‖ ≤ 18 * M * ε := by
      by_cases hj : (j : ℕ) < 3
      · simp only [eval6CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε]
        have h2 := hscA.2.2.2 (ξ j) (hξ j)
        simp only [Complex.ofReal_one, one_mul] at h2
        have h2' : ‖deriv gA (ξ j)‖ ≤ 18 * M := by linarith
        calc ε * ‖deriv gA (ξ j)‖ ≤ ε * (18 * M) := mul_le_mul_of_nonneg_left h2' hε
          _ = 18 * M * ε := by ring
      · simp only [eval6CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε]
        have h2 := hscB.2.2.2 (ξ j) (hξ j)
        have hs3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h2' : ‖deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ j)‖ ≤ 18 * M := by nlinarith
        calc ε * ‖deriv (fun w => gB ((Real.sqrt 3 : ℂ) * w)) (ξ j)‖ ≤ ε * (18 * M) :=
              mul_le_mul_of_nonneg_left h2' hε
          _ = 18 * M * ε := by ring
    have hM1 := B.hMφ_der_nonneg
    have hnum : ‖fderiv ℂ (fun η => B.φNF i (eval6 gA gB ε η)) ξ (Pi.single j 1)‖ ≤ B.Mφ_der * (18 * M * ε) := by
      rw [hfd, norm_mul]
      exact mul_le_mul (B.φ_der_bound i j (eval6 gA gB ε ξ) hEv_maps) hcd_le (norm_nonneg _) hM1
    have hden : (1 / 4 : ℝ) ≤ ‖Complex.sin (B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ))‖ :=
      B.sin_lower i j hij (eval6 gA gB ε ξ) hEv_maps
    rw [norm_div]
    calc ‖fderiv ℂ (fun η => B.φNF i (eval6 gA gB ε η)) ξ (Pi.single j 1)‖ /
          ‖Complex.sin (B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ))‖
        ≤ (B.Mφ_der * (18 * M * ε)) / (1 / 4 : ℝ) := by gcongr
      _ = (72 * B.Mφ_der * M) * ε := by ring
      _ ≤ (72 * B.Mφ_der * M + 1) * ε := by nlinarith
  bound_c := fun i j hij ξ hξ =>
    B.cos_upper i j hij (eval6 gA gB ε ξ) (eval6_mem_closed B gA gB hgA hgB hε hεM hξ)
  compat_offdiag := fun i j k hij hik hjk ξ hξ =>
    (mkSys6_tsarev_compat B hM gA gB hgA hgB hε hεM i j k hij hik hjk ξ hξ).1
  compat_diag := fun i j k hij hik hjk ξ hξ =>
    (mkSys6_tsarev_compat B hM gA gB hgA hgB hε hεM i j k hij hik hjk ξ hξ).2

/-! ### 3. Symmetries of `mkSys6` (`(2π,2π,2π,2π/√3,2π/√3,2π/√3)`-periodicity, reality, `-I`, `C_3`, `S_y`) -/

/-- `C_3` permutation on `Fin 6` with `permC3.symm = (1, 2, 0, 4, 5, 3)`. -/
def permC3 : Equiv.Perm (Fin 6) :=
  ⟨![2, 0, 1, 5, 3, 4], ![1, 2, 0, 4, 5, 3],
    fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

/-- `S_y` permutation `(0, 2, 1, 3, 5, 4)` on `Fin 6`. -/
def permSy6 : Equiv.Perm (Fin 6) :=
  ⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4],
    fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

/-- Signs `(1, 1, 1, -1, -1, -1)` for `S_y` on `Fin 6`. -/
def sSy6 : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]

private lemma admissible_int_periodic_n6 (g : AdmissibleProfile) (n : ℤ) {z : ℂ} (hz : z ∈ stripOne) :
    g (z + (n : ℝ) * (2 * Real.pi)) = g z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hz' : z + ((k : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
      show |(z + ((k : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
      have him : (z + ((k : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by simp [Complex.add_im, Complex.mul_im]
      rw [him]; exact hz
    have heq : z + ((((k : ℤ) + 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) =
        (z + ((k : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [heq, g.periodic _ hz']; simpa using ih
  | pred k ih =>
    have hz' : z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
      show |(z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
      have him : (z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [him]; exact hz
    have hstep := g.periodic _ hz'
    have heq : (z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi =
        z + (((-(k : ℤ) : ℤ) : ℝ) : ℂ) * (2 * Real.pi) := by push_cast; ring
    rw [heq] at hstep; rw [← hstep]; exact ih

private lemma sin_add_two_pi_c (z : ℂ) : Complex.sin (z + 2 * Real.pi) = Complex.sin z := by
  rw [show z + 2 * Real.pi = (z + Real.pi) + Real.pi by ring, Complex.sin_add_pi, Complex.sin_add_pi, neg_neg]

private lemma sin_sub_two_pi_c (z : ℂ) : Complex.sin (z - 2 * Real.pi) = Complex.sin z := by
  rw [show z - 2 * Real.pi = (z - Real.pi) - Real.pi by ring, Complex.sin_sub_pi, Complex.sin_sub_pi, neg_neg]

private lemma cos_add_two_pi_c (z : ℂ) : Complex.cos (z + 2 * Real.pi) = Complex.cos z := by
  rw [show z + 2 * Real.pi = (z + Real.pi) + Real.pi by ring, Complex.cos_add_pi, Complex.cos_add_pi, neg_neg]

private lemma cos_sub_two_pi_c (z : ℂ) : Complex.cos (z - 2 * Real.pi) = Complex.cos z := by
  rw [show z - 2 * Real.pi = (z - Real.pi) - Real.pi by ring, Complex.cos_sub_pi, Complex.cos_sub_pi, neg_neg]

lemma mkSys6_symmetries (B : Psi6BaseData) {M : ℝ} (hM : 0 ≤ M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    let sys := mkSys6 B hM gA gB hgA hgB hε hεM
    let TA : ℝ := 2 * Real.pi
    let TB : ℝ := 2 * Real.pi / Real.sqrt 3
    -- (1) Periodicity under `(n0*TA, n1*TA, n2*TA, n3*TB, n4*TB, n5*TB)`
    (∀ (n0 n1 n2 n3 n4 n5 : ℤ) (i j : Fin 6), i ≠ j → ∀ ξ ∈ stripD 6,
      let τ : Fin 6 → ℝ := ![(n0 : ℝ) * TA, (n1 : ℝ) * TA, (n2 : ℝ) * TA,
        (n3 : ℝ) * TB, (n4 : ℝ) * TB, (n5 : ℝ) * TB]
      sys.Γcoef i j (fun k => ξ k + (τ k : ℂ)) = sys.Γcoef i j ξ ∧
      sys.cCoef i j (fun k => ξ k + (τ k : ℂ)) = sys.cCoef i j ξ) ∧
    -- (2) Schwarz reality
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
      starRingEnd ℂ (sys.Γcoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.Γcoef i j ξ ∧
      starRingEnd ℂ (sys.cCoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.cCoef i j ξ) ∧
    -- (3) Central inversion `-I`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
      sys.Γcoef i j (fun k => -ξ k) = -sys.Γcoef i j ξ ∧
      sys.cCoef i j (fun k => -ξ k) = sys.cCoef i j ξ) ∧
    -- (4) `C_3` cyclic shift `ξ ↦ (ξ 1, ξ 2, ξ 0, ξ 4, ξ 5, ξ 3)`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
      sys.Γcoef (permC3 i) (permC3 j) (fun k => ξ (permC3.symm k)) = sys.Γcoef i j ξ ∧
      sys.cCoef (permC3 i) (permC3 j) (fun k => ξ (permC3.symm k)) = sys.cCoef i j ξ) ∧
    -- (5) `S_y` reflection `(ξ 0, ξ 2, ξ 1, -ξ 3, -ξ 5, -ξ 4)`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
      sys.Γcoef (permSy6 i) (permSy6 j) (fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)) =
        (sSy6 i : ℂ) * sys.Γcoef i j ξ ∧
      sys.cCoef (permSy6 i) (permSy6 j) (fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)) =
        (sSy6 i : ℂ) * (sSy6 j : ℂ) * sys.cCoef i j ξ) := by
  let sys := mkSys6 B hM gA gB hgA hgB hε hεM
  let TA : ℝ := 2 * Real.pi
  let TB : ℝ := 2 * Real.pi / Real.sqrt 3
  let φ : Fin 6 → (Fin 6 → ℂ) → ℂ := fun i ξ => B.φNF i (eval6 gA gB ε ξ)
  have hEv_maps : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval6_mem_closed B gA gB hgA hgB hε hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hφ_holo : ∀ i, DifferentiableOn ℂ (φ i) (stripD 6) := fun i =>
    (B.φ_holo i).comp (eval6_diff_on gA gB ε) hEv_open
  have hUopen : IsOpen (stripD 6) := by
    have heq : stripD 6 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 3) (r := 1 / 10)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt3_half_add_tenth_lt_one
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  -- Helper: `C_3` action on `B.φNF`
  let αC3 : Fin 6 → ℂ :=
    ![(4 * Real.pi / 3 : ℝ), -((2 * Real.pi / 3 : ℝ) : ℂ), -((2 * Real.pi / 3 : ℝ) : ℂ),
      -((2 * Real.pi / 3 : ℝ) : ℂ), -((2 * Real.pi / 3 : ℝ) : ℂ), (4 * Real.pi / 3 : ℝ)]
  have hφ_C3 : ∀ i : Fin 6, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
      B.φNF (permC3 i) ![R 1, R 2, R 0, R 4, R 5, R 3] = B.φNF i R + αC3 i := by
    intro i R hR
    let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
    let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
    have hR_C : R_C ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_C]; exact hR 1; exact hR 2; exact hR 0; exact hR 4; exact hR 5; exact hR 3
    have hR_C2 : R_C2 ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_C2]; exact hR 2; exact hR 0; exact hR 1; exact hR 5; exact hR 3; exact hR 4
    have hR_2 : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR j).trans (by linarith [B.hδ1_pos])
    have hRC_2 : R_C ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR_C j).trans (by linarith [B.hδ1_pos])
    have hRC2_2 : R_C2 ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR_C2 j).trans (by linarith [B.hδ1_pos])
    have hφR := B.φ_eq_θ R hR_2
    have hφRC := B.φ_eq_θ R_C hRC_2
    have hφRC2 := B.φ_eq_θ R_C2 hRC2_2
    have hdR := B.D6_sym R hR
    have hdRC := B.D6_sym R_C hR_C
    have hRCC : (![R_C 1, R_C 2, R_C 0, R_C 4, R_C 5, R_C 3] : Fin 6 → ℂ) = R_C2 := by
      ext j; fin_cases j <;> rfl
    have hRCC2 : (![R_C 2, R_C 0, R_C 1, R_C 5, R_C 3, R_C 4] : Fin 6 → ℂ) = R := by
      ext j; fin_cases j <;> rfl
    fin_cases i <;> dsimp [permC3, αC3]
    · have h1 := hdRC.2.2.2.1; rw [hRCC2] at h1
      rw [hφRC.2.2.1, hφR.1, h1]; push_cast; ring
    · have h1 := hdR.2.2.1
      rw [hφRC.1, hφR.2.1, h1]; push_cast; ring
    · have h1 := hdRC.2.2.1; rw [hRCC] at h1
      have h2 := hdR.2.2.2.1
      rw [hφRC.2.1, hφR.2.2.1, h1, h2]; push_cast; ring
    · have h1 := hdRC.2.2.2.2.2.1; rw [hRCC2] at h1
      rw [hφRC.2.2.2.2.2, hφR.2.2.2.1, h1]; push_cast; ring
    · have h1 := hdR.2.2.2.2.1
      rw [hφRC.2.2.2.1, hφR.2.2.2.2.1, h1]; push_cast; ring
    · have h1 := hdRC.2.2.2.2.1; rw [hRCC] at h1
      have h2 := hdR.2.2.2.2.2.1
      rw [hφRC.2.2.2.2.1, hφR.2.2.2.2.2, h1, h2]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Periodicity
    intro n0 n1 n2 n3 n4 n5 i j _ ξ hξ
    let τ : Fin 6 → ℝ := ![(n0 : ℝ) * TA, (n1 : ℝ) * TA, (n2 : ℝ) * TA,
      (n3 : ℝ) * TB, (n4 : ℝ) * TB, (n5 : ℝ) * TB]
    have hshift_eval : ∀ η ∈ stripD 6, eval6 gA gB ε (fun k => η k + (τ k : ℂ)) = eval6 gA gB ε η := by
      intro η hη; ext k
      fin_cases k <;> dsimp [eval6, τ, TA, TB]
      · have h1 : η 0 ∈ stripOne := lt_trans (hη 0) (by norm_num)
        congr 2; simpa [Complex.ofReal_mul] using admissible_int_periodic_n6 gA n0 h1
      · have h1 : η 1 ∈ stripOne := lt_trans (hη 1) (by norm_num)
        congr 2; simpa [Complex.ofReal_mul] using admissible_int_periodic_n6 gA n1 h1
      · have h1 : η 2 ∈ stripOne := lt_trans (hη 2) (by norm_num)
        congr 2; simpa [Complex.ofReal_mul] using admissible_int_periodic_n6 gA n2 h1
      · have h1 : (Real.sqrt 3 : ℂ) * η 3 ∈ stripOne := hscB.1 (η 3) (hη 3)
        have heq : (Real.sqrt 3 : ℂ) * (η 3 + (((n3 : ℝ) * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ)) =
            (Real.sqrt 3 : ℂ) * η 3 + ((n3 : ℝ) : ℂ) * (2 * Real.pi) := by
          push_cast; field_simp [hs3_ne]
        congr 2; rw [heq]; exact admissible_int_periodic_n6 gB n3 h1
      · have h1 : (Real.sqrt 3 : ℂ) * η 4 ∈ stripOne := hscB.1 (η 4) (hη 4)
        have heq : (Real.sqrt 3 : ℂ) * (η 4 + (((n4 : ℝ) * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ)) =
            (Real.sqrt 3 : ℂ) * η 4 + ((n4 : ℝ) : ℂ) * (2 * Real.pi) := by
          push_cast; field_simp [hs3_ne]
        congr 2; rw [heq]; exact admissible_int_periodic_n6 gB n4 h1
      · have h1 : (Real.sqrt 3 : ℂ) * η 5 ∈ stripOne := hscB.1 (η 5) (hη 5)
        have heq : (Real.sqrt 3 : ℂ) * (η 5 + (((n5 : ℝ) * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ)) =
            (Real.sqrt 3 : ℂ) * η 5 + ((n5 : ℝ) : ℂ) * (2 * Real.pi) := by
          push_cast; field_simp [hs3_ne]
        congr 2; rw [heq]; exact admissible_int_periodic_n6 gB n5 h1
    have hφ_shift : ∀ m, ∀ η ∈ stripD 6, φ m (fun k => η k + (τ k : ℂ)) = φ m η := fun m η hη => by
      simp only [φ, hshift_eval η hη]
    have hfd_shift : fderiv ℂ (φ i) (fun k => ξ k + (τ k : ℂ)) (Pi.single j 1) =
        fderiv ℂ (φ i) ξ (Pi.single j 1) := by
      have htr : HasFDerivAt (fun η : Fin 6 → ℂ => fun k => η k + (τ k : ℂ))
          (ContinuousLinearMap.id ℂ (Fin 6 → ℂ)) ξ := by
        change HasFDerivAt (fun η : Fin 6 → ℂ => η + fun k => (τ k : ℂ)) _ ξ
        exact (hasFDerivAt_id ξ).add_const _
      have hξτ : (fun k => ξ k + (τ k : ℂ)) ∈ stripD 6 := fun k => by simpa using hξ k
      have hcomp := ((hφ_holo i).differentiableAt (hUopen.mem_nhds hξτ) |>.hasFDerivAt.comp ξ htr).fderiv
      have hev : (φ i ∘ fun η => fun k => η k + (τ k : ℂ)) =ᶠ[nhds ξ] φ i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨stripD 6, hUopen.mem_nhds hξ, fun η hη => hφ_shift i η hη⟩
      rw [← hev.fderiv_eq] at *
      simpa using (congrArg (fun L => L (Pi.single j 1)) hcomp).symm
    refine ⟨?_, ?_⟩
    · change fderiv ℂ (φ i) (fun k => ξ k + (τ k : ℂ)) (Pi.single j 1) /
          Complex.sin (φ j (fun k => ξ k + (τ k : ℂ)) - φ i (fun k => ξ k + (τ k : ℂ))) =
        fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)
      rw [hfd_shift, hφ_shift i ξ hξ, hφ_shift j ξ hξ]
    · change Complex.cos (φ j (fun k => ξ k + (τ k : ℂ)) - φ i (fun k => ξ k + (τ k : ℂ))) =
        Complex.cos (φ j ξ - φ i ξ)
      rw [hφ_shift i ξ hξ, hφ_shift j ξ hξ]
  · -- (2) Schwarz reality
    have hconj := ts_coeff_conj_of_angle_conj sys φ hφ_holo
      (fun i ξ hξ => by
        have hev_conj : eval6 gA gB ε (fun k => starRingEnd ℂ (ξ k)) =
            fun k => starRingEnd ℂ (eval6 gA gB ε ξ k) := by
          ext k; by_cases hk : (k : ℕ) < 3
          · have hk1 : ξ k ∈ stripOne := lt_trans (hξ k) (by norm_num)
            have hg2 : gA (starRingEnd ℂ (ξ k)) = starRingEnd ℂ (gA (ξ k)) := by
              have := congrArg (starRingEnd ℂ) (admissible_real_sym gA (ξ k) hk1); simpa using this
            simp [eval6, hk, hg2]
          · have hk1 : (Real.sqrt 3 : ℂ) * ξ k ∈ stripOne := hscB.1 (ξ k) (hξ k)
            have hg2 : gB (starRingEnd ℂ ((Real.sqrt 3 : ℂ) * ξ k)) =
                starRingEnd ℂ (gB ((Real.sqrt 3 : ℂ) * ξ k)) := by
              have := congrArg (starRingEnd ℂ) (admissible_real_sym gB _ hk1); simpa using this
            simp [eval6, hk, ← hg2]
        simp only [φ, hev_conj]; exact B.φ_conj i (eval6 gA gB ε ξ) (hEv_maps ξ hξ))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    exact fun i j hij ξ hξ => ⟨hconj.1 i j hij ξ hξ, hconj.2 i j hij ξ hξ⟩
  · -- (3) Central inversion -I
    have hev_neg : ∀ ξ ∈ stripD 6, eval6 gA gB ε (fun k => ((-1 : ℝ) : ℂ) * ξ k) = eval6 gA gB ε ξ := by
      intro ξ hξ; ext k; by_cases hk : (k : ℕ) < 3
      · have hk1 : ξ k ∈ stripOne := lt_trans (hξ k) (by norm_num)
        simp only [eval6, ite_eq_left_iff.mpr (fun h => absurd hk h), Complex.ofReal_neg,
          Complex.ofReal_one, neg_mul, one_mul, gA.even _ hk1]
      · have hk1 : (Real.sqrt 3 : ℂ) * ξ k ∈ stripOne := hscB.1 (ξ k) (hξ k)
        simp only [eval6, ite_eq_right_iff.mpr (fun h => absurd h hk), Complex.ofReal_neg,
          Complex.ofReal_one, neg_mul, one_mul, mul_neg, gB.even _ hk1]
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      1 (fun _ => (-1 : ℝ)) (fun _ => Or.inr rfl) 1 (Or.inl rfl)
      (fun i => ⟨0, fun ξ hξ => by
        show φ i (fun k => ((-1 : ℝ) : ℂ) * ξ k) = ((1 : ℝ) : ℂ) * φ i ξ + 0
        simp only [φ, hev_neg ξ hξ, Complex.ofReal_one, one_mul, add_zero]⟩)
      (fun i j _ ξ hξ => by
        show Complex.sin (φ j (fun k => ((-1 : ℝ) : ℂ) * ξ k) - φ i (fun k => ((-1 : ℝ) : ℂ) * ξ k)) =
          ((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * Complex.sin (φ j ξ - φ i ξ)
        simp only [φ]; rw [hev_neg ξ hξ]; simp only [Complex.ofReal_one, Complex.ofReal_neg]; ring)
      (fun i j _ ξ hξ => by
        show Complex.cos (φ j (fun k => ((-1 : ℝ) : ℂ) * ξ k) - φ i (fun k => ((-1 : ℝ) : ℂ) * ξ k)) =
          ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * Complex.cos (φ j ξ - φ i ξ)
        simp only [φ]; rw [hev_neg ξ hξ]; simp only [Complex.ofReal_one, Complex.ofReal_neg]; ring)
    intro i j hij ξ hξ
    have h1 := hsym.1 i j hij ξ hξ
    have h2 := hsym.2 i j hij ξ hξ
    have hneg : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 6))) k)) = fun k => -ξ k := by
      funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 6))) k = k := rfl; rw [hk]; simp
    rw [hneg] at h1 h2
    exact ⟨by simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h1,
           by simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_neg, one_mul] using h2⟩
  · -- (4) C_3 cyclic shift
    have hEv_C3 : ∀ ξ ∈ stripD 6,
        eval6 gA gB ε (fun k => ξ (permC3.symm k)) =
        ![eval6 gA gB ε ξ 1, eval6 gA gB ε ξ 2, eval6 gA gB ε ξ 0,
          eval6 gA gB ε ξ 4, eval6 gA gB ε ξ 5, eval6 gA gB ε ξ 3] := by
      intro ξ _; ext k; fin_cases k <;> simp [eval6, permC3]
    have hαC3_cases : ∀ m : Fin 6, αC3 m = -((2 * Real.pi / 3 : ℝ) : ℂ) ∨ αC3 m = (4 * Real.pi / 3 : ℝ) := by
      intro m; fin_cases m <;> simp [αC3]
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      permC3 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl) 1 (Or.inl rfl)
      (fun i => ⟨αC3 i, fun ξ hξ => by
        simp only [φ, Complex.ofReal_one, one_mul, hEv_C3 ξ hξ, hφ_C3 i _ (hEv_maps ξ hξ)]⟩)
      (fun i j _ ξ hξ => by
        simp only [φ, Complex.ofReal_one, one_mul, hEv_C3 ξ hξ, hφ_C3 i _ (hEv_maps ξ hξ), hφ_C3 j _ (hEv_maps ξ hξ)]
        rcases hαC3_cases i with hi | hi <;> rcases hαC3_cases j with hj | hj <;> rw [hi, hj]
        · congr 1; ring
        · rw [show B.φNF j _ + ((4 * Real.pi / 3 : ℝ) : ℂ) -
              (B.φNF i _ + -((2 * Real.pi / 3 : ℝ) : ℂ)) =
              (B.φNF j _ - B.φNF i _) + 2 * Real.pi by push_cast; ring, sin_add_two_pi_c]
        · rw [show B.φNF j _ + -((2 * Real.pi / 3 : ℝ) : ℂ) -
              (B.φNF i _ + ((4 * Real.pi / 3 : ℝ) : ℂ)) =
              (B.φNF j _ - B.φNF i _) - 2 * Real.pi by push_cast; ring, sin_sub_two_pi_c]
        · congr 1; ring)
      (fun i j _ ξ hξ => by
        simp only [φ, Complex.ofReal_one, one_mul, hEv_C3 ξ hξ, hφ_C3 i _ (hEv_maps ξ hξ), hφ_C3 j _ (hEv_maps ξ hξ)]
        rcases hαC3_cases i with hi | hi <;> rcases hαC3_cases j with hj | hj <;> rw [hi, hj]
        · congr 1; ring
        · rw [show B.φNF j _ + ((4 * Real.pi / 3 : ℝ) : ℂ) -
              (B.φNF i _ + -((2 * Real.pi / 3 : ℝ) : ℂ)) =
              (B.φNF j _ - B.φNF i _) + 2 * Real.pi by push_cast; ring, cos_add_two_pi_c]
        · rw [show B.φNF j _ + -((2 * Real.pi / 3 : ℝ) : ℂ) -
              (B.φNF i _ + ((4 * Real.pi / 3 : ℝ) : ℂ)) =
              (B.φNF j _ - B.φNF i _) - 2 * Real.pi by push_cast; ring, cos_sub_two_pi_c]
        · congr 1; ring)
    intro i j hij ξ hξ
    have h1 := hsym.1 i j hij ξ hξ
    have h2 := hsym.2 i j hij ξ hξ
    simp only [Complex.ofReal_one, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  · -- (5) S_y reflection
    have hEv_Sy : ∀ ξ ∈ stripD 6,
        eval6 gA gB ε (fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)) =
        ![eval6 gA gB ε ξ 0, eval6 gA gB ε ξ 2, eval6 gA gB ε ξ 1,
          eval6 gA gB ε ξ 3, eval6 gA gB ε ξ 5, eval6 gA gB ε ξ 4] := by
      intro ξ hξ; ext k; fin_cases k <;> dsimp [eval6, permSy6, sSy6]
      · simp
      · simp
      · simp
      · have h3 : (Real.sqrt 3 : ℂ) * ξ 3 ∈ stripOne := hscB.1 (ξ 3) (hξ 3)
        simp [mul_neg, gB.even _ h3]
      · have h5 : (Real.sqrt 3 : ℂ) * ξ 5 ∈ stripOne := hscB.1 (ξ 5) (hξ 5)
        simp [mul_neg, gB.even _ h5]
      · have h4 : (Real.sqrt 3 : ℂ) * ξ 4 ∈ stripOne := hscB.1 (ξ 4) (hξ 4)
        simp [mul_neg, gB.even _ h4]
    let αSy6 : Fin 6 → ℂ := ![0, (2 * Real.pi : ℂ), (2 * Real.pi : ℂ), (Real.pi : ℂ), (Real.pi : ℂ), (Real.pi : ℂ)]
    have hφ_Sy : ∀ i : Fin 6, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
        B.φNF (permSy6 i) ![R 0, R 2, R 1, R 3, R 5, R 4] = -B.φNF i R + αSy6 i := by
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
      have hdR := B.D6_sym R hR
      have hdRC := B.D6_sym R_C hR_C
      have hdRC2 := B.D6_sym R_C2 hR_C2
      have hdRSy := B.D6_sym R_Sy hR_Sy
      have hφR := h2 R hR
      have hφRC := h2 R_C hR_C
      have hφRC2 := h2 R_C2 hR_C2
      have hφRSy := h2 R_Sy hR_Sy
      fin_cases i <;> dsimp [permSy6, αSy6]
      · rw [hdR.2.2.2.2.2.2.1]; ring
      · have hA : B.φNF 2 R_Sy = B.φNF 0 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] + (4 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C 0; exact hR_C 2; exact hR_C 1; exact hR_C 3; exact hR_C 5; exact hR_C 4)
          have h4 := hdRSy.2.2.2.1; rw [hRSy_C2] at h4
          rw [hφRSy.2.2.1, h3.1, h4]; push_cast; ring
        have hB : B.φNF 0 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] = -B.φNF 0 R_C := hdRC.2.2.2.2.2.2.1
        have hC : B.φNF 0 R_C = B.φNF 1 R - (2 * Real.pi / 3 : ℂ) := by
          rw [hφRC.1, hφR.2.1, hdR.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
      · have hA : B.φNF 1 R_Sy = B.φNF 0 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] + (2 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C2 0; exact hR_C2 2; exact hR_C2 1; exact hR_C2 3; exact hR_C2 5; exact hR_C2 4)
          have h4 := hdRSy.2.2.1; rw [hRSy_C] at h4
          rw [hφRSy.2.1, h3.1, h4]; push_cast; ring
        have hB : B.φNF 0 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] = -B.φNF 0 R_C2 := hdRC2.2.2.2.2.2.2.1
        have hC : B.φNF 0 R_C2 = B.φNF 2 R - (4 * Real.pi / 3 : ℂ) := by
          rw [hφRC2.1, hφR.2.2.1, hdR.2.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
      · rw [hdR.2.2.2.2.2.2.2]; ring
      · have hA : B.φNF 5 R_Sy = B.φNF 3 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] - (2 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C 0; exact hR_C 2; exact hR_C 1; exact hR_C 3; exact hR_C 5; exact hR_C 4)
          have h4 := hdRSy.2.2.2.2.2.1; rw [hRSy_C2] at h4
          rw [hφRSy.2.2.2.2.2, h3.2.2.2.1, h4]; push_cast; ring
        have hB : B.φNF 3 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] = (Real.pi : ℂ) - B.φNF 3 R_C := hdRC.2.2.2.2.2.2.2
        have hC : B.φNF 3 R_C = B.φNF 4 R - (2 * Real.pi / 3 : ℂ) := by
          rw [hφRC.2.2.2.1, hφR.2.2.2.2.1, hdR.2.2.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
      · have hA : B.φNF 4 R_Sy = B.φNF 3 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] + (2 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C2 0; exact hR_C2 2; exact hR_C2 1; exact hR_C2 3; exact hR_C2 5; exact hR_C2 4)
          have h4 := hdRSy.2.2.2.2.1; rw [hRSy_C] at h4
          rw [hφRSy.2.2.2.2.1, h3.2.2.2.1, h4]; push_cast; ring
        have hB : B.φNF 3 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] = (Real.pi : ℂ) - B.φNF 3 R_C2 := hdRC2.2.2.2.2.2.2.2
        have hC : B.φNF 3 R_C2 = B.φNF 5 R + (2 * Real.pi / 3 : ℂ) := by
          rw [hφRC2.2.2.2.1, hφR.2.2.2.2.2, hdR.2.2.2.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
    have hαSy_cases : ∀ m : Fin 6,
        (sSy6 m = 1 ∧ (αSy6 m = 0 ∨ αSy6 m = 2 * Real.pi)) ∨
        (sSy6 m = -1 ∧ αSy6 m = Real.pi) := by
      intro m; fin_cases m <;> simp [sSy6, αSy6]
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      permSy6 sSy6 (fun i => by fin_cases i <;> simp [sSy6]) (-1) (Or.inr rfl)
      (fun i => ⟨αSy6 i, fun ξ hξ => by
        simp only [φ, hEv_Sy ξ hξ, hφ_Sy i _ (hEv_maps ξ hξ), Complex.ofReal_neg, Complex.ofReal_one,
          neg_mul, one_mul]⟩)
      (fun i j _ ξ hξ => by
        simp only [φ, hEv_Sy ξ hξ, hφ_Sy i _ (hEv_maps ξ hξ), hφ_Sy j _ (hEv_maps ξ hξ)]
        rcases hαSy_cases i with ⟨hsi, hai | hai⟩ | ⟨hsi, hai⟩ <;>
        rcases hαSy_cases j with ⟨hsj, haj | haj⟩ | ⟨hsj, haj⟩ <;>
        rw [hsi, hsj, hai, haj] <;>
        simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) by ring, Complex.sin_neg]
        · rw [show -B.φNF j _ + 2 * Real.pi - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) + 2 * Real.pi by ring,
            sin_add_two_pi_c, Complex.sin_neg]
        · rw [show -B.φNF j _ + Real.pi - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) + Real.pi by ring,
            Complex.sin_add_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + 2 * Real.pi) = -(B.φNF j _ - B.φNF i _) - 2 * Real.pi by ring,
            sin_sub_two_pi_c, Complex.sin_neg]
        · rw [show -B.φNF j _ + 2 * Real.pi - (-B.φNF i _ + 2 * Real.pi) = -(B.φNF j _ - B.φNF i _) by ring,
            Complex.sin_neg]
        · rw [show -B.φNF j _ + Real.pi - (-B.φNF i _ + 2 * Real.pi) = -(B.φNF j _ - B.φNF i _) - Real.pi by ring,
            Complex.sin_sub_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + Real.pi) = -(B.φNF j _ - B.φNF i _) - Real.pi by ring,
            Complex.sin_sub_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + 2 * Real.pi - (-B.φNF i _ + Real.pi) = -(B.φNF j _ - B.φNF i _) + Real.pi by ring,
            Complex.sin_add_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + Real.pi - (-B.φNF i _ + Real.pi) = -(B.φNF j _ - B.φNF i _) by ring,
            Complex.sin_neg])
      (fun i j _ ξ hξ => by
        simp only [φ, hEv_Sy ξ hξ, hφ_Sy i _ (hEv_maps ξ hξ), hφ_Sy j _ (hEv_maps ξ hξ)]
        rcases hαSy_cases i with ⟨hsi, hai | hai⟩ | ⟨hsi, hai⟩ <;>
        rcases hαSy_cases j with ⟨hsj, haj | haj⟩ | ⟨hsj, haj⟩ <;>
        rw [hsi, hsj, hai, haj] <;>
        simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) by ring, Complex.cos_neg]
        · rw [show -B.φNF j _ + 2 * Real.pi - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) + 2 * Real.pi by ring,
            cos_add_two_pi_c, Complex.cos_neg]
        · rw [show -B.φNF j _ + Real.pi - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) + Real.pi by ring,
            Complex.cos_add_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + 2 * Real.pi) = -(B.φNF j _ - B.φNF i _) - 2 * Real.pi by ring,
            cos_sub_two_pi_c, Complex.cos_neg]
        · rw [show -B.φNF j _ + 2 * Real.pi - (-B.φNF i _ + 2 * Real.pi) = -(B.φNF j _ - B.φNF i _) by ring,
            Complex.cos_neg]
        · rw [show -B.φNF j _ + Real.pi - (-B.φNF i _ + 2 * Real.pi) = -(B.φNF j _ - B.φNF i _) - Real.pi by ring,
            Complex.cos_sub_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + Real.pi) = -(B.φNF j _ - B.φNF i _) - Real.pi by ring,
            Complex.cos_sub_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + 2 * Real.pi - (-B.φNF i _ + Real.pi) = -(B.φNF j _ - B.φNF i _) + Real.pi by ring,
            Complex.cos_add_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + Real.pi - (-B.φNF i _ + Real.pi) = -(B.φNF j _ - B.φNF i _) by ring,
            Complex.cos_neg])
    exact fun i j hij ξ hξ => ⟨hsym.1 i j hij ξ hξ, hsym.2 i j hij ξ hξ⟩

/-! ### 4. Global Volterra lift, symmetries, `G6A/G6B/L6` contraction for `n = 6` -/

private lemma mem_stripD6 {z0 z1 z2 z3 z4 z5 : ℂ}
    (h0 : z0 ∈ stripHalf) (h1 : z1 ∈ stripHalf) (h2 : z2 ∈ stripHalf)
    (h3 : z3 ∈ stripHalf) (h4 : z4 ∈ stripHalf) (h5 : z5 ∈ stripHalf) :
    (![z0, z1, z2, z3, z4, z5] : Fin 6 → ℂ) ∈ stripD 6 := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma zero_mem_stripHalf_n6 : (0 : ℂ) ∈ stripHalf := by
  show |(0 : ℂ).im| < 1 / 2; simp

private lemma real_mem_stripHalf_n6 (r : ℝ) : (r : ℂ) ∈ stripHalf := by
  show |(r : ℂ).im| < 1 / 2; simp

private lemma add_real_mem_stripHalf_n6 {z : ℂ} (hz : z ∈ stripHalf) (r : ℝ) :
    z + (r : ℂ) ∈ stripHalf := by
  show |(z + (r : ℂ)).im| < 1 / 2
  have him : (z + (r : ℂ)).im = z.im := by simp
  rw [him]; exact hz

private lemma sub_real_mem_stripHalf_n6 {z : ℂ} (hz : z ∈ stripHalf) (r : ℝ) :
    z - (r : ℂ) ∈ stripHalf := by
  show |(z - (r : ℂ)).im| < 1 / 2
  have him : (z - (r : ℂ)).im = z.im := by simp
  rw [him]; exact hz

private lemma neg_mem_stripHalf_n6 {z : ℂ} (hz : z ∈ stripHalf) : -z ∈ stripHalf := by
  show |(-z).im| < 1 / 2
  have him : (-z).im = -z.im := by simp
  rw [him, abs_neg]; exact hz

private lemma conj_mem_stripHalf_n6 {z : ℂ} (hz : z ∈ stripHalf) : starRingEnd ℂ z ∈ stripHalf := by
  show |(starRingEnd ℂ z).im| < 1 / 2
  have him : (starRingEnd ℂ z).im = -z.im := by simp
  rw [him, abs_neg]; exact hz

/-- Orbit A period `T_A = 2π`. -/
noncomputable def TA6 : ℝ := 2 * Real.pi

/-- Orbit B period `T_B = 2π / √3`. -/
noncomputable def TB6 : ℝ := 2 * Real.pi / Real.sqrt 3

/-- Slab radius `R = 5π / 2` for `n = 6`. -/
noncomputable def R6 : ℝ := 5 * Real.pi / 2

/-- Slab constant `A_6 = 2^5 exp(α * 5π/2)` for `n = 6`. -/
noncomputable def A6Const : ℝ := (2 : ℝ) ^ 5 * Real.exp (alphaWeight * (5 * Real.pi / 2))

lemma TA6_pos : 0 < TA6 := by unfold TA6; positivity

lemma TB6_pos : 0 < TB6 := by unfold TB6; positivity

private lemma R6_pos : 0 < R6 := by unfold R6; positivity

private lemma A6Const_ge_32 : (32 : ℝ) ≤ A6Const := by
  unfold A6Const
  have h1 : (1 : ℝ) ≤ Real.exp (alphaWeight * (5 * Real.pi / 2)) :=
    Real.one_le_exp (by unfold alphaWeight; positivity)
  linarith

private lemma A6Const_pos : 0 < A6Const := lt_of_lt_of_le (by norm_num) A6Const_ge_32

lemma TA6_mem_Icc : TA6 ∈ Set.Icc (3 : ℝ) 10 := by
  unfold TA6; exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_lt_four]⟩

lemma TB6_mem_Icc : TB6 ∈ Set.Icc (3 : ℝ) 10 := by
  unfold TB6
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [le_div_iff₀ hs3_pos]; linarith [Real.pi_gt_three]
  · rw [div_le_iff₀ hs3_pos]; linarith [Real.pi_lt_four]

private lemma TA6_le_R6 : TA6 ≤ R6 := by unfold TA6 R6; linarith [Real.pi_pos]

private lemma TB6_le_TA6 : TB6 ≤ TA6 := by
  unfold TA6 TB6
  have hs3_ge : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact div_le_self (by positivity) hs3_ge

private lemma two_TB6_le_R6 : 2 * TB6 ≤ R6 := by
  unfold TB6 R6
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (8 / 5 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [show 2 * (2 * Real.pi / Real.sqrt 3) = (4 * Real.pi) / Real.sqrt 3 by ring, div_le_iff₀ hs3_pos]
  nlinarith [Real.pi_pos]

private lemma TB6_le_R6 : TB6 ≤ R6 := by linarith [TB6_pos, two_TB6_le_R6]

lemma TA6_mem_range : 2 * Real.pi / Real.sqrt 3 ≤ TA6 ∧ TA6 ≤ 2 * Real.pi :=
  ⟨TB6_le_TA6, le_rfl⟩

lemma TB6_mem_range : 2 * Real.pi / Real.sqrt 3 ≤ TB6 ∧ TB6 ≤ 2 * Real.pi :=
  ⟨le_rfl, TB6_le_TA6⟩

lemma exp_alpha_TA6_le_two : Real.exp (alphaWeight * TA6) ≤ 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have harg : alphaWeight * TA6 ≤ 2 / 3 := by unfold alphaWeight TA6; linarith
  have he2 : Real.exp (2 : ℝ) < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num; exact he2
  have h23 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hle : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := by gcongr
    linarith
  exact (Real.exp_le_exp.mpr harg).trans h23

lemma exp_alpha_TB6_le_two : Real.exp (alphaWeight * TB6) ≤ 2 := by
  have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left TB6_le_TA6 hα.le)).trans exp_alpha_TA6_le_two

private lemma path_len_A6_le_24 : TA6 + 4 * TB6 ≤ 24 := by
  unfold TA6 TB6
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have htb : 2 * Real.pi / Real.sqrt 3 ≤ 2 * 3.15 / (17 / 10) := by
    rw [div_le_div_iff₀ hs3_pos (by norm_num)]; nlinarith [Real.pi_pos]
  linarith

private lemma path_len_B6_le_24 : 2 * TA6 + 3 * TB6 ≤ 24 := by
  unfold TA6 TB6
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have htb : 2 * Real.pi / Real.sqrt 3 ≤ 2 * 3.15 / (17 / 10) := by
    rw [div_le_div_iff₀ hs3_pos (by norm_num)]; nlinarith [Real.pi_pos]
  linarith

private lemma diffInverseOddOp_sub_eq_n6 {T : ℝ} (hT : 2 * Real.pi / Real.sqrt 3 ≤ T ∧ T ≤ 2 * Real.pi)
    (F₁ F₂ D : HInftyAlpha) (hD : ∀ z ∈ stripHalf, D z = F₁ z - F₂ z)
    {z : ℂ} (hz : z ∈ stripHalf) :
    diffInverseOddOp T F₁ z - diffInverseOddOp T F₂ z = diffInverseOddOp T D z := by
  have hlin := ((lemma_3_1_difference_inverse_proved T hT).2.1 F₁ F₂ 1 (-1) z hz).2
  have hfun_eq : diffInverseOddOp T (fun w => ((1 : ℝ) : ℂ) * F₁ w + ((-1 : ℝ) : ℂ) * F₂ w) z =
      diffInverseOddOp T D z := by
    unfold diffInverseOddOp diffInverseOp splitPlus splitMinus
    have hterm : ∀ w ∈ stripHalf, ((1 : ℝ) : ℂ) * F₁ w + ((-1 : ℝ) : ℂ) * F₂ w = D w :=
      fun w hw => by rw [hD w hw]; push_cast; ring
    have hsp : ∀ w ∈ stripHalf,
        (∑' k : ℕ, (((1 : ℝ) : ℂ) * F₁ (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) +
          ((-1 : ℝ) : ℂ) * F₂ (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) /
          (1 + Complex.exp (-(w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) / 2))) =
        (∑' k : ℕ, D (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) /
          (1 + Complex.exp (-(w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) / 2))) := by
      intro w hw; congr 1; ext k
      have hmem : w - ((k + 1 : ℕ) : ℂ) * (T : ℂ) ∈ stripHalf := by
        have := sub_real_mem_stripHalf_n6 hw (((k + 1 : ℕ) : ℝ) * T)
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using this
      rw [hterm _ hmem]
    have hsm : ∀ w ∈ stripHalf,
        (∑' k : ℕ, (((1 : ℝ) : ℂ) * F₁ (w + (k : ℂ) * (T : ℂ)) +
          ((-1 : ℝ) : ℂ) * F₂ (w + (k : ℂ) * (T : ℂ))) /
          (1 + Complex.exp ((w + (k : ℂ) * (T : ℂ)) / 2))) =
        (∑' k : ℕ, D (w + (k : ℂ) * (T : ℂ)) /
          (1 + Complex.exp ((w + (k : ℂ) * (T : ℂ)) / 2))) := by
      intro w hw; congr 1; ext k
      have hmem : w + (k : ℂ) * (T : ℂ) ∈ stripHalf := by
        have := add_real_mem_stripHalf_n6 hw ((k : ℝ) * T)
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using this
      rw [hterm _ hmem]
    rw [hsp z hz, hsm z hz, hsp (-z) (neg_mem_stripHalf_n6 hz), hsm (-z) (neg_mem_stripHalf_n6 hz)]
  rw [← hfun_eq, hlin]; push_cast; ring

/-- Unique global Volterra lift `S[φA, φB]` for `n = 6` on `stripD 6` with slab radius `R6 = 5π/2`. -/
noncomputable def lift6Of (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : (Fin 6 → ℂ) → (Fin 6 → ℂ) :=
  Classical.choose (lemma_3_2_part2_global_volterra_lift_proved (d := 6) (by omega)
    (C0OfN6 B M) ε R6 (C0OfN6_pos B hM.le).le hε0
    ⟨by unfold R6; linarith [Real.pi_pos], by unfold R6; linarith [Real.pi_pos]⟩
    h33 (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) ![p.1, p.1, p.1, p.2, p.2, p.2]).1

private lemma lift6Of_spec (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let sys := mkSys6 B hM.le gA gB hgA hgB hε0 hεM
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
    IsTSSolution sys S ∧
    (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = p.1 z ∧ S (Pi.single 1 z) 1 = p.1 z ∧
                      S (Pi.single 2 z) 2 = p.1 z ∧ S (Pi.single 3 z) 3 = p.2 z ∧
                      S (Pi.single 4 z) 4 = p.2 z ∧ S (Pi.single 5 z) 5 = p.2 z) ∧
    (∀ k : Fin 6, ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖S ξ m‖ ≤ A6Const * max p.1.weightedNorm p.2.weightedNorm) := by
  have hs := Classical.choose_spec (lemma_3_2_part2_global_volterra_lift_proved (d := 6) (by omega)
    (C0OfN6 B M) ε R6 (C0OfN6_pos B hM.le).le hε0
    ⟨by unfold R6; linarith [Real.pi_pos], by unfold R6; linarith [Real.pi_pos]⟩
    h33 (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) ![p.1, p.1, p.1, p.2, p.2, p.2]).1
  refine ⟨hs.1, fun z hz => ⟨hs.2.1 0 z hz, hs.2.1 1 z hz, hs.2.1 2 z hz,
    hs.2.1 3 z hz, hs.2.1 4 z hz, hs.2.1 5 z hz⟩, fun k ξ hξ m => ?_⟩
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin 6 => ((![p.1, p.1, p.1, p.2, p.2, p.2] : Fin 6 → HInftyAlpha) j).weightedNorm) ≤
      max p.1.weightedNorm p.2.weightedNorm := by
    apply Finset.sup'_le; intro j _; fin_cases j <;> dsimp
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
  have h := hs.2.2 k ξ hξ m
  exact h.trans (mul_le_mul_of_nonneg_left hsup A6Const_pos.le)

private lemma lift6Of_uniq (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    {S₁ S₂ : (Fin 6 → ℂ) → (Fin 6 → ℂ)}
    (h1 : IsTSSolution (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) S₁)
    (h2 : IsTSSolution (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) S₂)
    (hax : ∀ m : Fin 6, ∀ z ∈ stripHalf, S₁ (Pi.single m z) m = S₂ (Pi.single m z) m) :
    ∀ ξ ∈ stripD 6, S₁ ξ = S₂ ξ :=
  (lemma_3_2_part2_global_volterra_lift_proved (d := 6) (by omega)
    (C0OfN6 B M) ε R6 (C0OfN6_pos B hM.le).le hε0
    ⟨by unfold R6; linarith [Real.pi_pos], by unfold R6; linarith [Real.pi_pos]⟩
    h33 (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) (fun _ => phi0HInfty)).2.1 S₁ S₂ h1 h2 hax

private lemma lift6Of_symmetries (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
    (∀ ξ ∈ stripD 6, ∀ i : Fin 6, starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i) ∧
    (IsOddOnStrip p.1 → IsOddOnStrip p.2 → ∀ ξ ∈ stripD 6, ∀ i : Fin 6, S (fun k => -ξ k) i = -S ξ i) ∧
    (∀ ξ ∈ stripD 6, ∀ i : Fin 6, S (fun k => ξ (permC3.symm k)) (permC3 i) = S ξ i) ∧
    (IsOddOnStrip p.2 → ∀ ξ ∈ stripD 6, ∀ i : Fin 6,
      (sSy6 i : ℂ) * S (fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)) (permSy6 i) = S ξ i) := by
  let sys := mkSys6 B hM.le gA gB hgA hgB hε0 hεM
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hsyms := mkSys6_symmetries B hM.le gA gB hgA hgB hε0 hεM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hSc := isTSSolution_conj hs.1 (fun i j hij ξ hξ => (hsyms.2.1 i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hsyms.2.1 i j hij ξ hξ).2)
    have heq := lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSc hs.1 (fun m z hz => by
      have hsing : (fun k => starRingEnd ℂ ((Pi.single m z : Fin 6 → ℂ) k)) =
          Pi.single m (starRingEnd ℂ z) := by ext k; by_cases hk : k = m <;> simp [hk]
      rw [hsing]
      fin_cases m <;> dsimp
      · rw [(hs.2.1 _ (conj_mem_stripHalf_n6 hz)).1, (hs.2.1 z hz).1, p.1.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf_n6 hz)).2.1, (hs.2.1 z hz).2.1, p.1.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf_n6 hz)).2.2.1, (hs.2.1 z hz).2.2.1, p.1.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf_n6 hz)).2.2.2.1, (hs.2.1 z hz).2.2.2.1, p.2.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf_n6 hz)).2.2.2.2.1, (hs.2.1 z hz).2.2.2.2.1, p.2.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf_n6 hz)).2.2.2.2.2, (hs.2.1 z hz).2.2.2.2.2, p.2.real_sym z hz])
    exact fun ξ hξ i => congrFun (heq ξ hξ) i
  · intro ho1 ho2
    have hSn : IsTSSolution sys (fun ξ i => ((-1 : ℝ) : ℂ) * S (fun k => ((-1 : ℝ) : ℂ) * ξ k) i) :=
      isTSSolution_signed_perm hs.1 1 (fun _ => (-1 : ℝ)) (fun _ => Or.inr rfl)
        (fun i j hij ξ hξ => by
          have h := (hsyms.2.2.1 i j hij ξ hξ).1
          have hf : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 6))) k)) = fun k => -ξ k := by
            funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 6))) k = k := rfl; rw [hk]; simp
          rw [hf]; simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h)
        (fun i j hij ξ hξ => by
          have h := (hsyms.2.2.1 i j hij ξ hξ).2
          have hf : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 6))) k)) = fun k => -ξ k := by
            funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 6))) k = k := rfl; rw [hk]; simp
          rw [hf]; simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_neg, one_mul] using h)
    have heq := lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSn hs.1 (fun m z hz => by
      have hsing : (fun k => ((-1 : ℝ) : ℂ) * (Pi.single m z : Fin 6 → ℂ) k) = Pi.single m (-z) := by
        ext k; by_cases hk : k = m <;> simp [hk]
      dsimp only [S]; rw [hsing]
      fin_cases m <;> dsimp
      · rw [(hs.2.1 _ (neg_mem_stripHalf_n6 hz)).1, (hs.2.1 z hz).1, ho1 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf_n6 hz)).2.1, (hs.2.1 z hz).2.1, ho1 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf_n6 hz)).2.2.1, (hs.2.1 z hz).2.2.1, ho1 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf_n6 hz)).2.2.2.1, (hs.2.1 z hz).2.2.2.1, ho2 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf_n6 hz)).2.2.2.2.1, (hs.2.1 z hz).2.2.2.2.1, ho2 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf_n6 hz)).2.2.2.2.2, (hs.2.1 z hz).2.2.2.2.2, ho2 z hz]; push_cast; ring)
    intro ξ hξ i
    have h1 := congrFun (heq ξ hξ) i
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h1
    linear_combination -h1
  · have hC3 := isTSSolution_signed_perm hs.1 permC3 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl)
      (fun i j hij ξ hξ => by simpa only [Complex.ofReal_one, one_mul] using (hsyms.2.2.2.1 i j hij ξ hξ).1)
      (fun i j hij ξ hξ => by simpa only [Complex.ofReal_one, one_mul] using (hsyms.2.2.2.1 i j hij ξ hξ).2)
    have heq := lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hC3 hs.1 (fun m z hz => by
      have hsing : (fun k => ((1 : ℝ) : ℂ) * (Pi.single m z : Fin 6 → ℂ) (permC3.symm k)) =
          Pi.single (permC3 m) z := by
        ext k; by_cases hk : k = permC3 m
        · subst hk; simp
        · have hne : permC3.symm k ≠ m := fun h => hk (by rw [← h]; simp)
          simp [hk, hne]
      rw [hsing]; simp only [Complex.ofReal_one, one_mul]
      fin_cases m <;> dsimp [permC3]
      · rw [(hs.2.1 z hz).2.2.1, (hs.2.1 z hz).1]
      · rw [(hs.2.1 z hz).1, (hs.2.1 z hz).2.1]
      · rw [(hs.2.1 z hz).2.1, (hs.2.1 z hz).2.2.1]
      · rw [(hs.2.1 z hz).2.2.2.2.2, (hs.2.1 z hz).2.2.2.1]
      · rw [(hs.2.1 z hz).2.2.2.1, (hs.2.1 z hz).2.2.2.2.1]
      · rw [(hs.2.1 z hz).2.2.2.2.1, (hs.2.1 z hz).2.2.2.2.2])
    intro ξ hξ i
    have h1 := congrFun (heq ξ hξ) i
    simpa only [Complex.ofReal_one, one_mul] using h1
  · intro ho2
    have hSy := isTSSolution_signed_perm hs.1 permSy6 sSy6 (fun i => by fin_cases i <;> simp [sSy6])
      (fun i j hij ξ hξ => (hsyms.2.2.2.2 i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hsyms.2.2.2.2 i j hij ξ hξ).2)
    have heq := lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSy hs.1 (fun m z hz => by
      have hsing : (fun k => (sSy6 (permSy6.symm k) : ℂ) * (Pi.single m z : Fin 6 → ℂ) (permSy6.symm k)) =
          Pi.single (permSy6 m) ((sSy6 m : ℂ) * z) := by
        ext k; by_cases hk : k = permSy6 m
        · subst hk; simp
        · have hne : permSy6.symm k ≠ m := fun h => hk (by rw [← h]; simp)
          simp [hk, hne]
      rw [hsing]
      fin_cases m <;> dsimp [permSy6, sSy6]
      · simp only [one_mul]
      · simp only [one_mul]; rw [(hs.2.1 z hz).2.2.1, (hs.2.1 z hz).2.1]
      · simp only [one_mul]; rw [(hs.2.1 z hz).2.1, (hs.2.1 z hz).2.2.1]
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
        rw [(hs.2.1 (-z) (neg_mem_stripHalf_n6 hz)).2.2.2.1, (hs.2.1 z hz).2.2.2.1, ho2 z hz]; ring
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
        rw [(hs.2.1 (-z) (neg_mem_stripHalf_n6 hz)).2.2.2.2.2, (hs.2.1 z hz).2.2.2.2.1, ho2 z hz]; ring
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
        rw [(hs.2.1 (-z) (neg_mem_stripHalf_n6 hz)).2.2.2.2.1, (hs.2.1 z hz).2.2.2.2.2, ho2 z hz]; ring)
    exact fun ξ hξ i => congrFun (heq ξ hξ) i

private lemma lift6Of_sub (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p q : HInftyAlpha × HInftyAlpha) {ξ : Fin 6 → ℂ} (hξ : ξ ∈ stripD 6) :
    lift6Of B hM gA gB hgA hgB hε0 hεM h33 (subHInfty p.1 q.1, subHInfty p.2 q.2) ξ =
      fun i => lift6Of B hM gA gB hgA hgB hε0 hεM h33 p ξ i -
        lift6Of B hM gA gB hgA hgB hε0 hεM h33 q ξ i := by
  have hp := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hq := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 q
  have hpq := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 (subHInfty p.1 q.1, subHInfty p.2 q.2)
  exact lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hpq.1 (isTSSolution_sub hp.1 hq.1) (fun m z hz => by
    fin_cases m <;> dsimp
    · rw [(hpq.2.1 z hz).1, (hp.2.1 z hz).1, (hq.2.1 z hz).1, subHInfty_apply p.1 q.1 hz]
    · rw [(hpq.2.1 z hz).2.1, (hp.2.1 z hz).2.1, (hq.2.1 z hz).2.1, subHInfty_apply p.1 q.1 hz]
    · rw [(hpq.2.1 z hz).2.2.1, (hp.2.1 z hz).2.2.1, (hq.2.1 z hz).2.2.1, subHInfty_apply p.1 q.1 hz]
    · rw [(hpq.2.1 z hz).2.2.2.1, (hp.2.1 z hz).2.2.2.1, (hq.2.1 z hz).2.2.2.1, subHInfty_apply p.2 q.2 hz]
    · rw [(hpq.2.1 z hz).2.2.2.2.1, (hp.2.1 z hz).2.2.2.2.1, (hq.2.1 z hz).2.2.2.2.1, subHInfty_apply p.2 q.2 hz]
    · rw [(hpq.2.1 z hz).2.2.2.2.2, (hp.2.1 z hz).2.2.2.2.2, (hq.2.1 z hz).2.2.2.2.2, subHInfty_apply p.2 q.2 hz]) ξ hξ

/-- Generic 4-segment axis-path bound in `slabD 6 k R6` for any `IsTSSolution sys F`
bounded by `M_F` on `slabD 6 k R6`. -/
private lemma norm_sub_ts6_path4 {C0 ε M_F : ℝ} (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hMF : 0 ≤ M_F)
    {sys : CompatibleTS 6 C0 ε} {F : (Fin 6 → ℂ) → (Fin 6 → ℂ)} (hF : IsTSSolution sys F)
    (k : Fin 6) (hbd : ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6, Real.exp (-alphaWeight * |(ξ k).re|) * ‖F ξ m‖ ≤ M_F)
    (j1 j2 j3 j4 : Fin 6) (hj1 : j1 ≠ k) (hj2 : j2 ≠ k) (hj3 : j3 ≠ k) (hj4 : j4 ≠ k)
    (p0 p1 p2 p3 p4 : Fin 6 → ℂ)
    (hp0 : p0 ∈ slabD 6 k R6) (hp1 : p1 ∈ slabD 6 k R6) (hp2 : p2 ∈ slabD 6 k R6)
    (hp3 : p3 ∈ slabD 6 k R6) (hp4 : p4 ∈ slabD 6 k R6)
    (h01 : ∀ m, m ≠ j1 → p0 m = p1 m) (h12 : ∀ m, m ≠ j2 → p1 m = p2 m)
    (h23 : ∀ m, m ≠ j3 → p2 m = p3 m) (h34 : ∀ m, m ≠ j4 → p3 m = p4 m)
    (him01 : (p0 j1).im = 0 ∧ (p1 j1).im = 0) (him12 : (p1 j2).im = 0 ∧ (p2 j2).im = 0)
    (him23 : (p2 j3).im = 0 ∧ (p3 j3).im = 0) (him34 : (p3 j4).im = 0 ∧ (p4 j4).im = 0)
    {L : ℝ} (hL : |(p1 j1).re - (p0 j1).re| + |(p2 j2).re - (p1 j2).re| +
        |(p3 j3).re - (p2 j3).re| + |(p4 j4).re - (p3 j4).re| ≤ L) :
    Real.exp (-alphaWeight * |(p0 k).re|) * ‖F p4 k - F p0 k‖ ≤ 3 * C0 * ε * M_F * L := by
  have hs1 := norm_sub_ts_along_axis hC0 hε hMF hF k k j1 hj1.symm hj1 hbd hp0 hp1 (fun m hm => (h01 m hm).symm) him01.1 him01.2
  have hs2 := norm_sub_ts_along_axis hC0 hε hMF hF k k j2 hj2.symm hj2 hbd hp1 hp2 (fun m hm => (h12 m hm).symm) him12.1 him12.2
  have hs3 := norm_sub_ts_along_axis hC0 hε hMF hF k k j3 hj3.symm hj3 hbd hp2 hp3 (fun m hm => (h23 m hm).symm) him23.1 him23.2
  have hs4 := norm_sub_ts_along_axis hC0 hε hMF hF k k j4 hj4.symm hj4 hbd hp3 hp4 (fun m hm => (h34 m hm).symm) him34.1 him34.2
  have hk01 : p0 k = p1 k := h01 k hj1.symm
  have hk12 : p1 k = p2 k := h12 k hj2.symm
  have hk23 : p2 k = p3 k := h23 k hj3.symm
  rw [← hk01] at hs2
  rw [← hk12, ← hk01] at hs3
  rw [← hk23, ← hk12, ← hk01] at hs4
  have htri : ‖F p4 k - F p0 k‖ ≤
      ‖F p4 k - F p3 k‖ + ‖F p3 k - F p2 k‖ + ‖F p2 k - F p1 k‖ + ‖F p1 k - F p0 k‖ := by
    have hsplit : F p4 k - F p0 k =
        (F p4 k - F p3 k) + (F p3 k - F p2 k) + (F p2 k - F p1 k) + (F p1 k - F p0 k) := by ring
    rw [hsplit]
    have h1 := norm_add_le ((F p4 k - F p3 k) + (F p3 k - F p2 k) + (F p2 k - F p1 k)) (F p1 k - F p0 k)
    have h2 := norm_add_le ((F p4 k - F p3 k) + (F p3 k - F p2 k)) (F p2 k - F p1 k)
    have h3 := norm_add_le (F p4 k - F p3 k) (F p3 k - F p2 k)
    linarith
  have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |(p0 k).re|)).le
  have hce : 0 ≤ 3 * C0 * ε * M_F := by positivity
  nlinarith only [hm, hs1, hs2, hs3, hs4, hL, hce]

/-- Generic 5-segment axis-path bound in `slabD 6 k R6` for any `IsTSSolution sys F`
bounded by `M_F` on `slabD 6 k R6`. -/
private lemma norm_sub_ts6_path5 {C0 ε M_F : ℝ} (hC0 : 0 ≤ C0) (hε : 0 ≤ ε) (hMF : 0 ≤ M_F)
    {sys : CompatibleTS 6 C0 ε} {F : (Fin 6 → ℂ) → (Fin 6 → ℂ)} (hF : IsTSSolution sys F)
    (k : Fin 6) (hbd : ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6, Real.exp (-alphaWeight * |(ξ k).re|) * ‖F ξ m‖ ≤ M_F)
    (j1 j2 j3 j4 j5 : Fin 6) (hj1 : j1 ≠ k) (hj2 : j2 ≠ k) (hj3 : j3 ≠ k) (hj4 : j4 ≠ k) (hj5 : j5 ≠ k)
    (p0 p1 p2 p3 p4 p5 : Fin 6 → ℂ)
    (hp0 : p0 ∈ slabD 6 k R6) (hp1 : p1 ∈ slabD 6 k R6) (hp2 : p2 ∈ slabD 6 k R6)
    (hp3 : p3 ∈ slabD 6 k R6) (hp4 : p4 ∈ slabD 6 k R6) (hp5 : p5 ∈ slabD 6 k R6)
    (h01 : ∀ m, m ≠ j1 → p0 m = p1 m) (h12 : ∀ m, m ≠ j2 → p1 m = p2 m)
    (h23 : ∀ m, m ≠ j3 → p2 m = p3 m) (h34 : ∀ m, m ≠ j4 → p3 m = p4 m)
    (h45 : ∀ m, m ≠ j5 → p4 m = p5 m)
    (him01 : (p0 j1).im = 0 ∧ (p1 j1).im = 0) (him12 : (p1 j2).im = 0 ∧ (p2 j2).im = 0)
    (him23 : (p2 j3).im = 0 ∧ (p3 j3).im = 0) (him34 : (p3 j4).im = 0 ∧ (p4 j4).im = 0)
    (him45 : (p4 j5).im = 0 ∧ (p5 j5).im = 0)
    {L : ℝ} (hL : |(p1 j1).re - (p0 j1).re| + |(p2 j2).re - (p1 j2).re| +
        |(p3 j3).re - (p2 j3).re| + |(p4 j4).re - (p3 j4).re| + |(p5 j5).re - (p4 j5).re| ≤ L) :
    Real.exp (-alphaWeight * |(p0 k).re|) * ‖F p5 k - F p0 k‖ ≤ 3 * C0 * ε * M_F * L := by
  have h04 := norm_sub_ts6_path4 hC0 hε hMF hF k hbd j1 j2 j3 j4 hj1 hj2 hj3 hj4
    p0 p1 p2 p3 p4 hp0 hp1 hp2 hp3 hp4 h01 h12 h23 h34 him01 him12 him23 him34 le_rfl
  have hs5 := norm_sub_ts_along_axis hC0 hε hMF hF k k j5 hj5.symm hj5 hbd hp4 hp5 (fun m hm => (h45 m hm).symm) him45.1 him45.2
  have hk04 : p0 k = p4 k := (h01 k hj1.symm).trans ((h12 k hj2.symm).trans ((h23 k hj3.symm).trans (h34 k hj4.symm)))
  rw [← hk04] at hs5
  have htri : ‖F p5 k - F p0 k‖ ≤ ‖F p5 k - F p4 k‖ + ‖F p4 k - F p0 k‖ := by
    rw [show F p5 k - F p0 k = (F p5 k - F p4 k) + (F p4 k - F p0 k) by ring]; exact norm_add_le _ _
  have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |(p0 k).re|)).le
  have hce : 0 ≤ 3 * C0 * ε * M_F := by positivity
  nlinarith only [hm, h04, hs5, hL, hce]

private lemma exp_shift_le_two {T : ℝ} (hT : 0 < T) (heT : Real.exp (alphaWeight * T) ≤ 2) (z : ℂ) :
    Real.exp (-alphaWeight * |z.re|) ≤ 2 * Real.exp (-alphaWeight * |(z + (T : ℂ)).re|) := by
  have htri : |(z + (T : ℂ)).re| ≤ |z.re| + T := by
    rw [Complex.add_re, Complex.ofReal_re]
    simpa [abs_of_pos hT] using abs_add_le z.re T
  have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
  have h1 : -alphaWeight * |z.re| ≤ alphaWeight * T + (-alphaWeight * |(z + (T : ℂ)).re|) := by
    nlinarith only [hα, htri]
  calc Real.exp (-alphaWeight * |z.re|)
      ≤ Real.exp (alphaWeight * T + (-alphaWeight * |(z + (T : ℂ)).re|)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (alphaWeight * T) * Real.exp (-alphaWeight * |(z + (T : ℂ)).re|) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (-alphaWeight * |(z + (T : ℂ)).re|) := by gcongr

private lemma exp_shift_sub_le_two {T : ℝ} (hT : 0 < T) (heT : Real.exp (alphaWeight * T) ≤ 2) (z : ℂ) :
    Real.exp (-alphaWeight * |z.re|) ≤ 2 * Real.exp (-alphaWeight * |(z - (T : ℂ)).re|) := by
  have htri : |(z - (T : ℂ)).re| ≤ |z.re| + T := by
    rw [Complex.sub_re, Complex.ofReal_re, sub_eq_add_neg]
    simpa [abs_neg, abs_of_pos hT] using abs_add_le z.re (-T)
  have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
  have h1 : -alphaWeight * |z.re| ≤ alphaWeight * T + (-alphaWeight * |(z - (T : ℂ)).re|) := by
    nlinarith only [hα, htri]
  calc Real.exp (-alphaWeight * |z.re|)
      ≤ Real.exp (alphaWeight * T + (-alphaWeight * |(z - (T : ℂ)).re|)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (alphaWeight * T) * Real.exp (-alphaWeight * |(z - (T : ℂ)).re|) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (-alphaWeight * |(z - (T : ℂ)).re|) := by gcongr

private lemma slabD6_mk {k : Fin 6} {z0 z1 z2 z3 z4 z5 : ℂ}
    (h0 : z0 ∈ stripHalf) (h1 : z1 ∈ stripHalf) (h2 : z2 ∈ stripHalf)
    (h3 : z3 ∈ stripHalf) (h4 : z4 ∈ stripHalf) (h5 : z5 ∈ stripHalf)
    (r0 : 0 ≠ k → |z0.re| ≤ R6) (r1 : 1 ≠ k → |z1.re| ≤ R6) (r2 : 2 ≠ k → |z2.re| ≤ R6)
    (r3 : 3 ≠ k → |z3.re| ≤ R6) (r4 : 4 ≠ k → |z4.re| ≤ R6) (r5 : 5 ≠ k → |z5.re| ≤ R6) :
    (![z0, z1, z2, z3, z4, z5] : Fin 6 → ℂ) ∈ slabD 6 k R6 :=
  ⟨mem_stripD6 h0 h1 h2 h3 h4 h5, fun j hj => by
    fin_cases j <;> dsimp
    · exact r0 hj
    · exact r1 hj
    · exact r2 hj
    · exact r3 hj
    · exact r4 hj
    · exact r5 hj⟩

private lemma n6_GA_bd (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let C0 := C0OfN6 B M
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
    let Mφ := max p.1.weightedNorm p.2.weightedNorm
    ∀ a ∈ stripHalf, Real.exp (-alphaWeight * |a.re|) *
      ‖S ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
        S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0‖ ≤ 144 * A6Const * C0 * ε * Mφ := by
  dsimp only
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
  let Mφ := max p.1.weightedNorm p.2.weightedNorm
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hMφ_nn : 0 ≤ Mφ := le_trans p.1.weightedNorm_nonneg (le_max_left _ _)
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hTB_R : |((TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have hm2TB_R : |(-((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))
  intro a ha
  have haT := add_real_mem_stripHalf_n6 ha TA6
  let p0 : Fin 6 → ℂ := ![a + (TA6 : ℂ), 0, 0, 0, 0, 0]
  let p1 : Fin 6 → ℂ := ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), 0, 0, 0]
  let p2 : Fin 6 → ℂ := ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), 0, 0]
  let p3 : Fin 6 → ℂ := ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), 0]
  let p4 : Fin 6 → ℂ := ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)]
  have hpath := norm_sub_ts6_path4 hC0_pos.le hε0 (mul_nonneg A6Const_pos.le hMφ_nn) hs.1
    0 (hs.2.2 0) 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
    p0 p1 p2 p3 p4
    (slabD6_mk haT h0s h0s h0s h0s h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk haT h0s hmTAs h0s h0s h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk haT h0s hmTAs hTBs h0s h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hmTA_R) (fun _ => hTB_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk haT h0s hmTAs hTBs hm2TBs h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hmTA_R) (fun _ => hTB_R) (fun _ => hm2TB_R) (fun _ => h0_R))
    (slabD6_mk haT h0s hmTAs hTBs hm2TBs hTBs (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hmTA_R) (fun _ => hTB_R) (fun _ => hm2TB_R) (fun _ => hTB_R))
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    ⟨by simp [p0], by simp [p1]⟩ ⟨by simp [p1], by simp [p2]⟩
    ⟨by simp [p2], by simp [p3]⟩ ⟨by simp [p3], by simp [p4]⟩
    (L := 24) (by
      have hlen : |(p1 2).re - (p0 2).re| + |(p2 3).re - (p1 3).re| +
          |(p3 4).re - (p2 4).re| + |(p4 5).re - (p3 5).re| = TA6 + 4 * TB6 := by
        dsimp [p0, p1, p2, p3, p4]
        simp only [sub_zero, abs_neg, abs_of_pos TA6_pos, abs_of_pos TB6_pos, abs_of_pos h2TB_pos]
        ring
      rw [hlen]; exact path_len_A6_le_24)
  have hsh := exp_shift_le_two TA6_pos exp_alpha_TA6_le_two a
  have hpath' : Real.exp (-alphaWeight * |(a + (TA6 : ℂ)).re|) * ‖S p4 0 - S p0 0‖ ≤ 72 * A6Const * C0 * ε * Mφ := by
    have heq0 : p0 0 = a + (TA6 : ℂ) := rfl
    rw [heq0] at hpath
    linarith only [hpath]
  have hm := mul_le_mul_of_nonneg_right hsh (norm_nonneg (S p4 0 - S p0 0))
  linarith only [hm, hpath']

lemma n6_GA_mk (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let C0 := C0OfN6 B M
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
    let Mφ := max p.1.weightedNorm p.2.weightedNorm
    ∃ GA : HInftyAlpha,
      (∀ a ∈ stripHalf, GA a =
        S ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
        S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) ∧
      GA.weightedNorm ≤ 144 * A6Const * C0 * ε * Mφ := by
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
  let Mφ := max p.1.weightedNorm p.2.weightedNorm
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 p
  have hUopen : IsOpen (stripD 6) := by
    have heq : stripD 6 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))
  have hholo : DifferentiableOn ℂ (fun a =>
      S ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
      S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) stripHalf := by
    have h1 : DifferentiableOn ℂ (fun a =>
        S ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0) stripHalf := by
      intro a ha
      have hm := mem_stripD6 (add_real_mem_stripHalf_n6 ha TA6) h0s hmTAs hTBs hm2TBs hTBs
      have hmap : DifferentiableAt ℂ (fun w : ℂ =>
          (![w + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ)) a := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
        · exact differentiableAt_id.add (differentiableAt_const _)
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact ((hs.1.1 0).differentiableAt (hUopen.mem_nhds hm) |>.comp a hmap).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun a => S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) stripHalf := by
      intro a ha
      have hm := mem_stripD6 (add_real_mem_stripHalf_n6 ha TA6) h0s h0s h0s h0s h0s
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w + (TA6 : ℂ), 0, 0, 0, 0, 0] : Fin 6 → ℂ)) a := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
        · exact differentiableAt_id.add (differentiableAt_const _)
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact ((hs.1.1 0).differentiableAt (hUopen.mem_nhds hm) |>.comp a hmap).differentiableWithinAt
    exact h1.sub h2
  have hreal : ∀ a ∈ stripHalf,
      starRingEnd ℂ (S ![starRingEnd ℂ a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
        S ![starRingEnd ℂ a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) =
      S ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
        S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0 := by
    intro a ha
    have hm1 := mem_stripD6 (add_real_mem_stripHalf_n6 ha TA6) h0s hmTAs hTBs hm2TBs hTBs
    have hm2 := mem_stripD6 (add_real_mem_stripHalf_n6 ha TA6) h0s h0s h0s h0s h0s
    have hc1 := hsym.1 _ hm1 0
    have hc2 := hsym.1 _ hm2 0
    have hv1 : (fun k => starRingEnd ℂ ((![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) k)) =
        ![starRingEnd ℂ a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [map_add, map_neg, map_mul, map_ofNat]
    have hv2 : (fun k => starRingEnd ℂ ((![a + (TA6 : ℂ), 0, 0, 0, 0, 0] : Fin 6 → ℂ) k)) =
        ![starRingEnd ℂ a + (TA6 : ℂ), 0, 0, 0, 0, 0] := by
      ext k; fin_cases k <;> simp [map_add]
    rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
  have hbd := n6_GA_bd B hM gA gB hgA hgB hε0 hεM h33 p
  let GA := mkHInftyAlpha (fun a =>
    S ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
    S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) hholo hreal ⟨144 * A6Const * C0 * ε * Mφ, hbd⟩
  exact ⟨GA, fun a ha => mkHInftyAlpha_apply ha,
    HInftyAlpha.weightedNorm_le GA (fun a ha => by rw [mkHInftyAlpha_apply ha]; exact hbd a ha)⟩

private lemma n6_GB_bd (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let C0 := C0OfN6 B M
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
    let Mφ := max p.1.weightedNorm p.2.weightedNorm
    ∀ d ∈ stripHalf, Real.exp (-alphaWeight * |d.re|) *
      ‖S ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
        S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3‖ ≤ 144 * A6Const * C0 * ε * Mφ := by
  dsimp only
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
  let Mφ := max p.1.weightedNorm p.2.weightedNorm
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hMφ_nn : 0 ≤ Mφ := le_trans p.1.weightedNorm_nonneg (le_max_left _ _)
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hTB_R : |((TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have hm2TB_R : |(-((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))
  intro d hd
  have hdT := add_real_mem_stripHalf_n6 hd TB6
  let p0 : Fin 6 → ℂ := ![0, 0, 0, d + (TB6 : ℂ), 0, 0]
  let p1 : Fin 6 → ℂ := ![(TA6 : ℂ), 0, 0, d + (TB6 : ℂ), 0, 0]
  let p2 : Fin 6 → ℂ := ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), 0, 0]
  let p3 : Fin 6 → ℂ := ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), 0]
  let p4 : Fin 6 → ℂ := ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)]
  have hpath := norm_sub_ts6_path4 hC0_pos.le hε0 (mul_nonneg A6Const_pos.le hMφ_nn) hs.1
    3 (hs.2.2 3) 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
    p0 p1 p2 p3 p4
    (slabD6_mk h0s h0s h0s hdT h0s h0s (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hTAs h0s h0s hdT h0s h0s (fun _ => hTA_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hTAs h0s hmTAs hdT h0s h0s (fun _ => hTA_R) (fun _ => h0_R) (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hTAs h0s hmTAs hdT hm2TBs h0s (fun _ => hTA_R) (fun _ => h0_R) (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hm2TB_R) (fun _ => h0_R))
    (slabD6_mk hTAs h0s hmTAs hdT hm2TBs hTBs (fun _ => hTA_R) (fun _ => h0_R) (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hm2TB_R) (fun _ => hTB_R))
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    ⟨by simp [p0], by simp [p1]⟩ ⟨by simp [p1], by simp [p2]⟩
    ⟨by simp [p2], by simp [p3]⟩ ⟨by simp [p3], by simp [p4]⟩
    (L := 24) (by
      have hlen : |(p1 0).re - (p0 0).re| + |(p2 2).re - (p1 2).re| +
          |(p3 4).re - (p2 4).re| + |(p4 5).re - (p3 5).re| = 2 * TA6 + 3 * TB6 := by
        dsimp [p0, p1, p2, p3, p4]
        simp only [sub_zero, abs_neg, abs_of_pos TA6_pos, abs_of_pos TB6_pos, abs_of_pos h2TB_pos]
        ring
      rw [hlen]; exact path_len_B6_le_24)
  have hsh := exp_shift_le_two TB6_pos exp_alpha_TB6_le_two d
  have hpath' : Real.exp (-alphaWeight * |(d + (TB6 : ℂ)).re|) * ‖S p4 3 - S p0 3‖ ≤ 72 * A6Const * C0 * ε * Mφ := by
    have heq3 : p0 3 = d + (TB6 : ℂ) := rfl
    rw [heq3] at hpath
    linarith only [hpath]
  have hm := mul_le_mul_of_nonneg_right hsh (norm_nonneg (S p4 3 - S p0 3))
  linarith only [hm, hpath']

lemma n6_GB_mk (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let C0 := C0OfN6 B M
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
    let Mφ := max p.1.weightedNorm p.2.weightedNorm
    ∃ GB : HInftyAlpha,
      (∀ d ∈ stripHalf, GB d =
        S ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
        S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) ∧
      GB.weightedNorm ≤ 144 * A6Const * C0 * ε * Mφ := by
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
  let Mφ := max p.1.weightedNorm p.2.weightedNorm
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 p
  have hUopen : IsOpen (stripD 6) := by
    have heq : stripD 6 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))
  have hholo : DifferentiableOn ℂ (fun d =>
      S ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
      S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) stripHalf := by
    have h1 : DifferentiableOn ℂ (fun d =>
        S ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3) stripHalf := by
      intro d hd
      have hm := mem_stripD6 hTAs h0s hmTAs (add_real_mem_stripHalf_n6 hd TB6) hm2TBs hTBs
      have hmap : DifferentiableAt ℂ (fun w : ℂ =>
          (![(TA6 : ℂ), 0, -(TA6 : ℂ), w + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ)) d := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_id.add (differentiableAt_const _)
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact ((hs.1.1 3).differentiableAt (hUopen.mem_nhds hm) |>.comp d hmap).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun d => S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) stripHalf := by
      intro d hd
      have hm := mem_stripD6 h0s h0s h0s (add_real_mem_stripHalf_n6 hd TB6) h0s h0s
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![0, 0, 0, w + (TB6 : ℂ), 0, 0] : Fin 6 → ℂ)) d := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_id.add (differentiableAt_const _)
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact ((hs.1.1 3).differentiableAt (hUopen.mem_nhds hm) |>.comp d hmap).differentiableWithinAt
    exact h1.sub h2
  have hreal : ∀ d ∈ stripHalf,
      starRingEnd ℂ (S ![(TA6 : ℂ), 0, -(TA6 : ℂ), starRingEnd ℂ d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
        S ![0, 0, 0, starRingEnd ℂ d + (TB6 : ℂ), 0, 0] 3) =
      S ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
        S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3 := by
    intro d hd
    have hm1 := mem_stripD6 hTAs h0s hmTAs (add_real_mem_stripHalf_n6 hd TB6) hm2TBs hTBs
    have hm2 := mem_stripD6 h0s h0s h0s (add_real_mem_stripHalf_n6 hd TB6) h0s h0s
    have hc1 := hsym.1 _ hm1 3
    have hc2 := hsym.1 _ hm2 3
    have hv1 : (fun k => starRingEnd ℂ ((![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) k)) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), starRingEnd ℂ d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [map_add, map_neg, map_mul, map_ofNat]
    have hv2 : (fun k => starRingEnd ℂ ((![0, 0, 0, d + (TB6 : ℂ), 0, 0] : Fin 6 → ℂ) k)) =
        ![0, 0, 0, starRingEnd ℂ d + (TB6 : ℂ), 0, 0] := by
      ext k; fin_cases k <;> simp [map_add]
    rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
  have hbd := n6_GB_bd B hM gA gB hgA hgB hε0 hεM h33 p
  let GB := mkHInftyAlpha (fun d =>
    S ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
    S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) hholo hreal ⟨144 * A6Const * C0 * ε * Mφ, hbd⟩
  exact ⟨GB, fun d hd => mkHInftyAlpha_apply hd,
    HInftyAlpha.weightedNorm_le GB (fun d hd => by rw [mkHInftyAlpha_apply hd]; exact hbd d hd)⟩

noncomputable def G6AOf (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (n6_GA_mk B hM gA gB hgA hgB hε0 hεM h33 p)

private lemma G6AOf_spec (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ a ∈ stripHalf, G6AOf B hM gA gB hgA hgB hε0 hεM h33 p a =
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
        ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 p ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) ∧
    (G6AOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      144 * A6Const * C0OfN6 B M * ε * max p.1.weightedNorm p.2.weightedNorm :=
  Classical.choose_spec (n6_GA_mk B hM gA gB hgA hgB hε0 hεM h33 p)

noncomputable def G6BOf (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (n6_GB_mk B hM gA gB hgA hgB hε0 hεM h33 p)

private lemma G6BOf_spec (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ d ∈ stripHalf, G6BOf B hM gA gB hgA hgB hε0 hεM h33 p d =
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 p
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 p ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) ∧
    (G6BOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      144 * A6Const * C0OfN6 B M * ε * max p.1.weightedNorm p.2.weightedNorm :=
  Classical.choose_spec (n6_GB_mk B hM gA gB hgA hgB hε0 hεM h33 p)

/-- Generic `T`-symmetrization `z ↦ (1/2) (F(z) + F(-z - T))` in `HInftyAlpha`. -/
lemma symHInfty_mk (T : ℝ) (hT : 0 < T) (heT : Real.exp (alphaWeight * T) ≤ 2) (F : HInftyAlpha) :
    ∃ Fs : HInftyAlpha,
      (∀ z ∈ stripHalf, Fs z = (1 / 2 : ℂ) * (F z + F (-z - (T : ℂ)))) ∧
      Fs.weightedNorm ≤ (3 / 2 : ℝ) * F.weightedNorm := by
  have hholo : DifferentiableOn ℂ (fun z => (1 / 2 : ℂ) * (F z + F (-z - (T : ℂ)))) stripHalf := by
    have hcomp : DifferentiableOn ℂ (fun z => F (-z - (T : ℂ))) stripHalf := by
      intro z hz
      have hm := sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hz) T
      exact (F.holo.differentiableAt (isOpen_stripHalf.mem_nhds hm) |>.comp z
        (differentiableAt_id.neg.sub (differentiableAt_const _))).differentiableWithinAt
    exact (differentiableOn_const _).mul (F.holo.add hcomp)
  have hreal : ∀ z ∈ stripHalf,
      starRingEnd ℂ ((1 / 2 : ℂ) * (F (starRingEnd ℂ z) + F (-starRingEnd ℂ z - (T : ℂ)))) =
      (1 / 2 : ℂ) * (F z + F (-z - (T : ℂ))) := by
    intro z hz
    have hm := sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hz) T
    have h1 := F.real_sym z hz
    have h2 := F.real_sym (-z - (T : ℂ)) hm
    have hv : starRingEnd ℂ (-z - (T : ℂ)) = -starRingEnd ℂ z - (T : ℂ) := by simp
    rw [hv] at h2
    simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, h1, h2]
  have hbd : ∀ z ∈ stripHalf, Real.exp (-alphaWeight * |z.re|) *
      ‖(1 / 2 : ℂ) * (F z + F (-z - (T : ℂ)))‖ ≤ (3 / 2 : ℝ) * F.weightedNorm := by
    intro z hz
    have hm := sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hz) T
    have h1 := F.exp_mul_norm_le_weightedNorm hz
    have h2 := F.exp_mul_norm_le_weightedNorm hm
    have hsh : Real.exp (-alphaWeight * |z.re|) ≤ 2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := by
      have htri : |(-z - (T : ℂ)).re| ≤ |z.re| + T := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
        simpa [sub_eq_add_neg, abs_neg, abs_of_pos hT] using abs_add_le (-z.re) (-T)
      have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
      have h1' : -alphaWeight * |z.re| ≤ alphaWeight * T + (-alphaWeight * |(-z - (T : ℂ)).re|) := by
        nlinarith only [hα, htri]
      calc Real.exp (-alphaWeight * |z.re|)
          ≤ Real.exp (alphaWeight * T + (-alphaWeight * |(-z - (T : ℂ)).re|)) := Real.exp_le_exp.mpr h1'
        _ = Real.exp (alphaWeight * T) * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := by gcongr
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have ht := norm_add_le (F z) (F (-z - (T : ℂ)))
    have h2' : Real.exp (-alphaWeight * |z.re|) * ‖F (-z - (T : ℂ))‖ ≤ 2 * F.weightedNorm := by
      calc _ ≤ (2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|)) * ‖F (-z - (T : ℂ))‖ :=
            mul_le_mul_of_nonneg_right hsh (norm_nonneg _)
        _ = 2 * (Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) * ‖F (-z - (T : ℂ))‖) := by ring
        _ ≤ 2 * F.weightedNorm := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-alphaWeight * |z.re|)).le
    linarith only [h1, h2', hmul]
  let Fs := mkHInftyAlpha (fun z => (1 / 2 : ℂ) * (F z + F (-z - (T : ℂ)))) hholo hreal
    ⟨(3 / 2 : ℝ) * F.weightedNorm, hbd⟩
  exact ⟨Fs, fun z hz => mkHInftyAlpha_apply hz,
    HInftyAlpha.weightedNorm_le Fs (fun z hz => by rw [mkHInftyAlpha_apply hz]; exact hbd z hz)⟩

noncomputable def G6AsymOf (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (mk_symmetrized_HInftyAlpha (G6AOf B hM gA gB hgA hgB hε0 hεM h33 p)
    TA6_pos.le exp_alpha_TA6_le_two)

private lemma G6AsymOf_spec (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ a ∈ stripHalf, G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p a =
      (1 / 2 : ℂ) * (G6AOf B hM gA gB hgA hgB hε0 hεM h33 p a +
        G6AOf B hM gA gB hgA hgB hε0 hεM h33 p (-a - (TA6 : ℂ)))) ∧
    (∀ a ∈ stripHalf, G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p (-a - (TA6 : ℂ)) =
      G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p a) ∧
    (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      216 * A6Const * C0OfN6 B M * ε * max p.1.weightedNorm p.2.weightedNorm := by
  have hs := Classical.choose_spec (mk_symmetrized_HInftyAlpha (G6AOf B hM gA gB hgA hgB hε0 hεM h33 p)
    TA6_pos.le exp_alpha_TA6_le_two)
  have hGA := (G6AOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).2
  exact ⟨hs.1, hs.2.1, hs.2.2.trans (by linarith only [hGA])⟩

noncomputable def G6BsymOf (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (mk_symmetrized_HInftyAlpha (G6BOf B hM gA gB hgA hgB hε0 hεM h33 p)
    TB6_pos.le exp_alpha_TB6_le_two)

private lemma G6BsymOf_spec (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ d ∈ stripHalf, G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p d =
      (1 / 2 : ℂ) * (G6BOf B hM gA gB hgA hgB hε0 hεM h33 p d +
        G6BOf B hM gA gB hgA hgB hε0 hεM h33 p (-d - (TB6 : ℂ)))) ∧
    (∀ d ∈ stripHalf, G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p (-d - (TB6 : ℂ)) =
      G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p d) ∧
    (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      216 * A6Const * C0OfN6 B M * ε * max p.1.weightedNorm p.2.weightedNorm := by
  have hs := Classical.choose_spec (mk_symmetrized_HInftyAlpha (G6BOf B hM gA gB hgA hgB hε0 hεM h33 p)
    TB6_pos.le exp_alpha_TB6_le_two)
  have hGB := (G6BOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).2
  exact ⟨hs.1, hs.2.1, hs.2.2.trans (by linarith only [hGB])⟩

/-- Coupled contraction operator `L_6(φ_A, φ_B) = (id - I_odd^{(T_A)}(G_{A,sym}), id - I_odd^{(T_B)}(G_{B,sym}))`. -/
noncomputable def L6Of (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha × HInftyAlpha :=
  (subHInfty phi0HInfty (diffInverseOddHInfty TA6 TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p)),
   subHInfty phi0HInfty (diffInverseOddHInfty TB6 TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p)))

private lemma L6Of_props (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h6048 : 6048 * A6Const * C0OfN6 B M * ε ≤ 1) :
    have h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2 := by
      have hC0 : 0 < C0OfN6 B M := C0OfN6_pos B hM.le
      have hA6 := A6Const_ge_32
      have hprod : 0 ≤ C0OfN6 B M * ε := mul_nonneg hC0.le hε0
      nlinarith only [h6048, hA6, hprod]
    let L6 := L6Of B hM gA gB hgA hgB hε0 hεM h33
    (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L6 p).1 ∧ IsOddOnStrip (L6 p).2) ∧
    (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
      max (weightedDiffNorm (L6 p).1 (L6 q).1) (weightedDiffNorm (L6 p).2 (L6 q).2) ≤
        (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
    (∃ φA φB : HInftyAlpha,
      IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L6 (φA, φB) = (φA, φB) ∧
      (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L6 p = p → p = (φA, φB)) ∧
      max (weightedDiffNorm φA phi0HInfty) (weightedDiffNorm φB phi0HInfty) ≤
        6048 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm) := by
  have hC0_pos : 0 < C0OfN6 B M := C0OfN6_pos B hM.le
  have h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2 := by
    have hA6 := A6Const_ge_32
    have hprod : 0 ≤ C0OfN6 B M * ε := mul_nonneg hC0_pos.le hε0
    nlinarith only [h6048, hA6, hprod]
  let L6 := L6Of B hM gA gB hgA hgB hε0 hεM h33
  have hphi0_odd : IsOddOnStrip phi0HInfty := fun z hz => by
    rw [phi0HInfty, mkHInftyAlpha_apply (neg_mem_stripHalf_n6 hz), mkHInftyAlpha_apply hz]; rfl
  have hodd : ∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L6 p).1 ∧ IsOddOnStrip (L6 p).2 := fun _ _ _ =>
    ⟨subHInfty_isOdd hphi0_odd (fun z hz => by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply (neg_mem_stripHalf_n6 hz),
        mkHInftyAlpha_apply hz, diffInverseOddOp, neg_neg]; ring),
     subHInfty_isOdd hphi0_odd (fun z hz => by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply (neg_mem_stripHalf_n6 hz),
        mkHInftyAlpha_apply hz, diffInverseOddOp, neg_neg]; ring)⟩
  have hlip : ∀ p q,
      max (weightedDiffNorm (L6 p).1 (L6 q).1) (weightedDiffNorm (L6 p).2 (L6 q).2) ≤
        2592 * A6Const * C0OfN6 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by
    intro p q
    let d : HInftyAlpha × HInftyAlpha := (subHInfty p.1 q.1, subHInfty p.2 q.2)
    have hd_norm : max d.1.weightedNorm d.2.weightedNorm =
        max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by
      simp only [d, subHInfty_weightedNorm]
    have hGA_sub : ∀ z ∈ stripHalf, G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d z =
        G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p z - G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 q z := by
      intro z hz
      rw [(G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 z hz,
        (G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 z hz,
        (G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 z hz]
      have hpt : ∀ w ∈ stripHalf, G6AOf B hM gA gB hgA hgB hε0 hεM h33 d w =
          G6AOf B hM gA gB hgA hgB hε0 hεM h33 p w - G6AOf B hM gA gB hgA hgB hε0 hεM h33 q w := by
        intro w hw
        rw [(G6AOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 w hw,
          (G6AOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 w hw,
          (G6AOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 w hw]
        have h1 := congrFun (lift6Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q
          (mem_stripD6 (add_real_mem_stripHalf_n6 hw TA6) zero_mem_stripHalf_n6
            (neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 TA6)) (real_mem_stripHalf_n6 TB6)
            (neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))) (real_mem_stripHalf_n6 TB6))) 0
        have h2 := congrFun (lift6Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q
          (mem_stripD6 (add_real_mem_stripHalf_n6 hw TA6) zero_mem_stripHalf_n6
            zero_mem_stripHalf_n6 zero_mem_stripHalf_n6 zero_mem_stripHalf_n6 zero_mem_stripHalf_n6)) 0
        dsimp only [d]; rw [h1, h2]; ring
      rw [hpt z hz, hpt (-z - (TA6 : ℂ)) (sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hz) TA6)]; ring
    have hGB_sub : ∀ z ∈ stripHalf, G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d z =
        G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p z - G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 q z := by
      intro z hz
      rw [(G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 z hz,
        (G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 z hz,
        (G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 z hz]
      have hpt : ∀ w ∈ stripHalf, G6BOf B hM gA gB hgA hgB hε0 hεM h33 d w =
          G6BOf B hM gA gB hgA hgB hε0 hεM h33 p w - G6BOf B hM gA gB hgA hgB hε0 hεM h33 q w := by
        intro w hw
        rw [(G6BOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 w hw,
          (G6BOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 w hw,
          (G6BOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 w hw]
        have h1 := congrFun (lift6Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q
          (mem_stripD6 (real_mem_stripHalf_n6 TA6) zero_mem_stripHalf_n6
            (neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 TA6)) (add_real_mem_stripHalf_n6 hw TB6)
            (neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))) (real_mem_stripHalf_n6 TB6))) 3
        have h2 := congrFun (lift6Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q
          (mem_stripD6 zero_mem_stripHalf_n6 zero_mem_stripHalf_n6 zero_mem_stripHalf_n6
            (add_real_mem_stripHalf_n6 hw TB6) zero_mem_stripHalf_n6 zero_mem_stripHalf_n6)) 3
        dsimp only [d]; rw [h1, h2]; ring
      rw [hpt z hz, hpt (-z - (TB6 : ℂ)) (sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hz) TB6)]; ring
    apply max_le
    · apply weightedDiffNorm_le; intro z hz
      simp only [L6, L6Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
      have hsub := diffInverseOddOp_sub_eq_n6 TA6_mem_range
        (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p) (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 q)
        (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d) hGA_sub hz
      rw [show (phi0HInfty z - diffInverseOddOp TA6 (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 p) z) -
          (phi0HInfty z - diffInverseOddOp TA6 (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 q) z) =
          -diffInverseOddHInfty TA6 TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d) z by
        simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; linear_combination -hsub, norm_neg]
      have h1 := (diffInverseOddHInfty TA6 TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d)).exp_mul_norm_le_weightedNorm hz
      have h2 := diffInverseOddHInfty_weightedNorm_le TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d)
      have h3 : diffInverseConst TA6 ≤ 12 := diffInverseConst_le_12 TB6_le_TA6
      have hGs := (G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).2.2
      rw [hd_norm] at hGs
      have hnn := (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm_nonneg
      calc _ ≤ diffInverseConst TA6 * (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm := h1.trans h2
        _ ≤ 12 * (216 * A6Const * C0OfN6 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) :=
            mul_le_mul h3 hGs hnn (by norm_num)
        _ = 2592 * A6Const * C0OfN6 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by ring
    · apply weightedDiffNorm_le; intro z hz
      simp only [L6, L6Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
      have hsub := diffInverseOddOp_sub_eq_n6 TB6_mem_range
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p) (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 q)
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d) hGB_sub hz
      rw [show (phi0HInfty z - diffInverseOddOp TB6 (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 p) z) -
          (phi0HInfty z - diffInverseOddOp TB6 (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 q) z) =
          -diffInverseOddHInfty TB6 TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d) z by
        simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; linear_combination -hsub, norm_neg]
      have h1 := (diffInverseOddHInfty TB6 TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d)).exp_mul_norm_le_weightedNorm hz
      have h2 := diffInverseOddHInfty_weightedNorm_le TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d)
      have h3 : diffInverseConst TB6 ≤ 12 := diffInverseConst_le_12 le_rfl
      have hGs := (G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).2.2
      rw [hd_norm] at hGs
      have hnn := (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm_nonneg
      calc _ ≤ diffInverseConst TB6 * (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm := h1.trans h2
        _ ≤ 12 * (216 * A6Const * C0OfN6 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) :=
            mul_le_mul h3 hGs hnn (by norm_num)
        _ = 2592 * A6Const * C0OfN6 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by ring
  have hcontr : ∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
      max (weightedDiffNorm (L6 p).1 (L6 q).1) (weightedDiffNorm (L6 p).2 (L6 q).2) ≤
        (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by
    intro p q _ _ _ _
    have h1 := hlip p q
    have hnn : 0 ≤ max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) :=
      le_trans (weightedDiffNorm_nonneg _ _) (le_max_left _ _)
    have hfac : 2592 * A6Const * C0OfN6 B M * ε ≤ 1 / 2 := by
      have hprod : 0 ≤ A6Const * C0OfN6 B M * ε := by have := A6Const_pos; positivity
      nlinarith only [h6048, hprod]
    exact h1.trans (mul_le_mul_of_nonneg_right hfac hnn)
  have hL0 : max (weightedDiffNorm (L6 (phi0HInfty, phi0HInfty)).1 phi0HInfty)
      (weightedDiffNorm (L6 (phi0HInfty, phi0HInfty)).2 phi0HInfty) ≤
      2592 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm := by
    apply max_le
    · apply weightedDiffNorm_le; intro z hz
      rw [show (L6 (phi0HInfty, phi0HInfty)).1 z - phi0HInfty z =
          -diffInverseOddHInfty TA6 TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)) z by
        simp only [L6, L6Of, subHInfty_apply _ _ hz]; ring, norm_neg]
      have h1 := (diffInverseOddHInfty TA6 TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))).exp_mul_norm_le_weightedNorm hz
      have h2 := diffInverseOddHInfty_weightedNorm_le TA6_pos (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))
      have h3 : diffInverseConst TA6 ≤ 12 := diffInverseConst_le_12 TB6_le_TA6
      have hGs := (G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).2.2
      simp only [max_self] at hGs
      have hnn := (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm_nonneg
      calc _ ≤ diffInverseConst TA6 * (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm := h1.trans h2
        _ ≤ 12 * (216 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm) := mul_le_mul h3 hGs hnn (by norm_num)
        _ = 2592 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm := by ring
    · apply weightedDiffNorm_le; intro z hz
      rw [show (L6 (phi0HInfty, phi0HInfty)).2 z - phi0HInfty z =
          -diffInverseOddHInfty TB6 TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)) z by
        simp only [L6, L6Of, subHInfty_apply _ _ hz]; ring, norm_neg]
      have h1 := (diffInverseOddHInfty TB6 TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))).exp_mul_norm_le_weightedNorm hz
      have h2 := diffInverseOddHInfty_weightedNorm_le TB6_pos (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))
      have h3 : diffInverseConst TB6 ≤ 12 := diffInverseConst_le_12 le_rfl
      have hGs := (G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).2.2
      simp only [max_self] at hGs
      have hnn := (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm_nonneg
      calc _ ≤ diffInverseConst TB6 * (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm := h1.trans h2
        _ ≤ 12 * (216 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm) := mul_le_mul h3 hGs hnn (by norm_num)
        _ = 2592 * A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm := by ring
  obtain ⟨φA, φB, hoA, hoB, hfix, huniq, hdist⟩ :=
    exists_unique_fixedPoint_HInftyOdd_prod L6 hodd hcontr phi0HInfty hphi0_odd
  refine ⟨hodd, hcontr, φA, φB, hoA, hoB, hfix, huniq, ?_⟩
  have hprod : 0 ≤ A6Const * C0OfN6 B M * ε * phi0HInfty.weightedNorm := by
    have := A6Const_pos; have := phi0HInfty.weightedNorm_nonneg; positivity
  linarith only [hdist, hL0, hprod]

/-! ### 5. Proposition 6.2 (`C_3`-cocycle & central-inversion zero-defect proof) -/

private lemma path_len_E2_le_30 : 2 * TA6 + 4 * TB6 ≤ 30 := by
  unfold TA6 TB6
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have htb : 2 * Real.pi / Real.sqrt 3 ≤ 2 * 3.15 / (17 / 10) := by
    rw [div_le_div_iff₀ hs3_pos (by norm_num)]; nlinarith [Real.pi_pos]
  linarith

private noncomputable def τ16 : Fin 6 → ℝ := ![TA6, 0, -TA6, TB6, -(2 * TB6), TB6]
private noncomputable def τ26 : Fin 6 → ℝ := ![TA6, -TA6, 0, -TB6, -TB6, 2 * TB6]

private noncomputable def U1fun6 (B : Psi6BaseData) (gA gB : AdmissibleProfile) (ε : ℝ)
    (ζ : Fin 6 → ℂ) (i : Fin 6) : ℂ :=
  (TA6 : ℂ) * Complex.cos (B.φNF i (eval6 gA gB ε ζ)) +
  (TB6 : ℂ) * Complex.sin (B.φNF i (eval6 gA gB ε ζ))

private noncomputable def U2fun6 (B : Psi6BaseData) (gA gB : AdmissibleProfile) (ε : ℝ)
    (ζ : Fin 6 → ℂ) (i : Fin 6) : ℂ :=
  (TA6 : ℂ) * Complex.cos (B.φNF i (eval6 gA gB ε ζ)) +
  (-(TB6 : ℝ) : ℂ) * Complex.sin (B.φNF i (eval6 gA gB ε ζ))

private noncomputable def D1S6 (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) (ζ : Fin 6 → ℂ) (i : Fin 6) : ℂ :=
  lift6Of B hM gA gB hgA hgB hε0 hεM h33 p (fun k => ζ k + (τ16 k : ℂ)) i -
  lift6Of B hM gA gB hgA hgB hε0 hεM h33 p ζ i -
  U1fun6 B gA gB ε ζ i

private noncomputable def D2S6 (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) (ζ : Fin 6 → ℂ) (i : Fin 6) : ℂ :=
  lift6Of B hM gA gB hgA hgB hε0 hεM h33 p (fun k => ζ k + (τ26 k : ℂ)) i -
  lift6Of B hM gA gB hgA hgB hε0 hεM h33 p ζ i -
  U2fun6 B gA gB ε ζ i

private lemma n6_U1_trig_vals :
    ((TA6 : ℂ) * Complex.cos 0 + (TB6 : ℂ) * Complex.sin 0 = (TA6 : ℂ)) ∧
    ((TA6 : ℂ) * Complex.cos (2 * Real.pi / 3 : ℂ) + (TB6 : ℂ) * Complex.sin (2 * Real.pi / 3 : ℂ) = 0) ∧
    ((TA6 : ℂ) * Complex.cos (4 * Real.pi / 3 : ℂ) + (TB6 : ℂ) * Complex.sin (4 * Real.pi / 3 : ℂ) = -(TA6 : ℂ)) ∧
    ((TA6 : ℂ) * Complex.cos (Real.pi / 2 : ℂ) + (TB6 : ℂ) * Complex.sin (Real.pi / 2 : ℂ) = (TB6 : ℂ)) ∧
    ((TA6 : ℂ) * Complex.cos (7 * Real.pi / 6 : ℂ) + (TB6 : ℂ) * Complex.sin (7 * Real.pi / 6 : ℂ) = -((2 * TB6 : ℝ) : ℂ)) ∧
    ((TA6 : ℂ) * Complex.cos (-(Real.pi / 6 : ℂ)) + (TB6 : ℂ) * Complex.sin (-(Real.pi / 6 : ℂ)) = (TB6 : ℂ)) := by
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hs3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (2 * Real.pi / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    unfold TA6 TB6; push_cast; field_simp [hs3_ne]; ring
  · rw [show (4 * Real.pi / 3 : ℂ) = ((4 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    unfold TA6 TB6; push_cast; field_simp [hs3_ne]; ring
  · rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [show (7 * Real.pi / 6 : ℂ) = ((7 * Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six]
    unfold TA6 TB6; push_cast; field_simp [hs3_ne]; rw [hs3sq]; ring
  · rw [Complex.cos_neg, Complex.sin_neg,
      show (Real.pi / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    unfold TA6 TB6; push_cast; field_simp [hs3_ne]; rw [hs3sq]; ring

private lemma n6_phi_ax_vals (B : Psi6BaseData) :
    (∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1, R 1 = R 2 → R 4 = R 5 →
      B.φNF 0 R = 0 ∧ B.φNF 3 R = (Real.pi / 2 : ℂ)) ∧
    (∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1, R 0 = R 2 → R 3 = R 5 →
      B.φNF 1 R = (2 * Real.pi / 3 : ℂ) ∧ B.φNF 4 R = (7 * Real.pi / 6 : ℂ)) ∧
    (∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1, R 0 = R 1 → R 3 = R 4 →
      B.φNF 2 R = (4 * Real.pi / 3 : ℂ) ∧ B.φNF 5 R = -(Real.pi / 6 : ℂ)) := by
  have hSy : ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1, R 1 = R 2 → R 4 = R 5 →
      B.φNF 0 R = 0 ∧ B.φNF 3 R = (Real.pi / 2 : ℂ) := by
    intro R hR h12 h45
    have hd := B.D6_sym R hR
    have hmat : (![R 0, R 2, R 1, R 3, R 5, R 4] : Fin 6 → ℂ) = R := by
      ext k; fin_cases k <;> simp [h12, h45]
    have h0 : B.φNF 0 R = -B.φNF 0 R := by simpa [hmat] using hd.2.2.2.2.2.2.1
    have h3 : B.φNF 3 R = (Real.pi : ℂ) - B.φNF 3 R := by simpa [hmat] using hd.2.2.2.2.2.2.2
    exact ⟨by linear_combination (1 / 2 : ℂ) * h0, by linear_combination (1 / 2 : ℂ) * h3⟩
  refine ⟨hSy, ?_, ?_⟩
  · intro R hR h02 h35
    let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
    have hR_C : R_C ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_C]; exact hR 1; exact hR 2; exact hR 0; exact hR 4; exact hR 5; exact hR 3
    have hax := hSy R_C hR_C (by simp [R_C, h02]) (by simp [R_C, h35])
    have hd := B.D6_sym R hR
    have hφR := B.φ_eq_θ R (fun j => (hR j).trans (by linarith [B.hδ1_pos]))
    have hφRC := B.φ_eq_θ R_C (fun j => (hR_C j).trans (by linarith [B.hδ1_pos]))
    constructor
    · rw [hφR.2.1, hd.2.2.1]; push_cast at hφRC hax ⊢; linear_combination -hφRC.1 + hax.1
    · rw [hφR.2.2.2.2.1, hd.2.2.2.2.1]; push_cast at hφRC hax ⊢; linear_combination -hφRC.2.2.2.1 + hax.2
  · intro R hR h01 h34
    let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
    have hR_C2 : R_C2 ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_C2]; exact hR 2; exact hR 0; exact hR 1; exact hR 5; exact hR 3; exact hR 4
    have hax := hSy R_C2 hR_C2 (by simp [R_C2, h01]) (by simp [R_C2, h34])
    have hd := B.D6_sym R hR
    have hφR := B.φ_eq_θ R (fun j => (hR j).trans (by linarith [B.hδ1_pos]))
    have hφRC2 := B.φ_eq_θ R_C2 (fun j => (hR_C2 j).trans (by linarith [B.hδ1_pos]))
    constructor
    · rw [hφR.2.2.1, hd.2.2.2.1]; push_cast at hφRC2 hax ⊢; linear_combination -hφRC2.1 + hax.1
    · rw [hφR.2.2.2.2.2, hd.2.2.2.2.2.1]; push_cast at hφRC2 hax ⊢; linear_combination -hφRC2.2.2.2.1 + hax.2

private lemma n6_D_sols (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    IsTSSolution (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) (D1S6 B hM gA gB hgA hgB hε0 hεM h33 p) ∧
    IsTSSolution (mkSys6 B hM.le gA gB hgA hgB hε0 hεM) (D2S6 B hM gA gB hgA hgB hε0 hεM h33 p) := by
  let sys := mkSys6 B hM.le gA gB hgA hgB hε0 hεM
  let φang : Fin 6 → (Fin 6 → ℂ) → ℂ := fun m ζ => B.φNF m (eval6 gA gB ε ζ)
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hsyms := mkSys6_symmetries B hM.le gA gB hgA hgB hε0 hεM
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  have hEv_open : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ζ hζ)
  have hφ_holo : ∀ i, DifferentiableOn ℂ (φang i) (stripD 6) := fun i =>
    (B.φ_holo i).comp (eval6_diff_on gA gB ε) hEv_open
  have hsin_ne : ∀ i j, i ≠ j → ∀ ζ ∈ stripD 6, Complex.sin (φang j ζ - φang i ζ) ≠ 0 := by
    intro i j hij ζ hζ hz
    have hlo := B.sin_lower i j hij (eval6 gA gB ε ζ) (hEv_maps ζ hζ)
    rw [show B.φNF j (eval6 gA gB ε ζ) - B.φNF i (eval6 gA gB ε ζ) = φang j ζ - φang i ζ from rfl,
      hz, norm_zero] at hlo
    linarith
  have hU1_sol : IsTSSolution sys (U1fun6 B gA gB ε) := by
    have h := affine_isTSSolution sys φang hφ_holo hsin_ne (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) GammaHex.e1
    convert h using 1; funext ζ i; simp [U1fun6, φang, GammaHex, TA6, TB6]
  have hU2_sol : IsTSSolution sys (U2fun6 B gA gB ε) := by
    have h := affine_isTSSolution sys φang hφ_holo hsin_ne (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) GammaHex.e2
    convert h using 1; funext ζ i; simp [U2fun6, φang, GammaHex, TA6, TB6]
  refine ⟨?_, ?_⟩
  · exact isTSSolution_sub (isTSSolution_sub
      (isTSSolution_shift hs.1 τ16
        (fun i j hij ζ hζ => by simpa [τ16, TA6, TB6] using (hsyms.1 1 0 (-1) 1 (-2) 1 i j hij ζ hζ).1)
        (fun i j hij ζ hζ => by simpa [τ16, TA6, TB6] using (hsyms.1 1 0 (-1) 1 (-2) 1 i j hij ζ hζ).2))
      hs.1) hU1_sol
  · exact isTSSolution_sub (isTSSolution_sub
      (isTSSolution_shift hs.1 τ26
        (fun i j hij ζ hζ => by simpa [τ26, TA6, TB6] using (hsyms.1 1 (-1) 0 (-1) (-1) 2 i j hij ζ hζ).1)
        (fun i j hij ζ hζ => by simpa [τ26, TA6, TB6] using (hsyms.1 1 (-1) 0 (-1) (-1) 2 i j hij ζ hζ).2))
      hs.1) hU2_sol

private lemma n6_prop62_D2_conj (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (φA φB : HInftyAlpha) (hoB : IsOddOnStrip φB) :
    ∀ ζ ∈ stripD 6, ∀ i : Fin 6,
      (sSy6 i : ℂ) * D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
        (fun k => (sSy6 (permSy6.symm k) : ℂ) * ζ (permSy6.symm k)) (permSy6 i) =
      D2S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ i := by
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  have hscB := admissible_scaled_bounds gB hM.le hgB (s := Real.sqrt 3) (r := 1 / 10)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt3_half_add_tenth_lt_one
  intro ζ hζ i
  let ζSy : Fin 6 → ℂ := fun k => (sSy6 (permSy6.symm k) : ℂ) * ζ (permSy6.symm k)
  have hζ2 : (fun k => ζ k + (τ26 k : ℂ)) ∈ stripD 6 := fun k => add_real_mem_stripHalf_n6 (hζ k) (τ26 k)
  have hSy_sh : (fun k => (sSy6 (permSy6.symm k) : ℂ) * (ζ (permSy6.symm k) + (τ26 (permSy6.symm k) : ℂ))) =
      (fun k => ζSy k + (τ16 k : ℂ)) := by
    ext k; fin_cases k <;> dsimp [ζSy, permSy6, sSy6, τ16, τ26] <;> push_cast <;> ring
  have hS1 := hsym.2.2.2 hoB (fun k => ζ k + (τ26 k : ℂ)) hζ2 i
  rw [hSy_sh] at hS1
  have hS2 := hsym.2.2.2 hoB ζ hζ i
  have hEv_Sy : eval6 gA gB ε ζSy =
      ![eval6 gA gB ε ζ 0, eval6 gA gB ε ζ 2, eval6 gA gB ε ζ 1,
        eval6 gA gB ε ζ 3, eval6 gA gB ε ζ 5, eval6 gA gB ε ζ 4] := by
    ext k; fin_cases k <;> dsimp [eval6, ζSy, permSy6, sSy6]
    · simp
    · simp
    · simp
    · simp [mul_neg, gB.even _ (hscB.1 (ζ 3) (hζ 3))]
    · simp [mul_neg, gB.even _ (hscB.1 (ζ 5) (hζ 5))]
    · simp [mul_neg, gB.even _ (hscB.1 (ζ 4) (hζ 4))]
  have hU_Sy : (sSy6 i : ℂ) * U1fun6 B gA gB ε ζSy (permSy6 i) = U2fun6 B gA gB ε ζ i := by
    let R := eval6 gA gB ε ζ
    have hR := hEv_maps ζ hζ
    let R_C : Fin 6 → ℂ := ![R 1, R 2, R 0, R 4, R 5, R 3]
    let R_C2 : Fin 6 → ℂ := ![R 2, R 0, R 1, R 5, R 3, R 4]
    let R_Sy : Fin 6 → ℂ := ![R 0, R 2, R 1, R 3, R 5, R 4]
    have hR_C : R_C ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_C]; exact hR 1; exact hR 2; exact hR 0; exact hR 4; exact hR 5; exact hR 3
    have hR_C2 : R_C2 ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_C2]; exact hR 2; exact hR 0; exact hR 1; exact hR 5; exact hR 3; exact hR 4
    have hR_Sy : R_Sy ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := fun j => by
      fin_cases j <;> dsimp [R_Sy]; exact hR 0; exact hR 2; exact hR 1; exact hR 3; exact hR 5; exact hR 4
    have h2 := fun (X : Fin 6 → ℂ) (hX : X ∈ closedComplexPolydisk (fun _ => 1) B.δ1) =>
      B.φ_eq_θ X (fun j => (hX j).trans (by linarith [B.hδ1_pos]))
    have hdR := B.D6_sym R hR
    have hdRC := B.D6_sym R_C hR_C
    have hdRC2 := B.D6_sym R_C2 hR_C2
    have hdRSy := B.D6_sym R_Sy hR_Sy
    have hφR := h2 R hR
    have hφRC := h2 R_C hR_C
    have hφRC2 := h2 R_C2 hR_C2
    have hφRSy := h2 R_Sy hR_Sy
    have hRSy_C : (![R_Sy 1, R_Sy 2, R_Sy 0, R_Sy 4, R_Sy 5, R_Sy 3] : Fin 6 → ℂ) =
        ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] := by ext j; fin_cases j <;> rfl
    have hRSy_C2 : (![R_Sy 2, R_Sy 0, R_Sy 1, R_Sy 5, R_Sy 3, R_Sy 4] : Fin 6 → ℂ) =
        ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] := by ext j; fin_cases j <;> rfl
    have hφ_neg_eq : ∃ α : ℂ, B.φNF (permSy6 i) R_Sy = -B.φNF i R + α ∧
        ((sSy6 i = 1 ∧ (α = 0 ∨ α = 2 * Real.pi)) ∨ (sSy6 i = -1 ∧ α = Real.pi)) := by
      fin_cases i <;> dsimp [permSy6, sSy6]
      · exact ⟨0, by rw [hdR.2.2.2.2.2.2.1]; ring, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · refine ⟨2 * Real.pi, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        have hA : B.φNF 2 R_Sy = B.φNF 0 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] + (4 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C 0; exact hR_C 2; exact hR_C 1; exact hR_C 3; exact hR_C 5; exact hR_C 4)
          have h4 := hdRSy.2.2.2.1; rw [hRSy_C2] at h4
          rw [hφRSy.2.2.1, h3.1, h4]; push_cast; ring
        have hB : B.φNF 0 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] = -B.φNF 0 R_C := hdRC.2.2.2.2.2.2.1
        have hC : B.φNF 0 R_C = B.φNF 1 R - (2 * Real.pi / 3 : ℂ) := by
          rw [hφRC.1, hφR.2.1, hdR.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
      · refine ⟨2 * Real.pi, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        have hA : B.φNF 1 R_Sy = B.φNF 0 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] + (2 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C2 0; exact hR_C2 2; exact hR_C2 1; exact hR_C2 3; exact hR_C2 5; exact hR_C2 4)
          have h4 := hdRSy.2.2.1; rw [hRSy_C] at h4
          rw [hφRSy.2.1, h3.1, h4]; push_cast; ring
        have hB : B.φNF 0 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] = -B.φNF 0 R_C2 := hdRC2.2.2.2.2.2.2.1
        have hC : B.φNF 0 R_C2 = B.φNF 2 R - (4 * Real.pi / 3 : ℂ) := by
          rw [hφRC2.1, hφR.2.2.1, hdR.2.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
      · exact ⟨Real.pi, by rw [hdR.2.2.2.2.2.2.2]; ring, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨Real.pi, ?_, Or.inr ⟨rfl, rfl⟩⟩
        have hA : B.φNF 5 R_Sy = B.φNF 3 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] - (2 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C 0; exact hR_C 2; exact hR_C 1; exact hR_C 3; exact hR_C 5; exact hR_C 4)
          have h4 := hdRSy.2.2.2.2.2.1; rw [hRSy_C2] at h4
          rw [hφRSy.2.2.2.2.2, h3.2.2.2.1, h4]; push_cast; ring
        have hB : B.φNF 3 ![R_C 0, R_C 2, R_C 1, R_C 3, R_C 5, R_C 4] = (Real.pi : ℂ) - B.φNF 3 R_C := hdRC.2.2.2.2.2.2.2
        have hC : B.φNF 3 R_C = B.φNF 4 R - (2 * Real.pi / 3 : ℂ) := by
          rw [hφRC.2.2.2.1, hφR.2.2.2.2.1, hdR.2.2.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
      · refine ⟨Real.pi, ?_, Or.inr ⟨rfl, rfl⟩⟩
        have hA : B.φNF 4 R_Sy = B.φNF 3 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] + (2 * Real.pi / 3 : ℂ) := by
          have h3 := h2 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] (fun j => by
            fin_cases j <;> dsimp; exact hR_C2 0; exact hR_C2 2; exact hR_C2 1; exact hR_C2 3; exact hR_C2 5; exact hR_C2 4)
          have h4 := hdRSy.2.2.2.2.1; rw [hRSy_C] at h4
          rw [hφRSy.2.2.2.2.1, h3.2.2.2.1, h4]; push_cast; ring
        have hB : B.φNF 3 ![R_C2 0, R_C2 2, R_C2 1, R_C2 3, R_C2 5, R_C2 4] = (Real.pi : ℂ) - B.φNF 3 R_C2 := hdRC2.2.2.2.2.2.2.2
        have hC : B.φNF 3 R_C2 = B.φNF 5 R + (2 * Real.pi / 3 : ℂ) := by
          rw [hφRC2.2.2.2.1, hφR.2.2.2.2.2, hdR.2.2.2.2.2.1]; push_cast; ring
        linear_combination hA + hB - hC
    obtain ⟨α, hαeq, hcases⟩ := hφ_neg_eq
    dsimp only [U1fun6, U2fun6]; rw [hEv_Sy]; change (sSy6 i : ℂ) * _ = _
    rw [show B.φNF (permSy6 i) ![R 0, R 2, R 1, R 3, R 5, R 4] = -B.φNF i R + α from hαeq]
    rcases hcases with ⟨hs1, hα | hα⟩ | ⟨hs1, hα⟩
    · rw [hs1, hα, add_zero, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    · rw [hs1, hα, cos_add_two_pi_c, sin_add_two_pi_c, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    · rw [hs1, hα, Complex.cos_add_pi, Complex.sin_add_pi, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  dsimp only [D1S6, D2S6]
  rw [mul_sub, mul_sub, hS1, hS2, hU_Sy]

private lemma n6_prop62_S_T (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB) :
    ∀ ζ ∈ stripD 6,
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] 0 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ 2 ∧
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] 1 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ 1 ∧
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] 2 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ 0 ∧
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] 3 =
        lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ 5 ∧
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] 4 =
        lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ 4 ∧
      lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] 5 =
        lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ζ 3 := by
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  intro ζ hζ
  let ζC1 : Fin 6 → ℂ := fun k => ζ (permC3.symm k)
  have hζC1 : ζC1 ∈ stripD 6 := fun k => hζ (permC3.symm k)
  let ζC2 : Fin 6 → ℂ := fun k => ζC1 (permC3.symm k)
  have hζC2 : ζC2 ∈ stripD 6 := fun k => hζC1 (permC3.symm k)
  let ζSy : Fin 6 → ℂ := fun k => (sSy6 (permSy6.symm k) : ℂ) * ζC2 (permSy6.symm k)
  have hζSy : ζSy ∈ stripD 6 := fun k => by
    fin_cases k <;> dsimp [ζSy, permSy6, sSy6]
    · simp only [one_mul]; exact hζC2 0
    · simp only [one_mul]; exact hζC2 2
    · simp only [one_mul]; exact hζC2 1
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hζC2 3)
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hζC2 5)
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hζC2 4)
  have hneg_eq : (fun k => -ζSy k) = ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] := by
    ext k; fin_cases k <;> simp [ζSy, ζC2, ζC1, permSy6, sSy6, permC3]
  have h1 := fun i => hsym.2.1 hoA hoB ζSy hζSy i
  have h2 := fun i => hsym.2.2.2 hoB ζC2 hζC2 i
  have h3 := fun i => hsym.2.2.1 ζC1 hζC1 i
  have h4 := fun i => hsym.2.2.1 ζ hζ i
  have step : ∀ i : Fin 6, S ![-ζ 2, -ζ 1, -ζ 0, ζ 5, ζ 4, ζ 3] (permSy6 i) =
      -(sSy6 i : ℂ) * S ζ (permC3.symm (permC3.symm i)) := by
    intro i
    rw [← hneg_eq]
    have h1i : S (fun k => -ζSy k) (permSy6 i) = -S ζSy (permSy6 i) := h1 (permSy6 i)
    rw [h1i]
    have h2i : (sSy6 i : ℂ) * S ζSy (permSy6 i) = S ζC2 i := h2 i
    have h3i : S ζC2 i = S ζC1 (permC3.symm i) := by
      have h := h3 (permC3.symm i); simp only [Equiv.apply_symm_apply] at h; exact h
    have h4i : S ζC1 (permC3.symm i) = S ζ (permC3.symm (permC3.symm i)) := by
      have h := h4 (permC3.symm (permC3.symm i)); simp only [Equiv.apply_symm_apply] at h; exact h
    have hsq : (sSy6 i : ℂ) * (sSy6 i : ℂ) = 1 := by fin_cases i <;> simp [sSy6]
    have hm := congrArg (fun x => (sSy6 i : ℂ) * x) h2i
    rw [← mul_assoc, hsq, one_mul] at hm
    rw [hm, h3i, h4i]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [S, permSy6, sSy6, permC3] using step 0
  · simpa [S, permSy6, sSy6, permC3] using step 2
  · simpa [S, permSy6, sSy6, permC3] using step 1
  · simpa [S, permSy6, sSy6, permC3] using step 3
  · simpa [S, permSy6, sSy6, permC3] using step 5
  · simpa [S, permSy6, sSy6, permC3] using step 4

private lemma n6_prop62_axes (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (hfix : L6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) = (φA, φB)) :
    (∀ a ∈ stripHalf, φA (a + (TA6 : ℂ)) - φA a = (TA6 : ℂ) - G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) a) ∧
    (∀ d ∈ stripHalf, φB (d + (TB6 : ℂ)) - φB d = (TB6 : ℂ) - G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) d) ∧
    (∀ a ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![a, 0, 0, 0, 0, 0] 0 =
      (subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) a) ∧
    (∀ c ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, c, 0, 0, 0] 2 =
      -(subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) (-c)) ∧
    (∀ d ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, d, 0, 0] 3 =
      (subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) d) ∧
    (∀ f ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, 0, 0, f] 5 =
      (subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) f) ∧
    (∃ E2 δ5 : HInftyAlpha,
      (∀ b ∈ stripHalf, E2 b = D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, b, 0, 0, 0, 0] 1) ∧
      (∀ b ∈ stripHalf, E2 (-b) = -E2 b) ∧
      (∀ e ∈ stripHalf, δ5 e = D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, 0, e, 0] 4)) := by
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let D1S := D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let δA : HInftyAlpha := subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  let δB : HInftyAlpha := subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hD1_sol := (n6_D_sols B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  have hUopen : IsOpen (stripD 6) := by
    have heq : stripD 6 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hS_T := n6_prop62_S_T B hM gA gB hgA hgB hε0 hεM h33 φA φB hoA hoB
  obtain ⟨hφ_ax_Sy, hφ_ax_C1, hφ_ax_C2⟩ := n6_phi_ax_vals B
  obtain ⟨hU1_trig0, hU1_trig1, hU1_trig2, hU1_trig3, hU1_trig4, hU1_trig5⟩ := n6_U1_trig_vals
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have h2TBs := real_mem_stripHalf_n6 (2 * TB6)
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 h2TBs
  have hfixA : φA = (L6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 := (congrArg Prod.fst hfix).symm
  have hfixB : φB = (L6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2 := (congrArg Prod.snd hfix).symm
  have hFA : ∀ a ∈ stripHalf, φA (a + (TA6 : ℂ)) - φA a = (TA6 : ℂ) - G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) a := by
    intro a ha
    have haT := add_real_mem_stripHalf_n6 ha TA6
    conv_lhs => rw [hfixA]
    simp only [L6Of, subHInfty_apply _ _ ha, subHInfty_apply _ _ haT, phi0HInfty, diffInverseOddHInfty,
      mkHInftyAlpha_apply ha, mkHInftyAlpha_apply haT, id_eq]
    obtain ⟨_, Iodd, _, hIodd_eq, _, _, _, _, _, _, _, htele⟩ :=
      (lemma_3_1_difference_inverse_proved TA6 TA6_mem_range).2.2 (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    have ht := htele (G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2.1 a ha
    rw [hIodd_eq (a + (TA6 : ℂ)) haT, hIodd_eq a ha] at ht
    linear_combination -ht
  have hFB : ∀ d ∈ stripHalf, φB (d + (TB6 : ℂ)) - φB d = (TB6 : ℂ) - G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) d := by
    intro d hd
    have hdT := add_real_mem_stripHalf_n6 hd TB6
    conv_lhs => rw [hfixB]
    simp only [L6Of, subHInfty_apply _ _ hd, subHInfty_apply _ _ hdT, phi0HInfty, diffInverseOddHInfty,
      mkHInftyAlpha_apply hd, mkHInftyAlpha_apply hdT, id_eq]
    obtain ⟨_, Iodd, _, hIodd_eq, _, _, _, _, _, _, _, htele⟩ :=
      (lemma_3_1_difference_inverse_proved TB6 TB6_mem_range).2.2 (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    have ht := htele (G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2.1 d hd
    rw [hIodd_eq (d + (TB6 : ℂ)) hdT, hIodd_eq d hd] at ht
    linear_combination -ht
  have hD1_ax0 : ∀ a ∈ stripHalf, D1S ![a, 0, 0, 0, 0, 0] 0 = δA a := by
    intro a ha
    have hm := mem_stripD6 ha h0s h0s h0s h0s h0s
    have hφ := (hφ_ax_Sy _ (hEv_maps _ hm) (by simp [eval6]) (by simp [eval6])).1
    have hU : U1fun6 B gA gB ε ![a, 0, 0, 0, 0, 0] 0 = (TA6 : ℂ) := by dsimp only [U1fun6]; rw [hφ, hU1_trig0]
    have hsh : (fun k => (![a, 0, 0, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16]
    have hax1 : S ![a, 0, 0, 0, 0, 0] 0 = φA a := by
      have hv : (![a, 0, 0, 0, 0, 0] : Fin 6 → ℂ) = Pi.single 0 a := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 a ha).1
    have hax2 : S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0 = φA (a + (TA6 : ℂ)) := by
      have hv : (![a + (TA6 : ℂ), 0, 0, 0, 0, 0] : Fin 6 → ℂ) = Pi.single 0 (a + (TA6 : ℂ)) := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_real_mem_stripHalf_n6 ha TA6)).1
    have hG := (G6AOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 a ha
    have hF := hFA a ha
    simp only [D1S, D1S6, hsh, hU, δA, subHInfty_apply _ _ ha]
    dsimp only [S] at hax1 hax2
    linear_combination -hG + hax2 - hax1 + hF
  have hD1_ax3 : ∀ d ∈ stripHalf, D1S ![0, 0, 0, d, 0, 0] 3 = δB d := by
    intro d hd
    have hm := mem_stripD6 h0s h0s h0s hd h0s h0s
    have hφ := (hφ_ax_Sy _ (hEv_maps _ hm) (by simp [eval6]) (by simp [eval6])).2
    have hU : U1fun6 B gA gB ε ![0, 0, 0, d, 0, 0] 3 = (TB6 : ℂ) := by dsimp only [U1fun6]; rw [hφ, hU1_trig3]
    have hsh : (fun k => (![0, 0, 0, d, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16]
    have hax1 : S ![0, 0, 0, d, 0, 0] 3 = φB d := by
      have hv : (![0, 0, 0, d, 0, 0] : Fin 6 → ℂ) = Pi.single 3 d := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 d hd).2.2.2.1
    have hax2 : S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3 = φB (d + (TB6 : ℂ)) := by
      have hv : (![0, 0, 0, d + (TB6 : ℂ), 0, 0] : Fin 6 → ℂ) = Pi.single 3 (d + (TB6 : ℂ)) := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_real_mem_stripHalf_n6 hd TB6)).2.2.2.1
    have hG := (G6BOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 d hd
    have hF := hFB d hd
    simp only [D1S, D1S6, hsh, hU, δB, subHInfty_apply _ _ hd]
    dsimp only [S] at hax1 hax2
    linear_combination -hG + hax2 - hax1 + hF
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hTB_R : |((TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have hm2TB_R : |(-((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have hE2_mk : ∃ E2 : HInftyAlpha, ∀ b ∈ stripHalf, E2 b = D1S ![0, b, 0, 0, 0, 0] 1 := by
    have hU1_ax1 : ∀ b ∈ stripHalf, U1fun6 B gA gB ε ![0, b, 0, 0, 0, 0] 1 = 0 := fun b hb => by
      have hm := mem_stripD6 h0s hb h0s h0s h0s h0s
      have hφ := (hφ_ax_C1 _ (hEv_maps _ hm) (by simp [eval6]) (by simp [eval6])).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig1]
    have hE2_holo : DifferentiableOn ℂ (fun b => D1S ![0, b, 0, 0, 0, 0] 1) stripHalf := by
      intro b hb
      have hm := mem_stripD6 h0s hb h0s h0s h0s h0s
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![0, w, 0, 0, 0, 0] : Fin 6 → ℂ)) b := by
        rw [differentiableAt_pi]; intro j; fin_cases j <;> dsimp
        · exact differentiableAt_const _
        · exact differentiableAt_id
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact ((hD1_sol.1 1).differentiableAt (hUopen.mem_nhds hm) |>.comp b hmap).differentiableWithinAt
    have hE2_real : ∀ b ∈ stripHalf,
        starRingEnd ℂ (D1S ![0, starRingEnd ℂ b, 0, 0, 0, 0] 1) = D1S ![0, b, 0, 0, 0, 0] 1 := by
      intro b hb
      have hsh : ∀ w : ℂ, (fun k => (![0, w, 0, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
          ![(TA6 : ℂ), w, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := fun w => by
        ext k; fin_cases k <;> simp [τ16]
      simp only [D1S, D1S6, hsh, hU1_ax1 b hb, hU1_ax1 _ (conj_mem_stripHalf_n6 hb), sub_zero]
      have hm1 := mem_stripD6 hTAs hb hmTAs hTBs hm2TBs hTBs
      have hm2 := mem_stripD6 h0s hb h0s h0s h0s h0s
      have hc1 := hsym.1 _ hm1 1
      have hc2 := hsym.1 _ hm2 1
      have hv1 : (fun k => starRingEnd ℂ ((![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) k)) =
          ![(TA6 : ℂ), starRingEnd ℂ b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
        ext k; fin_cases k <;> simp [map_neg, map_mul, map_ofNat]
      have hv2 : (fun k => starRingEnd ℂ ((![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) k)) = ![0, starRingEnd ℂ b, 0, 0, 0, 0] := by
        ext k; fin_cases k <;> simp
      rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
    have hE2_bd : ∃ C : ℝ, ∀ b ∈ stripHalf, Real.exp (-alphaWeight * |b.re|) * ‖D1S ![0, b, 0, 0, 0, 0] 1‖ ≤ C := by
      refine ⟨2 * A6Const * max φA.weightedNorm φB.weightedNorm, fun b hb => ?_⟩
      have hsh : (fun k => (![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
          ![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
        ext k; fin_cases k <;> simp [τ16]
      simp only [D1S, D1S6, hsh, hU1_ax1 b hb, sub_zero]
      have hs1 := hs.2.2 1 _ (slabD6_mk hTAs hb hmTAs hTBs hm2TBs hTBs
        (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => hmTA_R) (fun _ => hTB_R) (fun _ => hm2TB_R) (fun _ => hTB_R)) 1
      have hs2 := hs.2.2 1 _ (slabD6_mk h0s hb h0s h0s h0s h0s
        (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R)) 1
      change Real.exp (-alphaWeight * |b.re|) * ‖S ![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 1‖ ≤
        A6Const * max φA.weightedNorm φB.weightedNorm at hs1
      change Real.exp (-alphaWeight * |b.re|) * ‖S ![0, b, 0, 0, 0, 0] 1‖ ≤
        A6Const * max φA.weightedNorm φB.weightedNorm at hs2
      have htri := norm_sub_le (S ![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 1) (S ![0, b, 0, 0, 0, 0] 1)
      have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |b.re|)).le
      linarith only [hm, hs1, hs2]
    exact ⟨mkHInftyAlpha (fun b => D1S ![0, b, 0, 0, 0, 0] 1) hE2_holo hE2_real hE2_bd, fun b hb => mkHInftyAlpha_apply hb⟩
  obtain ⟨E2, hE2_eq⟩ := hE2_mk
  have hδ5_mk : ∃ δ5 : HInftyAlpha, ∀ e ∈ stripHalf, δ5 e = D1S ![0, 0, 0, 0, e, 0] 4 := by
    have hU1_ax4 : ∀ e ∈ stripHalf, U1fun6 B gA gB ε ![0, 0, 0, 0, e, 0] 4 = -((2 * TB6 : ℝ) : ℂ) := fun e he => by
      have hm := mem_stripD6 h0s h0s h0s h0s he h0s
      have hφ := (hφ_ax_C1 _ (hEv_maps _ hm) (by simp [eval6]) (by simp [eval6])).2
      dsimp only [U1fun6]; rw [hφ, hU1_trig4]
    have hδ5_holo : DifferentiableOn ℂ (fun e => D1S ![0, 0, 0, 0, e, 0] 4) stripHalf := by
      intro e he
      have hm := mem_stripD6 h0s h0s h0s h0s he h0s
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![0, 0, 0, 0, w, 0] : Fin 6 → ℂ)) e := by
        rw [differentiableAt_pi]; intro j; fin_cases j <;> dsimp
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_const _
        · exact differentiableAt_id
        · exact differentiableAt_const _
      exact ((hD1_sol.1 4).differentiableAt (hUopen.mem_nhds hm) |>.comp e hmap).differentiableWithinAt
    have hδ5_real : ∀ e ∈ stripHalf,
        starRingEnd ℂ (D1S ![0, 0, 0, 0, starRingEnd ℂ e, 0] 4) = D1S ![0, 0, 0, 0, e, 0] 4 := by
      intro e he
      have hsh : ∀ w : ℂ, (fun k => (![0, 0, 0, 0, w, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
          ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), w - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := fun w => by
        ext k; fin_cases k <;> simp [τ16, sub_eq_add_neg]
      simp only [D1S, D1S6, hsh, hU1_ax4 e he, hU1_ax4 _ (conj_mem_stripHalf_n6 he)]
      have hm1 := mem_stripD6 hTAs h0s hmTAs hTBs (sub_real_mem_stripHalf_n6 he (2 * TB6)) hTBs
      have hm2 := mem_stripD6 h0s h0s h0s h0s he h0s
      have hc1 := hsym.1 _ hm1 4
      have hc2 := hsym.1 _ hm2 4
      have hv1 : (fun k => starRingEnd ℂ ((![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) k)) =
          ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), starRingEnd ℂ e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
        ext k; fin_cases k <;> simp [map_sub, map_neg, map_mul, map_ofNat]
      have hv2 : (fun k => starRingEnd ℂ ((![0, 0, 0, 0, e, 0] : Fin 6 → ℂ) k)) = ![0, 0, 0, 0, starRingEnd ℂ e, 0] := by
        ext k; fin_cases k <;> simp
      rw [hv1] at hc1; rw [hv2] at hc2
      simp only [map_sub, map_neg, Complex.conj_ofReal, hc1, hc2]
    have hδ5_bd : ∃ C : ℝ, ∀ e ∈ stripHalf, Real.exp (-alphaWeight * |e.re|) * ‖D1S ![0, 0, 0, 0, e, 0] 4‖ ≤ C := by
      let Mφ := max φA.weightedNorm φB.weightedNorm
      let MGs := (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).weightedNorm
      refine ⟨8 * A6Const * Mφ + 6 * MGs, fun e he => ?_⟩
      have he1 := sub_real_mem_stripHalf_n6 he TB6
      have he2 := sub_real_mem_stripHalf_n6 he (2 * TB6)
      have hsh : (fun k => (![0, 0, 0, 0, e, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
          ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
        ext k; fin_cases k <;> simp [τ16, sub_eq_add_neg]
      have hax0 : S ![0, 0, 0, 0, e, 0] 4 = φB e := by
        have hv : (![0, 0, 0, 0, e, 0] : Fin 6 → ℂ) = Pi.single 4 e := by ext k; fin_cases k <;> simp
        rw [hv]; exact (hs.2.1 e he).2.2.2.2.1
      have hax2 : S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4 = φB (e - ((2 * TB6 : ℝ) : ℂ)) := by
        have hv : (![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] : Fin 6 → ℂ) = Pi.single 4 (e - ((2 * TB6 : ℝ) : ℂ)) := by
          ext k; fin_cases k <;> simp
        rw [hv]; exact (hs.2.1 _ he2).2.2.2.2.1
      have hfb1 := hFB (e - (TB6 : ℂ)) he1
      have hfb2 := hFB (e - ((2 * TB6 : ℝ) : ℂ)) he2
      rw [show e - (TB6 : ℂ) + (TB6 : ℂ) = e by ring] at hfb1
      rw [show e - ((2 * TB6 : ℝ) : ℂ) + (TB6 : ℂ) = e - (TB6 : ℂ) by push_cast; ring] at hfb2
      have h2c : ((2 * TB6 : ℝ) : ℂ) = 2 * (TB6 : ℂ) := by push_cast; ring
      have hsplit : D1S ![0, 0, 0, 0, e, 0] 4 =
          (S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4 -
           S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4) +
          (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ)) +
           G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ))) := by
        simp only [D1S, D1S6, hsh, hU1_ax4 e he]
        dsimp only [S] at hax0 hax2 ⊢
        linear_combination hax2 - hax0 - hfb1 - hfb2 + h2c
      rw [hsplit]
      have hsh1 : Real.exp (-alphaWeight * |e.re|) ≤ 2 * Real.exp (-alphaWeight * |(e - (TB6 : ℂ)).re|) :=
        exp_shift_sub_le_two TB6_pos exp_alpha_TB6_le_two e
      have hsh2 : Real.exp (-alphaWeight * |e.re|) ≤ 4 * Real.exp (-alphaWeight * |(e - ((2 * TB6 : ℝ) : ℂ)).re|) := by
        have h1 := exp_shift_sub_le_two TB6_pos exp_alpha_TB6_le_two e
        have h2 := exp_shift_sub_le_two TB6_pos exp_alpha_TB6_le_two (e - (TB6 : ℂ))
        rw [show e - (TB6 : ℂ) - (TB6 : ℂ) = e - ((2 * TB6 : ℝ) : ℂ) by push_cast; ring] at h2
        linarith only [h1, h2]
      have hs1 := hs.2.2 4 _ (slabD6_mk hTAs h0s hmTAs hTBs he2 hTBs
        (fun _ => hTA_R) (fun _ => h0_R) (fun _ => hmTA_R) (fun _ => hTB_R) (fun h => absurd rfl h) (fun _ => hTB_R)) 4
      have hs2 := hs.2.2 4 _ (slabD6_mk h0s h0s h0s h0s he2 h0s
        (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R)) 4
      change Real.exp (-alphaWeight * |(e - ((2 * TB6 : ℝ) : ℂ)).re|) *
        ‖S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4‖ ≤ A6Const * Mφ at hs1
      change Real.exp (-alphaWeight * |(e - ((2 * TB6 : ℝ) : ℂ)).re|) *
        ‖S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4‖ ≤ A6Const * Mφ at hs2
      have hg1 := (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).exp_mul_norm_le_weightedNorm he1
      have hg2 := (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).exp_mul_norm_le_weightedNorm he2
      have htri : ‖(S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4 -
            S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4) +
          (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ)) +
           G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ)))‖ ≤
          ‖S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4‖ +
          ‖S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4‖ +
          ‖G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ))‖ +
          ‖G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ))‖ := by
        have h1 := norm_add_le
          (S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4 -
            S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4)
          (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ)) +
           G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ)))
        have h2 := norm_sub_le (S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4)
          (S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4)
        have h3 := norm_add_le (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ)))
          (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ)))
        linarith
      have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |e.re|)).le
      have hb1 : Real.exp (-alphaWeight * |e.re|) * ‖S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4‖ ≤ 4 * A6Const * Mφ := by
        have hm := mul_le_mul_of_nonneg_right hsh2 (norm_nonneg (S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4))
        linarith only [hm, hs1]
      have hb2 : Real.exp (-alphaWeight * |e.re|) * ‖S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4‖ ≤ 4 * A6Const * Mφ := by
        have hm := mul_le_mul_of_nonneg_right hsh2 (norm_nonneg (S ![0, 0, 0, 0, e - ((2 * TB6 : ℝ) : ℂ), 0] 4))
        linarith only [hm, hs2]
      have hb3 : Real.exp (-alphaWeight * |e.re|) * ‖G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ))‖ ≤ 2 * MGs := by
        have hm := mul_le_mul_of_nonneg_right hsh1 (norm_nonneg (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - (TB6 : ℂ))))
        linarith only [hm, hg1]
      have hb4 : Real.exp (-alphaWeight * |e.re|) * ‖G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ))‖ ≤ 4 * MGs := by
        have hm := mul_le_mul_of_nonneg_right hsh2 (norm_nonneg (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (e - ((2 * TB6 : ℝ) : ℂ))))
        linarith only [hm, hg2]
      linarith only [hmul, hb1, hb2, hb3, hb4]
    exact ⟨mkHInftyAlpha (fun e => D1S ![0, 0, 0, 0, e, 0] 4) hδ5_holo hδ5_real hδ5_bd, fun e he => mkHInftyAlpha_apply he⟩
  obtain ⟨δ5, hδ5_eq⟩ := hδ5_mk
  have hE2_odd : ∀ b ∈ stripHalf, E2 (-b) = -E2 b := by
    intro b hb
    rw [hE2_eq (-b) (neg_mem_stripHalf_n6 hb), hE2_eq b hb]
    have hU1_b : U1fun6 B gA gB ε ![0, b, 0, 0, 0, 0] 1 = 0 := by
      have hφ := (hφ_ax_C1 _ (hEv_maps _ (mem_stripD6 h0s hb h0s h0s h0s h0s)) (by simp [eval6]) (by simp [eval6])).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig1]
    have hU1_nb : U1fun6 B gA gB ε ![0, -b, 0, 0, 0, 0] 1 = 0 := by
      have hφ := (hφ_ax_C1 _ (hEv_maps _ (mem_stripD6 h0s (neg_mem_stripHalf_n6 hb) h0s h0s h0s h0s)) (by simp [eval6]) (by simp [eval6])).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig1]
    have hT1 : lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
        ![(TA6 : ℂ), -b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 1 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
          ![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 1 := by
      have h := (hS_T ![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)]
        (mem_stripD6 hTAs hb hmTAs hTBs hm2TBs hTBs)).2.1
      have hv : (![-((![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 2),
          -((![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 1),
          -((![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 0),
          (![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 5,
          (![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 4,
          (![(TA6 : ℂ), b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 3] : Fin 6 → ℂ) =
          ![(TA6 : ℂ), -b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hT2 : lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, -b, 0, 0, 0, 0] 1 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, b, 0, 0, 0, 0] 1 := by
      have h := (hS_T ![0, b, 0, 0, 0, 0] (mem_stripD6 h0s hb h0s h0s h0s h0s)).2.1
      have hv : (![-((![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) 2), -((![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) 1),
          -((![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) 0), (![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) 5,
          (![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) 4, (![0, b, 0, 0, 0, 0] : Fin 6 → ℂ) 3] : Fin 6 → ℂ) =
          ![0, -b, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hsh : ∀ w : ℂ, (fun k => (![0, w, 0, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), w, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := fun w => by
      ext k; fin_cases k <;> simp [τ16]
    simp only [D1S, D1S6, hsh, hU1_b, hU1_nb, sub_zero]
    linear_combination hT1 - hT2
  have hD1_ax2 : ∀ c ∈ stripHalf, D1S ![0, 0, c, 0, 0, 0] 2 = -δA (-c) := by
    intro c hc
    rw [← hD1_ax0 (-c) (neg_mem_stripHalf_n6 hc)]
    have hU2 : U1fun6 B gA gB ε ![0, 0, c, 0, 0, 0] 2 = -(TA6 : ℂ) := by
      have hφ := (hφ_ax_C2 _ (hEv_maps _ (mem_stripD6 h0s h0s hc h0s h0s h0s)) (by simp [eval6]) (by simp [eval6])).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig2]
    have hU0 : U1fun6 B gA gB ε ![-c, 0, 0, 0, 0, 0] 0 = (TA6 : ℂ) := by
      have hφ := (hφ_ax_Sy _ (hEv_maps _ (mem_stripD6 (neg_mem_stripHalf_n6 hc) h0s h0s h0s h0s h0s)) (by simp [eval6]) (by simp [eval6])).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig0]
    have hT1 : lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
        ![(TA6 : ℂ), 0, c - (TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 2 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
          ![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 := by
      have h := (hS_T ![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)]
        (mem_stripD6 (add_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hc) TA6) h0s hmTAs hTBs hm2TBs hTBs)).2.2.1
      have hv : (![-((![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 2),
          -((![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 1),
          -((![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 0),
          (![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 5,
          (![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 4,
          (![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 3] : Fin 6 → ℂ) =
          ![(TA6 : ℂ), 0, c - (TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
        ext k; fin_cases k <;> simp; ring
      rwa [hv] at h
    have hT2 : lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, c, 0, 0, 0] 2 =
        -lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![-c, 0, 0, 0, 0, 0] 0 := by
      have h := (hS_T ![-c, 0, 0, 0, 0, 0] (mem_stripD6 (neg_mem_stripHalf_n6 hc) h0s h0s h0s h0s h0s)).2.2.1
      have hv : (![-((![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 2), -((![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 1),
          -((![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 0), (![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 5,
          (![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 4, (![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 3] : Fin 6 → ℂ) =
          ![0, 0, c, 0, 0, 0] := by ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hsh1 : (fun k => (![0, 0, c, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), 0, c - (TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16, sub_eq_add_neg]
    have hsh2 : (fun k => (![-c, 0, 0, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![-c + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16]
    simp only [D1S, D1S6, hsh1, hsh2, hU2, hU0]
    linear_combination hT1 - hT2
  have hD1_ax5 : ∀ f ∈ stripHalf, D1S ![0, 0, 0, 0, 0, f] 5 = δB f := by
    intro f hf
    rw [← hD1_ax3 f hf]
    have hU5 : U1fun6 B gA gB ε ![0, 0, 0, 0, 0, f] 5 = (TB6 : ℂ) := by
      have hφ := (hφ_ax_C2 _ (hEv_maps _ (mem_stripD6 h0s h0s h0s h0s h0s hf)) (by simp [eval6]) (by simp [eval6])).2
      dsimp only [U1fun6]; rw [hφ, hU1_trig5]
    have hU3 : U1fun6 B gA gB ε ![0, 0, 0, f, 0, 0] 3 = (TB6 : ℂ) := by
      have hφ := (hφ_ax_Sy _ (hEv_maps _ (mem_stripD6 h0s h0s h0s hf h0s h0s)) (by simp [eval6]) (by simp [eval6])).2
      dsimp only [U1fun6]; rw [hφ, hU1_trig3]
    have hT1 : lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), f + (TB6 : ℂ)] 5 =
        lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
          ![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 := by
      have h := (hS_T ![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)]
        (mem_stripD6 hTAs h0s hmTAs (add_real_mem_stripHalf_n6 hf TB6) hm2TBs hTBs)).2.2.2.2.2
      have hv : (![-((![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 2),
          -((![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 1),
          -((![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 0),
          (![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 5,
          (![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 4,
          (![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) 3] : Fin 6 → ℂ) =
          ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), f + (TB6 : ℂ)] := by ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hT2 : lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, 0, 0, f] 5 =
        lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, f, 0, 0] 3 := by
      have h := (hS_T ![0, 0, 0, f, 0, 0] (mem_stripD6 h0s h0s h0s hf h0s h0s)).2.2.2.2.2
      have hv : (![-((![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) 2), -((![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) 1),
          -((![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) 0), (![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) 5,
          (![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) 4, (![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) 3] : Fin 6 → ℂ) =
          ![0, 0, 0, 0, 0, f] := by ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hsh1 : (fun k => (![0, 0, 0, 0, 0, f] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), f + (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16]
    have hsh2 : (fun k => (![0, 0, 0, f, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), f + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16]
    simp only [D1S, D1S6, hsh1, hsh2, hU5, hU3]
    linear_combination hT1 - hT2
  exact ⟨hFA, hFB, hD1_ax0, hD1_ax2, hD1_ax3, hD1_ax5, E2, δ5, hE2_eq, hE2_odd, hδ5_eq⟩

private lemma n6_prop62_stepA_δA (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (hFA : ∀ a ∈ stripHalf, φA (a + (TA6 : ℂ)) - φA a = (TA6 : ℂ) - G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) a)
    (hD1_ax0 : ∀ a ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![a, 0, 0, 0, 0, 0] 0 =
      (subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) a)
    {M_def : ℝ} (hMdef_nn : 0 ≤ M_def)
    (hD1_slab : ∀ k : Fin 6, ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ξ m‖ ≤ A6Const * M_def) :
    (subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
      (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))).weightedNorm ≤ 36 * A6Const * C0OfN6 B M * ε * M_def := by
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let D1S := D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let δA := subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)) (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hD1_sol := (n6_D_sols B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  obtain ⟨hφ_ax_Sy, _, _⟩ := n6_phi_ax_vals B
  obtain ⟨hU1_trig0, _, _, _, _, _⟩ := n6_U1_trig_vals
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hgpA : ∀ n : ℤ, gA ((n : ℝ) * TA6 : ℂ) = gA 0 := fun n => by
    have h := admissible_int_periodic_n6 gA n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show ((n : ℝ) : ℂ) * (TA6 : ℂ) = (0 : ℂ) + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TA6; push_cast; ring]; exact h
  have hgpB : ∀ n : ℤ, gB ((Real.sqrt 3 : ℂ) * ((n : ℝ) * TB6 : ℂ)) = gB 0 := fun n => by
    have h := admissible_int_periodic_n6 gB n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show (Real.sqrt 3 : ℂ) * ((n : ℝ) * TB6 : ℂ) = 0 + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TB6; push_cast; field_simp [hs3_ne]; ring]; exact h
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hTBs := real_mem_stripHalf_n6 TB6
  have hmTBs : -(TB6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTBs
  have h2TBs := real_mem_stripHalf_n6 (2 * TB6)
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTB_R : |(-(TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have h2TB_R : |(((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have hCI_A : ∀ a ∈ stripHalf, D1S ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 0 = -δA a := by
    intro a ha
    have hm := mem_stripD6 ha h0s hTAs hmTBs h2TBs hmTBs
    have hU : U1fun6 B gA gB ε ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 0 = (TA6 : ℂ) := by
      have h12 : eval6 gA gB ε ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 1 =
          eval6 gA gB ε ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 2 := by
        dsimp [eval6]; congr 2; exact (by simpa using hgpA 1 : gA (TA6 : ℂ) = gA 0).symm
      have h45 : eval6 gA gB ε ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 4 =
          eval6 gA gB ε ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 5 := by
        dsimp [eval6]; congr 2
        have h4 : gB ((Real.sqrt 3 : ℂ) * ((2 * TB6 : ℝ) : ℂ)) = gB 0 := by simpa using hgpB 2
        have h5 : gB ((Real.sqrt 3 : ℂ) * (-(TB6 : ℂ))) = gB 0 := by simpa using hgpB (-1)
        rw [h4, h5]
      have hφ := (hφ_ax_Sy _ (hEv_maps _ hm) h12 h45).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig0]
    have hsh : (fun k => (![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [τ16]
    have hax1 : S ![a, 0, 0, 0, 0, 0] 0 = φA a := by
      have hv : (![a, 0, 0, 0, 0, 0] : Fin 6 → ℂ) = Pi.single 0 a := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 a ha).1
    have hax2 : S ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0 = φA (a + (TA6 : ℂ)) := by
      have hv : (![a + (TA6 : ℂ), 0, 0, 0, 0, 0] : Fin 6 → ℂ) = Pi.single 0 (a + (TA6 : ℂ)) := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_real_mem_stripHalf_n6 ha TA6)).1
    have ha_neg := sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 ha) TA6
    have hGneg := (G6AOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 (-a - (TA6 : ℂ)) ha_neg
    have hodd1 := hsym.2.1 hoA hoB _ hm 0
    have hodd2 := hsym.2.1 hoA hoB _ (mem_stripD6 ha h0s h0s h0s h0s h0s) 0
    have hv1 : (fun k => -((![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] : Fin 6 → ℂ) k)) =
        ![-a, 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> simp
    have hv2 : (fun k => -((![a, 0, 0, 0, 0, 0] : Fin 6 → ℂ) k)) = ![-a, 0, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hva : (![-a - (TA6 : ℂ) + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) =
        ![-a, 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> simp
    have hvb : (![-a - (TA6 : ℂ) + (TA6 : ℂ), 0, 0, 0, 0, 0] : Fin 6 → ℂ) = ![-a, 0, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hva, hvb] at hGneg
    have hsym_eq := (G6AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 a ha
    have hfa := hFA a ha
    simp only [D1S, D1S6, hsh, hU, δA, subHInfty_apply _ _ ha]
    dsimp only [S] at hax1 hax2
    linear_combination hax2 - hax1 + hfa - hGneg - hodd1 + hodd2 - 2 * hsym_eq
  apply HInftyAlpha.weightedNorm_le δA; intro a ha
  let q0 : Fin 6 → ℂ := ![a, 0, 0, 0, 0, 0]
  let q1 : Fin 6 → ℂ := ![a, 0, (TA6 : ℂ), 0, 0, 0]
  let q2 : Fin 6 → ℂ := ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), 0, 0]
  let q3 : Fin 6 → ℂ := ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), 0]
  let q4 : Fin 6 → ℂ := ![a, 0, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)]
  have hpath := norm_sub_ts6_path4 hC0_pos.le hε0 (mul_nonneg A6Const_pos.le hMdef_nn) hD1_sol
    0 (hD1_slab 0) 2 3 4 5 (by decide) (by decide) (by decide) (by decide) q0 q1 q2 q3 q4
    (slabD6_mk ha h0s h0s h0s h0s h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk ha h0s hTAs h0s h0s h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hTA_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk ha h0s hTAs hmTBs h0s h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hTA_R) (fun _ => hmTB_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk ha h0s hTAs hmTBs h2TBs h0s (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hTA_R) (fun _ => hmTB_R) (fun _ => h2TB_R) (fun _ => h0_R))
    (slabD6_mk ha h0s hTAs hmTBs h2TBs hmTBs (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hTA_R) (fun _ => hmTB_R) (fun _ => h2TB_R) (fun _ => hmTB_R))
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    ⟨by simp [q0], by simp [q1]⟩ ⟨by simp [q1], by simp [q2]⟩
    ⟨by simp [q2], by simp [q3]⟩ ⟨by simp [q3], by simp [q4]⟩
    (L := 24) (by
      have hlen : |(q1 2).re - (q0 2).re| + |(q2 3).re - (q1 3).re| +
          |(q3 4).re - (q2 4).re| + |(q4 5).re - (q3 5).re| = TA6 + 4 * TB6 := by
        dsimp [q0, q1, q2, q3, q4]
        simp only [sub_zero, abs_neg, abs_of_pos TA6_pos, abs_of_pos TB6_pos, abs_of_pos h2TB_pos]
        ring
      rw [hlen]; exact path_len_A6_le_24)
  have h2eq : ‖D1S q4 0 - D1S q0 0‖ = 2 * ‖δA a‖ := by
    rw [show D1S q4 0 = -δA a from hCI_A a ha, show D1S q0 0 = δA a from hD1_ax0 a ha,
      show -δA a - δA a = -(2 : ℂ) * δA a by ring, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  change Real.exp (-alphaWeight * |a.re|) * ‖D1S q4 0 - D1S q0 0‖ ≤ _ at hpath
  rw [h2eq] at hpath; linarith only [hpath]

private lemma n6_prop62_stepA_E2 (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (E2 : HInftyAlpha)
    (hE2_eq : ∀ b ∈ stripHalf, E2 b = D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, b, 0, 0, 0, 0] 1)
    (hE2_odd : ∀ b ∈ stripHalf, E2 (-b) = -E2 b)
    {M_def : ℝ} (hMdef_nn : 0 ≤ M_def)
    (hD1_slab : ∀ k : Fin 6, ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ξ m‖ ≤ A6Const * M_def) :
    E2.weightedNorm ≤ 45 * A6Const * C0OfN6 B M * ε * M_def := by
  let C0 := C0OfN6 B M
  let D1S := D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hD1_sol := (n6_D_sols B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  obtain ⟨_, hφ_ax_C1, _⟩ := n6_phi_ax_vals B
  obtain ⟨_, hU1_trig1, _, _, _, _⟩ := n6_U1_trig_vals
  have hgpA : ∀ n : ℤ, gA ((n : ℝ) * TA6 : ℂ) = gA 0 := fun n => by
    have h := admissible_int_periodic_n6 gA n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show ((n : ℝ) : ℂ) * (TA6 : ℂ) = (0 : ℂ) + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TA6; push_cast; ring]; exact h
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hmTBs : -(TB6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTBs
  have h2TBs := real_mem_stripHalf_n6 (2 * TB6)
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 h2TBs
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTB_R : |(-(TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have h2TB_R : |(((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have hCI_E2 : ∀ b ∈ stripHalf, D1S ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 1 = -E2 b := by
    intro b hb
    have hm := mem_stripD6 hmTAs hb hTAs hmTBs h2TBs hmTBs
    have hU : U1fun6 B gA gB ε ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 1 = 0 := by
      have h02 : eval6 gA gB ε ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 0 =
          eval6 gA gB ε ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 2 := by
        dsimp [eval6]; congr 2
        have h0 : gA (-(TA6 : ℂ)) = gA 0 := by simpa using hgpA (-1)
        have h2 : gA (TA6 : ℂ) = gA 0 := by simpa using hgpA 1
        rw [h0, h2]
      have h35 : eval6 gA gB ε ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 3 =
          eval6 gA gB ε ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 5 := by
        dsimp [eval6]
      have hφ := (hφ_ax_C1 _ (hEv_maps _ hm) h02 h35).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig1]
    have hsh : (fun k => (![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![0, b, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp [τ16]
    have hodd1 := hsym.2.1 hoA hoB _ (mem_stripD6 hTAs (neg_mem_stripHalf_n6 hb) hmTAs hTBs hm2TBs hTBs) 1
    have hodd2 := hsym.2.1 hoA hoB _ (mem_stripD6 h0s (neg_mem_stripHalf_n6 hb) h0s h0s h0s h0s) 1
    have hv1 : (fun k => -((![(TA6 : ℂ), -b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) k)) =
        ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] := by ext k; fin_cases k <;> simp
    have hv2 : (fun k => -((![0, -b, 0, 0, 0, 0] : Fin 6 → ℂ) k)) = ![0, b, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hE_nb := hE2_eq (-b) (neg_mem_stripHalf_n6 hb)
    have hU_nb : U1fun6 B gA gB ε ![0, -b, 0, 0, 0, 0] 1 = 0 := by
      have hφ := (hφ_ax_C1 _ (hEv_maps _ (mem_stripD6 h0s (neg_mem_stripHalf_n6 hb) h0s h0s h0s h0s)) (by simp [eval6]) (by simp [eval6])).1
      dsimp only [U1fun6]; rw [hφ, hU1_trig1]
    have hsh_nb : (fun k => (![0, -b, 0, 0, 0, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), -b, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> simp [τ16]
    simp only [D1S6, hsh_nb, hU_nb, sub_zero] at hE_nb
    simp only [D1S, D1S6, hsh, hU, sub_zero]
    rw [← hE2_odd b hb]
    linear_combination hodd2 - hodd1 - hE_nb
  apply HInftyAlpha.weightedNorm_le E2; intro b hb
  let q0 : Fin 6 → ℂ := ![0, b, 0, 0, 0, 0]
  let q1 : Fin 6 → ℂ := ![-(TA6 : ℂ), b, 0, 0, 0, 0]
  let q2 : Fin 6 → ℂ := ![-(TA6 : ℂ), b, (TA6 : ℂ), 0, 0, 0]
  let q3 : Fin 6 → ℂ := ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), 0, 0]
  let q4 : Fin 6 → ℂ := ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), 0]
  let q5 : Fin 6 → ℂ := ![-(TA6 : ℂ), b, (TA6 : ℂ), -(TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)]
  have hpath := norm_sub_ts6_path5 hC0_pos.le hε0 (mul_nonneg A6Const_pos.le hMdef_nn) hD1_sol
    1 (hD1_slab 1) 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) q0 q1 q2 q3 q4 q5
    (slabD6_mk h0s hb h0s h0s h0s h0s (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs hb h0s h0s h0s h0s (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs hb hTAs h0s h0s h0s (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hTA_R) (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs hb hTAs hmTBs h0s h0s (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hTA_R) (fun _ => hmTB_R) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs hb hTAs hmTBs h2TBs h0s (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hTA_R) (fun _ => hmTB_R) (fun _ => h2TB_R) (fun _ => h0_R))
    (slabD6_mk hmTAs hb hTAs hmTBs h2TBs hmTBs (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hTA_R) (fun _ => hmTB_R) (fun _ => h2TB_R) (fun _ => hmTB_R))
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    ⟨by simp [q0], by simp [q1]⟩ ⟨by simp [q1], by simp [q2]⟩
    ⟨by simp [q2], by simp [q3]⟩ ⟨by simp [q3], by simp [q4]⟩ ⟨by simp [q4], by simp [q5]⟩
    (L := 30) (by
      have hlen : |(q1 0).re - (q0 0).re| + |(q2 2).re - (q1 2).re| +
          |(q3 3).re - (q2 3).re| + |(q4 4).re - (q3 4).re| + |(q5 5).re - (q4 5).re| = 2 * TA6 + 4 * TB6 := by
        dsimp [q0, q1, q2, q3, q4, q5]
        simp only [sub_zero, abs_neg, abs_of_pos TA6_pos, abs_of_pos TB6_pos, abs_of_pos h2TB_pos]
        ring
      rw [hlen]; exact path_len_E2_le_30)
  have h2eq : ‖D1S q5 1 - D1S q0 1‖ = 2 * ‖E2 b‖ := by
    rw [show D1S q5 1 = -E2 b from hCI_E2 b hb, show D1S q0 1 = E2 b from (hE2_eq b hb).symm,
      show -E2 b - E2 b = -(2 : ℂ) * E2 b by ring, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  change Real.exp (-alphaWeight * |b.re|) * ‖D1S q5 1 - D1S q0 1‖ ≤ _ at hpath
  rw [h2eq] at hpath; linarith only [hpath]

private lemma n6_prop62_stepA_δB (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (hFB : ∀ d ∈ stripHalf, φB (d + (TB6 : ℂ)) - φB d = (TB6 : ℂ) - G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) d)
    (hD1_ax3 : ∀ d ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, d, 0, 0] 3 =
      (subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) d)
    {M_def : ℝ} (hMdef_nn : 0 ≤ M_def)
    (hD1_slab : ∀ k : Fin 6, ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ξ m‖ ≤ A6Const * M_def) :
    (∀ d ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
        ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 3 =
      -(subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) d) ∧
    (subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
      (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))).weightedNorm ≤ 36 * A6Const * C0OfN6 B M * ε * M_def := by
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let D1S := D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let δB := subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)) (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hs := lift6Of_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hD1_sol := (n6_D_sols B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  obtain ⟨hφ_ax_Sy, _, _⟩ := n6_phi_ax_vals B
  obtain ⟨_, _, _, hU1_trig3, _, _⟩ := n6_U1_trig_vals
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hgpA : ∀ n : ℤ, gA ((n : ℝ) * TA6 : ℂ) = gA 0 := fun n => by
    have h := admissible_int_periodic_n6 gA n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show ((n : ℝ) : ℂ) * (TA6 : ℂ) = (0 : ℂ) + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TA6; push_cast; ring]; exact h
  have hgpB : ∀ n : ℤ, gB ((Real.sqrt 3 : ℂ) * ((n : ℝ) * TB6 : ℂ)) = gB 0 := fun n => by
    have h := admissible_int_periodic_n6 gB n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show (Real.sqrt 3 : ℂ) * ((n : ℝ) * TB6 : ℂ) = 0 + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TB6; push_cast; field_simp [hs3_ne]; ring]; exact h
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hmTBs : -(TB6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTBs
  have h2TBs := real_mem_stripHalf_n6 (2 * TB6)
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTB_R : |(-(TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have h2TB_R : |(((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have hCI_B : ∀ d ∈ stripHalf, D1S ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 3 = -δB d := by
    intro d hd
    have hm := mem_stripD6 hmTAs h0s hTAs hd h2TBs hmTBs
    have hU : U1fun6 B gA gB ε ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 3 = (TB6 : ℂ) := by
      have h12 : eval6 gA gB ε ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 1 =
          eval6 gA gB ε ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 2 := by
        dsimp [eval6]; congr 2; exact (by simpa using hgpA 1 : gA (TA6 : ℂ) = gA 0).symm
      have h45 : eval6 gA gB ε ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 4 =
          eval6 gA gB ε ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 5 := by
        dsimp [eval6]; congr 2
        have h4 : gB ((Real.sqrt 3 : ℂ) * ((2 * TB6 : ℝ) : ℂ)) = gB 0 := by simpa using hgpB 2
        have h5 : gB ((Real.sqrt 3 : ℂ) * (-(TB6 : ℂ))) = gB 0 := by simpa using hgpB (-1)
        rw [h4, h5]
      have hφ := (hφ_ax_Sy _ (hEv_maps _ hm) h12 h45).2
      dsimp only [U1fun6]; rw [hφ, hU1_trig3]
    have hsh : (fun k => (![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![0, 0, 0, d + (TB6 : ℂ), 0, 0] := by ext k; fin_cases k <;> simp [τ16]
    have hax1 : S ![0, 0, 0, d, 0, 0] 3 = φB d := by
      have hv : (![0, 0, 0, d, 0, 0] : Fin 6 → ℂ) = Pi.single 3 d := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 d hd).2.2.2.1
    have hax2 : S ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3 = φB (d + (TB6 : ℂ)) := by
      have hv : (![0, 0, 0, d + (TB6 : ℂ), 0, 0] : Fin 6 → ℂ) = Pi.single 3 (d + (TB6 : ℂ)) := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_real_mem_stripHalf_n6 hd TB6)).2.2.2.1
    have hd_neg := sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hd) TB6
    have hGneg := (G6BOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 (-d - (TB6 : ℂ)) hd_neg
    have hodd1 := hsym.2.1 hoA hoB _ hm 3
    have hodd2 := hsym.2.1 hoA hoB _ (mem_stripD6 h0s h0s h0s hd h0s h0s) 3
    have hv1 : (fun k => -((![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] : Fin 6 → ℂ) k)) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), -d, -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> simp
    have hv2 : (fun k => -((![0, 0, 0, d, 0, 0] : Fin 6 → ℂ) k)) = ![0, 0, 0, -d, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hva : (![(TA6 : ℂ), 0, -(TA6 : ℂ), -d - (TB6 : ℂ) + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), -d, -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> simp
    have hvb : (![0, 0, 0, -d - (TB6 : ℂ) + (TB6 : ℂ), 0, 0] : Fin 6 → ℂ) = ![0, 0, 0, -d, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hva, hvb] at hGneg
    have hsym_eq := (G6BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 d hd
    have hfb := hFB d hd
    simp only [D1S, D1S6, hsh, hU, δB, subHInfty_apply _ _ hd]
    dsimp only [S] at hax1 hax2
    linear_combination hax2 - hax1 + hfb - hGneg - hodd1 + hodd2 - 2 * hsym_eq
  refine ⟨hCI_B, ?_⟩
  apply HInftyAlpha.weightedNorm_le δB; intro d hd
  let q0 : Fin 6 → ℂ := ![0, 0, 0, d, 0, 0]
  let q1 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, 0, d, 0, 0]
  let q2 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, 0, 0]
  let q3 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), 0]
  let q4 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)]
  have hpath := norm_sub_ts6_path4 hC0_pos.le hε0 (mul_nonneg A6Const_pos.le hMdef_nn) hD1_sol
    3 (hD1_slab 3) 0 2 4 5 (by decide) (by decide) (by decide) (by decide) q0 q1 q2 q3 q4
    (slabD6_mk h0s h0s h0s hd h0s h0s (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s h0s hd h0s h0s (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s hTAs hd h0s h0s (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s hTAs hd h2TBs h0s (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => h2TB_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s hTAs hd h2TBs hmTBs (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => h2TB_R) (fun _ => hmTB_R))
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    ⟨by simp [q0], by simp [q1]⟩ ⟨by simp [q1], by simp [q2]⟩
    ⟨by simp [q2], by simp [q3]⟩ ⟨by simp [q3], by simp [q4]⟩
    (L := 24) (by
      have hlen : |(q1 0).re - (q0 0).re| + |(q2 2).re - (q1 2).re| +
          |(q3 4).re - (q2 4).re| + |(q4 5).re - (q3 5).re| = 2 * TA6 + 3 * TB6 := by
        dsimp [q0, q1, q2, q3, q4]
        simp only [sub_zero, abs_neg, abs_of_pos TA6_pos, abs_of_pos TB6_pos, abs_of_pos h2TB_pos]
        ring
      rw [hlen]; exact path_len_B6_le_24)
  have h2eq : ‖D1S q4 3 - D1S q0 3‖ = 2 * ‖δB d‖ := by
    rw [show D1S q4 3 = -δB d from hCI_B d hd, show D1S q0 3 = δB d from hD1_ax3 d hd,
      show -δB d - δB d = -(2 : ℂ) * δB d by ring, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  change Real.exp (-alphaWeight * |d.re|) * ‖D1S q4 3 - D1S q0 3‖ ≤ _ at hpath
  rw [h2eq] at hpath; linarith only [hpath]

private lemma n6_prop62_stepB (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1)
    (φA φB : HInftyAlpha) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (δ5 : HInftyAlpha)
    (hD1_ax3 : ∀ d ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, d, 0, 0] 3 =
      (subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) d)
    (hδ5_eq : ∀ e ∈ stripHalf, δ5 e = D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, 0, e, 0] 4)
    (hCI_B : ∀ d ∈ stripHalf, D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
        ![-(TA6 : ℂ), 0, (TA6 : ℂ), d, ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)] 3 =
      -(subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
        (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))) d)
    {M_def : ℝ} (hMdef_nn : 0 ≤ M_def)
    (hδB_le : (subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
      (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))).weightedNorm ≤ 36 * A6Const * C0OfN6 B M * ε * M_def)
    (hD2_slab3 : ∀ ξ ∈ slabD 6 3 R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ 3).re|) * ‖D2S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ξ m‖ ≤ A6Const * M_def) :
    δ5.weightedNorm ≤ 288 * A6Const * C0OfN6 B M * ε * M_def := by
  let C0 := C0OfN6 B M
  let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let D1S := D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let D2S := D2S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let δB := subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)) (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hsym := lift6Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hD2_sol := (n6_D_sols B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2
  have hD2_conj_D1 := n6_prop62_D2_conj B hM gA gB hgA hgB hε0 hεM h33 φA φB hoB
  have hEv_maps : ∀ ζ ∈ stripD 6, eval6 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval6_mem_closed B gA gB hgA hgB hε0 hεM hζ
  obtain ⟨hφ_ax_Sy, hφ_ax_C1, _⟩ := n6_phi_ax_vals B
  obtain ⟨_, _, _, hU1_trig3, hU1_trig4, _⟩ := n6_U1_trig_vals
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hgpA : ∀ n : ℤ, gA ((n : ℝ) * TA6 : ℂ) = gA 0 := fun n => by
    have h := admissible_int_periodic_n6 gA n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show ((n : ℝ) : ℂ) * (TA6 : ℂ) = (0 : ℂ) + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TA6; push_cast; ring]; exact h
  have hgpB : ∀ n : ℤ, gB ((Real.sqrt 3 : ℂ) * ((n : ℝ) * TB6 : ℂ)) = gB 0 := fun n => by
    have h := admissible_int_periodic_n6 gB n (by simp [stripOne] : (0 : ℂ) ∈ stripOne)
    rw [show (Real.sqrt 3 : ℂ) * ((n : ℝ) * TB6 : ℂ) = 0 + ((n : ℝ) : ℂ) * (2 * Real.pi) by unfold TB6; push_cast; field_simp [hs3_ne]; ring]; exact h
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hmTBs : -(TB6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTBs
  have h2TBs := real_mem_stripHalf_n6 (2 * TB6)
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTB_R : |(-(TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have h2TB_pos : 0 < 2 * TB6 := mul_pos (by norm_num) TB6_pos
  have h2TB_R : |(((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by simp [abs_of_pos h2TB_pos, two_TB6_le_R6]
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  apply HInftyAlpha.weightedNorm_le δ5; intro e he
  have heTB := sub_real_mem_stripHalf_n6 he TB6
  let η : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, (TA6 : ℂ), e - (TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), -(TB6 : ℂ)]
  have hη_strip : η ∈ stripD 6 := mem_stripD6 hmTAs h0s hTAs heTB h2TBs hmTBs
  have hcocycle : δ5 e = D2S η 3 - D1S η 3 := by
    rw [hδ5_eq e he]
    have hU4 : U1fun6 B gA gB ε ![0, 0, 0, 0, e, 0] 4 = -((2 * TB6 : ℝ) : ℂ) := by
      have hφ := (hφ_ax_C1 _ (hEv_maps _ (mem_stripD6 h0s h0s h0s h0s he h0s)) (by simp [eval6]) (by simp [eval6])).2
      dsimp only [U1fun6]; rw [hφ, hU1_trig4]
    have hφ_η : B.φNF 3 (eval6 gA gB ε η) = (Real.pi / 2 : ℂ) := by
      have h12 : eval6 gA gB ε η 1 = eval6 gA gB ε η 2 := by
        dsimp [eval6, η]; congr 2; exact (by simpa using hgpA 1 : gA (TA6 : ℂ) = gA 0).symm
      have h45 : eval6 gA gB ε η 4 = eval6 gA gB ε η 5 := by
        dsimp [eval6, η]; congr 2
        have h4 : gB ((Real.sqrt 3 : ℂ) * ((2 * TB6 : ℝ) : ℂ)) = gB 0 := by simpa using hgpB 2
        have h5 : gB ((Real.sqrt 3 : ℂ) * (-(TB6 : ℂ))) = gB 0 := by simpa using hgpB (-1)
        rw [h4, h5]
      exact (hφ_ax_Sy _ (hEv_maps _ hη_strip) h12 h45).2
    have hU1_η : U1fun6 B gA gB ε η 3 = (TB6 : ℂ) := by dsimp only [U1fun6]; rw [hφ_η, hU1_trig3]
    have hU2_η : U2fun6 B gA gB ε η 3 = -(TB6 : ℂ) := by
      dsimp only [U2fun6]; rw [hφ_η, show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hC3_1 := hsym.2.2.1 ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)]
      (mem_stripD6 hTAs h0s hmTAs hTBs (sub_real_mem_stripHalf_n6 he (2 * TB6)) hTBs) 4
    have hC3_2 := hsym.2.2.1 ![0, 0, 0, 0, e, 0] (mem_stripD6 h0s h0s h0s h0s he h0s) 4
    have hη1 : (fun k => η k + (τ16 k : ℂ)) = ![0, 0, 0, e, 0, 0] := by ext k; fin_cases k <;> simp [η, τ16]
    have hη2 : (fun k => η k + (τ26 k : ℂ)) = ![0, -(TA6 : ℂ), (TA6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [η, τ26] <;> ring
    have hv1 : (fun k => (![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] : Fin 6 → ℂ) (permC3.symm k)) =
        ![0, -(TA6 : ℂ), (TA6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ), (TB6 : ℂ)] := by ext k; fin_cases k <;> rfl
    have hv2 : (fun k => (![0, 0, 0, 0, e, 0] : Fin 6 → ℂ) (permC3.symm k)) = ![0, 0, 0, e, 0, 0] := by ext k; fin_cases k <;> rfl
    have hsh4 : (fun k => (![0, 0, 0, 0, e, 0] : Fin 6 → ℂ) k + (τ16 k : ℂ)) =
        ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16, sub_eq_add_neg]
    have hC3_1' : S ![0, -(TA6 : ℂ), (TA6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ), (TB6 : ℂ)] 3 =
        S ![(TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), e - ((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 4 := by
      rw [← hv1]; exact hC3_1
    have hC3_2' : S ![0, 0, 0, e, 0, 0] 3 = S ![0, 0, 0, 0, e, 0] 4 := by
      rw [← hv2]; exact hC3_2
    have h2c : ((2 * TB6 : ℝ) : ℂ) = 2 * (TB6 : ℂ) := by push_cast; ring
    simp only [D1S, D2S, D1S6, D2S6, hsh4, hU4, hη1, hη2, hU1_η, hU2_η]
    dsimp only [S] at hC3_1' hC3_2'
    linear_combination -hC3_1' + hC3_2' + h2c
  let q0 : Fin 6 → ℂ := ![0, 0, 0, e - (TB6 : ℂ), 0, 0]
  let q1 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, 0, e - (TB6 : ℂ), 0, 0]
  let q2 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, (TA6 : ℂ), e - (TB6 : ℂ), 0, 0]
  let q3 : Fin 6 → ℂ := ![-(TA6 : ℂ), 0, (TA6 : ℂ), e - (TB6 : ℂ), ((2 * TB6 : ℝ) : ℂ), 0]
  have hpath := norm_sub_ts6_path4 hC0_pos.le hε0 (mul_nonneg A6Const_pos.le hMdef_nn) hD2_sol
    3 hD2_slab3 0 2 4 5 (by decide) (by decide) (by decide) (by decide) q0 q1 q2 q3 η
    (slabD6_mk h0s h0s h0s heTB h0s h0s (fun _ => h0_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s h0s heTB h0s h0s (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => h0_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s hTAs heTB h0s h0s (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s hTAs heTB h2TBs h0s (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => h2TB_R) (fun _ => h0_R))
    (slabD6_mk hmTAs h0s hTAs heTB h2TBs hmTBs (fun _ => hmTA_R) (fun _ => h0_R) (fun _ => hTA_R) (fun h => absurd rfl h) (fun _ => h2TB_R) (fun _ => hmTB_R))
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
    ⟨by simp [q0], by simp [q1]⟩ ⟨by simp [q1], by simp [q2]⟩
    ⟨by simp [q2], by simp [q3]⟩ ⟨by simp [q3], by simp [η]⟩
    (L := 24) (by
      have hlen : |(q1 0).re - (q0 0).re| + |(q2 2).re - (q1 2).re| +
          |(q3 4).re - (q2 4).re| + |(η 5).re - (q3 5).re| = 2 * TA6 + 3 * TB6 := by
        dsimp [q0, q1, q2, q3, η]
        simp only [sub_zero, abs_neg, abs_of_pos TA6_pos, abs_of_pos TB6_pos, abs_of_pos h2TB_pos]
        ring
      rw [hlen]; exact path_len_B6_le_24)
  have hD2_q0 : D2S q0 3 = -δB ((TB6 : ℂ) - e) := by
    have hc := hD2_conj_D1 q0 (mem_stripD6 h0s h0s h0s heTB h0s h0s) 3
    have hv : (fun k => (sSy6 (permSy6.symm k) : ℂ) * q0 (permSy6.symm k)) = ![0, 0, 0, (TB6 : ℂ) - e, 0, 0] := by
      ext k; fin_cases k <;> simp [q0, permSy6, sSy6]
    rw [hv] at hc
    have h3 := hD1_ax3 ((TB6 : ℂ) - e) (by
      have h := neg_mem_stripHalf_n6 heTB
      rwa [show -(e - (TB6 : ℂ)) = (TB6 : ℂ) - e by ring] at h)
    have hc' : -(D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) ![0, 0, 0, (TB6 : ℂ) - e, 0, 0] 3) = D2S q0 3 := by
      simpa [D2S, permSy6, sSy6] using hc
    rw [h3] at hc'; exact hc'.symm
  have hD1_η : D1S η 3 = -δB (e - (TB6 : ℂ)) := hCI_B (e - (TB6 : ℂ)) heTB
  have hsplit : δ5 e = (D2S η 3 - D2S q0 3) - δB ((TB6 : ℂ) - e) + δB (e - (TB6 : ℂ)) := by
    rw [hcocycle, hD2_q0, hD1_η]; ring
  rw [hsplit]
  have htri : ‖(D2S η 3 - D2S q0 3) - δB ((TB6 : ℂ) - e) + δB (e - (TB6 : ℂ))‖ ≤
      ‖D2S η 3 - D2S q0 3‖ + ‖δB ((TB6 : ℂ) - e)‖ + ‖δB (e - (TB6 : ℂ))‖ := by
    have h1 := norm_add_le ((D2S η 3 - D2S q0 3) - δB ((TB6 : ℂ) - e)) (δB (e - (TB6 : ℂ)))
    have h2 := norm_sub_le (D2S η 3 - D2S q0 3) (δB ((TB6 : ℂ) - e))
    linarith
  have hb_neg : Real.exp (-alphaWeight * |(e - (TB6 : ℂ)).re|) * ‖δB ((TB6 : ℂ) - e)‖ ≤ δB.weightedNorm := by
    have h := δB.exp_mul_norm_le_weightedNorm (by
      have := neg_mem_stripHalf_n6 heTB; rwa [show -(e - (TB6 : ℂ)) = (TB6 : ℂ) - e by ring] at this)
    have hre : |((TB6 : ℂ) - e).re| = |(e - (TB6 : ℂ)).re| := by
      rw [show (TB6 : ℂ) - e = -(e - (TB6 : ℂ)) by ring, Complex.neg_re, abs_neg]
    rwa [hre] at h
  have hb_pos : Real.exp (-alphaWeight * |(e - (TB6 : ℂ)).re|) * ‖δB (e - (TB6 : ℂ))‖ ≤ δB.weightedNorm :=
    δB.exp_mul_norm_le_weightedNorm heTB
  have hsh := exp_shift_sub_le_two TB6_pos exp_alpha_TB6_le_two e
  have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |(e - (TB6 : ℂ)).re|)).le
  change Real.exp (-alphaWeight * |(e - (TB6 : ℂ)).re|) * ‖D2S η 3 - D2S q0 3‖ ≤ _ at hpath
  have hcomb : Real.exp (-alphaWeight * |(e - (TB6 : ℂ)).re|) *
      ‖(D2S η 3 - D2S q0 3) - δB ((TB6 : ℂ) - e) + δB (e - (TB6 : ℂ))‖ ≤ 144 * A6Const * C0 * ε * M_def := by
    linarith only [hmul, hpath, hb_neg, hb_pos, hδB_le]
  have hmul2 := mul_le_mul_of_nonneg_right hsh
    (norm_nonneg ((D2S η 3 - D2S q0 3) - δB ((TB6 : ℂ) - e) + δB (e - (TB6 : ℂ))))
  linarith only [hmul2, hcomb]

private lemma n6_prop62_qp (B : Psi6BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h6048 : 6048 * A6Const * C0OfN6 B M * ε ≤ 1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2)
    (hfix : L6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) = (φA, φB)) :
    let S := lift6Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
    let φang : Fin 6 → (Fin 6 → ℂ) → ℂ := fun m ζ => B.φNF m (eval6 gA gB ε ζ)
    ∀ ξ ∈ stripD 6, ∀ i : Fin 6,
      S ![ξ 0 + (TA6 : ℂ), ξ 1, ξ 2 - (TA6 : ℂ), ξ 3 + (TB6 : ℂ), ξ 4 - 2 * (TB6 : ℂ), ξ 5 + (TB6 : ℂ)] i -
        S ξ i = (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) + (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ) ∧
      S ![ξ 0 + (TA6 : ℂ), ξ 1 - (TA6 : ℂ), ξ 2, ξ 3 - (TB6 : ℂ), ξ 4 - (TB6 : ℂ), ξ 5 + 2 * (TB6 : ℂ)] i -
        S ξ i = (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) + (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ) := by
  dsimp only
  let C0 := C0OfN6 B M
  let sys := mkSys6 B hM.le gA gB hgA hgB hε0 hεM
  let D1S := D1S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let D2S := D2S6 B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let δA := subHInfty (G6AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)) (G6AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  let δB := subHInfty (G6BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)) (G6BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  have hD1_sol := (n6_D_sols B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1
  have hD2_conj_D1 := n6_prop62_D2_conj B hM gA gB hgA hgB hε0 hεM h33 φA φB hoB
  obtain ⟨hFA, hFB, hD1_ax0, hD1_ax2, hD1_ax3, hD1_ax5, E2, δ5, hE2_eq, hE2_odd, hδ5_eq⟩ :=
    n6_prop62_axes B hM gA gB hgA hgB hε0 hεM φA φB hoA hoB h33 hfix
  have hδA_flip_mk : ∃ δAf : HInftyAlpha, (∀ c ∈ stripHalf, δAf c = -δA (-c)) ∧ δAf.weightedNorm ≤ δA.weightedNorm := by
    have hholo : DifferentiableOn ℂ (fun c => -δA (-c)) stripHalf := by
      intro c hc
      exact (δA.holo.differentiableAt (isOpen_stripHalf.mem_nhds (neg_mem_stripHalf_n6 hc)) |>.comp c
        differentiableAt_id.neg).neg.differentiableWithinAt
    have hreal : ∀ c ∈ stripHalf, starRingEnd ℂ (-δA (-starRingEnd ℂ c)) = -δA (-c) := fun c hc => by
      have h := δA.real_sym (-c) (neg_mem_stripHalf_n6 hc)
      simp only [map_neg] at h ⊢; rw [h]
    have hbd : ∀ c ∈ stripHalf, Real.exp (-alphaWeight * |c.re|) * ‖-δA (-c)‖ ≤ δA.weightedNorm := fun c hc => by
      have h := δA.exp_mul_norm_le_weightedNorm (neg_mem_stripHalf_n6 hc)
      simpa [norm_neg, Complex.neg_re, abs_neg] using h
    let F := mkHInftyAlpha (fun c => -δA (-c)) hholo hreal ⟨δA.weightedNorm, hbd⟩
    exact ⟨F, fun c hc => mkHInftyAlpha_apply hc,
      HInftyAlpha.weightedNorm_le F (fun c hc => by rw [mkHInftyAlpha_apply hc]; exact hbd c hc)⟩
  obtain ⟨δAf, hδAf_eq, hδAf_norm⟩ := hδA_flip_mk
  let M_def : ℝ := max (max δA.weightedNorm E2.weightedNorm) (max δB.weightedNorm δ5.weightedNorm)
  have hMdef_nn : 0 ≤ M_def := le_trans δA.weightedNorm_nonneg ((le_max_left _ _).trans (le_max_left _ _))
  have hD1_slab : ∀ k : Fin 6, ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖D1S ξ m‖ ≤ A6Const * M_def := by
    obtain ⟨D1', hD1'_sol, hD1'_ax, hD1'_bd⟩ :=
      (lemma_3_2_part2_global_volterra_lift_proved (d := 6) (by omega)
        C0 ε R6 hC0_pos.le hε0 ⟨by unfold R6; linarith [Real.pi_pos], by unfold R6; linarith [Real.pi_pos]⟩ h33 sys
        ![δA, E2, δAf, δB, δ5, δB]).1
    have hD1_eq : ∀ ξ ∈ stripD 6, D1S ξ = D1' ξ :=
      lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hD1_sol hD1'_sol (fun m z hz => by
        rw [hD1'_ax m z hz]; dsimp only [D1S]; fin_cases m <;> dsimp
        · have hv : (Pi.single 0 z : Fin 6 → ℂ) = ![z, 0, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax0 z hz]
        · have hv : (Pi.single 1 z : Fin 6 → ℂ) = ![0, z, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, ← hE2_eq z hz]
        · have hv : (Pi.single 2 z : Fin 6 → ℂ) = ![0, 0, z, 0, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax2 z hz, hδAf_eq z hz]
        · have hv : (Pi.single 3 z : Fin 6 → ℂ) = ![0, 0, 0, z, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax3 z hz]
        · have hv : (Pi.single 4 z : Fin 6 → ℂ) = ![0, 0, 0, 0, z, 0] := by ext k; fin_cases k <;> simp
          rw [hv, ← hδ5_eq z hz]
        · have hv : (Pi.single 5 z : Fin 6 → ℂ) = ![0, 0, 0, 0, 0, z] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax5 z hz])
    intro k ξ hξ m
    rw [congrFun (hD1_eq ξ hξ.1) m]
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin 6 => ((![δA, E2, δAf, δB, δ5, δB] : Fin 6 → HInftyAlpha) j).weightedNorm) ≤ M_def := by
      apply Finset.sup'_le; intro j _; fin_cases j <;> dsimp [M_def]
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact hδAf_norm.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
    exact (hD1'_bd k ξ hξ m).trans (mul_le_mul_of_nonneg_left hsup A6Const_pos.le)
  have hD2_slab3 : ∀ ξ ∈ slabD 6 3 R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ 3).re|) * ‖D2S ξ m‖ ≤ A6Const * M_def := by
    intro ξ hξ m
    let ξSy : Fin 6 → ℂ := fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)
    have hξSy_slab : ξSy ∈ slabD 6 3 R6 := by
      refine ⟨fun k => ?_, fun j hj => ?_⟩
      · fin_cases k <;> dsimp [ξSy, permSy6, sSy6]
        · simp only [one_mul]; exact hξ.1 0
        · simp only [one_mul]; exact hξ.1 2
        · simp only [one_mul]; exact hξ.1 1
        · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hξ.1 3)
        · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hξ.1 5)
        · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hξ.1 4)
      · fin_cases j <;> dsimp [ξSy, permSy6, sSy6]
        · simpa using hξ.2 0 (by decide)
        · simpa using hξ.2 2 (by decide)
        · simpa using hξ.2 1 (by decide)
        · exact absurd rfl hj
        · simpa [Complex.neg_re, abs_neg] using hξ.2 5 (by decide)
        · simpa [Complex.neg_re, abs_neg] using hξ.2 4 (by decide)
    dsimp only [D2S]
    rw [← hD2_conj_D1 ξ hξ.1 m, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsabs : |sSy6 m| = 1 := by fin_cases m <;> simp [sSy6]
    rw [hsabs, one_mul]
    have hre : |(ξSy 3).re| = |(ξ 3).re| := by simp [ξSy, permSy6, sSy6]
    rw [← hre]
    exact hD1_slab 3 ξSy hξSy_slab (permSy6 m)
  have hδA_le :=
    n6_prop62_stepA_δA B hM gA gB hgA hgB hε0 hεM φA φB hoA hoB h33 hFA hD1_ax0 hMdef_nn hD1_slab
  have hE2_le :=
    n6_prop62_stepA_E2 B hM gA gB hgA hgB hε0 hεM φA φB hoA hoB h33 E2 hE2_eq hE2_odd hMdef_nn hD1_slab
  obtain ⟨hCI_B, hδB_le⟩ :=
    n6_prop62_stepA_δB B hM gA gB hgA hgB hε0 hεM φA φB hoA hoB h33 hFB hD1_ax3 hMdef_nn hD1_slab
  have hδ5_le :=
    n6_prop62_stepB B hM gA gB hgA hgB hε0 hεM φA φB hoB h33 δ5 hD1_ax3 hδ5_eq hCI_B hMdef_nn hδB_le hD2_slab3
  have hMdef_zero : M_def = 0 := by
    have hce : 0 ≤ A6Const * C0 * ε * M_def := by have := A6Const_pos; positivity
    have hmax : M_def ≤ 288 * A6Const * C0 * ε * M_def := by
      apply max_le
      · exact max_le (by linarith only [hδA_le, hce]) (by linarith only [hE2_le, hce])
      · exact max_le (by linarith only [hδB_le, hce]) hδ5_le
    have h288 : 288 * A6Const * C0 * ε ≤ 1 / 2 := by
      have hprod : 0 ≤ A6Const * C0 * ε := by have := A6Const_pos; positivity
      nlinarith only [h6048, hprod]
    nlinarith only [hmax, h288, hMdef_nn]
  have hzero_of_le : ∀ F : HInftyAlpha, F.weightedNorm ≤ M_def → ∀ z ∈ stripHalf, F z = 0 := by
    intro F hF z hz
    have h1 := (F.exp_mul_norm_le_weightedNorm hz).trans (hF.trans hMdef_zero.le)
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (norm_nonneg _))
  have hδA_z := hzero_of_le δA ((le_max_left _ _).trans (le_max_left _ _))
  have hE2_z := hzero_of_le E2 ((le_max_right _ _).trans (le_max_left _ _))
  have hδB_z := hzero_of_le δB ((le_max_left _ _).trans (le_max_right _ _))
  have hδ5_z := hzero_of_le δ5 ((le_max_right _ _).trans (le_max_right _ _))
  have hD1_zero : ∀ ζ ∈ stripD 6, D1S ζ = 0 :=
    lift6Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hD1_sol (isTSSolution_zero sys) (fun m z hz => by
      dsimp only [D1S]; fin_cases m <;> dsimp
      · have hv : (Pi.single 0 z : Fin 6 → ℂ) = ![z, 0, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax0 z hz, hδA_z z hz]
      · have hv : (Pi.single 1 z : Fin 6 → ℂ) = ![0, z, 0, 0, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, ← hE2_eq z hz, hE2_z z hz]
      · have hv : (Pi.single 2 z : Fin 6 → ℂ) = ![0, 0, z, 0, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax2 z hz, hδA_z (-z) (neg_mem_stripHalf_n6 hz), neg_zero]
      · have hv : (Pi.single 3 z : Fin 6 → ℂ) = ![0, 0, 0, z, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax3 z hz, hδB_z z hz]
      · have hv : (Pi.single 4 z : Fin 6 → ℂ) = ![0, 0, 0, 0, z, 0] := by ext k; fin_cases k <;> simp
        rw [hv, ← hδ5_eq z hz, hδ5_z z hz]
      · have hv : (Pi.single 5 z : Fin 6 → ℂ) = ![0, 0, 0, 0, 0, z] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax5 z hz, hδB_z z hz])
  intro ξ hξ i
  constructor
  · have h1 := congrFun (hD1_zero ξ hξ) i
    have hv : (fun k => ξ k + (τ16 k : ℂ)) =
        ![ξ 0 + (TA6 : ℂ), ξ 1, ξ 2 - (TA6 : ℂ), ξ 3 + (TB6 : ℂ), ξ 4 - 2 * (TB6 : ℂ), ξ 5 + (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ16, sub_eq_add_neg]
    simp only [D1S, D1S6, hv, U1fun6, Pi.zero_apply] at h1
    simpa [GammaHex, TA6, TB6] using sub_eq_zero.mp h1
  · let ξSy : Fin 6 → ℂ := fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)
    have hξSy : ξSy ∈ stripD 6 := fun k => by
      fin_cases k <;> dsimp [ξSy, permSy6, sSy6]
      · simp only [one_mul]; exact hξ 0
      · simp only [one_mul]; exact hξ 2
      · simp only [one_mul]; exact hξ 1
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hξ 3)
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hξ 5)
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf_n6 (hξ 4)
    have h2 : D2S ξ i = 0 := by
      dsimp only [D2S]
      rw [← hD2_conj_D1 ξ hξ i]
      change (sSy6 i : ℂ) * D1S ξSy (permSy6 i) = 0
      rw [congrFun (hD1_zero ξSy hξSy) (permSy6 i), Pi.zero_apply, mul_zero]
    have hv : (fun k => ξ k + (τ26 k : ℂ)) =
        ![ξ 0 + (TA6 : ℂ), ξ 1 - (TA6 : ℂ), ξ 2, ξ 3 - (TB6 : ℂ), ξ 4 - (TB6 : ℂ), ξ 5 + 2 * (TB6 : ℂ)] := by
      ext k; fin_cases k <;> simp [τ26, sub_eq_add_neg]
    simp only [D2S, D2S6, hv, U2fun6] at h2
    simpa [GammaHex, TA6, TB6] using sub_eq_zero.mp h2

/-! ### 6. Uniform `(gA, gB)`-Lipschitz stability & final `n = 6` theorems -/

private lemma complex_trig_lip_stripOne_n6 {w₁ w₂ : ℂ} (h1 : |w₁.im| ≤ 1) (h2 : |w₂.im| ≤ 1) :
    ‖Complex.cos w₁ - Complex.cos w₂‖ ≤ 2 * Real.exp 1 * ‖w₁ - w₂‖ ∧
    ‖Complex.sin w₁ - Complex.sin w₂‖ ≤ 2 * Real.exp 1 * ‖w₁ - w₂‖ := by
  have hexp_bd : ∀ z : ℂ, |z.im| ≤ 1 → ‖Complex.sin z‖ ≤ Real.exp 1 ∧ ‖Complex.cos z‖ ≤ Real.exp 1 := by
    intro z hz
    have he1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).1])
    have he2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub, neg_neg]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).2])
    constructor
    · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have := (norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))).trans (add_le_add he2 he1)
      linarith
    · rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have := (norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))).trans (add_le_add he1 he2)
      linarith
  have hconv : Convex ℝ {z : ℂ | |z.im| ≤ 1} := by
    intro x hx y hy a b ha hb hab
    show |(a • x + b • y).im| ≤ 1
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have h1' := abs_add_le (a * x.im) (b * y.im)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1'
    have hx' : |x.im| ≤ 1 := hx
    have hy' : |y.im| ≤ 1 := hy
    nlinarith [hx', hy']
  constructor
  · have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.cos) (s := {z : ℂ | |z.im| ≤ 1})
      (C := Real.exp 1) (fun z _ => Complex.differentiable_cos z)
      (fun z hz => by rw [Complex.deriv_cos, norm_neg]; exact (hexp_bd z hz).1) hconv h2 h1
    nlinarith [Real.exp_pos 1, norm_nonneg (w₁ - w₂)]
  · have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Complex.sin) (s := {z : ℂ | |z.im| ≤ 1})
      (C := Real.exp 1) (fun z _ => Complex.differentiable_sin z)
      (fun z hz => by rw [Complex.deriv_sin]; exact (hexp_bd z hz).2) hconv h2 h1
    nlinarith [Real.exp_pos 1, norm_nonneg (w₁ - w₂)]

private lemma n6_lipschitz_props (B : Psi6BaseData) {M : ℝ} (hM : 0 < M) :
    let C0 := C0OfN6 B M
    let ε0 := min (B.δ1 / M) (1 / (6048 * A6Const * C0))
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ∀ (gA₁ gB₁ gA₂ gB₂ : AdmissibleProfile)
        (hgA₁ : ∀ z ∈ stripOne, ‖gA₁ z‖ ≤ M) (hgB₁ : ∀ z ∈ stripOne, ‖gB₁ z‖ ≤ M)
        (hgA₂ : ∀ z ∈ stripOne, ‖gA₂ z‖ ≤ M) (hgB₂ : ∀ z ∈ stripOne, ‖gB₂ z‖ ≤ M)
        {ε : ℝ} (hε : ε ∈ Set.Ioc 0 ε0)
        {Δg : ℝ} (_hΔg : 0 ≤ Δg)
        (_hdiffA : ∀ z ∈ stripOne, ‖gA₁ z - gA₂ z‖ ≤ Δg)
        (_hdiffB : ∀ z ∈ stripOne, ‖gB₁ z - gB₂ z‖ ≤ Δg),
        have hεM : ε * M ≤ B.δ1 := by
          have h1 : ε ≤ B.δ1 / M := hε.2.trans (min_le_left _ _)
          exact (le_div_iff₀ hM).mp h1
        have h6048 : 6048 * A6Const * C0 * ε ≤ 1 := by
          have hC0 : 0 < C0 := C0OfN6_pos B hM.le
          have hA6 : 0 < A6Const := A6Const_pos
          have h1 : ε ≤ 1 / (6048 * A6Const * C0) := hε.2.trans (min_le_right _ _)
          have h2 := (le_div_iff₀ (by positivity : 0 < 6048 * A6Const * C0)).mp h1
          linarith only [h2]
        have h33 : 33 * C0 * ε ≤ 1 / 2 := by
          have hC0 : 0 < C0 := C0OfN6_pos B hM.le
          have hA6 := A6Const_ge_32
          have hprod : 0 ≤ C0 * ε := mul_nonneg hC0.le hε.1.le
          nlinarith only [h6048, hA6, hprod]
        let sys₁ := mkSys6 B hM.le gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM
        let sys₂ := mkSys6 B hM.le gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM
        (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
          ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_lip * ε * Δg ∧
          ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_lip * ε * Δg) ∧
        (∀ p1 p2 : HInftyAlpha × HInftyAlpha,
          IsOddOnStrip p1.1 → IsOddOnStrip p1.2 → IsOddOnStrip p2.1 → IsOddOnStrip p2.2 →
          L6Of B hM gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM h33 p1 = p1 →
          L6Of B hM gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM h33 p2 = p2 →
          max (weightedDiffNorm p2.1 phi0HInfty) (weightedDiffNorm p2.2 phi0HInfty) ≤
            6048 * A6Const * C0 * ε * phi0HInfty.weightedNorm →
          max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) ≤ K_lip * ε * Δg) := by
  let C0 := C0OfN6 B M
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  let ε0 := min (B.δ1 / M) (1 / (6048 * A6Const * C0))
  have hε0_pos : 0 < ε0 := lt_min (div_pos B.hδ1_pos hM) (by have := A6Const_pos; positivity)
  have hA6_pos : 0 < A6Const := A6Const_pos
  have hMφ_nn := B.hMφ_der_nonneg
  have hKφ_nn := B.hKφ_nonneg
  have hKφd_nn := B.hKφ_der_nonneg
  let K_c : ℝ := 2 * Real.exp 1 * (2 * B.Kφ)
  let K_Γ : ℝ := 4 * (18 * B.Mφ_der + B.Kφ_der * (18 * M * ε0)) +
    16 * (B.Mφ_der * (18 * M * ε0)) * K_c
  let M_phi_bd : ℝ := 2 * phi0HInfty.weightedNorm
  let M_S2 : ℝ := A6Const * M_phi_bd
  let K_G : ℝ := 2 * (2 * (5 * (R6 + 1 / 2) + 11) * (3 * K_Γ + C0 * ε0 * K_c) * M_S2)
  let K_lip : ℝ := max (max K_Γ K_c) (36 * K_G)
  have hKc_nn : 0 ≤ K_c := by positivity
  have hKΓ_nn : 0 ≤ K_Γ := by positivity
  have hKG_nn : 0 ≤ K_G := by have := phi0HInfty.weightedNorm_nonneg; have := R6_pos; positivity
  have hKlip_nn : 0 ≤ K_lip := le_trans hKΓ_nn ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨K_lip, hKlip_nn, fun gA₁ gB₁ gA₂ gB₂ hgA₁ hgB₁ hgA₂ hgB₂ ε hε Δg hΔg hdiffA hdiffB => ?_⟩
  have hεnn : 0 ≤ ε := hε.1.le
  have hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h6048 : 6048 * A6Const * C0 * ε ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 6048 * A6Const * C0)).mp (hε.2.trans (min_le_right _ _))
    linarith only [h1]
  have h33 : 33 * C0 * ε ≤ 1 / 2 := by
    have hA6 := A6Const_ge_32
    have hprod : 0 ≤ C0 * ε := mul_nonneg hC0_pos.le hεnn
    nlinarith only [h6048, hA6, hprod]
  let sys₁ := mkSys6 B hM.le gA₁ gB₁ hgA₁ hgB₁ hεnn hεM
  let sys₂ := mkSys6 B hM.le gA₂ gB₂ hgA₂ hgB₂ hεnn hεM
  have hscA₁ := admissible_scaled_bounds gA₁ hM.le hgA₁ (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hscB₁ := admissible_scaled_bounds gB₁ hM.le hgB₁ (s := Real.sqrt 3) (r := 1 / 10)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt3_half_add_tenth_lt_one
  have hΔ_ev : ∀ ξ ∈ stripD 6, ‖eval6 gA₁ gB₁ ε ξ - eval6 gA₂ gB₂ ε ξ‖ ≤ ε * Δg := by
    intro ξ hξ
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hεnn hΔg)]
    intro m; by_cases hm : (m : ℕ) < 3
    · have hm1 : ξ m ∈ stripOne := lt_trans (hξ m) (by norm_num)
      simp only [Pi.sub_apply, eval6, ite_eq_left_iff.mpr (fun h => absurd hm h)]
      rw [show (1 + (ε : ℂ) * gA₁ (ξ m)) - (1 + (ε : ℂ) * gA₂ (ξ m)) = (ε : ℂ) * (gA₁ (ξ m) - gA₂ (ξ m)) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      exact mul_le_mul_of_nonneg_left (hdiffA _ hm1) hεnn
    · have hm1 : (Real.sqrt 3 : ℂ) * ξ m ∈ stripOne := hscB₁.1 (ξ m) (hξ m)
      simp only [Pi.sub_apply, eval6, ite_eq_right_iff.mpr (fun h => absurd h hm)]
      rw [show (1 + (ε : ℂ) * gB₁ ((Real.sqrt 3 : ℂ) * ξ m)) - (1 + (ε : ℂ) * gB₂ ((Real.sqrt 3 : ℂ) * ξ m)) =
          (ε : ℂ) * (gB₁ ((Real.sqrt 3 : ℂ) * ξ m) - gB₂ ((Real.sqrt 3 : ℂ) * ξ m)) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      exact mul_le_mul_of_nonneg_left (hdiffB _ hm1) hεnn
  have hΔ_cd : ∀ j : Fin 6, ∀ z ∈ stripHalf,
      ‖eval6CoordDeriv gA₁ gB₁ ε j z - eval6CoordDeriv gA₂ gB₂ ε j z‖ ≤ 18 * ε * Δg := by
    intro j z hz
    by_cases hj : (j : ℕ) < 3
    · simp only [eval6CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h)]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      have hd := (holo_stripOne_diff_scaled_deriv_bound gA₁.holo gA₂.holo hΔg hdiffA
        (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)).2 z hz
      simp only [Complex.ofReal_one, one_mul] at hd
      have hd' : ‖deriv gA₁ z - deriv gA₂ z‖ ≤ 18 * Δg := by linarith only [hd, hΔg]
      calc ε * ‖deriv gA₁ z - deriv gA₂ z‖ ≤ ε * (18 * Δg) := mul_le_mul_of_nonneg_left hd' hεnn
        _ = 18 * ε * Δg := by ring
    · simp only [eval6CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj)]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      have hd := (holo_stripOne_diff_scaled_deriv_bound gB₁.holo gB₂.holo hΔg hdiffB
        (s := Real.sqrt 3) (r := 1 / 10) (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
        sqrt3_half_add_tenth_lt_one).2 z hz
      have hs3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hd' : ‖deriv (fun w => gB₁ ((Real.sqrt 3 : ℂ) * w)) z - deriv (fun w => gB₂ ((Real.sqrt 3 : ℂ) * w)) z‖ ≤ 18 * Δg := by
        nlinarith only [hd, hs3, hΔg]
      calc ε * _ ≤ ε * (18 * Δg) := mul_le_mul_of_nonneg_left hd' hεnn
        _ = 18 * ε * Δg := by ring
  have hΔ_coeffs : ∀ i j : Fin 6, i ≠ j → ∀ ξ ∈ stripD 6,
      ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_Γ * ε * Δg ∧
      ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_c * ε * Δg := by
    intro i j hij ξ hξ
    have hE1 := eval6_mem_closed B gA₁ gB₁ hgA₁ hgB₁ hεnn hεM hξ
    have hE2 := eval6_mem_closed B gA₂ gB₂ hgA₂ hgB₂ hεnn hεM hξ
    have hE1o := closedComplexPolydisk_subset_open B.hδ1_lt hE1
    have hE2o := closedComplexPolydisk_subset_open B.hδ1_lt hE2
    have hEv_d := hΔ_ev ξ hξ
    let w1 := B.φNF j (eval6 gA₁ gB₁ ε ξ) - B.φNF i (eval6 gA₁ gB₁ ε ξ)
    let w2 := B.φNF j (eval6 gA₂ gB₂ ε ξ) - B.φNF i (eval6 gA₂ gB₂ ε ξ)
    have him_bd : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        |(B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ)).im| ≤ 1 := by
      intro gA gB hA hB
      have hEm := eval6_mem_closed B gA gB hA hB hεnn hεM hξ
      have h1 := Complex.abs_im_le_norm (B.φNF j (eval6 gA gB ε ξ) - (phi0Base6 j : ℂ))
      have h2 := Complex.abs_im_le_norm (B.φNF i (eval6 gA gB ε ξ) - (phi0Base6 i : ℂ))
      have hc1 := B.φ_close j _ hEm
      have hc2 := B.φ_close i _ hEm
      have hpi := Real.pi_lt_four
      have heq : (B.φNF j (eval6 gA gB ε ξ) - B.φNF i (eval6 gA gB ε ξ)).im =
          (B.φNF j (eval6 gA gB ε ξ) - (phi0Base6 j : ℂ)).im - (B.φNF i (eval6 gA gB ε ξ) - (phi0Base6 i : ℂ)).im := by simp
      have hsub := abs_sub_le (B.φNF j (eval6 gA gB ε ξ) - (phi0Base6 j : ℂ)).im 0
        (B.φNF i (eval6 gA gB ε ξ) - (phi0Base6 i : ℂ)).im
      simp only [sub_zero, zero_sub, abs_neg] at hsub
      rw [heq]; linarith only [hsub, h1, h2, hc1, hc2, hpi]
    have hw_diff : ‖w1 - w2‖ ≤ 2 * B.Kφ * (ε * Δg) := by
      have hsp : w1 - w2 = (B.φNF j (eval6 gA₁ gB₁ ε ξ) - B.φNF j (eval6 gA₂ gB₂ ε ξ)) -
          (B.φNF i (eval6 gA₁ gB₁ ε ξ) - B.φNF i (eval6 gA₂ gB₂ ε ξ)) := by simp only [w1, w2]; ring
      rw [hsp]
      have h1 := (B.φ_lip j _ hE1 _ hE2).trans (mul_le_mul_of_nonneg_left hEv_d hKφ_nn)
      have h2 := (B.φ_lip i _ hE1 _ hE2).trans (mul_le_mul_of_nonneg_left hEv_d hKφ_nn)
      have ht := norm_sub_le (B.φNF j (eval6 gA₁ gB₁ ε ξ) - B.φNF j (eval6 gA₂ gB₂ ε ξ))
        (B.φNF i (eval6 gA₁ gB₁ ε ξ) - B.φNF i (eval6 gA₂ gB₂ ε ξ))
      linarith only [ht, h1, h2]
    have htrig := complex_trig_lip_stripOne_n6 (him_bd gA₁ gB₁ hgA₁ hgB₁) (him_bd gA₂ gB₂ hgA₂ hgB₂)
    have hc_diff : ‖Complex.cos w1 - Complex.cos w2‖ ≤ K_c * ε * Δg := by
      calc _ ≤ 2 * Real.exp 1 * ‖w1 - w2‖ := htrig.1
        _ ≤ 2 * Real.exp 1 * (2 * B.Kφ * (ε * Δg)) := mul_le_mul_of_nonneg_left hw_diff (by positivity)
        _ = K_c * ε * Δg := by simp only [K_c]; ring
    have hs_diff : ‖Complex.sin w1 - Complex.sin w2‖ ≤ K_c * ε * Δg := by
      calc _ ≤ 2 * Real.exp 1 * ‖w1 - w2‖ := htrig.2
        _ ≤ 2 * Real.exp 1 * (2 * B.Kφ * (ε * Δg)) := mul_le_mul_of_nonneg_left hw_diff (by positivity)
        _ = K_c * ε * Δg := by simp only [K_c]; ring
    refine ⟨?_, hc_diff⟩
    let a1 := fderiv ℂ (fun η => B.φNF i (eval6 gA₁ gB₁ ε η)) ξ (Pi.single j 1)
    let a2 := fderiv ℂ (fun η => B.φNF i (eval6 gA₂ gB₂ ε η)) ξ (Pi.single j 1)
    have ha1_eq : a1 = fderiv ℂ (B.φNF i) (eval6 gA₁ gB₁ ε ξ) (Pi.single j 1) * eval6CoordDeriv gA₁ gB₁ ε j (ξ j) :=
      fderiv_comp_eval6 (B.φ_holo i) gA₁ gB₁ ε hξ hE1o j
    have ha2_eq : a2 = fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1) * eval6CoordDeriv gA₂ gB₂ ε j (ξ j) :=
      fderiv_comp_eval6 (B.φ_holo i) gA₂ gB₂ ε hξ hE2o j
    have hcd1_le : ‖eval6CoordDeriv gA₁ gB₁ ε j (ξ j)‖ ≤ 18 * M * ε0 := by
      by_cases hj : (j : ℕ) < 3
      · simp only [eval6CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have h2 := hscA₁.2.2.2 (ξ j) (hξ j); simp only [Complex.ofReal_one, one_mul] at h2
        have h2' : ‖deriv gA₁ (ξ j)‖ ≤ 18 * M := by linarith only [h2, hM]
        nlinarith only [h2', hεnn, hε.2, hM, norm_nonneg (deriv gA₁ (ξ j))]
      · simp only [eval6CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have h2 := hscB₁.2.2.2 (ξ j) (hξ j)
        have hs3 : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h2' : ‖deriv (fun w => gB₁ ((Real.sqrt 3 : ℂ) * w)) (ξ j)‖ ≤ 18 * M := by nlinarith only [h2, hs3, hM]
        nlinarith only [h2', hεnn, hε.2, hM, norm_nonneg (deriv (fun w => gB₁ ((Real.sqrt 3 : ℂ) * w)) (ξ j))]
    have ha1_le : ‖a1‖ ≤ B.Mφ_der * (18 * M * ε0) := by
      rw [ha1_eq, norm_mul]
      exact mul_le_mul (B.φ_der_bound i j _ hE1) hcd1_le (norm_nonneg _) hMφ_nn
    have ha_diff : ‖a1 - a2‖ ≤ (18 * B.Mφ_der + B.Kφ_der * (18 * M * ε0)) * (ε * Δg) := by
      rw [ha1_eq, ha2_eq]
      have hsp : fderiv ℂ (B.φNF i) (eval6 gA₁ gB₁ ε ξ) (Pi.single j 1) * eval6CoordDeriv gA₁ gB₁ ε j (ξ j) -
          fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1) * eval6CoordDeriv gA₂ gB₂ ε j (ξ j) =
          (fderiv ℂ (B.φNF i) (eval6 gA₁ gB₁ ε ξ) (Pi.single j 1) - fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1)) *
            eval6CoordDeriv gA₁ gB₁ ε j (ξ j) +
          fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1) *
            (eval6CoordDeriv gA₁ gB₁ ε j (ξ j) - eval6CoordDeriv gA₂ gB₂ ε j (ξ j)) := by ring
      rw [hsp]
      have ht1 : ‖(fderiv ℂ (B.φNF i) (eval6 gA₁ gB₁ ε ξ) (Pi.single j 1) -
          fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1)) * eval6CoordDeriv gA₁ gB₁ ε j (ξ j)‖ ≤
          (B.Kφ_der * (ε * Δg)) * (18 * M * ε0) := by
        rw [norm_mul]
        exact mul_le_mul ((B.φ_der_lip i j _ hE1 _ hE2).trans (mul_le_mul_of_nonneg_left hEv_d hKφd_nn))
          hcd1_le (norm_nonneg _) (by positivity)
      have ht2 : ‖fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1) *
          (eval6CoordDeriv gA₁ gB₁ ε j (ξ j) - eval6CoordDeriv gA₂ gB₂ ε j (ξ j))‖ ≤
          B.Mφ_der * (18 * ε * Δg) := by
        rw [norm_mul]
        exact mul_le_mul (B.φ_der_bound i j _ hE2) (hΔ_cd j (ξ j) (hξ j)) (norm_nonneg _) hMφ_nn
      have hadd := norm_add_le
        ((fderiv ℂ (B.φNF i) (eval6 gA₁ gB₁ ε ξ) (Pi.single j 1) - fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1)) *
          eval6CoordDeriv gA₁ gB₁ ε j (ξ j))
        (fderiv ℂ (B.φNF i) (eval6 gA₂ gB₂ ε ξ) (Pi.single j 1) *
          (eval6CoordDeriv gA₁ gB₁ ε j (ξ j) - eval6CoordDeriv gA₂ gB₂ ε j (ξ j)))
      linarith only [hadd, ht1, ht2]
    have hb1 : (1 / 4 : ℝ) ≤ ‖Complex.sin w1‖ := B.sin_lower i j hij _ hE1
    have hb2 : (1 / 4 : ℝ) ≤ ‖Complex.sin w2‖ := B.sin_lower i j hij _ hE2
    have hnz1 : Complex.sin w1 ≠ 0 := fun h => by rw [h, norm_zero] at hb1; linarith
    have hnz2 : Complex.sin w2 ≠ 0 := fun h => by rw [h, norm_zero] at hb2; linarith
    change ‖a1 / Complex.sin w1 - a2 / Complex.sin w2‖ ≤ K_Γ * ε * Δg
    have hdiv_sp : a1 / Complex.sin w1 - a2 / Complex.sin w2 =
        (a1 - a2) / Complex.sin w2 + a1 * (Complex.sin w2 - Complex.sin w1) / (Complex.sin w1 * Complex.sin w2) := by
      field_simp [hnz1, hnz2]; ring
    rw [hdiv_sp]
    have hq1 : ‖(a1 - a2) / Complex.sin w2‖ ≤ 4 * ((18 * B.Mφ_der + B.Kφ_der * (18 * M * ε0)) * (ε * Δg)) := by
      rw [norm_div]
      calc ‖a1 - a2‖ / ‖Complex.sin w2‖
          ≤ ((18 * B.Mφ_der + B.Kφ_der * (18 * M * ε0)) * (ε * Δg)) / (1 / 4 : ℝ) := by gcongr
        _ = 4 * ((18 * B.Mφ_der + B.Kφ_der * (18 * M * ε0)) * (ε * Δg)) := by ring
    have hq2 : ‖a1 * (Complex.sin w2 - Complex.sin w1) / (Complex.sin w1 * Complex.sin w2)‖ ≤
        16 * (B.Mφ_der * (18 * M * ε0)) * (K_c * ε * Δg) := by
      rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
      have hnum : ‖a1‖ * ‖Complex.sin w1 - Complex.sin w2‖ ≤ (B.Mφ_der * (18 * M * ε0)) * (K_c * ε * Δg) :=
        mul_le_mul ha1_le hs_diff (norm_nonneg _) (by positivity)
      have hden : (1 / 16 : ℝ) ≤ ‖Complex.sin w1‖ * ‖Complex.sin w2‖ := by nlinarith only [hb1, hb2]
      calc (‖a1‖ * ‖Complex.sin w1 - Complex.sin w2‖) / (‖Complex.sin w1‖ * ‖Complex.sin w2‖)
          ≤ ((B.Mφ_der * (18 * M * ε0)) * (K_c * ε * Δg)) / (1 / 16 : ℝ) := by gcongr
        _ = 16 * (B.Mφ_der * (18 * M * ε0)) * (K_c * ε * Δg) := by ring
    have htri := norm_add_le ((a1 - a2) / Complex.sin w2)
      (a1 * (Complex.sin w2 - Complex.sin w1) / (Complex.sin w1 * Complex.sin w2))
    have hKeq : K_Γ * ε * Δg = 4 * ((18 * B.Mφ_der + B.Kφ_der * (18 * M * ε0)) * (ε * Δg)) +
        16 * (B.Mφ_der * (18 * M * ε0)) * (K_c * ε * Δg) := by simp only [K_Γ]; ring
    linarith only [htri, hq1, hq2, hKeq]
  refine ⟨fun i j hij ξ hξ => ⟨(hΔ_coeffs i j hij ξ hξ).1.trans (by
      have hle : K_Γ ≤ K_lip := (le_max_left _ _).trans (le_max_left _ _)
      have hnn : 0 ≤ ε * Δg := mul_nonneg hεnn hΔg
      nlinarith only [hle, hnn]),
    (hΔ_coeffs i j hij ξ hξ).2.trans (by
      have hle : K_c ≤ K_lip := (le_max_right _ _).trans (le_max_left _ _)
      have hnn : 0 ≤ ε * Δg := mul_nonneg hεnn hΔg
      nlinarith only [hle, hnn])⟩, ?_⟩
  intro p1 p2 ho1A ho1B ho2A ho2B hfix1 hfix2 hdist2
  have hp2_bd : max p2.1.weightedNorm p2.2.weightedNorm ≤ M_phi_bd := by
    have htri : ∀ F : HInftyAlpha, F.weightedNorm ≤ phi0HInfty.weightedNorm + weightedDiffNorm F phi0HInfty := by
      intro F; apply HInftyAlpha.weightedNorm_le F; intro z hz
      have h1 := phi0HInfty.exp_mul_norm_le_weightedNorm hz
      have h2 := exp_mul_norm_sub_le_weightedDiffNorm F phi0HInfty hz
      have h3 : ‖F z‖ ≤ ‖phi0HInfty z‖ + ‖F z - phi0HInfty z‖ := by
        simpa [add_sub_cancel] using norm_add_le (phi0HInfty z) (F z - phi0HInfty z)
      have hm := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-alphaWeight * |z.re|)).le
      linarith only [hm, h1, h2]
    have hmul : 6048 * A6Const * C0 * ε * phi0HInfty.weightedNorm ≤ phi0HInfty.weightedNorm := by
      nlinarith only [h6048, phi0HInfty.weightedNorm_nonneg]
    have hA : p2.1.weightedNorm ≤ M_phi_bd := by
      have := (le_max_left (weightedDiffNorm p2.1 phi0HInfty) (weightedDiffNorm p2.2 phi0HInfty)).trans hdist2
      simp only [M_phi_bd]; linarith only [htri p2.1, this, hmul]
    have hB : p2.2.weightedNorm ≤ M_phi_bd := by
      have := (le_max_right (weightedDiffNorm p2.1 phi0HInfty) (weightedDiffNorm p2.2 phi0HInfty)).trans hdist2
      simp only [M_phi_bd]; linarith only [htri p2.2, this, hmul]
    exact max_le hA hB
  have hs1_p2 := lift6Of_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2
  have hs2_p2 := lift6Of_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2
  have hsmall_pert : 3 * C0 * ε * (((6 : ℝ) - 1) * (R6 + 1 / 2) + 11) ≤ 1 / 2 := by
    have hA6 := A6Const_ge_32
    have hprod : 0 ≤ C0 * ε := mul_nonneg hC0_pos.le hεnn
    have hR : R6 ≤ 10 := by unfold R6; linarith only [Real.pi_lt_four]
    have h2 : ((6 : ℝ) - 1) * (R6 + 1 / 2) + 11 ≤ 64 := by linarith only [hR]
    nlinarith only [h6048, hA6, hprod, h2]
  have hpert : ∀ k : Fin 6, ∀ ξ ∈ slabD 6 k R6, ∀ m : Fin 6,
      Real.exp (-alphaWeight * |(ξ k).re|) *
        ‖lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ξ m -
         lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ξ m‖ ≤
        2 * (((6 : ℝ) - 1) * (R6 + 1 / 2) + 11) *
          (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2 := by
    intro k
    refine ts_solution_perturbation_bound (d := 6) (by omega) hC0_pos.le hεnn R6_pos.le
      (by positivity : 0 ≤ K_Γ * ε * Δg) (by positivity : 0 ≤ K_c * ε * Δg)
      (by have := phi0HInfty.weightedNorm_nonneg; positivity : 0 ≤ M_S2)
      hs1_p2.1 hs2_p2.1 (fun m z hz => by
        fin_cases m <;> dsimp
        · rw [(hs1_p2.2.1 z hz).1, (hs2_p2.2.1 z hz).1]
        · rw [(hs1_p2.2.1 z hz).2.1, (hs2_p2.2.1 z hz).2.1]
        · rw [(hs1_p2.2.1 z hz).2.2.1, (hs2_p2.2.1 z hz).2.2.1]
        · rw [(hs1_p2.2.1 z hz).2.2.2.1, (hs2_p2.2.1 z hz).2.2.2.1]
        · rw [(hs1_p2.2.1 z hz).2.2.2.2.1, (hs2_p2.2.1 z hz).2.2.2.2.1]
        · rw [(hs1_p2.2.1 z hz).2.2.2.2.2, (hs2_p2.2.1 z hz).2.2.2.2.2])
      k ⟨_, hs1_p2.2.2 k⟩
      (fun ξ hξ m => (hs2_p2.2.2 k ξ hξ m).trans (mul_le_mul_of_nonneg_left hp2_bd hA6_pos.le))
      (fun i j hij ξ hξ => (hΔ_coeffs i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hΔ_coeffs i j hij ξ hξ).2)
      (by simpa using hsmall_pert)
  have hstep_c : 3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg) ≤ (3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg) := by
    have hnn : 0 ≤ C0 * K_c * (ε * Δg) := by positivity
    nlinarith only [hε.2, hnn]
  have hMnn : 0 ≤ M_S2 := by have := phi0HInfty.weightedNorm_nonneg; positivity
  have hcoef_nn : 0 ≤ 2 * (5 * (R6 + 1 / 2) + 11) := by have := R6_pos; positivity
  have hTA_R : |((TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hmTA_R : |(-(TA6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TA6_pos, TA6_le_R6]
  have hTB_R : |((TB6 : ℂ)).re| ≤ R6 := by simp [abs_of_pos TB6_pos, TB6_le_R6]
  have hm2TB_R : |(-((2 * TB6 : ℝ) : ℂ)).re| ≤ R6 := by
    rw [Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_pos (mul_pos (by norm_num) TB6_pos)]
    exact two_TB6_le_R6
  have h0_R : |(0 : ℂ).re| ≤ R6 := by simp [R6_pos.le]
  have h0s := zero_mem_stripHalf_n6
  have hTAs := real_mem_stripHalf_n6 TA6
  have hmTAs : -(TA6 : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 hTAs
  have hTBs := real_mem_stripHalf_n6 TB6
  have hm2TBs : -((2 * TB6 : ℝ) : ℂ) ∈ stripHalf := neg_mem_stripHalf_n6 (real_mem_stripHalf_n6 (2 * TB6))
  have hGA_diff : weightedDiffNorm (G6AOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2)
      (G6AOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) ≤ K_G * ε * Δg := by
    apply weightedDiffNorm_le; intro a ha
    rw [(G6AOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 a ha,
      (G6AOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 a ha]
    have hax : lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0 =
        lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0 := by
      have hv : (![a + (TA6 : ℂ), 0, 0, 0, 0, 0] : Fin 6 → ℂ) = Pi.single 0 (a + (TA6 : ℂ)) := by ext k; fin_cases k <;> simp
      rw [hv, (hs1_p2.2.1 _ (add_real_mem_stripHalf_n6 ha TA6)).1, (hs2_p2.2.1 _ (add_real_mem_stripHalf_n6 ha TA6)).1]
    rw [show (lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
          lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) -
        (lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
          lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0) =
        lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
          lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 by
      rw [hax]; ring]
    have hslab := slabD6_mk (k := 0) (add_real_mem_stripHalf_n6 ha TA6) h0s hmTAs hTBs hm2TBs hTBs
      (fun h => absurd rfl h) (fun _ => h0_R) (fun _ => hmTA_R) (fun _ => hTB_R) (fun _ => hm2TB_R) (fun _ => hTB_R)
    have hp := hpert 0 _ hslab 0; simp only [Matrix.cons_val_zero] at hp
    have hsh := exp_shift_le_two TA6_pos exp_alpha_TA6_le_two a
    calc _ ≤ 2 * (Real.exp (-alphaWeight * |(a + (TA6 : ℂ)).re|) *
          ‖lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
           lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0‖) := by
          have hm := mul_le_mul_of_nonneg_right hsh
            (norm_nonneg (lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
              lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0))
          linarith only [hm]
      _ ≤ 2 * (2 * (((6 : ℝ) - 1) * (R6 + 1 / 2) + 11) * (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2 * (2 * (5 * (R6 + 1 / 2) + 11) * ((3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg)) * M_S2) := by
          rw [show ((6 : ℝ) - 1) = 5 by norm_num]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_c hcoef_nn) hMnn) (by norm_num)
      _ = K_G * ε * Δg := by simp only [K_G]; ring
  have hGB_diff : weightedDiffNorm (G6BOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2)
      (G6BOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) ≤ K_G * ε * Δg := by
    apply weightedDiffNorm_le; intro d hd
    rw [(G6BOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 d hd,
      (G6BOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 d hd]
    have hax : lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3 =
        lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3 := by
      have hv : (![0, 0, 0, d + (TB6 : ℂ), 0, 0] : Fin 6 → ℂ) = Pi.single 3 (d + (TB6 : ℂ)) := by ext k; fin_cases k <;> simp
      rw [hv, (hs1_p2.2.1 _ (add_real_mem_stripHalf_n6 hd TB6)).2.2.2.1, (hs2_p2.2.1 _ (add_real_mem_stripHalf_n6 hd TB6)).2.2.2.1]
    rw [show (lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
          lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) -
        (lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
          lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3) =
        lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
          lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 by
      rw [hax]; ring]
    have hslab := slabD6_mk (k := 3) hTAs h0s hmTAs (add_real_mem_stripHalf_n6 hd TB6) hm2TBs hTBs
      (fun _ => hTA_R) (fun _ => h0_R) (fun _ => hmTA_R) (fun h => absurd rfl h) (fun _ => hm2TB_R) (fun _ => hTB_R)
    have hp := hpert 3 _ hslab 3; simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
    have hsh := exp_shift_le_two TB6_pos exp_alpha_TB6_le_two d
    calc _ ≤ 2 * (Real.exp (-alphaWeight * |(d + (TB6 : ℂ)).re|) *
          ‖lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
           lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3‖) := by
          have hm := mul_le_mul_of_nonneg_right hsh
            (norm_nonneg (lift6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
              lift6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3))
          linarith only [hm]
      _ ≤ 2 * (2 * (((6 : ℝ) - 1) * (R6 + 1 / 2) + 11) * (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2 * (2 * (5 * (R6 + 1 / 2) + 11) * ((3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg)) * M_S2) := by
          rw [show ((6 : ℝ) - 1) = 5 by norm_num]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_c hcoef_nn) hMnn) (by norm_num)
      _ = K_G * ε * Δg := by simp only [K_G]; ring
  have hsym_diff : ∀ (T : ℝ) (hT_pos : 0 < T) (heT : Real.exp (alphaWeight * T) ≤ 2)
      (F₁ F₂ S₁ S₂ : HInftyAlpha),
      weightedDiffNorm F₁ F₂ ≤ K_G * ε * Δg →
      (∀ z ∈ stripHalf, S₁ z = (1 / 2 : ℂ) * (F₁ z + F₁ (-z - (T : ℂ)))) →
      (∀ z ∈ stripHalf, S₂ z = (1 / 2 : ℂ) * (F₂ z + F₂ (-z - (T : ℂ)))) →
      (subHInfty S₁ S₂).weightedNorm ≤ (3 / 2 : ℝ) * (K_G * ε * Δg) := by
    intro T hT_pos heT F₁ F₂ S₁ S₂ hF hS1 hS2
    apply HInftyAlpha.weightedNorm_le (subHInfty S₁ S₂); intro z hz
    rw [subHInfty_apply _ _ hz, hS1 z hz, hS2 z hz]
    have hz2 := sub_real_mem_stripHalf_n6 (neg_mem_stripHalf_n6 hz) T
    have h1 := (exp_mul_norm_sub_le_weightedDiffNorm F₁ F₂ hz).trans hF
    have h2 := (exp_mul_norm_sub_le_weightedDiffNorm F₁ F₂ hz2).trans hF
    have hsh : Real.exp (-alphaWeight * |z.re|) ≤ 2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := by
      have htri : |(-z - (T : ℂ)).re| ≤ |z.re| + T := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
        simpa [sub_eq_add_neg, abs_neg, abs_of_pos hT_pos] using abs_add_le (-z.re) (-T)
      have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
      have h1' : -alphaWeight * |z.re| ≤ alphaWeight * T + (-alphaWeight * |(-z - (T : ℂ)).re|) := by nlinarith only [hα, htri]
      calc _ ≤ Real.exp (alphaWeight * T + (-alphaWeight * |(-z - (T : ℂ)).re|)) := Real.exp_le_exp.mpr h1'
        _ = Real.exp (alphaWeight * T) * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := by gcongr
    rw [show (1 / 2 : ℂ) * (F₁ z + F₁ (-z - (T : ℂ))) - (1 / 2 : ℂ) * (F₂ z + F₂ (-z - (T : ℂ))) =
        (1 / 2 : ℂ) * ((F₁ z - F₂ z) + (F₁ (-z - (T : ℂ)) - F₂ (-z - (T : ℂ)))) by ring,
      norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hexp : 0 ≤ Real.exp (-alphaWeight * |z.re|) := (Real.exp_pos _).le
    have ht := norm_add_le (F₁ z - F₂ z) (F₁ (-z - (T : ℂ)) - F₂ (-z - (T : ℂ)))
    have h2' : Real.exp (-alphaWeight * |z.re|) * ‖F₁ (-z - (T : ℂ)) - F₂ (-z - (T : ℂ))‖ ≤ 2 * (K_G * ε * Δg) := by
      calc _ ≤ (2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|)) * ‖F₁ (-z - (T : ℂ)) - F₂ (-z - (T : ℂ))‖ :=
            mul_le_mul_of_nonneg_right hsh (norm_nonneg _)
        _ = 2 * (Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) * ‖F₁ (-z - (T : ℂ)) - F₂ (-z - (T : ℂ))‖) := by ring
        _ ≤ 2 * (K_G * ε * Δg) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hm := mul_le_mul_of_nonneg_left ht hexp
    linarith only [h1, h2', hm]
  have hL_diff_1 : weightedDiffNorm (L6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1
      (L6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 ≤ 18 * K_G * ε * Δg := by
    let ΔGA := subHInfty (G6AsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) (G6AsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2)
    have hΔ := hsym_diff TA6 TA6_pos exp_alpha_TA6_le_two _ _ _ _ hGA_diff
      (G6AsymOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1
      (G6AsymOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1
    apply weightedDiffNorm_le; intro z hz
    simp only [L6Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
    have heq := diffInverseOddOp_sub_eq_n6 TA6_mem_range _ _ ΔGA (fun w hw => subHInfty_apply _ _ hw) hz
    rw [show (phi0HInfty z - diffInverseOddOp TA6 (G6AsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) z) -
        (phi0HInfty z - diffInverseOddOp TA6 (G6AsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) z) =
        -diffInverseOddHInfty TA6 TA6_pos ΔGA z by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; linear_combination -heq, norm_neg]
    have h1 := (diffInverseOddHInfty TA6 TA6_pos ΔGA).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le TA6_pos ΔGA
    have h3 : diffInverseConst TA6 ≤ 12 := diffInverseConst_le_12 TB6_le_TA6
    calc _ ≤ diffInverseConst TA6 * ΔGA.weightedNorm := h1.trans h2
      _ ≤ 12 * ((3 / 2 : ℝ) * (K_G * ε * Δg)) := mul_le_mul h3 hΔ ΔGA.weightedNorm_nonneg (by norm_num)
      _ = 18 * K_G * ε * Δg := by ring
  have hL_diff_2 : weightedDiffNorm (L6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).2
      (L6Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).2 ≤ 18 * K_G * ε * Δg := by
    let ΔGB := subHInfty (G6BsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) (G6BsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2)
    have hΔ := hsym_diff TB6 TB6_pos exp_alpha_TB6_le_two _ _ _ _ hGB_diff
      (G6BsymOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1
      (G6BsymOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1
    apply weightedDiffNorm_le; intro z hz
    simp only [L6Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
    have heq := diffInverseOddOp_sub_eq_n6 TB6_mem_range _ _ ΔGB (fun w hw => subHInfty_apply _ _ hw) hz
    rw [show (phi0HInfty z - diffInverseOddOp TB6 (G6BsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) z) -
        (phi0HInfty z - diffInverseOddOp TB6 (G6BsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) z) =
        -diffInverseOddHInfty TB6 TB6_pos ΔGB z by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; linear_combination -heq, norm_neg]
    have h1 := (diffInverseOddHInfty TB6 TB6_pos ΔGB).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le TB6_pos ΔGB
    have h3 : diffInverseConst TB6 ≤ 12 := diffInverseConst_le_12 le_rfl
    calc _ ≤ diffInverseConst TB6 * ΔGB.weightedNorm := h1.trans h2
      _ ≤ 12 * ((3 / 2 : ℝ) * (K_G * ε * Δg)) := mul_le_mul h3 hΔ ΔGB.weightedNorm_nonneg (by norm_num)
      _ = 18 * K_G * ε * Δg := by ring
  have hhalf := (L6Of_props B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h6048).2.1 p1 p2 ho1A ho1B ho2A ho2B
  rw [hfix1] at hhalf
  rw [hfix2] at hL_diff_1 hL_diff_2
  have htri_max : ∀ a b : HInftyAlpha, ∀ c : HInftyAlpha,
      weightedDiffNorm a c ≤ weightedDiffNorm a b + weightedDiffNorm b c := by
    intro a b c; apply weightedDiffNorm_le; intro z hz
    have h1 := exp_mul_norm_sub_le_weightedDiffNorm a b hz
    have h2 := exp_mul_norm_sub_le_weightedDiffNorm b c hz
    have ht : ‖a z - c z‖ ≤ ‖a z - b z‖ + ‖b z - c z‖ := by
      rw [show a z - c z = (a z - b z) + (b z - c z) by ring]; exact norm_add_le _ _
    have hm := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-alphaWeight * |z.re|)).le
    linarith only [hm, h1, h2]
  have hA : weightedDiffNorm p1.1 p2.1 ≤
      (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) + 18 * K_G * ε * Δg := by
    have h1 := htri_max p1.1 (L6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 p2.1
    have h2 := (le_max_left _ _).trans hhalf
    linarith only [h1, h2, hL_diff_1]
  have hB : weightedDiffNorm p1.2 p2.2 ≤
      (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) + 18 * K_G * ε * Δg := by
    have h1 := htri_max p1.2 (L6Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).2 p2.2
    have h2 := (le_max_right _ _).trans hhalf
    linarith only [h1, h2, hL_diff_2]
  have hmax : max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) ≤ 36 * K_G * ε * Δg := by
    have hm := max_le hA hB; linarith only [hm]
  have hle : 36 * K_G ≤ K_lip := le_max_right _ _
  have hnn : 0 ≤ ε * Δg := mul_nonneg hεnn hΔg
  nlinarith only [hmax, hle, hnn]

/-- Uniform-in-`M` sextic (`n = 6`) contraction, `Γ_hex`-quasiperiodicity, `D_6` symmetries,
and `(gA, gB)`-Lipschitz stability theorem. -/
theorem quasiperiodicity_n6_uniform (B : Psi6BaseData) {M : ℝ} (hM : 0 < M) :
    let C0 := C0OfN6 B M
    let ε0 := min (B.δ1 / M) (1 / (6048 * A6Const * C0))
    0 < ε0 ∧ 0 < C0 ∧ 6048 * A6Const * C0 * ε0 ≤ 1 ∧
    ∃ (K_lip : ℝ) (_ : 0 ≤ K_lip)
      (L6of : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 ε0, HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
      (φOf : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 ε0, HInftyAlpha × HInftyAlpha)
      (Sof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
        ∀ ε ∈ Set.Ioc 0 ε0, (Fin 6 → ℂ) → (Fin 6 → ℂ)),
      (∀ (gA gB : AdmissibleProfile)
         (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
         (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0),
        have hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
        let sys := mkSys6 B hM.le gA gB hgA hgB hε.1.le hεM
        let L6 := L6of gA gB hgA hgB ε hε
        let φA := (φOf gA gB hgA hgB ε hε).1
        let φB := (φOf gA gB hgA hgB ε hε).2
        let S := Sof gA gB hgA hgB ε hε
        let φang : Fin 6 → (Fin 6 → ℂ) → ℂ := fun i ξ => B.φNF i (eval6 gA gB ε ξ)
        (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L6 p).1 ∧ IsOddOnStrip (L6 p).2) ∧
        (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
          max (weightedDiffNorm (L6 p).1 (L6 q).1) (weightedDiffNorm (L6 p).2 (L6 q).2) ≤
            (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
        IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L6 (φA, φB) = (φA, φB) ∧
        (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L6 p = p → p = (φA, φB)) ∧
        max (weightedDiffNorm φA phi0HInfty) (weightedDiffNorm φB phi0HInfty) ≤
          6048 * A6Const * C0 * ε * phi0HInfty.weightedNorm ∧
        IsTSSolution sys S ∧
        (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                          S (Pi.single 2 z) 2 = φA z ∧ S (Pi.single 3 z) 3 = φB z ∧
                          S (Pi.single 4 z) 4 = φB z ∧ S (Pi.single 5 z) 5 = φB z) ∧
        (∀ ξ ∈ stripD 6, ∀ i : Fin 6,
          S ![ξ 0 + (TA6 : ℂ), ξ 1, ξ 2 - (TA6 : ℂ), ξ 3 + (TB6 : ℂ), ξ 4 - 2 * (TB6 : ℂ), ξ 5 + (TB6 : ℂ)] i -
            S ξ i = (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) + (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ) ∧
          S ![ξ 0 + (TA6 : ℂ), ξ 1 - (TA6 : ℂ), ξ 2, ξ 3 - (TB6 : ℂ), ξ 4 - (TB6 : ℂ), ξ 5 + 2 * (TB6 : ℂ)] i -
            S ξ i = (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) + (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)) ∧
        (∀ ξ ∈ stripD 6, ∀ i : Fin 6,
          starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i ∧
          S (fun k => -ξ k) i = -S ξ i ∧
          S (fun k => ξ (permC3.symm k)) (permC3 i) = S ξ i ∧
          (sSy6 i : ℂ) * S (fun k => (sSy6 (permSy6.symm k) : ℂ) * ξ (permSy6.symm k)) (permSy6 i) = S ξ i)) ∧
      (∀ (gA₁ gB₁ gA₂ gB₂ : AdmissibleProfile)
         (hgA₁ : ∀ z ∈ stripOne, ‖gA₁ z‖ ≤ M) (hgB₁ : ∀ z ∈ stripOne, ‖gB₁ z‖ ≤ M)
         (hgA₂ : ∀ z ∈ stripOne, ‖gA₂ z‖ ≤ M) (hgB₂ : ∀ z ∈ stripOne, ‖gB₂ z‖ ≤ M)
         (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0)
         (Δg : ℝ) (_ : 0 ≤ Δg)
         (_ : ∀ z ∈ stripOne, ‖gA₁ z - gA₂ z‖ ≤ Δg)
         (_ : ∀ z ∈ stripOne, ‖gB₁ z - gB₂ z‖ ≤ Δg),
        have hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
        let sys₁ := mkSys6 B hM.le gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM
        let sys₂ := mkSys6 B hM.le gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM
        (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
          ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_lip * ε * Δg ∧
          ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_lip * ε * Δg) ∧
        max (weightedDiffNorm (φOf gA₁ gB₁ hgA₁ hgB₁ ε hε).1 (φOf gA₂ gB₂ hgA₂ hgB₂ ε hε).1)
            (weightedDiffNorm (φOf gA₁ gB₁ hgA₁ hgB₁ ε hε).2 (φOf gA₂ gB₂ hgA₂ hgB₂ ε hε).2) ≤ K_lip * ε * Δg) := by
  let C0 := C0OfN6 B M
  have hC0_pos : 0 < C0 := C0OfN6_pos B hM.le
  let ε0 := min (B.δ1 / M) (1 / (6048 * A6Const * C0))
  have hε0_pos : 0 < ε0 := lt_min (div_pos B.hδ1_pos hM) (by have := A6Const_pos; positivity)
  have h6048_ε0 : 6048 * A6Const * C0 * ε0 ≤ 1 := by
    have h1 := (le_div_iff₀ (by have := A6Const_pos; positivity : 0 < 6048 * A6Const * C0)).mp
      (min_le_right (B.δ1 / M) (1 / (6048 * A6Const * C0)))
    linarith only [h1]
  have hεM_of : ∀ {ε}, ε ∈ Set.Ioc 0 ε0 → ε * M ≤ B.δ1 := fun hε =>
    (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h6048_of : ∀ {ε}, ε ∈ Set.Ioc 0 ε0 → 6048 * A6Const * C0 * ε ≤ 1 := fun {ε} hε =>
    (mul_le_mul_of_nonneg_left hε.2 (by have := A6Const_pos; positivity)).trans h6048_ε0
  have h33_of : ∀ {ε}, ε ∈ Set.Ioc 0 ε0 → 33 * C0 * ε ≤ 1 / 2 := fun {ε} hε => by
    have hA6 := A6Const_ge_32
    have hprod : 0 ≤ C0 * ε := mul_nonneg hC0_pos.le hε.1.le
    nlinarith only [h6048_of hε, hA6, hprod]
  let L6of : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 ε0, HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha :=
    fun gA gB hgA hgB ε hε => L6Of B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε)
  let φOf : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 ε0, HInftyAlpha × HInftyAlpha :=
    fun gA gB hgA hgB ε hε =>
      let h := (L6Of_props B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h6048_of hε)).2.2
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let Sof : ∀ (gA gB : AdmissibleProfile), (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
      ∀ ε ∈ Set.Ioc 0 ε0, (Fin 6 → ℂ) → (Fin 6 → ℂ) :=
    fun gA gB hgA hgB ε hε => lift6Of B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε) (φOf gA gB hgA hgB ε hε)
  obtain ⟨K_lip, hKlip_nn, hLip⟩ := n6_lipschitz_props B hM
  refine ⟨hε0_pos, hC0_pos, h6048_ε0, K_lip, hKlip_nn, L6of, φOf, Sof, ?_, ?_⟩
  · intro gA gB hgA hgB ε hε
    have hLp := L6Of_props B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h6048_of hε)
    have hspec := Classical.choose_spec (Classical.choose_spec hLp.2.2)
    have hφA_eq : (φOf gA gB hgA hgB ε hε).1 = Classical.choose hLp.2.2 := rfl
    have hφB_eq : (φOf gA gB hgA hgB ε hε).2 = Classical.choose (Classical.choose_spec hLp.2.2) := rfl
    have hpair : φOf gA gB hgA hgB ε hε = ((φOf gA gB hgA hgB ε hε).1, (φOf gA gB hgA hgB ε hε).2) := rfl
    have hSspec := lift6Of_spec B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε) (φOf gA gB hgA hgB ε hε)
    have hSsym := lift6Of_symmetries B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε) (φOf gA gB hgA hgB ε hε)
    have hqp := n6_prop62_qp B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h6048_of hε)
      (φOf gA gB hgA hgB ε hε).1 (φOf gA gB hgA hgB ε hε).2 hspec.1 hspec.2.1 (h33_of hε) hspec.2.2.1
    exact ⟨hLp.1, hLp.2.1, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2,
      hSspec.1, hSspec.2.1, hqp,
      fun ξ hξ i => ⟨hSsym.1 ξ hξ i, hSsym.2.1 hspec.1 hspec.2.1 ξ hξ i,
        hSsym.2.2.1 ξ hξ i, hSsym.2.2.2 hspec.2.1 ξ hξ i⟩⟩
  · intro gA₁ gB₁ gA₂ gB₂ hgA₁ hgB₁ hgA₂ hgB₂ ε hε Δg hΔg hdiffA hdiffB
    have hL1 := (L6Of_props B hM gA₁ gB₁ hgA₁ hgB₁ hε.1.le (hεM_of hε) (h6048_of hε)).2.2
    have hL2 := (L6Of_props B hM gA₂ gB₂ hgA₂ hgB₂ hε.1.le (hεM_of hε) (h6048_of hε)).2.2
    have hs1 := Classical.choose_spec (Classical.choose_spec hL1)
    have hs2 := Classical.choose_spec (Classical.choose_spec hL2)
    have h := hLip gA₁ gB₁ gA₂ gB₂ hgA₁ hgB₁ hgA₂ hgB₂ hε hΔg hdiffA hdiffB
    exact ⟨h.1, h.2 (φOf gA₁ gB₁ hgA₁ hgB₁ ε hε) (φOf gA₂ gB₂ hgA₂ hgB₂ ε hε)
      hs1.1 hs1.2.1 hs2.1 hs2.2.1 hs1.2.2.1 hs2.2.2.1 hs2.2.2.2.2⟩


private lemma subPhi0_diffInverseOddHInfty_diff_pin {T : ℝ} (hT : 0 < T) (F : HInftyAlpha)
    (hsym : ∀ z ∈ stripHalf, F (-z - (T : ℂ)) = F z) {z : ℂ} (hz : z ∈ stripHalf) :
    (subHInfty phi0HInfty (diffInverseOddHInfty T hT F)) (z + (T : ℂ)) -
      (subHInfty phi0HInfty (diffInverseOddHInfty T hT F)) z = (T : ℂ) - F z := by
  have hzT : z + (T : ℂ) ∈ stripHalf := by simpa [stripHalf] using hz
  have hmzT : -z - (T : ℂ) ∈ stripHalf := by simpa [stripHalf, abs_neg] using hz
  have h1 := diffInverseOp_telescope F hT hz
  have h2 := diffInverseOp_telescope F hT hmzT
  have hsimp1 : (-z - (T : ℂ)) + (T : ℂ) = -z := by ring
  have hsimp2 : -(z + (T : ℂ)) = -z - (T : ℂ) := by ring
  rw [hsimp1] at h2
  have h3 := hsym z hz
  rw [subHInfty_apply _ _ hzT, subHInfty_apply _ _ hz,
    phi0HInfty, mkHInftyAlpha_apply hzT, mkHInftyAlpha_apply hz,
    diffInverseOddHInfty, mkHInftyAlpha_apply hzT, mkHInftyAlpha_apply hz]
  unfold diffInverseOddOp
  rw [hsimp2]
  simp only [id_eq]
  linear_combination -((1 / 2 : ℂ) * h1) - ((1 / 2 : ℂ) * h2) - ((1 / 2 : ℂ) * h3)

/-- Section 6.2 & Proposition 6.2 (proved): Coupled `1/2`-contraction `L_6` (`6048 A_6 C₀ ε₀ ≤ 1`),
unique odd fixed point `(φ_A^*, φ_B^*) = (id, id) + O(ε)`, and global `Γ_hex`-quasiperiodicity on
`S_{1/2}^{(6)}` via central inversion and the `C_3`-cocycle identity (13). -/
theorem sec6_2_contraction_and_prop_6_2_quasiperiodicity_n6_proved
    (gA gB : AdmissibleProfile) :
    let TA : ℝ := 2 * Real.pi
    let TB : ℝ := 2 * Real.pi / Real.sqrt 3
    let A6 : ℝ := (2 : ℝ) ^ 5 * Real.exp (alphaWeight * (5 * Real.pi / 2))
    ∃ (ε0 C0 : ℝ) (_ : 0 < ε0) (_ : 0 < C0) (_ : 6048 * A6 * C0 * ε0 ≤ 1),
      ∀ ε ∈ Set.Ioc 0 ε0,
        ∃ (sys : CompatibleTS 6 C0 ε)
          (L6 : HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
          (φA φB : HInftyAlpha)
          (S : (Fin 6 → ℂ) → (Fin 6 → ℂ))
          (w0Inv u2Inv v2Inv u4Inv v4Inv ΛInv : (Fin 6 → ℂ) → ℂ)
          (φang : Fin 6 → (Fin 6 → ℂ) → ℂ),
          let φ0base : Fin 6 → ℝ :=
            ![0, 2 * Real.pi / 3, 4 * Real.pi / 3, Real.pi / 2, 7 * Real.pi / 6, -(Real.pi / 6)]
          DifferentiableOn ℂ w0Inv (stripD 6) ∧
          DifferentiableOn ℂ u2Inv (stripD 6) ∧
          DifferentiableOn ℂ v2Inv (stripD 6) ∧
          DifferentiableOn ℂ u4Inv (stripD 6) ∧
          DifferentiableOn ℂ v4Inv (stripD 6) ∧
          DifferentiableOn ℂ ΛInv (stripD 6) ∧
          (∀ i, DifferentiableOn ℂ (φang i) (stripD 6)) ∧
          (∀ i, ∀ ξ ∈ stripD 6, ‖φang i ξ - (φ0base i : ℂ)‖ < Real.pi / 24) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6, Complex.sin (φang j ξ - φang i ξ) ≠ 0) ∧
          (∀ ξ ∈ stripD 6, ∀ i : Fin 6,
            let θi := if (i = 0 ∨ i = 5) then φang i ξ + (Real.pi / 2 : ℝ) else φang i ξ - (Real.pi / 2 : ℝ)
            deriv (g6Profile (w0Inv ξ) (u2Inv ξ) (v2Inv ξ) (u4Inv ξ) (v4Inv ξ)) θi = 0) ∧
          (∀ ξ : Fin 6 → ℝ,
            let ξc : Fin 6 → ℂ := fun j => (ξ j : ℂ)
            let θval (i : Fin 6) : ℂ :=
              if (i = 0 ∨ i = 5) then φang i ξc + (Real.pi / 2 : ℝ) else φang i ξc - (Real.pi / 2 : ℝ)
            let gval (i : Fin 6) : ℝ :=
              (g6Profile (w0Inv ξc) (u2Inv ξc) (v2Inv ξc) (u4Inv ξc) (v4Inv ξc) (θval i)).re
            (ΛInv ξc).im = 0 ∧ 1 / 2 < (ΛInv ξc).re ∧
            -((ΛInv ξc).re) ^ 3 * gval 0 = 1 + ε * (gA (ξ 0)).re ∧
            -((ΛInv ξc).re) ^ 3 * gval 1 = 1 + ε * (gA (ξ 1)).re ∧
            -((ΛInv ξc).re) ^ 3 * gval 2 = 1 + ε * (gA (ξ 2)).re ∧
            ((ΛInv ξc).re) ^ 3 * gval 3 = 1 + ε * (gB (Real.sqrt 3 * ξ 3)).re ∧
            ((ΛInv ξc).re) ^ 3 * gval 4 = 1 + ε * (gB (Real.sqrt 3 * ξ 4)).re ∧
            ((ΛInv ξc).re) ^ 3 * gval 5 = 1 + ε * (gB (Real.sqrt 3 * ξ 5)).re) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 6,
            sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ) ∧
            sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L6 p).1 ∧ IsOddOnStrip (L6 p).2) ∧
          (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
            max (weightedDiffNorm (L6 p).1 (L6 q).1) (weightedDiffNorm (L6 p).2 (L6 q).2) ≤
              (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
          (∀ p : HInftyAlpha × HInftyAlpha, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
            ∃ Sp : (Fin 6 → ℂ) → (Fin 6 → ℂ),
              IsTSSolution sys Sp ∧
              (∀ z ∈ stripHalf, Sp (Pi.single 0 z) 0 = p.1 z ∧ Sp (Pi.single 1 z) 1 = p.1 z ∧
                                Sp (Pi.single 2 z) 2 = p.1 z ∧ Sp (Pi.single 3 z) 3 = p.2 z ∧
                                Sp (Pi.single 4 z) 4 = p.2 z ∧ Sp (Pi.single 5 z) 5 = p.2 z) ∧
              (∀ z ∈ stripHalf,
                let GA (a : ℂ) := Sp ![a + (TA : ℂ), 0, -(TA : ℂ), (TB : ℂ), -((2 * TB : ℝ) : ℂ), (TB : ℂ)] 0 -
                                  Sp ![a + (TA : ℂ), 0, 0, 0, 0, 0] 0
                let GB (d : ℂ) := Sp ![(TA : ℂ), 0, -(TA : ℂ), d + (TB : ℂ), -((2 * TB : ℝ) : ℂ), (TB : ℂ)] 3 -
                                  Sp ![0, 0, 0, d + (TB : ℂ), 0, 0] 3
                (L6 p).1 (z + (TA : ℂ)) - (L6 p).1 z =
                  (TA : ℂ) - (1 / 2 : ℂ) * (GA z + GA (-z - (TA : ℂ))) ∧
                (L6 p).2 (z + (TB : ℂ)) - (L6 p).2 z =
                  (TB : ℂ) - (1 / 2 : ℂ) * (GB z + GB (-z - (TB : ℂ))))) ∧
          IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L6 (φA, φB) = (φA, φB) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L6 p = p → p = (φA, φB)) ∧
          (∃ φ0 : HInftyAlpha, (∀ z ∈ stripHalf, φ0 z = z) ∧
            max (weightedDiffNorm φA φ0) (weightedDiffNorm φB φ0) ≤ 6048 * A6 * C0 * ε * φ0.weightedNorm) ∧
          IsTSSolution sys S ∧
          (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                            S (Pi.single 2 z) 2 = φA z ∧ S (Pi.single 3 z) 3 = φB z ∧
                            S (Pi.single 4 z) 4 = φB z ∧ S (Pi.single 5 z) 5 = φB z) ∧
          (∀ ξ ∈ stripD 6, ∀ i : Fin 6,
            let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ)
            let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)
            S ![ξ 0 + TA, ξ 1, ξ 2 - TA, ξ 3 + TB, ξ 4 - 2 * TB, ξ 5 + TB] i - S ξ i = U1 ∧
            S ![ξ 0 + TA, ξ 1 - TA, ξ 2, ξ 3 - TB, ξ 4 - TB, ξ 5 + 2 * TB] i - S ξ i = U2) := by
  obtain ⟨B⟩ := exists_psi6BaseData
  obtain ⟨MA, hMA⟩ := gA.bounded
  obtain ⟨MB, hMB⟩ := gB.bounded
  let M : ℝ := max (max MA MB) 1
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M := fun z hz =>
    (hMA z hz).trans ((le_max_left MA MB).trans (le_max_left _ _))
  have hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M := fun z hz =>
    (hMB z hz).trans ((le_max_right MA MB).trans (le_max_left _ _))
  obtain ⟨hε0, hC0, h6048, _, _, _, _, _, _, _⟩ := quasiperiodicity_n6_uniform B hM
  refine ⟨min (B.δ1 / M) (1 / (6048 * A6Const * C0OfN6 B M)), C0OfN6 B M, hε0, hC0, h6048, ?_⟩
  intro ε hε
  have hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h6048ε : 6048 * A6Const * C0OfN6 B M * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (6048 * A6Const * C0OfN6 B M) := hε.2.trans (min_le_right _ _)
    have hA6 := A6Const_ge_32
    have hden : 0 < 6048 * A6Const * C0OfN6 B M := by positivity
    have := (le_div_iff₀ hden).mp h1
    linarith
  have h33 : 33 * C0OfN6 B M * ε ≤ 1 / 2 := by
    have hA6 := A6Const_ge_32
    have hprod : 0 ≤ C0OfN6 B M * ε := mul_nonneg hC0.le hε.1.le
    nlinarith only [h6048ε, hA6, hprod]
  have hEv_maps : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval6_mem_closed B gA gB hgA hgB hε.1.le hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 6, eval6 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hLp := L6Of_props B hM gA gB hgA hgB hε.1.le hεM h6048ε
  obtain ⟨φA, φB, hfpA_odd, hfpB_odd, hfp_fix, hfp_uniq, hfp_est⟩ := hLp.2.2
  have hs := lift6Of_spec B hM gA gB hgA hgB hε.1.le hεM h33 (φA, φB)
  have hqp := n6_prop62_qp B hM gA gB hgA hgB hε.1.le hεM h6048ε φA φB hfpA_odd hfpB_odd h33 hfp_fix
  have hL6_pin : ∀ p : HInftyAlpha × HInftyAlpha, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
      ∃ Sp : (Fin 6 → ℂ) → (Fin 6 → ℂ),
        IsTSSolution (mkSys6 B hM.le gA gB hgA hgB hε.1.le hεM) Sp ∧
        (∀ z ∈ stripHalf, Sp (Pi.single 0 z) 0 = p.1 z ∧ Sp (Pi.single 1 z) 1 = p.1 z ∧
                          Sp (Pi.single 2 z) 2 = p.1 z ∧ Sp (Pi.single 3 z) 3 = p.2 z ∧
                          Sp (Pi.single 4 z) 4 = p.2 z ∧ Sp (Pi.single 5 z) 5 = p.2 z) ∧
        (∀ z ∈ stripHalf,
          let GA (a : ℂ) := Sp ![a + (TA6 : ℂ), 0, -(TA6 : ℂ), (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 0 -
                            Sp ![a + (TA6 : ℂ), 0, 0, 0, 0, 0] 0
          let GB (d : ℂ) := Sp ![(TA6 : ℂ), 0, -(TA6 : ℂ), d + (TB6 : ℂ), -((2 * TB6 : ℝ) : ℂ), (TB6 : ℂ)] 3 -
                            Sp ![0, 0, 0, d + (TB6 : ℂ), 0, 0] 3
          (L6Of B hM gA gB hgA hgB hε.1.le hεM h33 p).1 (z + (TA6 : ℂ)) -
            (L6Of B hM gA gB hgA hgB hε.1.le hεM h33 p).1 z =
            (TA6 : ℂ) - (1 / 2 : ℂ) * (GA z + GA (-z - (TA6 : ℂ))) ∧
          (L6Of B hM gA gB hgA hgB hε.1.le hεM h33 p).2 (z + (TB6 : ℂ)) -
            (L6Of B hM gA gB hgA hgB hε.1.le hεM h33 p).2 z =
            (TB6 : ℂ) - (1 / 2 : ℂ) * (GB z + GB (-z - (TB6 : ℂ)))) := by
    intro p _ _
    have hls := lift6Of_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGA := G6AOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGB := G6BOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGAs := G6AsymOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGBs := G6BsymOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    refine ⟨lift6Of B hM gA gB hgA hgB hε.1.le hεM h33 p, hls.1, hls.2.1, fun z hz => ⟨?_, ?_⟩⟩
    · have hmzT : -z - (TA6 : ℂ) ∈ stripHalf := by simpa [stripHalf, abs_neg] using hz
      have hdiff := subPhi0_diffInverseOddHInfty_diff_pin TA6_pos
        (G6AsymOf B hM gA gB hgA hgB hε.1.le hεM h33 p) hGAs.2.1 hz
      rw [hGAs.1 z hz, hGA.1 z hz, hGA.1 (-z - (TA6 : ℂ)) hmzT] at hdiff
      simpa [L6Of] using hdiff
    · have hmzT : -z - (TB6 : ℂ) ∈ stripHalf := by simpa [stripHalf, abs_neg] using hz
      have hdiff := subPhi0_diffInverseOddHInfty_diff_pin TB6_pos
        (G6BsymOf B hM gA gB hgA hgB hε.1.le hεM h33 p) hGBs.2.1 hz
      rw [hGBs.1 z hz, hGB.1 z hz, hGB.1 (-z - (TB6 : ℂ)) hmzT] at hdiff
      simpa [L6Of] using hdiff
  refine ⟨mkSys6 B hM.le gA gB hgA hgB hε.1.le hεM,
    L6Of B hM gA gB hgA hgB hε.1.le hεM h33, φA, φB,
    lift6Of B hM gA gB hgA hgB hε.1.le hεM h33 (φA, φB),
    fun ξ => B.w0NF (eval6 gA gB ε ξ), fun ξ => B.u2NF (eval6 gA gB ε ξ),
    fun ξ => B.v2NF (eval6 gA gB ε ξ), fun ξ => B.u4NF (eval6 gA gB ε ξ),
    fun ξ => B.v4NF (eval6 gA gB ε ξ), fun ξ => B.ΛNF (eval6 gA gB ε ξ),
    fun i ξ => B.φNF i (eval6 gA gB ε ξ),
    B.w0_holo.comp (eval6_diff_on gA gB ε) hEv_open,
    B.u2_holo.comp (eval6_diff_on gA gB ε) hEv_open,
    B.v2_holo.comp (eval6_diff_on gA gB ε) hEv_open,
    B.u4_holo.comp (eval6_diff_on gA gB ε) hEv_open,
    B.v4_holo.comp (eval6_diff_on gA gB ε) hEv_open,
    B.Λ_holo.comp (eval6_diff_on gA gB ε) hEv_open,
    fun i => (B.φ_holo i).comp (eval6_diff_on gA gB ε) hEv_open,
    fun i ξ hξ => B.φ_close i (eval6 gA gB ε ξ) (hEv_maps ξ hξ),
    fun i j hij ξ hξ hzero => by
      have hlo := B.sin_lower i j hij (eval6 gA gB ε ξ) (hEv_maps ξ hξ)
      rw [hzero, norm_zero] at hlo; linarith,
    ?_, ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    hLp.1, hLp.2.1, hL6_pin,
    hfpA_odd, hfpB_odd, hfp_fix, hfp_uniq,
    ⟨phi0HInfty, fun z hz => mkHInftyAlpha_apply hz, hfp_est⟩,
    hs.1, hs.2.1, hqp⟩
  · intro ξ hξ i
    have h2cl : eval6 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξ hξ j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ (eval6 gA gB ε ξ) h2cl
    have hθ : (if (i = 0 ∨ i = 5) then B.φNF i (eval6 gA gB ε ξ) + (Real.pi / 2 : ℝ)
        else B.φNF i (eval6 gA gB ε ξ) - (Real.pi / 2 : ℝ)) = B.θNF i (eval6 gA gB ε ξ) := by
      fin_cases i <;> dsimp
      · simp [hφeq.1]
      · simp [hφeq.2.1]
      · simp [hφeq.2.2.1]
      · simp [hφeq.2.2.2.1]
      · simp [hφeq.2.2.2.2.1]
      · simp [hφeq.2.2.2.2.2]
    dsimp only; rw [hθ]; exact B.crit (eval6 gA gB ε ξ) h2cl i
  · intro ξ; dsimp only
    let ξc : Fin 6 → ℂ := fun j => (ξ j : ℂ)
    have hξc_strip : ξc ∈ stripD 6 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    let R : Fin 6 → ℝ := fun j =>
      if (j : ℕ) < 3 then 1 + ε * (gA (ξ j)).re else 1 + ε * (gB (Real.sqrt 3 * ξ j)).re
    have hRc_eq : eval6 gA gB ε ξc = fun j => (R j : ℂ) := by
      ext j; by_cases hj : (j : ℕ) < 3
      · have hgx : gA (ξ j : ℂ) = ((gA (ξ j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (ξ j)])
        dsimp only [eval6, ξc, R]
        rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]
        push_cast; rfl
      · have hgx : gB ((Real.sqrt 3 * ξ j : ℝ) : ℂ) = ((gB ((Real.sqrt 3 * ξ j : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 3 * ξ j))
        dsimp only [eval6, ξc, R]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
          show (Real.sqrt 3 : ℂ) * (ξ j : ℂ) = ((Real.sqrt 3 * ξ j : ℝ) : ℂ) by push_cast; rfl, hgx]
        push_cast; rfl
    have hR_bd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := by
      intro j; have h := hEv_maps ξc hξc_strip j; rw [hRc_eq] at h
      have h1 : |R j - 1| ≤ B.δ1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
      linarith [B.hδ1_pos]
    have hre := B.real_eqs R hR_bd
    have h2cl : eval6 gA gB ε ξc ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξc hξc_strip j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ (eval6 gA gB ε ξc) h2cl
    have hθ : ∀ i : Fin 6, (if (i = 0 ∨ i = 5) then B.φNF i (eval6 gA gB ε ξc) + (Real.pi / 2 : ℝ)
        else B.φNF i (eval6 gA gB ε ξc) - (Real.pi / 2 : ℝ)) = B.θNF i (eval6 gA gB ε ξc) := fun i => by
      fin_cases i <;> dsimp
      · simp [hφeq.1]
      · simp [hφeq.2.1]
      · simp [hφeq.2.2.1]
      · simp [hφeq.2.2.2.1]
      · simp [hφeq.2.2.2.2.1]
      · simp [hφeq.2.2.2.2.2]
    dsimp only [ξc] at hRc_eq hθ ⊢
    rw [hθ 0, hθ 1, hθ 2, hθ 3, hθ 4, hθ 5, hRc_eq]
    have hR0 : R 0 = 1 + ε * (gA (ξ 0)).re := by simp [R]
    have hR1 : R 1 = 1 + ε * (gA (ξ 1)).re := by simp [R]
    have hR2 : R 2 = 1 + ε * (gA (ξ 2)).re := by simp [R]
    have hR3 : R 3 = 1 + ε * (gB (Real.sqrt 3 * ξ 3)).re := by simp [R]
    have hR4 : R 4 = 1 + ε * (gB (Real.sqrt 3 * ξ 4)).re := by simp [R]
    have hR5 : R 5 = 1 + ε * (gB (Real.sqrt 3 * ξ 5)).re := by simp [R]
    rw [← hR0, ← hR1, ← hR2, ← hR3, ← hR4, ← hR5]
    exact ⟨hre.2.2.2.2.2.1, hre.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2.2.2.1,
      hre.2.2.2.2.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hre.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end BKFTorus.Proofs
