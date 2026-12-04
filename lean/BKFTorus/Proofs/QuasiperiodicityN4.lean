module

/-
BKFTorus/Proofs/QuasiperiodicityN4.lean — Section 5.2 & Proposition 5.2:
Quartic (n = 4) unfolded (TS_4) system on S_{1/2}^{(4)}, coupled strict 1/2-contraction
L_4 on (H^{∞,odd}_{1/10})² (34560 C₀ ε₀ ≤ 1), simultaneous central-inversion zero-defect
Γ_sq-quasiperiodicity, D_4 symmetries, and uniform Lipschitz stability in (gA, gB).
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

/-! ### 1. Shrunk local `Ψ₄⁻¹` normal-form package (independent of `gA, gB, ε`) -/

/-- Base normal-form angles `(π/2, 0, -π/4, π/4)` for `n = 4`. -/
noncomputable def phi0Base4 : Fin 4 → ℝ := ![Real.pi / 2, 0, -(Real.pi / 4), Real.pi / 4]

/-- Bundled shrunk normal-form inverse `Ψ₄⁻¹` on `closedComplexPolydisk (fun _ => 1) δ1`
together with all `C¹`/Lipschitz bounds, Tsarev hypotheses, reality, and `D_4` symmetries. -/
structure Psi4BaseData where
  δ0 : ℝ
  δ1 : ℝ
  hδ1_pos : 0 < δ1
  hδ1_lt : δ1 < δ0
  h2δ1_lt : 2 * δ1 < δ0
  hδ0_lt : δ0 < 1 / 4
  w0NF : (Fin 4 → ℂ) → ℂ
  uNF : (Fin 4 → ℂ) → ℂ
  vNF : (Fin 4 → ℂ) → ℂ
  ΛNF : (Fin 4 → ℂ) → ℂ
  θNF : Fin 4 → (Fin 4 → ℂ) → ℂ
  φNF : Fin 4 → (Fin 4 → ℂ) → ℂ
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
  u_holo : DifferentiableOn ℂ uNF (complexPolydisk (fun _ => 1) δ0)
  v_holo : DifferentiableOn ℂ vNF (complexPolydisk (fun _ => 1) δ0)
  Λ_holo : DifferentiableOn ℂ ΛNF (complexPolydisk (fun _ => 1) δ0)
  θ_holo : ∀ i, DifferentiableOn ℂ (θNF i) (complexPolydisk (fun _ => 1) δ0)
  φ_holo : ∀ i, DifferentiableOn ℂ (φNF i) (complexPolydisk (fun _ => 1) δ0)
  base_vals : w0NF (fun _ => 1) = 0 ∧ uNF (fun _ => 1) = 0 ∧ vNF (fun _ => 1) = 0 ∧ ΛNF (fun _ => 1) = 1
  θ_base : θNF 0 (fun _ => 1) = 0 ∧ θNF 1 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧
           θNF 2 (fun _ => 1) = (Real.pi / 4 : ℝ) ∧ θNF 3 (fun _ => 1) = (3 * Real.pi / 4 : ℝ)
  crit : ∀ R ∈ closedComplexPolydisk (fun _ => 1) (2 * δ1), ∀ i : Fin 4,
    deriv (g4Profile (w0NF R) (uNF R) (vNF R)) (θNF i R) = 0
  real_eqs : ∀ R : Fin 4 → ℝ, (∀ j, |R j - 1| ≤ 2 * δ1) →
    let rc : Fin 4 → ℂ := fun j => (R j : ℂ)
    (w0NF rc).im = 0 ∧ (uNF rc).im = 0 ∧ (vNF rc).im = 0 ∧ (ΛNF rc).im = 0 ∧
    1 / 2 < (ΛNF rc).re ∧
    (∀ i : Fin 4, (θNF i rc).im = 0 ∧ (φNF i rc).im = 0) ∧
    ((ΛNF rc).re) ^ 2 * (g4Profile (w0NF rc) (uNF rc) (vNF rc) (θNF 0 rc)).re = R 0 ∧
    ((ΛNF rc).re) ^ 2 * (g4Profile (w0NF rc) (uNF rc) (vNF rc) (θNF 1 rc)).re = R 1 ∧
    -((ΛNF rc).re) ^ 2 * (g4Profile (w0NF rc) (uNF rc) (vNF rc) (θNF 2 rc)).re = R 2 ∧
    -((ΛNF rc).re) ^ 2 * (g4Profile (w0NF rc) (uNF rc) (vNF rc) (θNF 3 rc)).re = R 3
  φ_eq_θ : ∀ R ∈ closedComplexPolydisk (fun _ => 1) (2 * δ1),
    φNF 0 R = θNF 0 R + (Real.pi / 2 : ℝ) ∧
    φNF 1 R = θNF 1 R - (Real.pi / 2 : ℝ) ∧
    φNF 2 R = θNF 2 R - (Real.pi / 2 : ℝ) ∧
    φNF 3 R = θNF 3 R - (Real.pi / 2 : ℝ)
  Λ_quad : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖ΛNF R - (1 + (1 / 8 : ℂ) * ∑ j : Fin 4, (R j - 1))‖ ≤
      Cquad * (∑ j : Fin 4, ‖R j - 1‖) ^ 2
  φ_close : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖φNF i R - (phi0Base4 i : ℂ)‖ < Real.pi / 12
  sin_lower : ∀ i j, i ≠ j → ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    (1 / 2 : ℝ) ≤ ‖Complex.sin (φNF j R - φNF i R)‖
  cos_upper : ∀ i j, i ≠ j → ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖Complex.cos (φNF j R - φNF i R)‖ ≤ 2
  sin_θ_ne : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk (fun _ => 1) (2 * δ1),
    Complex.sin (θNF j R - θNF i R) ≠ 0
  Λ_real_der_ne : ∀ i : Fin 4, ∀ R ∈ realPolydisk (fun _ => 1) (2 * δ1),
    fderiv ℝ (fun X : Fin 4 → ℝ => (ΛNF (fun j => (X j : ℂ))).re) R (Pi.single i 1) ≠ 0
  g4_second_deriv_ne : ∀ i : Fin 4, ∀ R ∈ realPolydisk (fun _ => 1) (2 * δ1),
    let rc : Fin 4 → ℂ := fun j => (R j : ℂ)
    let gR : ℝ → ℝ := tsarevNormalG 4 1 ⟨(uNF rc).re, -(vNF rc).re⟩ ![(w0NF rc).re]
    deriv (deriv gR) (θNF i rc).re ≠ 0
  D4_sym : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    let R_Sy : Fin 4 → ℂ := ![R 0, R 1, R 3, R 2]
    let R_Sxy : Fin 4 → ℂ := ![R 1, R 0, R 2, R 3]
    ΛNF R_Sy = ΛNF R ∧ ΛNF R_Sxy = ΛNF R ∧
    θNF 0 R_Sy = -θNF 0 R ∧ θNF 1 R_Sy = (Real.pi : ℝ) - θNF 1 R ∧
    θNF 2 R_Sy = (Real.pi : ℝ) - θNF 3 R ∧ θNF 3 R_Sy = (Real.pi : ℝ) - θNF 2 R ∧
    θNF 0 R_Sxy = (Real.pi / 2 : ℝ) - θNF 1 R ∧ θNF 1 R_Sxy = (Real.pi / 2 : ℝ) - θNF 0 R ∧
    θNF 2 R_Sxy = (Real.pi / 2 : ℝ) - θNF 2 R ∧ θNF 3 R_Sxy = (3 * Real.pi / 2 : ℝ) - θNF 3 R
  φ_conj : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    starRingEnd ℂ (φNF i (fun j => starRingEnd ℂ (R j))) = φNF i R
  φ_der_bound : ∀ i j : Fin 4, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖fderiv ℂ (φNF i) R (Pi.single j 1)‖ ≤ Mφ_der
  φ_lip : ∀ i : Fin 4, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1, ‖φNF i R₁ - φNF i R₂‖ ≤ Kφ * ‖R₁ - R₂‖
  φ_der_lip : ∀ i j : Fin 4, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖fderiv ℂ (φNF i) R₁ (Pi.single j 1) - fderiv ℂ (φNF i) R₂ (Pi.single j 1)‖ ≤ Kφ_der * ‖R₁ - R₂‖
  Λ_lip : ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1, ‖ΛNF R₁ - ΛNF R₂‖ ≤ KΛ * ‖R₁ - R₂‖

private lemma tsarevNormalG_eq_g4Profile_re (w0 u v t : ℝ) :
    tsarevNormalG 4 1 ⟨u, -v⟩ ![w0] t = (g4Profile (w0 : ℂ) (u : ℂ) (v : ℂ) (t : ℂ)).re := by
  unfold tsarevNormalG tsarevNormalF g4Profile evalHomogMom
  have hcos2 : Complex.cos (2 * (t : ℂ)) = (Real.cos (2 * t) : ℂ) := by
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  have hsin2 : Complex.sin (2 * (t : ℂ)) = (Real.sin (2 * t) : ℂ) := by
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  have hcos4 : Complex.cos (4 * (t : ℂ)) = (Real.cos (4 * t) : ℂ) := by
    rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  rw [hcos2, hsin2, hcos4]
  have hu : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
  have hp2 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 2 = ⟨Real.cos (2 * t), Real.sin (2 * t)⟩ := by
    rw [hu, ← Complex.exp_nat_mul,
      show (2 : ℕ) * ((t : ℂ) * Complex.I) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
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
  have hc2 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hsum : (∑ x : Fin (4 - 4 + 1), ![w0] x * Real.cos t ^ (x : ℕ) * Real.sin t ^ (4 - 4 - (x : ℕ))) = w0 := by
    simp
  simp only [hp2, hp4, show 4 ≤ 4 by decide, ↓reduceIte, hsum, Complex.add_re, Complex.mul_re,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hc2]
  ring

private lemma deriv_g4_real (w0 u v t : ℝ) :
    HasDerivAt (fun x : ℝ => tsarevNormalG 4 1 ⟨u, -v⟩ ![w0] x)
      (-2 * u * Real.sin (2 * t) + 2 * v * Real.cos (2 * t) - 4 * Real.sin (4 * t)) t := by
  have heq : (fun x : ℝ => tsarevNormalG 4 1 ⟨u, -v⟩ ![w0] x) =
      (fun x : ℝ => w0 + u * Real.cos (2 * x) + v * Real.sin (2 * x) + Real.cos (4 * x)) := by
    funext x
    rw [tsarevNormalG_eq_g4Profile_re]
    unfold g4Profile
    rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring,
      show (4 : ℂ) * (x : ℂ) = ((4 * x : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      mul_zero, sub_zero]
  rw [heq]
  have ha2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have ha4 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have h1 := ((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul u
  have h2 := ((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul v
  have h3 := (Real.hasDerivAt_cos (4 * t)).comp t ha4
  have h : HasDerivAt (fun x : ℝ => w0 + u * Real.cos (2 * x) + v * Real.sin (2 * x) + Real.cos (4 * x))
      (0 + u * (-Real.sin (2 * t) * 2) + v * (Real.cos (2 * t) * 2) + -Real.sin (4 * t) * 4) t :=
    (((hasDerivAt_const t w0).add h1).add h2).add h3
  convert h using 1; ring

private lemma deriv_g4Profile_complex (w0 u v θ : ℂ) :
    deriv (g4Profile w0 u v) θ =
      -2 * u * Complex.sin (2 * θ) + 2 * v * Complex.cos (2 * θ) - 4 * Complex.sin (4 * θ) := by
  have ha2 : HasDerivAt (fun w : ℂ => 2 * w) 2 θ := by simpa using (hasDerivAt_id θ).const_mul (2 : ℂ)
  have ha4 : HasDerivAt (fun w : ℂ => 4 * w) 4 θ := by simpa using (hasDerivAt_id θ).const_mul (4 : ℂ)
  have h1 := ((Complex.hasDerivAt_cos (2 * θ)).comp θ ha2).const_mul u
  have h2 := ((Complex.hasDerivAt_sin (2 * θ)).comp θ ha2).const_mul v
  have h3 := (Complex.hasDerivAt_cos (4 * θ)).comp θ ha4
  have h : HasDerivAt (g4Profile w0 u v)
      (0 + u * (-Complex.sin (2 * θ) * 2) + v * (Complex.cos (2 * θ) * 2) + -Complex.sin (4 * θ) * 4) θ :=
    (((hasDerivAt_const θ w0).add h1).add h2).add h3
  rw [h.deriv]; ring

private lemma deriv2_g4_real (w0 u v t : ℝ) :
    deriv (deriv (fun x : ℝ => tsarevNormalG 4 1 ⟨u, -v⟩ ![w0] x)) t =
      -4 * u * Real.cos (2 * t) - 4 * v * Real.sin (2 * t) - 16 * Real.cos (4 * t) := by
  have hd1 : deriv (fun x : ℝ => tsarevNormalG 4 1 ⟨u, -v⟩ ![w0] x) =
      (fun x : ℝ => -2 * u * Real.sin (2 * x) + 2 * v * Real.cos (2 * x) - 4 * Real.sin (4 * x)) :=
    funext (fun x => (deriv_g4_real w0 u v x).deriv)
  rw [hd1]
  have ha2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have ha4 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have h1 := ((Real.hasDerivAt_sin (2 * t)).comp t ha2).const_mul (-2 * u)
  have h2 := ((Real.hasDerivAt_cos (2 * t)).comp t ha2).const_mul (2 * v)
  have h3 := ((Real.hasDerivAt_sin (4 * t)).comp t ha4).const_mul (4 : ℝ)
  have h : HasDerivAt (fun x : ℝ => -2 * u * Real.sin (2 * x) + 2 * v * Real.cos (2 * x) - 4 * Real.sin (4 * x))
      (-2 * u * (Real.cos (2 * t) * 2) + 2 * v * (-Real.sin (2 * t) * 2) - 4 * (Real.cos (4 * t) * 4)) t :=
    (h1.add h2).sub h3
  rw [h.deriv]; ring

/-- Existence of the shrunk `Ψ₄⁻¹` normal-form package `Psi4BaseData`. -/
lemma exists_psi4BaseData : Nonempty Psi4BaseData := by
  obtain ⟨δ0, ⟨hδ0_pos, hδ0_lt⟩, w0Inv, uInv, vInv, ΛInv, θInv, φInv,
    _hdet, hJ4, hbase, hθbase, hcrit, hreal, hφeq,
    hw0_holo, hu_holo, hv_holo, hΛ_holo, hθφ_holo, ⟨Cquad, hCquad⟩,
    hsin_lo, hD4⟩ := sec5_1_psi4_inversion_proved
  have hQopen : IsOpen (complexPolydisk (fun _ : Fin 4 => (1 : ℝ)) δ0) :=
    isOpen_complexPolydisk _ _
  have h1_mem : (fun _ : Fin 4 => (1 : ℂ)) ∈ complexPolydisk (fun _ : Fin 4 => (1 : ℝ)) δ0 := by
    intro j; simp [hδ0_pos]
  have hφ_cont : ∀ i, ContinuousAt (φInv i) (fun _ => 1) := fun i =>
    ((hθφ_holo i).2.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hθ_cont : ∀ i, ContinuousAt (θInv i) (fun _ => 1) := fun i =>
    ((hθφ_holo i).1.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hu_cont : ContinuousAt uInv (fun _ => 1) :=
    (hu_holo.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hv_cont : ContinuousAt vInv (fun _ => 1) :=
    (hv_holo.differentiableAt (hQopen.mem_nhds h1_mem)).continuousAt
  have hΛ_an : AnalyticOnNhd ℂ ΛInv (complexPolydisk (fun _ => 1) δ0) :=
    analyticOnNhd_of_differentiableOn_fin hQopen hΛ_holo
  have hΛ_fd_cont : ContinuousAt (fderiv ℂ ΛInv) (fun _ => 1) :=
    ((hΛ_an.contDiffOn hQopen.uniqueDiffOn : ContDiffOn ℂ 1 ΛInv _).continuousOn_fderiv_of_isOpen
      hQopen (by norm_num)).continuousAt (hQopen.mem_nhds h1_mem)
  have hφ_base : ∀ i : Fin 4, φInv i (fun _ => 1) = (phi0Base4 i : ℂ) := by
    have h1_QC : (fun _ : Fin 4 => (1 : ℂ)) ∈ {R : Fin 4 → ℂ | ∀ j, ‖R j - 1‖ ≤ δ0} :=
      fun _ => by simp [hδ0_pos.le]
    have hφ1 := hφeq (fun _ => 1) h1_QC
    intro i; fin_cases i <;> dsimp
    · rw [hφ1.1, hθbase.1]; simp [phi0Base4]
    · rw [hφ1.2.1, hθbase.2.1]; simp [phi0Base4]
    · rw [hφ1.2.2.1, hθbase.2.2.1]; simp [phi0Base4]; ring
    · rw [hφ1.2.2.2, hθbase.2.2.2]; simp [phi0Base4]; ring
  have hΛ_der_base : ∀ i : Fin 4, fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1) = (1 / 8 : ℂ) := by
    intro i
    have hJ := hJ4 (Pi.single i 1)
    let wv := fderiv ℂ (fun R => ![w0Inv R, uInv R, vInv R, ΛInv R]) (fun _ => 1) (Pi.single i 1)
    have hΛw : wv 3 = fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1) := by
      have hproj : HasFDerivAt (fun v : Fin 4 → ℂ => v 3) (ContinuousLinearMap.proj (R := ℂ) 3)
          (![w0Inv (fun _ => 1), uInv (fun _ => 1), vInv (fun _ => 1), ΛInv (fun _ => 1)]) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3).hasFDerivAt
      have hvec : DifferentiableAt ℂ (fun R => ![w0Inv R, uInv R, vInv R, ΛInv R]) (fun _ => 1) := by
        rw [differentiableAt_pi]
        intro j; fin_cases j
        · exact hw0_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hu_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hv_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hΛ_holo.differentiableAt (hQopen.mem_nhds h1_mem)
      have hcomp := (hproj.comp (fun _ => 1) hvec.hasFDerivAt).fderiv
      have heq : ((fun v : Fin 4 → ℂ => v 3) ∘ fun R => ![w0Inv R, uInv R, vInv R, ΛInv R]) = ΛInv := by
        funext R; simp
      rw [heq] at hcomp
      exact (congrArg (fun L => L (Pi.single i 1)) hcomp).symm
    have h0 := congrFun hJ 0
    have h1 := congrFun hJ 1
    have h2 := congrFun hJ 2
    have h3 := congrFun hJ 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map] at h0 h1 h2 h3
    have hsum : (Pi.single i (1 : ℂ) : Fin 4 → ℂ) 0 + (Pi.single i (1 : ℂ) : Fin 4 → ℂ) 1 +
        (Pi.single i (1 : ℂ) : Fin 4 → ℂ) 2 + (Pi.single i (1 : ℂ) : Fin 4 → ℂ) 3 = 1 := by
      fin_cases i <;> simp
    have hadd : (8 : ℂ) * wv 3 = 1 := by
      have hlin := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2) h3
      rw [hsum] at hlin
      dsimp only [wv]
      linear_combination hlin
    rw [← hΛw]
    linear_combination (1 / 8 : ℂ) * hadd
  have hcond_open : ∀ᶠ R in nhds (fun _ : Fin 4 => (1 : ℂ)),
      (∀ i : Fin 4, ‖φInv i R - (phi0Base4 i : ℂ)‖ < Real.pi / 12) ∧
      (∀ i j : Fin 4, i ≠ j → ‖Complex.cos (φInv j R - φInv i R)‖ ≤ 2) ∧
      (∀ i : Fin 4, (1 / 16 : ℝ) < (fderiv ℂ ΛInv R (Pi.single i 1)).re) ∧
      (∀ i : Fin 4,
        1 < |-4 * (uInv R).re * Real.cos (2 * (θInv i R).re) -
          4 * (vInv R).re * Real.sin (2 * (θInv i R).re) - 16 * Real.cos (4 * (θInv i R).re)|) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · rw [Filter.eventually_all]; intro i
      have h : ContinuousAt (fun R => ‖φInv i R - (phi0Base4 i : ℂ)‖) (fun _ => 1) :=
        ((hφ_cont i).sub continuousAt_const).norm
      have h0 : ‖φInv i (fun _ => 1) - (phi0Base4 i : ℂ)‖ < Real.pi / 12 := by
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
      have h0 : (1 / 16 : ℝ) < (fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1)).re := by
        rw [hΛ_der_base i]; norm_num
      exact h.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
    · rw [Filter.eventually_all]; intro i
      let expr : (Fin 4 → ℂ) → ℝ := fun R =>
        |-4 * (uInv R).re * Real.cos (2 * (θInv i R).re) -
          4 * (vInv R).re * Real.sin (2 * (θInv i R).re) - 16 * Real.cos (4 * (θInv i R).re)|
      have hcont_e : ContinuousAt expr (fun _ => 1) := by
        have hu' := Complex.continuous_re.continuousAt.comp hu_cont
        have hv' := Complex.continuous_re.continuousAt.comp hv_cont
        have hθ' := Complex.continuous_re.continuousAt.comp (hθ_cont i)
        exact ((((continuousAt_const.mul hu').mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hθ'))).sub
          ((continuousAt_const.mul hv').mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hθ')))).sub
          (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hθ')))).abs
      have h0 : 1 < expr (fun _ => 1) := by
        dsimp only [expr]
        rw [hbase.2.1, hbase.2.2.1]
        simp only [Complex.zero_re, mul_zero, zero_mul, sub_zero, zero_sub, abs_neg]
        fin_cases i <;> dsimp
        · rw [hθbase.1]; simp
        · rw [hθbase.2.1]; simp only [Complex.ofReal_re]
          rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num
        · rw [hθbase.2.2.1]; simp only [Complex.ofReal_re]
          rw [show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]; norm_num
        · rw [hθbase.2.2.2]; simp only [Complex.ofReal_re]
          rw [show 4 * (3 * Real.pi / 4) = (Real.pi + Real.pi) + Real.pi by ring,
            Real.cos_add_pi, Real.cos_add_pi, Real.cos_pi]; norm_num
      exact hcont_e.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hcond_open
  obtain ⟨ρ, hρ_pos, hρ⟩ := hcond_open
  let δ1 : ℝ := min (δ0 / 4) (ρ / 4)
  have hδ1_pos : 0 < δ1 := lt_min (by linarith) (by linarith)
  have h2δ1_lt : 2 * δ1 < δ0 := by linarith [min_le_left (δ0 / 4) (ρ / 4)]
  have hδ1_lt : δ1 < δ0 := by linarith
  have h2δ1_lt_ρ : 2 * δ1 < ρ := by linarith [min_le_right (δ0 / 4) (ρ / 4)]
  have hsub_ρ : ∀ R ∈ complexPolydisk (fun _ : Fin 4 => (1 : ℝ)) (2 * δ1),
      dist R (fun _ => 1) < ρ := by
    intro R hR; rw [dist_eq_norm, pi_norm_lt_iff hρ_pos]; intro j; exact (hR j).trans h2δ1_lt_ρ
  have hclosed_in_2δ1 : closedComplexPolydisk (fun _ : Fin 4 => (1 : ℝ)) δ1 ⊆
      complexPolydisk (fun _ : Fin 4 => (1 : ℝ)) (2 * δ1) :=
    closedComplexPolydisk_subset_open (by linarith)
  have h2closed_in_QC : ∀ R ∈ closedComplexPolydisk (fun _ : Fin 4 => (1 : ℝ)) (2 * δ1),
      ∀ j, ‖R j - 1‖ ≤ δ0 := fun R hR j => (hR j).trans h2δ1_lt.le
  have hclosed_in_QC : ∀ R ∈ closedComplexPolydisk (fun _ : Fin 4 => (1 : ℝ)) δ1,
      ∀ j, ‖R j - 1‖ ≤ δ0 := fun R hR j => (hR j).trans hδ1_lt.le
  obtain ⟨_, KΛ, _, _, _, hKΛ_nn, _, _, _, hΛ_lip, _, _⟩ :=
    polydisk_holo_bounds_and_lipschitz hδ1_pos hδ1_lt hΛ_holo
  have hφ_bds : ∀ i : Fin 4, ∃ Kφ M1 K1 : ℝ, 0 ≤ Kφ ∧ 0 ≤ M1 ∧ 0 ≤ K1 ∧
      (∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖φInv i R₁ - φInv i R₂‖ ≤ Kφ * ‖R₁ - R₂‖) ∧
      (∀ j : Fin 4, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖fderiv ℂ (φInv i) R (Pi.single j 1)‖ ≤ M1) ∧
      (∀ j : Fin 4, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖fderiv ℂ (φInv i) R₁ (Pi.single j 1) - fderiv ℂ (φInv i) R₂ (Pi.single j 1)‖ ≤ K1 * ‖R₁ - R₂‖) := by
    intro i
    obtain ⟨_, K, M1, K1, _, hK, hM1, hK1, _, hlip, hder, hdlip⟩ :=
      polydisk_holo_bounds_and_lipschitz hδ1_pos hδ1_lt (hθφ_holo i).2
    exact ⟨K, M1, K1, hK, hM1, hK1, hlip, hder, hdlip⟩
  choose Kφ_f M1_f K1_f hKφ_f hM1_f hK1_f hφ_lip_f hφ_der_f hφ_dlip_f using hφ_bds
  let Kφ : ℝ := max (max (Kφ_f 0) (Kφ_f 1)) (max (Kφ_f 2) (Kφ_f 3))
  let Mφ_der : ℝ := max (max (M1_f 0) (M1_f 1)) (max (M1_f 2) (M1_f 3))
  let Kφ_der : ℝ := max (max (K1_f 0) (K1_f 1)) (max (K1_f 2) (K1_f 3))
  have hKφ_le : ∀ i, Kφ_f i ≤ Kφ := fun i => by fin_cases i <;> simp [Kφ]
  have hM1_le : ∀ i, M1_f i ≤ Mφ_der := fun i => by fin_cases i <;> simp [Mφ_der]
  have hK1_le : ∀ i, K1_f i ≤ Kφ_der := fun i => by fin_cases i <;> simp [Kφ_der]
  have hφ_conj : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
      starRingEnd ℂ (φInv i (fun j => starRingEnd ℂ (R j))) = φInv i R := by
    intro i R hR
    refine holo_conj_of_real_on_polydisk hδ0_pos (hθφ_holo i).2 ?_ R
      (closedComplexPolydisk_subset_open hδ1_lt hR)
    intro X hX
    exact ((hreal X (fun j => (hX j).le)).2.2.2.2.2.1 i).2
  have hΛ_an_re := analyticOnNhd_re_of_holo_realPolydisk hδ0_pos hΛ_holo
    (fun X hX => (hreal X (fun j => (hX j).le)).2.2.2.1)
  refine ⟨{
    δ0 := δ0
    δ1 := δ1
    hδ1_pos := hδ1_pos
    hδ1_lt := hδ1_lt
    h2δ1_lt := h2δ1_lt
    hδ0_lt := hδ0_lt
    w0NF := w0Inv
    uNF := uInv
    vNF := vInv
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
    u_holo := hu_holo
    v_holo := hv_holo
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
      have hdiff_sin : ‖Complex.sin (θInv j R - θInv i R)‖ = ‖Complex.sin (φInv j R - φInv i R)‖ := by
        fin_cases i <;> fin_cases j <;> dsimp
        · exact absurd rfl hij
        · rw [hφR.1, hφR.2.1, show θInv 1 R - (Real.pi / 2 : ℝ) - (θInv 0 R + (Real.pi / 2 : ℝ)) =
            (θInv 1 R - θInv 0 R) - Real.pi by push_cast; ring, Complex.sin_sub_pi, norm_neg]
        · rw [hφR.1, hφR.2.2.1, show θInv 2 R - (Real.pi / 2 : ℝ) - (θInv 0 R + (Real.pi / 2 : ℝ)) =
            (θInv 2 R - θInv 0 R) - Real.pi by push_cast; ring, Complex.sin_sub_pi, norm_neg]
        · rw [hφR.1, hφR.2.2.2, show θInv 3 R - (Real.pi / 2 : ℝ) - (θInv 0 R + (Real.pi / 2 : ℝ)) =
            (θInv 3 R - θInv 0 R) - Real.pi by push_cast; ring, Complex.sin_sub_pi, norm_neg]
        · rw [hφR.1, hφR.2.1, show θInv 0 R + (Real.pi / 2 : ℝ) - (θInv 1 R - (Real.pi / 2 : ℝ)) =
            (θInv 0 R - θInv 1 R) + Real.pi by push_cast; ring, Complex.sin_add_pi, norm_neg]
        · exact absurd rfl hij
        · rw [hφR.2.1, hφR.2.2.1]; ring_nf
        · rw [hφR.2.1, hφR.2.2.2]; ring_nf
        · rw [hφR.1, hφR.2.2.1, show θInv 0 R + (Real.pi / 2 : ℝ) - (θInv 2 R - (Real.pi / 2 : ℝ)) =
            (θInv 0 R - θInv 2 R) + Real.pi by push_cast; ring, Complex.sin_add_pi, norm_neg]
        · rw [hφR.2.1, hφR.2.2.1]; ring_nf
        · exact absurd rfl hij
        · rw [hφR.2.2.1, hφR.2.2.2]; ring_nf
        · rw [hφR.1, hφR.2.2.2, show θInv 0 R + (Real.pi / 2 : ℝ) - (θInv 3 R - (Real.pi / 2 : ℝ)) =
            (θInv 0 R - θInv 3 R) + Real.pi by push_cast; ring, Complex.sin_add_pi, norm_neg]
        · rw [hφR.2.1, hφR.2.2.2]; ring_nf
        · rw [hφR.2.2.1, hφR.2.2.2]; ring_nf
        · exact absurd rfl hij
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
    g4_second_deriv_ne := by
      intro i R hR
      dsimp only
      rw [deriv2_g4_real]
      have hRc : (fun j => (R j : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * δ1) := by
        intro j
        show ‖(R j : ℂ) - ((1 : ℝ) : ℂ)‖ < 2 * δ1
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hR j
      have hgt := (hρ (hsub_ρ _ hRc)).2.2.2 i
      intro hz; rw [hz, abs_zero] at hgt; linarith
    D4_sym := fun R hR => hD4 R (hclosed_in_QC R hR)
    φ_conj := hφ_conj
    φ_der_bound := fun i j R hR => (hφ_der_f i j R hR).trans (hM1_le i)
    φ_lip := fun i R₁ h1 R₂ h2 =>
      (hφ_lip_f i R₁ h1 R₂ h2).trans (mul_le_mul_of_nonneg_right (hKφ_le i) (norm_nonneg _))
    φ_der_lip := fun i j R₁ h1 R₂ h2 =>
      (hφ_dlip_f i j R₁ h1 R₂ h2).trans (mul_le_mul_of_nonneg_right (hK1_le i) (norm_nonneg _))
    Λ_lip := hΛ_lip
  }⟩

/-! ### 2. Unfolded `(TS_4)` system `mkSys4` and its symmetries -/

/-- Uniform `(TS_4)` constant `C0` depending ONLY on `Psi4BaseData` and profile bound `M`. -/
noncomputable def C0OfN4 (B : Psi4BaseData) (M : ℝ) : ℝ :=
  12 * B.Mφ_der * M + 1

lemma C0OfN4_pos (B : Psi4BaseData) {M : ℝ} (hM : 0 ≤ M) : 0 < C0OfN4 B M := by
  unfold C0OfN4; have := B.hMφ_der_nonneg; positivity

/-- Scale factors `(1, 1, √2, √2)` for the four quartic coordinates. -/
noncomputable def scale4 : Fin 4 → ℝ := ![1, 1, Real.sqrt 2, Real.sqrt 2]

/-- Unfolded Riemann-invariant map `ξ ↦ (1 + ε gA(ξ_0), 1 + ε gA(ξ_1), 1 + ε gB(√2 ξ_2), 1 + ε gB(√2 ξ_3))`. -/
noncomputable def eval4 (gA gB : AdmissibleProfile) (ε : ℝ) (ξ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun j => if (j : ℕ) < 2 then 1 + (ε : ℂ) * gA (ξ j) else 1 + (ε : ℂ) * gB ((Real.sqrt 2 : ℂ) * ξ j)

private lemma sqrt2_half_add_quarter_lt_one : Real.sqrt 2 * (1 / 2 : ℝ) + (1 / 4 : ℝ) < 1 := by
  have h1 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma eval4_mem_closed (B : Psi4BaseData) {M : ℝ} (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) {ξ : Fin 4 → ℂ} (hξ : ξ ∈ stripD 4) :
    eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
  intro j
  have hM : 0 ≤ M := le_trans (norm_nonneg (gA 0)) (hgA 0 (by simp [stripOne]))
  have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 2) (r := 1 / 4)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
  by_cases hj : (j : ℕ) < 2
  · have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [eval4, ite_eq_left_iff.mpr (fun h => absurd hj h), Complex.ofReal_one,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (hgA _ hj1) hε).trans hεM
  · simp only [eval4, ite_eq_right_iff.mpr (fun h => absurd h hj), Complex.ofReal_one,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    exact (mul_le_mul_of_nonneg_left (hscB.2.2.1 (ξ j) (hξ j)) hε).trans hεM

lemma eval4_diff_on (gA gB : AdmissibleProfile) (ε : ℝ) :
    DifferentiableOn ℂ (eval4 gA gB ε) (stripD 4) := by
  intro ξ hξ
  rw [differentiableWithinAt_pi]
  intro j
  by_cases hj : (j : ℕ) < 2
  · have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num : (1 / 2 : ℝ) < 1)
    have hg_at : DifferentiableAt ℂ gA (ξ j) := gA.holo.differentiableAt (isOpen_stripOne.mem_nhds hj1)
    have hproj : DifferentiableAt ℂ (fun η : Fin 4 → ℂ => η j) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).differentiableAt
    have heq : (fun η => eval4 gA gB ε η j) = fun η => 1 + (ε : ℂ) * gA (η j) := by
      funext η; simp [eval4, hj]
    rw [heq]
    exact ((differentiableAt_const (1 : ℂ)).add
      ((differentiableAt_const (ε : ℂ)).mul (hg_at.comp ξ hproj))).differentiableWithinAt
  · have hmem : (Real.sqrt 2 : ℂ) * ξ j ∈ stripOne := by
      show |((Real.sqrt 2 : ℂ) * ξ j).im| < 1
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      have h1 : |(ξ j).im| < 1 / 2 := hξ j
      have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [abs_nonneg (ξ j).im]
    have hg_at : DifferentiableAt ℂ gB ((Real.sqrt 2 : ℂ) * ξ j) :=
      gB.holo.differentiableAt (isOpen_stripOne.mem_nhds hmem)
    have hproj : DifferentiableAt ℂ (fun η : Fin 4 → ℂ => (Real.sqrt 2 : ℂ) * η j) ξ :=
      (differentiableAt_const _).mul
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).differentiableAt
    have heq : (fun η => eval4 gA gB ε η j) = fun η => 1 + (ε : ℂ) * gB ((Real.sqrt 2 : ℂ) * η j) := by
      funext η; simp [eval4, hj]
    rw [heq]
    exact ((differentiableAt_const (1 : ℂ)).add
      ((differentiableAt_const (ε : ℂ)).mul (hg_at.comp ξ hproj))).differentiableWithinAt

/-- Coordinate derivative of `eval4`: `ε * gA'(ξ_j)` for `j < 2`, `ε * (gB(√2 ·))'(ξ_j)` for `j ≥ 2`. -/
noncomputable def eval4CoordDeriv (gA gB : AdmissibleProfile) (ε : ℝ) (j : Fin 4) (z : ℂ) : ℂ :=
  if (j : ℕ) < 2 then (ε : ℂ) * deriv gA z else (ε : ℂ) * deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) z

lemma fderiv_comp_eval4 {f : (Fin 4 → ℂ) → ℂ} {δ0 : ℝ}
    (hf : DifferentiableOn ℂ f (complexPolydisk (fun _ => 1) δ0))
    (gA gB : AdmissibleProfile) (ε : ℝ) {ξ : Fin 4 → ℂ} (hξ : ξ ∈ stripD 4)
    (hmaps : eval4 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) δ0) (j : Fin 4) :
    fderiv ℂ (fun η => f (eval4 gA gB ε η)) ξ (Pi.single j 1) =
      fderiv ℂ f (eval4 gA gB ε ξ) (Pi.single j 1) * eval4CoordDeriv gA gB ε j (ξ j) := by
  have hQopen : IsOpen (complexPolydisk (fun _ : Fin 4 => (1 : ℝ)) δ0) := isOpen_complexPolydisk _ _
  have hf_at : DifferentiableAt ℂ f (eval4 gA gB ε ξ) := hf.differentiableAt (hQopen.mem_nhds hmaps)
  have hEv_fderiv : HasFDerivAt (eval4 gA gB ε)
      (ContinuousLinearMap.pi fun m =>
        eval4CoordDeriv gA gB ε m (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m) ξ := by
    rw [hasFDerivAt_pi]
    intro m
    have hproj : HasFDerivAt (fun η : Fin 4 → ℂ => η m)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m).hasFDerivAt
    by_cases hm : (m : ℕ) < 2
    · have hm1 : ξ m ∈ stripOne := lt_trans (hξ m) (by norm_num : (1 / 2 : ℝ) < 1)
      have hg_at : HasDerivAt gA (deriv gA (ξ m)) (ξ m) :=
        (gA.holo.differentiableAt (isOpen_stripOne.mem_nhds hm1)).hasDerivAt
      have h1 : HasFDerivAt (fun η : Fin 4 → ℂ => gA (η m))
          (deriv gA (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m) ξ := by
        have hc : HasFDerivAt (fun η : Fin 4 → ℂ => gA (η m))
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv gA (ξ m))).comp
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m)) ξ :=
          hg_at.hasFDerivAt.comp ξ hproj
        convert hc using 1; ext v; simp [mul_comm]
      have h3 := (h1.const_mul (ε : ℂ)).const_add (1 : ℂ)
      convert h3 using 1
      · funext η; simp [eval4, hm]
      · simp only [eval4CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hm h), mul_smul]
    · have hmem : (Real.sqrt 2 : ℂ) * ξ m ∈ stripOne := by
        show |((Real.sqrt 2 : ℂ) * ξ m).im| < 1
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        have h1 : |(ξ m).im| < 1 / 2 := hξ m
        have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        nlinarith [abs_nonneg (ξ m).im]
      have hg_sc : DifferentiableAt ℂ (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ m) :=
        (gB.holo.differentiableAt (isOpen_stripOne.mem_nhds hmem)).comp (ξ m)
          ((differentiableAt_const _).mul differentiableAt_id)
      have h1 : HasFDerivAt (fun η : Fin 4 → ℂ => gB ((Real.sqrt 2 : ℂ) * η m))
          (deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ m) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m) ξ := by
        have hc : HasFDerivAt (fun η : Fin 4 → ℂ => gB ((Real.sqrt 2 : ℂ) * η m))
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ m))).comp
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m)) ξ :=
          HasFDerivAt.comp (f := fun η : Fin 4 → ℂ => η m)
            (g := fun w : ℂ => gB ((Real.sqrt 2 : ℂ) * w)) ξ hg_sc.hasDerivAt.hasFDerivAt hproj
        convert hc using 1; ext v; simp [mul_comm]
      have h3 := (h1.const_mul (ε : ℂ)).const_add (1 : ℂ)
      convert h3 using 1
      · funext η; simp [eval4, hm]
      · simp only [eval4CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hm), mul_smul]
  have hcomp := (hf_at.hasFDerivAt.comp ξ hEv_fderiv).fderiv
  have hval := congrArg (fun L => L (Pi.single j 1)) hcomp
  rw [show fderiv ℂ (fun η => f (eval4 gA gB ε η)) ξ (Pi.single j 1) =
    (fderiv ℂ f (eval4 gA gB ε ξ) ∘L ContinuousLinearMap.pi fun m =>
      eval4CoordDeriv gA gB ε m (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m)
    (Pi.single j 1) from hval]
  have hvec : (ContinuousLinearMap.pi fun m =>
      eval4CoordDeriv gA gB ε m (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m)
      (Pi.single j 1) = eval4CoordDeriv gA gB ε j (ξ j) • (Pi.single j (1 : ℂ) : Fin 4 → ℂ) := by
    ext m; by_cases hm : m = j <;> simp [hm]
  simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul]
  ring

/-- Build the `CompatibleTS 4 (C0OfN4 B M) ε` system for any admissible profiles `gA, gB` bounded by `M`. -/
noncomputable def mkSys4 (B : Psi4BaseData) {M : ℝ} (hM : 0 ≤ M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    CompatibleTS 4 (C0OfN4 B M) ε where
  Γcoef := fun i j ξ =>
    fderiv ℂ (fun η => B.φNF i (eval4 gA gB ε η)) ξ (Pi.single j 1) /
      Complex.sin (B.φNF j (eval4 gA gB ε ξ) - B.φNF i (eval4 gA gB ε ξ))
  cCoef := fun i j ξ =>
    Complex.cos (B.φNF j (eval4 gA gB ε ξ) - B.φNF i (eval4 gA gB ε ξ))
  holo_Γ := by
    intro i j hij
    let φ : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m ξ => B.φNF m (eval4 gA gB ε ξ)
    have hUopen : IsOpen (stripD 4) := by
      have heq : stripD 4 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ξ hξ => eval4_mem_closed B gA gB hgA hgB hε hεM hξ
    have hEv_open : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
      fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
    have hφ_holo : ∀ m, DifferentiableOn ℂ (φ m) (stripD 4) := fun m =>
      (B.φ_holo m).comp (eval4_diff_on gA gB ε) hEv_open
    have hAn : AnalyticOnNhd ℂ (φ i) (stripD 4) :=
      analyticOnNhd_of_differentiableOn_fin hUopen (hφ_holo i)
    have hcd1 : ContDiffOn ℂ 1 (fderiv ℂ (φ i)) (stripD 4) :=
      (hAn.contDiffOn hUopen.uniqueDiffOn : ContDiffOn ℂ 2 (φ i) (stripD 4)).fderiv_of_isOpen
        hUopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hnum : DifferentiableOn ℂ (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1)) (stripD 4) := by
      intro ξ hξ
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin 4 → ℂ)).differentiableAt.comp ξ
        ((hcd1.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds hξ))).differentiableWithinAt
    have hden : DifferentiableOn ℂ (fun ξ => Complex.sin (φ j ξ - φ i ξ)) (stripD 4) :=
      Complex.differentiable_sin.comp_differentiableOn ((hφ_holo j).sub (hφ_holo i))
    change DifferentiableOn ℂ (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)) (stripD 4)
    rw [show (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)) =
        (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) * (Complex.sin (φ j ξ - φ i ξ))⁻¹) by
      funext ξ; rw [div_eq_mul_inv]]
    refine hnum.mul (hden.inv (fun ξ hξ hzero => ?_))
    have hlo := B.sin_lower i j hij (eval4 gA gB ε ξ) (hEv_maps ξ hξ)
    rw [show B.φNF j (eval4 gA gB ε ξ) - B.φNF i (eval4 gA gB ε ξ) = φ j ξ - φ i ξ from rfl,
      hzero, norm_zero] at hlo
    linarith
  holo_c := by
    intro i j _
    have hEv_open : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
      fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (eval4_mem_closed B gA gB hgA hgB hε hεM hξ)
    have hφ_holo : ∀ m, DifferentiableOn ℂ (fun ξ => B.φNF m (eval4 gA gB ε ξ)) (stripD 4) := fun m =>
      (B.φ_holo m).comp (eval4_diff_on gA gB ε) hEv_open
    exact Complex.differentiable_cos.comp_differentiableOn ((hφ_holo j).sub (hφ_holo i))
  bound_Γ := by
    intro i j hij ξ hξ
    have hEv_maps := eval4_mem_closed B gA gB hgA hgB hε hεM hξ
    have hEv_open := closedComplexPolydisk_subset_open B.hδ1_lt hEv_maps
    have hscA := admissible_scaled_bounds gA hM hgA (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 2) (r := 1 / 4)
      (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
    have hfd := fderiv_comp_eval4 (B.φ_holo i) gA gB ε hξ hEv_open j
    have hcd_le : ‖eval4CoordDeriv gA gB ε j (ξ j)‖ ≤ 6 * M * ε := by
      by_cases hj : (j : ℕ) < 2
      · simp only [eval4CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε]
        have h2 := hscA.2.2.2 (ξ j) (hξ j)
        simp only [Complex.ofReal_one, one_mul] at h2
        have h2' : ‖deriv gA (ξ j)‖ ≤ 6 * M := by linarith
        calc ε * ‖deriv gA (ξ j)‖ ≤ ε * (6 * M) := mul_le_mul_of_nonneg_left h2' hε
          _ = 6 * M * ε := by ring
      · simp only [eval4CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε]
        have h2 := hscB.2.2.2 (ξ j) (hξ j)
        have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h2' : ‖deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ j)‖ ≤ 6 * M := by nlinarith
        calc ε * ‖deriv (fun w => gB ((Real.sqrt 2 : ℂ) * w)) (ξ j)‖ ≤ ε * (6 * M) :=
              mul_le_mul_of_nonneg_left h2' hε
          _ = 6 * M * ε := by ring
    have hM1 := B.hMφ_der_nonneg
    have hnum : ‖fderiv ℂ (fun η => B.φNF i (eval4 gA gB ε η)) ξ (Pi.single j 1)‖ ≤ B.Mφ_der * (6 * M * ε) := by
      rw [hfd, norm_mul]
      exact mul_le_mul (B.φ_der_bound i j (eval4 gA gB ε ξ) hEv_maps) hcd_le (norm_nonneg _) hM1
    have hden : (1 / 2 : ℝ) ≤ ‖Complex.sin (B.φNF j (eval4 gA gB ε ξ) - B.φNF i (eval4 gA gB ε ξ))‖ :=
      B.sin_lower i j hij (eval4 gA gB ε ξ) hEv_maps
    rw [norm_div]
    calc ‖fderiv ℂ (fun η => B.φNF i (eval4 gA gB ε η)) ξ (Pi.single j 1)‖ /
          ‖Complex.sin (B.φNF j (eval4 gA gB ε ξ) - B.φNF i (eval4 gA gB ε ξ))‖
        ≤ (B.Mφ_der * (6 * M * ε)) / (1 / 2 : ℝ) := by gcongr
      _ = (12 * B.Mφ_der * M) * ε := by ring
      _ ≤ (12 * B.Mφ_der * M + 1) * ε := by nlinarith
  bound_c := fun i j hij ξ hξ => B.cos_upper i j hij (eval4 gA gB ε ξ) (eval4_mem_closed B gA gB hgA hgB hε hεM hξ)
  compat_offdiag := by
    intro i j k hij hik hjk ξ hξ
    let φ : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m η => B.φNF m (eval4 gA gB ε η)
    let Γcoef : Fin 4 → Fin 4 → (Fin 4 → ℂ) → ℂ := fun a b η =>
      fderiv ℂ (φ a) η (Pi.single b 1) / Complex.sin (φ b η - φ a η)
    let cCoef : Fin 4 → Fin 4 → (Fin 4 → ℂ) → ℂ := fun a b η =>
      Complex.cos (φ b η - φ a η)
    have hUopen : IsOpen (stripD 4) := by
      have heq : stripD 4 = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ζ hζ => eval4_mem_closed B gA gB hgA hgB hε hεM hζ
    let R0 : Fin 4 → ℝ := fun _ => 1
    let δ : ℝ := 2 * B.δ1
    have hδ_pos : 0 < δ := by have := B.hδ1_pos; positivity
    have hδ_sub : complexPolydisk R0 δ ⊆ complexPolydisk R0 B.δ0 := fun _ hR m => (hR m).trans B.h2δ1_lt
    have hΛ_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.Λ_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.2.1)).1
    have hw0_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.w0_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).1)).1
    have hu_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.u_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.1)).1
    have hv_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.v_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.1)).1
    let Ap : (Fin 4 → ℝ) → ℂ := fun R => ⟨(B.uNF (fun m => (R m : ℂ))).re, -(B.vNF (fun m => (R m : ℂ))).re⟩
    have hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ) := by
      have heq : Ap = fun R =>
          Complex.ofRealCLM ((B.uNF (fun m => (R m : ℂ))).re) +
          (Complex.I * Complex.ofRealCLM (-(B.vNF (fun m => (R m : ℂ))).re)) := by
        funext R; apply Complex.ext <;> simp [Ap]
      rw [heq]
      have h1 : AnalyticOnNhd ℝ (fun R => Complex.ofRealCLM ((B.uNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => (Complex.ofRealCLM.analyticAt _).comp (hu_an R hR)
      have h2 : AnalyticOnNhd ℝ (fun R => Complex.I * Complex.ofRealCLM (-(B.vNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hv_an.neg R hR))
      exact h1.add h2
    let Runf : Fin 4 → ℂ → ℂ := fun m z =>
      if (m : ℕ) < 2 then 1 + (ε : ℂ) * gA z else 1 + (ε : ℂ) * gB ((Real.sqrt 2 : ℂ) * z)
    have hRunf_holo : ∀ m : Fin 4, DifferentiableOn ℂ (Runf m) stripHalf := by
      intro m; by_cases hm : (m : ℕ) < 2
      · simp only [Runf, ite_eq_left_iff.mpr (fun h => absurd hm h)]
        exact (differentiableOn_const (1 : ℂ)).add
          ((differentiableOn_const (ε : ℂ)).mul (gA.holo.mono (fun z (hz : |z.im| < 1 / 2) => show |z.im| < 1 by linarith)))
      · simp only [Runf, ite_eq_right_iff.mpr (fun h => absurd h hm)]
        have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 2) (r := 1 / 4)
          (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
        exact (differentiableOn_const (1 : ℂ)).add ((differentiableOn_const (ε : ℂ)).mul hscB.2.1)
    have hRunf_maps : ∀ ζ ∈ stripD 4, (fun m => Runf m (ζ m)) ∈ complexPolydisk R0 δ := fun ζ hζ m =>
      (hEv_maps ζ hζ m).trans_lt (by linarith [B.hδ1_pos])
    let hsnorm : Fin 4 → ℝ := ![1, -1, -1, -1]
    have hφ_eq_snorm : ∀ m : Fin 4, ∀ ζ ∈ stripD 4,
        φ m ζ = B.θNF m (fun l => Runf l (ζ l)) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by
      intro m ζ hζ
      have h := B.φ_eq_θ (eval4 gA gB ε ζ) (fun l => (hEv_maps ζ hζ l).trans (by linarith [B.hδ1_pos]))
      have hev : (fun l => Runf l (ζ l)) = eval4 gA gB ε ζ := rfl
      rw [hev]
      fin_cases m <;> dsimp [φ, hsnorm]
      · rw [h.1]; push_cast; ring
      · rw [h.2.1]; push_cast; ring
      · rw [h.2.2.1]; push_cast; ring
      · rw [h.2.2.2]; push_cast; ring
    have hL22 := lemma_2_2_tsarev_compatibility_part2_proved
      (n := 4) (by omega) 1 one_ne_zero R0 δ hδ_pos
      (fun R => (B.ΛNF (fun m => (R m : ℂ))).re) Ap (fun R => ![(B.w0NF (fun m => (R m : ℂ))).re])
      hΛ_an (fun R hR => by linarith [(B.real_eqs R (fun m => (hR m).le)).2.2.2.2.1])
      B.Λ_real_der_ne hAp_an (fun j => by fin_cases j; exact hw0_an)
      ![1, 1, -1, -1] (fun m => by fin_cases m <;> simp)
      B.θNF (fun m => (B.θ_holo m).mono hδ_sub)
      (fun m R hR => ((B.real_eqs R (fun l => (hR l).le)).2.2.2.2.2.1 m).1)
      B.sin_θ_ne
      (by
        intro R hR m
        have hre := B.real_eqs R (fun l => (hR l).le)
        have hrc_closed : (fun l => (R l : ℂ)) ∈ closedComplexPolydisk R0 δ := fun l => by
          show ‖(R l : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ δ
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hR l).le
        have hw0_eq : B.w0NF (fun l => (R l : ℂ)) = ((B.w0NF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.1])
        have hu_eq : B.uNF (fun l => (R l : ℂ)) = ((B.uNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.2.1])
        have hv_eq : B.vNF (fun l => (R l : ℂ)) = ((B.vNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.2.2.1])
        have hθ_eq : B.θNF m (fun l => (R l : ℂ)) = ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [(hre.2.2.2.2.2.1 m).1])
        refine ⟨?_, B.g4_second_deriv_ne m R hR, ?_⟩
        · have hc := B.crit (fun l => (R l : ℂ)) hrc_closed m
          rw [deriv_g4Profile_complex, hu_eq, hv_eq, hθ_eq] at hc
          change deriv (fun x => tsarevNormalG 4 1 (Ap R) ![(B.w0NF (fun l => (R l : ℂ))).re] x)
            (B.θNF m (fun l => (R l : ℂ))).re = 0
          rw [(deriv_g4_real _ _ _ _).deriv]
          have hre_zero := congrArg Complex.re hc
          rw [show (2 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
              ((2 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring,
            show (4 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
              ((4 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring] at hre_zero
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            mul_zero, sub_zero] at hre_zero
          simpa using hre_zero
        · have hg_eq : tsarevNormalG 4 1 (Ap R) ![(B.w0NF (fun l => (R l : ℂ))).re]
              (B.θNF m (fun l => (R l : ℂ))).re =
              (g4Profile (B.w0NF (fun l => (R l : ℂ))) (B.uNF (fun l => (R l : ℂ)))
                (B.vNF (fun l => (R l : ℂ))) (B.θNF m (fun l => (R l : ℂ)))).re := by
            rw [hw0_eq, hu_eq, hv_eq, hθ_eq]; exact tsarevNormalG_eq_g4Profile_re _ _ _ _
          have hpow2 : (B.ΛNF (fun l => (R l : ℂ))).re ^ ((4 : ℕ) / 2 : ℝ) =
              (B.ΛNF (fun l => (R l : ℂ))).re ^ 2 := by
            norm_num
          rw [hg_eq, hpow2]; fin_cases m <;> dsimp
          · simpa using hre.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2.2.2)
      hsnorm (fun m => by fin_cases m <;> simp [hsnorm])
      Runf hRunf_holo hRunf_maps
    let φ2 : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m η =>
      B.θNF m (fun l => Runf l (η l)) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
    have hΓ_ev : ∀ a b, Γcoef a b =ᶠ[nhds ξ]
        (fun η => fderiv ℂ (φ2 a) η (Pi.single b 1) / Complex.sin (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      have hfd_eq : fderiv ℂ (φ a) η = fderiv ℂ (φ2 a) η :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨stripD 4, hUopen.mem_nhds hη, fun ζ hζ => hφ_eq_snorm a ζ hζ⟩)
      simp only [Γcoef, hfd_eq, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
    have hc_ev : ∀ a b, cCoef a b =ᶠ[nhds ξ] (fun η => Complex.cos (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      simp only [cCoef, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
    change fderiv ℂ (Γcoef i j) ξ (Pi.single k 1) =
      Γcoef i k ξ * Γcoef k j ξ + Γcoef i j ξ * Γcoef j k ξ * cCoef j k ξ -
      Γcoef i j ξ * Γcoef i k ξ * cCoef i k ξ
    rw [(hΓ_ev i j).fderiv_eq, (hΓ_ev i k).eq_of_nhds, (hΓ_ev k j).eq_of_nhds,
      (hΓ_ev i j).eq_of_nhds, (hΓ_ev j k).eq_of_nhds, (hc_ev j k).eq_of_nhds, (hc_ev i k).eq_of_nhds]
    exact (hL22 i j k hij hik hjk ξ hξ).1
  compat_diag := by
    intro i j k hij hik hjk ξ hξ
    let φ : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m η => B.φNF m (eval4 gA gB ε η)
    let Γcoef : Fin 4 → Fin 4 → (Fin 4 → ℂ) → ℂ := fun a b η =>
      fderiv ℂ (φ a) η (Pi.single b 1) / Complex.sin (φ b η - φ a η)
    let cCoef : Fin 4 → Fin 4 → (Fin 4 → ℂ) → ℂ := fun a b η =>
      Complex.cos (φ b η - φ a η)
    have hUopen : IsOpen (stripD 4) := by
      have heq : stripD 4 = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ζ hζ => eval4_mem_closed B gA gB hgA hgB hε hεM hζ
    let R0 : Fin 4 → ℝ := fun _ => 1
    let δ : ℝ := 2 * B.δ1
    have hδ_pos : 0 < δ := by have := B.hδ1_pos; positivity
    have hδ_sub : complexPolydisk R0 δ ⊆ complexPolydisk R0 B.δ0 := fun _ hR m => (hR m).trans B.h2δ1_lt
    have hΛ_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.Λ_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.2.1)).1
    have hw0_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.w0_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).1)).1
    have hu_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.u_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.1)).1
    have hv_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.v_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.1)).1
    let Ap : (Fin 4 → ℝ) → ℂ := fun R => ⟨(B.uNF (fun m => (R m : ℂ))).re, -(B.vNF (fun m => (R m : ℂ))).re⟩
    have hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ) := by
      have heq : Ap = fun R =>
          Complex.ofRealCLM ((B.uNF (fun m => (R m : ℂ))).re) +
          (Complex.I * Complex.ofRealCLM (-(B.vNF (fun m => (R m : ℂ))).re)) := by
        funext R; apply Complex.ext <;> simp [Ap]
      rw [heq]
      have h1 : AnalyticOnNhd ℝ (fun R => Complex.ofRealCLM ((B.uNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => (Complex.ofRealCLM.analyticAt _).comp (hu_an R hR)
      have h2 : AnalyticOnNhd ℝ (fun R => Complex.I * Complex.ofRealCLM (-(B.vNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hv_an.neg R hR))
      exact h1.add h2
    let Runf : Fin 4 → ℂ → ℂ := fun m z =>
      if (m : ℕ) < 2 then 1 + (ε : ℂ) * gA z else 1 + (ε : ℂ) * gB ((Real.sqrt 2 : ℂ) * z)
    have hRunf_holo : ∀ m : Fin 4, DifferentiableOn ℂ (Runf m) stripHalf := by
      intro m; by_cases hm : (m : ℕ) < 2
      · simp only [Runf, ite_eq_left_iff.mpr (fun h => absurd hm h)]
        exact (differentiableOn_const (1 : ℂ)).add
          ((differentiableOn_const (ε : ℂ)).mul (gA.holo.mono (fun z (hz : |z.im| < 1 / 2) => show |z.im| < 1 by linarith)))
      · simp only [Runf, ite_eq_right_iff.mpr (fun h => absurd h hm)]
        have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 2) (r := 1 / 4)
          (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
        exact (differentiableOn_const (1 : ℂ)).add ((differentiableOn_const (ε : ℂ)).mul hscB.2.1)
    have hRunf_maps : ∀ ζ ∈ stripD 4, (fun m => Runf m (ζ m)) ∈ complexPolydisk R0 δ := fun ζ hζ m =>
      (hEv_maps ζ hζ m).trans_lt (by linarith [B.hδ1_pos])
    let hsnorm : Fin 4 → ℝ := ![1, -1, -1, -1]
    have hφ_eq_snorm : ∀ m : Fin 4, ∀ ζ ∈ stripD 4,
        φ m ζ = B.θNF m (fun l => Runf l (ζ l)) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by
      intro m ζ hζ
      have h := B.φ_eq_θ (eval4 gA gB ε ζ) (fun l => (hEv_maps ζ hζ l).trans (by linarith [B.hδ1_pos]))
      have hev : (fun l => Runf l (ζ l)) = eval4 gA gB ε ζ := rfl
      rw [hev]
      fin_cases m <;> dsimp [φ, hsnorm]
      · rw [h.1]; push_cast; ring
      · rw [h.2.1]; push_cast; ring
      · rw [h.2.2.1]; push_cast; ring
      · rw [h.2.2.2]; push_cast; ring
    have hL22 := lemma_2_2_tsarev_compatibility_part2_proved
      (n := 4) (by omega) 1 one_ne_zero R0 δ hδ_pos
      (fun R => (B.ΛNF (fun m => (R m : ℂ))).re) Ap (fun R => ![(B.w0NF (fun m => (R m : ℂ))).re])
      hΛ_an (fun R hR => by linarith [(B.real_eqs R (fun m => (hR m).le)).2.2.2.2.1])
      B.Λ_real_der_ne hAp_an (fun j => by fin_cases j; exact hw0_an)
      ![1, 1, -1, -1] (fun m => by fin_cases m <;> simp)
      B.θNF (fun m => (B.θ_holo m).mono hδ_sub)
      (fun m R hR => ((B.real_eqs R (fun l => (hR l).le)).2.2.2.2.2.1 m).1)
      B.sin_θ_ne
      (by
        intro R hR m
        have hre := B.real_eqs R (fun l => (hR l).le)
        have hrc_closed : (fun l => (R l : ℂ)) ∈ closedComplexPolydisk R0 δ := fun l => by
          show ‖(R l : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ δ
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hR l).le
        have hw0_eq : B.w0NF (fun l => (R l : ℂ)) = ((B.w0NF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.1])
        have hu_eq : B.uNF (fun l => (R l : ℂ)) = ((B.uNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.2.1])
        have hv_eq : B.vNF (fun l => (R l : ℂ)) = ((B.vNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.2.2.1])
        have hθ_eq : B.θNF m (fun l => (R l : ℂ)) = ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [(hre.2.2.2.2.2.1 m).1])
        refine ⟨?_, B.g4_second_deriv_ne m R hR, ?_⟩
        · have hc := B.crit (fun l => (R l : ℂ)) hrc_closed m
          rw [deriv_g4Profile_complex, hu_eq, hv_eq, hθ_eq] at hc
          change deriv (fun x => tsarevNormalG 4 1 (Ap R) ![(B.w0NF (fun l => (R l : ℂ))).re] x)
            (B.θNF m (fun l => (R l : ℂ))).re = 0
          rw [(deriv_g4_real _ _ _ _).deriv]
          have hre_zero := congrArg Complex.re hc
          rw [show (2 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
              ((2 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring,
            show (4 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
              ((4 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring] at hre_zero
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            mul_zero, sub_zero] at hre_zero
          simpa using hre_zero
        · have hg_eq : tsarevNormalG 4 1 (Ap R) ![(B.w0NF (fun l => (R l : ℂ))).re]
              (B.θNF m (fun l => (R l : ℂ))).re =
              (g4Profile (B.w0NF (fun l => (R l : ℂ))) (B.uNF (fun l => (R l : ℂ)))
                (B.vNF (fun l => (R l : ℂ))) (B.θNF m (fun l => (R l : ℂ)))).re := by
            rw [hw0_eq, hu_eq, hv_eq, hθ_eq]; exact tsarevNormalG_eq_g4Profile_re _ _ _ _
          have hpow2 : (B.ΛNF (fun l => (R l : ℂ))).re ^ ((4 : ℕ) / 2 : ℝ) =
              (B.ΛNF (fun l => (R l : ℂ))).re ^ 2 := by norm_num
          rw [hg_eq, hpow2]; fin_cases m <;> dsimp
          · simpa using hre.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2.2.2)
      hsnorm (fun m => by fin_cases m <;> simp [hsnorm])
      Runf hRunf_holo hRunf_maps
    let φ2 : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m η =>
      B.θNF m (fun l => Runf l (η l)) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
    have hΓ_ev : ∀ a b, Γcoef a b =ᶠ[nhds ξ]
        (fun η => fderiv ℂ (φ2 a) η (Pi.single b 1) / Complex.sin (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      have hfd_eq : fderiv ℂ (φ a) η = fderiv ℂ (φ2 a) η :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨stripD 4, hUopen.mem_nhds hη, fun ζ hζ => hφ_eq_snorm a ζ hζ⟩)
      simp only [Γcoef, hfd_eq, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
    have hc_ev : ∀ a b, cCoef a b =ᶠ[nhds ξ] (fun η => Complex.cos (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      simp only [cCoef, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
    have hprod1 : (fun η => Γcoef i j η * cCoef i j η) =ᶠ[nhds ξ]
        (fun η => (fderiv ℂ (φ2 i) η (Pi.single j 1) / Complex.sin (φ2 j η - φ2 i η)) *
          Complex.cos (φ2 j η - φ2 i η)) := (hΓ_ev i j).mul (hc_ev i j)
    have hprod2 : (fun η => Γcoef i k η * cCoef i k η) =ᶠ[nhds ξ]
        (fun η => (fderiv ℂ (φ2 i) η (Pi.single k 1) / Complex.sin (φ2 k η - φ2 i η)) *
          Complex.cos (φ2 k η - φ2 i η)) := (hΓ_ev i k).mul (hc_ev i k)
    change fderiv ℂ (fun η => Γcoef i j η * cCoef i j η) ξ (Pi.single k 1) =
      fderiv ℂ (fun η => Γcoef i k η * cCoef i k η) ξ (Pi.single j 1)
    rw [hprod1.fderiv_eq, hprod2.fderiv_eq]
    exact (hL22 i j k hij hik hjk ξ hξ).2

/-! ### 3. Symmetries of `mkSys4` (`(2π, 2π, √2π, √2π)`-periodicity, reality, `-I`, `S_y`, `S_{xy}`) -/

/-- `S_y` permutation `2 ↔ 3` on `Fin 4`. -/
def permSy4 : Equiv.Perm (Fin 4) :=
  ⟨![0, 1, 3, 2], ![0, 1, 3, 2], fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

/-- Signs `(-1, 1, 1, 1)` for `S_y` on `Fin 4`. -/
def sSy4 : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- `S_{xy}` permutation `0 ↔ 1` on `Fin 4`. -/
def permSxy4 : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 2, 3], ![1, 0, 2, 3], fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩

/-- Signs `(1, 1, -1, 1)` for `S_{xy}` on `Fin 4`. -/
def sSxy4 : Fin 4 → ℝ := ![1, 1, -1, 1]

private lemma admissible_int_periodic (g : AdmissibleProfile) (n : ℤ) {z : ℂ} (hz : z ∈ stripOne) :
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

lemma mkSys4_symmetries (B : Psi4BaseData) {M : ℝ} (hM : 0 ≤ M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    let sys := mkSys4 B hM gA gB hgA hgB hε hεM
    -- (1) Periodicity under `(n0 * 2π, n1 * 2π, n2 * √2π, n3 * √2π)`
    (∀ (n0 n1 n2 n3 : ℤ) (i j : Fin 4), i ≠ j → ∀ ξ ∈ stripD 4,
      let τ : Fin 4 → ℝ := ![(n0 : ℝ) * (2 * Real.pi), (n1 : ℝ) * (2 * Real.pi),
        (n2 : ℝ) * (Real.sqrt 2 * Real.pi), (n3 : ℝ) * (Real.sqrt 2 * Real.pi)]
      sys.Γcoef i j (fun k => ξ k + (τ k : ℂ)) = sys.Γcoef i j ξ ∧
      sys.cCoef i j (fun k => ξ k + (τ k : ℂ)) = sys.cCoef i j ξ) ∧
    -- (2) Schwarz reality
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
      starRingEnd ℂ (sys.Γcoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.Γcoef i j ξ ∧
      starRingEnd ℂ (sys.cCoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.cCoef i j ξ) ∧
    -- (3) Central inversion `-I`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
      sys.Γcoef i j (fun k => -ξ k) = -sys.Γcoef i j ξ ∧
      sys.cCoef i j (fun k => -ξ k) = sys.cCoef i j ξ) ∧
    -- (4) `S_y` reflection `(-ξ_0, ξ_1, ξ_3, ξ_2)`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
      sys.Γcoef (permSy4 i) (permSy4 j) (fun k => (sSy4 (permSy4.symm k) : ℂ) * ξ (permSy4.symm k)) =
        (sSy4 i : ℂ) * sys.Γcoef i j ξ ∧
      sys.cCoef (permSy4 i) (permSy4 j) (fun k => (sSy4 (permSy4.symm k) : ℂ) * ξ (permSy4.symm k)) =
        (sSy4 i : ℂ) * (sSy4 j : ℂ) * sys.cCoef i j ξ) ∧
    -- (5) `S_{xy}` reflection `(ξ_1, ξ_0, -ξ_2, ξ_3)`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
      sys.Γcoef (permSxy4 i) (permSxy4 j) (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)) =
        (sSxy4 i : ℂ) * sys.Γcoef i j ξ ∧
      sys.cCoef (permSxy4 i) (permSxy4 j) (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)) =
        (sSxy4 i : ℂ) * (sSxy4 j : ℂ) * sys.cCoef i j ξ) := by
  let sys := mkSys4 B hM gA gB hgA hgB hε hεM
  let φ : Fin 4 → (Fin 4 → ℂ) → ℂ := fun i ξ => B.φNF i (eval4 gA gB ε ξ)
  have hEv_maps : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval4_mem_closed B gA gB hgA hgB hε hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hφ_holo : ∀ i, DifferentiableOn ℂ (φ i) (stripD 4) := fun i =>
    (B.φ_holo i).comp (eval4_diff_on gA gB ε) hEv_open
  have hUopen : IsOpen (stripD 4) := by
    have heq : stripD 4 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hscB := admissible_scaled_bounds gB hM hgB (s := Real.sqrt 2) (r := 1 / 4)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Periodicity
    intro n0 n1 n2 n3 i j _ ξ hξ
    let τ : Fin 4 → ℝ := ![(n0 : ℝ) * (2 * Real.pi), (n1 : ℝ) * (2 * Real.pi),
      (n2 : ℝ) * (Real.sqrt 2 * Real.pi), (n3 : ℝ) * (Real.sqrt 2 * Real.pi)]
    have hshift_eval : ∀ η ∈ stripD 4, eval4 gA gB ε (fun k => η k + (τ k : ℂ)) = eval4 gA gB ε η := by
      intro η hη; ext k
      have hs2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      fin_cases k <;> dsimp [eval4, τ]
      · have h1 : η 0 ∈ stripOne := lt_trans (hη 0) (by norm_num)
        congr 2; simpa [Complex.ofReal_mul] using admissible_int_periodic gA n0 h1
      · have h1 : η 1 ∈ stripOne := lt_trans (hη 1) (by norm_num)
        congr 2; simpa [Complex.ofReal_mul] using admissible_int_periodic gA n1 h1
      · have h1 : (Real.sqrt 2 : ℂ) * η 2 ∈ stripOne := hscB.1 (η 2) (hη 2)
        have heq : (Real.sqrt 2 : ℂ) * (η 2 + (((n2 : ℝ) * (Real.sqrt 2 * Real.pi) : ℝ) : ℂ)) =
            (Real.sqrt 2 : ℂ) * η 2 + ((n2 : ℝ) : ℂ) * (2 * Real.pi) := by
          push_cast; linear_combination ((n2 : ℂ) * (Real.pi : ℂ)) * hs2
        congr 2; rw [heq]; exact admissible_int_periodic gB n2 h1
      · have h1 : (Real.sqrt 2 : ℂ) * η 3 ∈ stripOne := hscB.1 (η 3) (hη 3)
        have heq : (Real.sqrt 2 : ℂ) * (η 3 + (((n3 : ℝ) * (Real.sqrt 2 * Real.pi) : ℝ) : ℂ)) =
            (Real.sqrt 2 : ℂ) * η 3 + ((n3 : ℝ) : ℂ) * (2 * Real.pi) := by
          push_cast; linear_combination ((n3 : ℂ) * (Real.pi : ℂ)) * hs2
        congr 2; rw [heq]; exact admissible_int_periodic gB n3 h1
    have hφ_shift : ∀ m, ∀ η ∈ stripD 4, φ m (fun k => η k + (τ k : ℂ)) = φ m η := fun m η hη => by
      simp only [φ, hshift_eval η hη]
    have hfd_shift : fderiv ℂ (φ i) (fun k => ξ k + (τ k : ℂ)) (Pi.single j 1) =
        fderiv ℂ (φ i) ξ (Pi.single j 1) := by
      have htr : HasFDerivAt (fun η : Fin 4 → ℂ => fun k => η k + (τ k : ℂ))
          (ContinuousLinearMap.id ℂ (Fin 4 → ℂ)) ξ := by
        change HasFDerivAt (fun η : Fin 4 → ℂ => η + fun k => (τ k : ℂ)) _ ξ
        exact (hasFDerivAt_id ξ).add_const _
      have hξτ : (fun k => ξ k + (τ k : ℂ)) ∈ stripD 4 := fun k => by simpa using hξ k
      have hcomp := ((hφ_holo i).differentiableAt (hUopen.mem_nhds hξτ) |>.hasFDerivAt.comp ξ htr).fderiv
      have hev : (φ i ∘ fun η => fun k => η k + (τ k : ℂ)) =ᶠ[nhds ξ] φ i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨stripD 4, hUopen.mem_nhds hξ, fun η hη => hφ_shift i η hη⟩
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
        have hev_conj : eval4 gA gB ε (fun k => starRingEnd ℂ (ξ k)) =
            fun k => starRingEnd ℂ (eval4 gA gB ε ξ k) := by
          ext k; by_cases hk : (k : ℕ) < 2
          · have hk1 : ξ k ∈ stripOne := lt_trans (hξ k) (by norm_num)
            have hg2 : gA (starRingEnd ℂ (ξ k)) = starRingEnd ℂ (gA (ξ k)) := by
              have := congrArg (starRingEnd ℂ) (admissible_real_sym gA (ξ k) hk1); simpa using this
            simp [eval4, hk, hg2]
          · have hk1 : (Real.sqrt 2 : ℂ) * ξ k ∈ stripOne := hscB.1 (ξ k) (hξ k)
            have hg2 : gB (starRingEnd ℂ ((Real.sqrt 2 : ℂ) * ξ k)) =
                starRingEnd ℂ (gB ((Real.sqrt 2 : ℂ) * ξ k)) := by
              have := congrArg (starRingEnd ℂ) (admissible_real_sym gB _ hk1); simpa using this
            simp [eval4, hk, ← hg2]
        simp only [φ, hev_conj]; exact B.φ_conj i (eval4 gA gB ε ξ) (hEv_maps ξ hξ))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    exact fun i j hij ξ hξ => ⟨hconj.1 i j hij ξ hξ, hconj.2 i j hij ξ hξ⟩
  · -- (3) Central inversion -I
    have hev_neg : ∀ ξ ∈ stripD 4, eval4 gA gB ε (fun k => ((-1 : ℝ) : ℂ) * ξ k) = eval4 gA gB ε ξ := by
      intro ξ hξ; ext k; by_cases hk : (k : ℕ) < 2
      · have hk1 : ξ k ∈ stripOne := lt_trans (hξ k) (by norm_num)
        simp only [eval4, ite_eq_left_iff.mpr (fun h => absurd hk h), Complex.ofReal_neg,
          Complex.ofReal_one, neg_mul, one_mul, gA.even _ hk1]
      · have hk1 : (Real.sqrt 2 : ℂ) * ξ k ∈ stripOne := hscB.1 (ξ k) (hξ k)
        simp only [eval4, ite_eq_right_iff.mpr (fun h => absurd h hk), Complex.ofReal_neg,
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
    have hneg : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 4))) k)) = fun k => -ξ k := by
      funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 4))) k = k := rfl; rw [hk]; simp
    rw [hneg] at h1 h2
    exact ⟨by simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h1,
           by simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_neg, one_mul] using h2⟩
  · -- (4) S_y reflection
    have hEv_Sy : ∀ ξ ∈ stripD 4,
        eval4 gA gB ε (fun k => (sSy4 (permSy4.symm k) : ℂ) * ξ (permSy4.symm k)) =
        ![eval4 gA gB ε ξ 0, eval4 gA gB ε ξ 1, eval4 gA gB ε ξ 3, eval4 gA gB ε ξ 2] := by
      intro ξ hξ; ext k; fin_cases k <;> dsimp [eval4, permSy4, sSy4]
      · have h0 : ξ 0 ∈ stripOne := lt_trans (hξ 0) (by norm_num)
        simp [gA.even _ h0]
      · simp
      · simp
      · simp
    let αSy4 : Fin 4 → ℂ := ![(Real.pi : ℂ), 0, 0, 0]
    have hφ_Sy : ∀ i : Fin 4, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
        B.φNF (permSy4 i) ![R 0, R 1, R 3, R 2] = -B.φNF i R + αSy4 i := by
      intro i R hR
      have hR_2 : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun j => (hR j).trans (by linarith [B.hδ1_pos])
      have hRSy_2 : (![R 0, R 1, R 3, R 2] : Fin 4 → ℂ) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := by
        intro j; fin_cases j <;> dsimp; exact hR_2 0; exact hR_2 1; exact hR_2 3; exact hR_2 2
      have hφ1 := B.φ_eq_θ R hR_2
      have hφ2 := B.φ_eq_θ ![R 0, R 1, R 3, R 2] hRSy_2
      have hd := B.D4_sym R hR
      fin_cases i <;> dsimp [permSy4, αSy4]
      · rw [hφ2.1, hφ1.1, hd.2.2.1]; push_cast; ring
      · rw [hφ2.2.1, hφ1.2.1, hd.2.2.2.1]; push_cast; ring
      · rw [hφ2.2.2.2, hφ1.2.2.1, hd.2.2.2.2.2.1]; push_cast; ring
      · rw [hφ2.2.2.1, hφ1.2.2.2, hd.2.2.2.2.1]; push_cast; ring
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      permSy4 sSy4 (fun i => by fin_cases i <;> simp [sSy4]) (-1) (Or.inr rfl)
      (fun i => ⟨αSy4 i, fun ξ hξ => by
        simp only [φ, hEv_Sy ξ hξ, hφ_Sy i _ (hEv_maps ξ hξ), Complex.ofReal_neg, Complex.ofReal_one,
          neg_mul, one_mul]⟩)
      (fun i j _ ξ hξ => by
        simp only [φ, hEv_Sy ξ hξ, hφ_Sy i _ (hEv_maps ξ hξ), hφ_Sy j _ (hEv_maps ξ hξ)]
        have hcases : ∀ m : Fin 4, (sSy4 m = -1 ∧ αSy4 m = (Real.pi : ℂ)) ∨ (sSy4 m = 1 ∧ αSy4 m = 0) := by
          intro m; fin_cases m <;> simp [sSy4, αSy4]
        rcases hcases i with ⟨hsi, hai⟩ | ⟨hsi, hai⟩ <;> rcases hcases j with ⟨hsj, haj⟩ | ⟨hsj, haj⟩ <;>
          rw [hsi, hsj, hai, haj] <;>
          simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]
        · rw [show -B.φNF j _ + (Real.pi : ℂ) - (-B.φNF i _ + (Real.pi : ℂ)) = -(B.φNF j _ - B.φNF i _) by ring, Complex.sin_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + (Real.pi : ℂ)) = -(B.φNF j _ - B.φNF i _) - (Real.pi : ℂ) by ring,
            Complex.sin_sub_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + (Real.pi : ℂ) - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) + (Real.pi : ℂ) by ring,
            Complex.sin_add_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) by ring, Complex.sin_neg])
      (fun i j _ ξ hξ => by
        simp only [φ, hEv_Sy ξ hξ, hφ_Sy i _ (hEv_maps ξ hξ), hφ_Sy j _ (hEv_maps ξ hξ)]
        have hcases : ∀ m : Fin 4, (sSy4 m = -1 ∧ αSy4 m = (Real.pi : ℂ)) ∨ (sSy4 m = 1 ∧ αSy4 m = 0) := by
          intro m; fin_cases m <;> simp [sSy4, αSy4]
        rcases hcases i with ⟨hsi, hai⟩ | ⟨hsi, hai⟩ <;> rcases hcases j with ⟨hsj, haj⟩ | ⟨hsj, haj⟩ <;>
          rw [hsi, hsj, hai, haj] <;>
          simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]
        · rw [show -B.φNF j _ + (Real.pi : ℂ) - (-B.φNF i _ + (Real.pi : ℂ)) = -(B.φNF j _ - B.φNF i _) by ring, Complex.cos_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + (Real.pi : ℂ)) = -(B.φNF j _ - B.φNF i _) - (Real.pi : ℂ) by ring,
            Complex.cos_sub_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + (Real.pi : ℂ) - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) + (Real.pi : ℂ) by ring,
            Complex.cos_add_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + 0 - (-B.φNF i _ + 0) = -(B.φNF j _ - B.φNF i _) by ring, Complex.cos_neg])
    exact fun i j hij ξ hξ => ⟨hsym.1 i j hij ξ hξ, hsym.2 i j hij ξ hξ⟩
  · -- (5) S_{xy} reflection
    have hEv_Sxy : ∀ ξ ∈ stripD 4,
        eval4 gA gB ε (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)) =
        ![eval4 gA gB ε ξ 1, eval4 gA gB ε ξ 0, eval4 gA gB ε ξ 2, eval4 gA gB ε ξ 3] := by
      intro ξ hξ; ext k; fin_cases k <;> dsimp [eval4, permSxy4, sSxy4]
      · simp
      · simp
      · have h2 : (Real.sqrt 2 : ℂ) * ξ 2 ∈ stripOne := hscB.1 (ξ 2) (hξ 2)
        simp [mul_neg, gB.even _ h2]
      · simp
    let αSxy4 : Fin 4 → ℂ := ![(Real.pi / 2 : ℂ), (Real.pi / 2 : ℂ), -(Real.pi / 2 : ℂ), (Real.pi / 2 : ℂ)]
    have hφ_Sxy : ∀ i : Fin 4, ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
        B.φNF (permSxy4 i) ![R 1, R 0, R 2, R 3] = -B.φNF i R + αSxy4 i := by
      intro i R hR
      have hR_2 : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
        fun j => (hR j).trans (by linarith [B.hδ1_pos])
      have hRSxy_2 : (![R 1, R 0, R 2, R 3] : Fin 4 → ℂ) ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := by
        intro j; fin_cases j <;> dsimp; exact hR_2 1; exact hR_2 0; exact hR_2 2; exact hR_2 3
      have hφ1 := B.φ_eq_θ R hR_2
      have hφ2 := B.φ_eq_θ ![R 1, R 0, R 2, R 3] hRSxy_2
      have hd := B.D4_sym R hR
      fin_cases i <;> dsimp [permSxy4, αSxy4]
      · rw [hφ2.2.1, hφ1.1, hd.2.2.2.2.2.2.2.1]; push_cast; ring
      · rw [hφ2.1, hφ1.2.1, hd.2.2.2.2.2.2.1]; push_cast; ring
      · rw [hφ2.2.2.1, hφ1.2.2.1, hd.2.2.2.2.2.2.2.2.1]; push_cast; ring
      · rw [hφ2.2.2.2, hφ1.2.2.2, hd.2.2.2.2.2.2.2.2.2]; push_cast; ring
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      permSxy4 sSxy4 (fun i => by fin_cases i <;> simp [sSxy4]) (-1) (Or.inr rfl)
      (fun i => ⟨αSxy4 i, fun ξ hξ => by
        simp only [φ, hEv_Sxy ξ hξ, hφ_Sxy i _ (hEv_maps ξ hξ), Complex.ofReal_neg, Complex.ofReal_one,
          neg_mul, one_mul]⟩)
      (fun i j _ ξ hξ => by
        simp only [φ, hEv_Sxy ξ hξ, hφ_Sxy i _ (hEv_maps ξ hξ), hφ_Sxy j _ (hEv_maps ξ hξ)]
        have hcases : ∀ m : Fin 4, (sSxy4 m = -1 ∧ αSxy4 m = -(Real.pi / 2 : ℂ)) ∨ (sSxy4 m = 1 ∧ αSxy4 m = (Real.pi / 2 : ℂ)) := by
          intro m; fin_cases m <;> simp [sSxy4, αSxy4]
        rcases hcases i with ⟨hsi, hai⟩ | ⟨hsi, hai⟩ <;> rcases hcases j with ⟨hsj, haj⟩ | ⟨hsj, haj⟩ <;>
          rw [hsi, hsj, hai, haj] <;>
          simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]
        · rw [show -B.φNF j _ + -(Real.pi / 2 : ℂ) - (-B.φNF i _ + -(Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) by ring, Complex.sin_neg]
        · rw [show -B.φNF j _ + (Real.pi / 2 : ℂ) - (-B.φNF i _ + -(Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) + (Real.pi : ℂ) by ring,
            Complex.sin_add_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + -(Real.pi / 2 : ℂ) - (-B.φNF i _ + (Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) - (Real.pi : ℂ) by ring,
            Complex.sin_sub_pi, Complex.sin_neg, neg_neg]
        · rw [show -B.φNF j _ + (Real.pi / 2 : ℂ) - (-B.φNF i _ + (Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) by ring, Complex.sin_neg])
      (fun i j _ ξ hξ => by
        simp only [φ, hEv_Sxy ξ hξ, hφ_Sxy i _ (hEv_maps ξ hξ), hφ_Sxy j _ (hEv_maps ξ hξ)]
        have hcases : ∀ m : Fin 4, (sSxy4 m = -1 ∧ αSxy4 m = -(Real.pi / 2 : ℂ)) ∨ (sSxy4 m = 1 ∧ αSxy4 m = (Real.pi / 2 : ℂ)) := by
          intro m; fin_cases m <;> simp [sSxy4, αSxy4]
        rcases hcases i with ⟨hsi, hai⟩ | ⟨hsi, hai⟩ <;> rcases hcases j with ⟨hsj, haj⟩ | ⟨hsj, haj⟩ <;>
          rw [hsi, hsj, hai, haj] <;>
          simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]
        · rw [show -B.φNF j _ + -(Real.pi / 2 : ℂ) - (-B.φNF i _ + -(Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) by ring, Complex.cos_neg]
        · rw [show -B.φNF j _ + (Real.pi / 2 : ℂ) - (-B.φNF i _ + -(Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) + (Real.pi : ℂ) by ring,
            Complex.cos_add_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + -(Real.pi / 2 : ℂ) - (-B.φNF i _ + (Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) - (Real.pi : ℂ) by ring,
            Complex.cos_sub_pi, Complex.cos_neg]
        · rw [show -B.φNF j _ + (Real.pi / 2 : ℂ) - (-B.φNF i _ + (Real.pi / 2 : ℂ)) = -(B.φNF j _ - B.φNF i _) by ring, Complex.cos_neg])
    exact fun i j hij ξ hξ => ⟨hsym.1 i j hij ξ hξ, hsym.2 i j hij ξ hξ⟩

/-! ### 4. Coupled 4D contraction `L₄`, Prop 5.2 simultaneous zero-defect proof, and stability -/

private lemma mem_stripD4 {a b c d : ℂ} (ha : a ∈ stripHalf) (hb : b ∈ stripHalf)
    (hc : c ∈ stripHalf) (hd : d ∈ stripHalf) :
    (![a, b, c, d] : Fin 4 → ℂ) ∈ stripD 4 := by
  intro i; fin_cases i <;> dsimp
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private lemma sqrt2_pi_pos : 0 < Real.sqrt 2 * Real.pi :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos

private lemma sqrt2_pi_le_two_pi : Real.sqrt 2 * Real.pi ≤ 2 * Real.pi := by
  have h : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right h Real.pi_pos.le

private lemma two_sqrt2_pi_le_10 : 2 * Real.sqrt 2 * Real.pi ≤ 10 := by
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith only [h1, h2, Real.pi_pos, Real.sqrt_nonneg 2]

private lemma two_pi_add_sqrt2_pi_le_12 : 2 * Real.pi + Real.sqrt 2 * Real.pi ≤ 12 := by
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith only [h1, h2, Real.pi_pos, Real.sqrt_nonneg 2]

private lemma two_pi_add_two_sqrt2_pi_le_16 : 2 * Real.pi + 2 * Real.sqrt 2 * Real.pi ≤ 16 := by
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith only [h1, h2, Real.pi_pos, Real.sqrt_nonneg 2]

private lemma hT_two_pi_n4 : 2 * Real.pi / Real.sqrt 3 ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ 2 * Real.pi :=
  ⟨div_le_self (by positivity) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num), le_rfl⟩

private lemma hT_sqrt2_pi_n4 :
    2 * Real.pi / Real.sqrt 3 ≤ Real.sqrt 2 * Real.pi ∧ Real.sqrt 2 * Real.pi ≤ 2 * Real.pi := by
  refine ⟨?_, sqrt2_pi_le_two_pi⟩
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h : (2 : ℝ) ≤ Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith only [h, Real.pi_pos]

private lemma exp_alpha_two_pi_le_two_n4 : Real.exp (alphaWeight * (2 * Real.pi)) ≤ 2 := by
  have h := (lemma_3_2_part2_global_volterra_lift_proved (d := 4) (by omega) 0 0 (2 * Real.pi)
    le_rfl le_rfl ⟨le_rfl, by linarith [Real.pi_pos]⟩ (by norm_num)
    ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => differentiableOn_const 0,
     fun _ _ _ => differentiableOn_const 0, fun _ _ _ _ _ => by simp,
     fun _ _ _ _ _ => by norm_num, fun _ _ _ _ _ _ _ _ => by simp,
     fun _ _ _ _ _ _ _ _ => by simp⟩ (fun _ => phi0HInfty)).2.2.1
  linarith

private lemma exp_alpha_sqrt2_pi_le_two_n4 : Real.exp (alphaWeight * (Real.sqrt 2 * Real.pi)) ≤ 2 := by
  have h1 : alphaWeight * (Real.sqrt 2 * Real.pi) ≤ alphaWeight * (2 * Real.pi) := by
    have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
    exact mul_le_mul_of_nonneg_left sqrt2_pi_le_two_pi hα.le
  exact (Real.exp_le_exp.mpr h1).trans exp_alpha_two_pi_le_two_n4

private lemma A4_two_pi_le_16 : (2 : ℝ) ^ 3 * Real.exp (alphaWeight * (2 * Real.pi)) ≤ 16 := by
  linarith only [exp_alpha_two_pi_le_two_n4]

private lemma diffInverseOddOp_sub_eq_n4 {T : ℝ} (hT : 2 * Real.pi / Real.sqrt 3 ≤ T ∧ T ≤ 2 * Real.pi)
    (F₁ F₂ H : HInftyAlpha) (hH : ∀ z ∈ stripHalf, H z = F₁ z - F₂ z) {z : ℂ} (hz : z ∈ stripHalf) :
    diffInverseOddOp T H z = diffInverseOddOp T F₁ z - diffInverseOddOp T F₂ z := by
  have hlin := ((lemma_3_1_difference_inverse_proved T hT).2.1 F₁ F₂ 1 (-1) z hz).2
  have hfun_eq : diffInverseOddOp T (fun w => ((1 : ℝ) : ℂ) * F₁ w + ((-1 : ℝ) : ℂ) * F₂ w) z =
      diffInverseOddOp T H z := by
    unfold diffInverseOddOp diffInverseOp splitPlus splitMinus
    have hterm : ∀ w ∈ stripHalf, ((1 : ℝ) : ℂ) * F₁ w + ((-1 : ℝ) : ℂ) * F₂ w = H w :=
      fun w hw => by rw [hH w hw]; push_cast; ring
    have hsp : ∀ w ∈ stripHalf,
        (∑' k : ℕ, (((1 : ℝ) : ℂ) * F₁ (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) +
          ((-1 : ℝ) : ℂ) * F₂ (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ))) /
          (1 + Complex.exp (-(w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) / 2))) =
        (∑' k : ℕ, H (w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) /
          (1 + Complex.exp (-(w - ((k + 1 : ℕ) : ℂ) * (T : ℂ)) / 2))) := by
      intro w hw; congr 1; ext k
      have hmem : w - ((k + 1 : ℕ) : ℂ) * (T : ℂ) ∈ stripHalf := by
        have := sub_real_mem_stripHalf hw (((k + 1 : ℕ) : ℝ) * T)
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using this
      rw [hterm _ hmem]
    have hsm : ∀ w ∈ stripHalf,
        (∑' k : ℕ, (((1 : ℝ) : ℂ) * F₁ (w + (k : ℂ) * (T : ℂ)) +
          ((-1 : ℝ) : ℂ) * F₂ (w + (k : ℂ) * (T : ℂ))) /
          (1 + Complex.exp ((w + (k : ℂ) * (T : ℂ)) / 2))) =
        (∑' k : ℕ, H (w + (k : ℂ) * (T : ℂ)) /
          (1 + Complex.exp ((w + (k : ℂ) * (T : ℂ)) / 2))) := by
      intro w hw; congr 1; ext k
      have hmem : w + (k : ℂ) * (T : ℂ) ∈ stripHalf := by
        have := add_real_mem_stripHalf hw ((k : ℝ) * T)
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using this
      rw [hterm _ hmem]
    rw [hsp z hz, hsm z hz, hsp (-z) (neg_mem_stripHalf hz), hsm (-z) (neg_mem_stripHalf hz)]
  rw [← hfun_eq, hlin]; push_cast; ring

/-- Canonical 4D Volterra lift `S[φA, φB]` with axis data `(φA, φA, φB, φB)`. -/
private noncomputable def lift4Of (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : (Fin 4 → ℂ) → (Fin 4 → ℂ) :=
  Classical.choose (lemma_3_2_part2_global_volterra_lift_proved (d := 4) (by omega)
    (C0OfN4 B M) ε (2 * Real.pi) (C0OfN4_pos B hM.le).le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    h33 (mkSys4 B hM.le gA gB hgA hgB hε0 hεM) ![p.1, p.1, p.2, p.2]).1

private lemma lift4Of_spec (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let sys := mkSys4 B hM.le gA gB hgA hgB hε0 hεM
    let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
    IsTSSolution sys S ∧
    (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = p.1 z ∧ S (Pi.single 1 z) 1 = p.1 z ∧
      S (Pi.single 2 z) 2 = p.2 z ∧ S (Pi.single 3 z) 3 = p.2 z) ∧
    (∀ k : Fin 4, ∀ ξ ∈ slabD 4 k (2 * Real.pi), ∀ m : Fin 4,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖S ξ m‖ ≤ 16 * max p.1.weightedNorm p.2.weightedNorm) := by
  have hs := Classical.choose_spec (lemma_3_2_part2_global_volterra_lift_proved (d := 4) (by omega)
    (C0OfN4 B M) ε (2 * Real.pi) (C0OfN4_pos B hM.le).le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    h33 (mkSys4 B hM.le gA gB hgA hgB hε0 hεM) ![p.1, p.1, p.2, p.2]).1
  refine ⟨hs.1, fun z hz => ⟨hs.2.1 0 z hz, hs.2.1 1 z hz, hs.2.1 2 z hz, hs.2.1 3 z hz⟩, fun k ξ hξ m => ?_⟩
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin 4 => ((![p.1, p.1, p.2, p.2] : Fin 4 → HInftyAlpha) j).weightedNorm) ≤
      max p.1.weightedNorm p.2.weightedNorm := by
    apply Finset.sup'_le; intro j _; fin_cases j <;> dsimp
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_max_right _ _
  have h := hs.2.2 k ξ hξ m
  have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin 4 => ((![p.1, p.1, p.2, p.2] : Fin 4 → HInftyAlpha) j).weightedNorm) :=
    le_trans p.1.weightedNorm_nonneg (Finset.le_sup' (f := fun j : Fin 4 => ((![p.1, p.1, p.2, p.2] : Fin 4 → HInftyAlpha) j).weightedNorm) (Finset.mem_univ (0 : Fin 4)))
  exact h.trans (mul_le_mul A4_two_pi_le_16 hsup hnn (by norm_num))

private lemma lift4Of_uniq (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    {S₁ S₂ : (Fin 4 → ℂ) → (Fin 4 → ℂ)}
    (h1 : IsTSSolution (mkSys4 B hM.le gA gB hgA hgB hε0 hεM) S₁)
    (h2 : IsTSSolution (mkSys4 B hM.le gA gB hgA hgB hε0 hεM) S₂)
    (hax : ∀ m : Fin 4, ∀ z ∈ stripHalf, S₁ (Pi.single m z) m = S₂ (Pi.single m z) m) :
    ∀ ξ ∈ stripD 4, S₁ ξ = S₂ ξ :=
  (lemma_3_2_part2_global_volterra_lift_proved (d := 4) (by omega)
    (C0OfN4 B M) ε (2 * Real.pi) (C0OfN4_pos B hM.le).le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    h33 (mkSys4 B hM.le gA gB hgA hgB hε0 hεM) (fun _ => phi0HInfty)).2.1 S₁ S₂ h1 h2 hax

private lemma lift4Of_symmetries (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
    (∀ ξ ∈ stripD 4, ∀ i : Fin 4, starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i) ∧
    (IsOddOnStrip p.1 → IsOddOnStrip p.2 → ∀ ξ ∈ stripD 4, ∀ i : Fin 4, S (fun k => -ξ k) i = -S ξ i) ∧
    (IsOddOnStrip p.1 → ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      (sSy4 i : ℂ) * S (fun k => (sSy4 (permSy4.symm k) : ℂ) * ξ (permSy4.symm k)) (permSy4 i) = S ξ i) ∧
    (IsOddOnStrip p.2 → ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      (sSxy4 i : ℂ) * S (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)) (permSxy4 i) = S ξ i) := by
  let sys := mkSys4 B hM.le gA gB hgA hgB hε0 hεM
  let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
  have hs := lift4Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hsyms := mkSys4_symmetries B hM.le gA gB hgA hgB hε0 hεM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hSc := isTSSolution_conj hs.1 (fun i j hij ξ hξ => (hsyms.2.1 i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hsyms.2.1 i j hij ξ hξ).2)
    have heq := lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSc hs.1 (fun m z hz => by
      have hsing : (fun k => starRingEnd ℂ ((Pi.single m z : Fin 4 → ℂ) k)) =
          Pi.single m (starRingEnd ℂ z) := by ext k; by_cases hk : k = m <;> simp [hk]
      rw [hsing]
      fin_cases m <;> dsimp
      · rw [(hs.2.1 _ (conj_mem_stripHalf hz)).1, (hs.2.1 z hz).1, p.1.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf hz)).2.1, (hs.2.1 z hz).2.1, p.1.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf hz)).2.2.1, (hs.2.1 z hz).2.2.1, p.2.real_sym z hz]
      · rw [(hs.2.1 _ (conj_mem_stripHalf hz)).2.2.2, (hs.2.1 z hz).2.2.2, p.2.real_sym z hz])
    exact fun ξ hξ i => congrFun (heq ξ hξ) i
  · intro ho1 ho2
    have hSn : IsTSSolution sys (fun ξ i => ((-1 : ℝ) : ℂ) * S (fun k => ((-1 : ℝ) : ℂ) * ξ k) i) :=
      isTSSolution_signed_perm hs.1 1 (fun _ => (-1 : ℝ)) (fun _ => Or.inr rfl)
        (fun i j hij ξ hξ => by
          have h := (hsyms.2.2.1 i j hij ξ hξ).1
          have hf : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 4))) k)) = fun k => -ξ k := by
            funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 4))) k = k := rfl; rw [hk]; simp
          rw [hf]; simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h)
        (fun i j hij ξ hξ => by
          have h := (hsyms.2.2.1 i j hij ξ hξ).2
          have hf : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 4))) k)) = fun k => -ξ k := by
            funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 4))) k = k := rfl; rw [hk]; simp
          rw [hf]; simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_neg, one_mul] using h)
    have heq := lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSn hs.1 (fun m z hz => by
      have hsing : (fun k => ((-1 : ℝ) : ℂ) * (Pi.single m z : Fin 4 → ℂ) k) = Pi.single m (-z) := by
        ext k; by_cases hk : k = m <;> simp [hk]
      dsimp only [S]; rw [hsing]
      fin_cases m <;> dsimp
      · rw [(hs.2.1 _ (neg_mem_stripHalf hz)).1, (hs.2.1 z hz).1, ho1 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf hz)).2.1, (hs.2.1 z hz).2.1, ho1 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf hz)).2.2.1, (hs.2.1 z hz).2.2.1, ho2 z hz]; push_cast; ring
      · rw [(hs.2.1 _ (neg_mem_stripHalf hz)).2.2.2, (hs.2.1 z hz).2.2.2, ho2 z hz]; push_cast; ring)
    intro ξ hξ i
    have h1 := congrFun (heq ξ hξ) i
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h1
    linear_combination -h1
  · intro ho1
    have hSy := isTSSolution_signed_perm hs.1 permSy4 sSy4 (fun i => by fin_cases i <;> simp [sSy4])
      (fun i j hij ξ hξ => (hsyms.2.2.2.1 i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hsyms.2.2.2.1 i j hij ξ hξ).2)
    have heq := lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSy hs.1 (fun m z hz => by
      have hsing : (fun k => (sSy4 (permSy4.symm k) : ℂ) * (Pi.single m z : Fin 4 → ℂ) (permSy4.symm k)) =
          Pi.single (permSy4 m) ((sSy4 m : ℂ) * z) := by
        ext k; by_cases hk : k = permSy4 m
        · subst hk; simp
        · have hne : permSy4.symm k ≠ m := fun h => hk (by rw [← h]; simp)
          simp [hk, hne]
      rw [hsing]
      fin_cases m <;> dsimp [permSy4, sSy4]
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
        rw [(hs.2.1 (-z) (neg_mem_stripHalf hz)).1, (hs.2.1 z hz).1, ho1 z hz]; ring
      · simp only [one_mul]
      · simp only [one_mul]; rw [(hs.2.1 z hz).2.2.2, (hs.2.1 z hz).2.2.1]
      · simp only [one_mul]; rw [(hs.2.1 z hz).2.2.1, (hs.2.1 z hz).2.2.2])
    exact fun ξ hξ i => congrFun (heq ξ hξ) i
  · intro ho2
    have hSxy := isTSSolution_signed_perm hs.1 permSxy4 sSxy4 (fun i => by fin_cases i <;> simp [sSxy4])
      (fun i j hij ξ hξ => (hsyms.2.2.2.2 i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hsyms.2.2.2.2 i j hij ξ hξ).2)
    have heq := lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hSxy hs.1 (fun m z hz => by
      have hsing : (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * (Pi.single m z : Fin 4 → ℂ) (permSxy4.symm k)) =
          Pi.single (permSxy4 m) ((sSxy4 m : ℂ) * z) := by
        ext k; by_cases hk : k = permSxy4 m
        · subst hk; simp
        · have hne : permSxy4.symm k ≠ m := fun h => hk (by rw [← h]; simp)
          simp [hk, hne]
      rw [hsing]
      fin_cases m <;> dsimp [permSxy4, sSxy4]
      · simp only [one_mul]; rw [(hs.2.1 z hz).2.1, (hs.2.1 z hz).1]
      · simp only [one_mul]; rw [(hs.2.1 z hz).1, (hs.2.1 z hz).2.1]
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
        rw [(hs.2.1 (-z) (neg_mem_stripHalf hz)).2.2.1, (hs.2.1 z hz).2.2.1, ho2 z hz]; ring
      · simp only [one_mul])
    exact fun ξ hξ i => congrFun (heq ξ hξ) i

private lemma lift4Of_sub (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p q : HInftyAlpha × HInftyAlpha) {ξ : Fin 4 → ℂ} (hξ : ξ ∈ stripD 4) :
    lift4Of B hM gA gB hgA hgB hε0 hεM h33 (subHInfty p.1 q.1, subHInfty p.2 q.2) ξ =
      fun i => lift4Of B hM gA gB hgA hgB hε0 hεM h33 p ξ i -
        lift4Of B hM gA gB hgA hgB hε0 hεM h33 q ξ i := by
  have hp := lift4Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hq := lift4Of_spec B hM gA gB hgA hgB hε0 hεM h33 q
  have hpq := lift4Of_spec B hM gA gB hgA hgB hε0 hεM h33 (subHInfty p.1 q.1, subHInfty p.2 q.2)
  exact lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hpq.1 (isTSSolution_sub hp.1 hq.1) (fun m z hz => by
    fin_cases m <;> dsimp
    · rw [(hpq.2.1 z hz).1, (hp.2.1 z hz).1, (hq.2.1 z hz).1, subHInfty_apply p.1 q.1 hz]
    · rw [(hpq.2.1 z hz).2.1, (hp.2.1 z hz).2.1, (hq.2.1 z hz).2.1, subHInfty_apply p.1 q.1 hz]
    · rw [(hpq.2.1 z hz).2.2.1, (hp.2.1 z hz).2.2.1, (hq.2.1 z hz).2.2.1, subHInfty_apply p.2 q.2 hz]
    · rw [(hpq.2.1 z hz).2.2.2, (hp.2.1 z hz).2.2.2, (hq.2.1 z hz).2.2.2, subHInfty_apply p.2 q.2 hz]) ξ hξ

private lemma add_sqrt2_pi_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) :
    z + Real.sqrt 2 * Real.pi ∈ stripHalf := by
  have h := add_real_mem_stripHalf hz (Real.sqrt 2 * Real.pi)
  simpa [Complex.ofReal_mul] using h

private lemma sub_sqrt2_pi_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) :
    z - Real.sqrt 2 * Real.pi ∈ stripHalf := by
  have h := sub_real_mem_stripHalf hz (Real.sqrt 2 * Real.pi)
  simpa [Complex.ofReal_mul] using h

private lemma add_two_pi_mem_stripHalf_n4 {z : ℂ} (hz : z ∈ stripHalf) :
    z + 2 * Real.pi ∈ stripHalf := by
  have h := add_real_mem_stripHalf hz (2 * Real.pi)
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma sub_two_pi_mem_stripHalf_n4 {z : ℂ} (hz : z ∈ stripHalf) :
    z - 2 * Real.pi ∈ stripHalf := by
  have h := sub_real_mem_stripHalf hz (2 * Real.pi)
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma real_mem_stripHalf (r : ℝ) : (r : ℂ) ∈ stripHalf := by
  show |((r : ℂ)).im| < 1 / 2; simp

private lemma n4_GA_GB_mk (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
    let Mφ := max p.1.weightedNorm p.2.weightedNorm
    (∃ GA : HInftyAlpha,
      (∀ b ∈ stripHalf, GA b =
        S ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
        S ![0, b + 2 * Real.pi, 0, 0] 1) ∧
      GA.weightedNorm ≤ 960 * C0OfN4 B M * ε * Mφ) ∧
    (∃ GB : HInftyAlpha,
      (∀ c ∈ stripHalf, GB c =
        S ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
        S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) ∧
      GB.weightedNorm ≤ 1152 * C0OfN4 B M * ε * Mφ) := by
  let C0 := C0OfN4 B M
  let sys := mkSys4 B hM.le gA gB hgA hgB hε0 hεM
  let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
  let Mφ := max p.1.weightedNorm p.2.weightedNorm
  have hC0_pos : 0 < C0 := C0OfN4_pos B hM.le
  have hMφ_nn : 0 ≤ Mφ := le_trans p.1.weightedNorm_nonneg (le_max_left _ _)
  have hs := lift4Of_spec B hM gA gB hgA hgB hε0 hεM h33 p
  have hsym := lift4Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 p
  have hUopen : IsOpen (stripD 4) := by
    have heq : stripD 4 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hR_s2 : |(Real.sqrt 2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by
    rw [abs_of_pos sqrt2_pi_pos]; exact sqrt2_pi_le_two_pi
  have hR_2pi : |(2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by rw [abs_of_pos (by positivity)]
  constructor
  · -- GA
    have hholo : DifferentiableOn ℂ (fun b =>
        S ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
        S ![0, b + 2 * Real.pi, 0, 0] 1) stripHalf := by
      have h1 : DifferentiableOn ℂ (fun b =>
          S ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1) stripHalf := by
        intro b hb
        have hm := mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb)
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        have hmap : DifferentiableAt ℂ (fun w : ℂ =>
            (![0, w + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ)) b := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_const _
          · exact differentiableAt_id.add (differentiableAt_const _)
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        exact ((hs.1.1 1).differentiableAt (hUopen.mem_nhds hm) |>.comp b hmap).differentiableWithinAt
      have h2 : DifferentiableOn ℂ (fun b => S ![0, b + 2 * Real.pi, 0, 0] 1) stripHalf := by
        intro b hb
        have hm := mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb) zero_mem_stripHalf zero_mem_stripHalf
        have hmap : DifferentiableAt ℂ (fun w : ℂ => (![0, w + 2 * Real.pi, 0, 0] : Fin 4 → ℂ)) b := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_const _
          · exact differentiableAt_id.add (differentiableAt_const _)
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        exact ((hs.1.1 1).differentiableAt (hUopen.mem_nhds hm) |>.comp b hmap).differentiableWithinAt
      exact h1.sub h2
    have hreal : ∀ b ∈ stripHalf,
        starRingEnd ℂ (S ![0, starRingEnd ℂ b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
          S ![0, starRingEnd ℂ b + 2 * Real.pi, 0, 0] 1) =
        S ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
          S ![0, b + 2 * Real.pi, 0, 0] 1 := by
      intro b hb
      have hm1 := mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb)
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
      have hm2 := mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb) zero_mem_stripHalf zero_mem_stripHalf
      have hc1 := hsym.1 _ hm1 1
      have hc2 := hsym.1 _ hm2 1
      have hv1 : (fun k => starRingEnd ℂ ((![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k)) =
          ![0, starRingEnd ℂ b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by
        ext k; fin_cases k <;> simp [map_add, map_mul, map_ofNat]
      have hv2 : (fun k => starRingEnd ℂ ((![0, b + 2 * Real.pi, 0, 0] : Fin 4 → ℂ) k)) =
          ![0, starRingEnd ℂ b + 2 * Real.pi, 0, 0] := by
        ext k; fin_cases k <;> simp [map_add, map_mul, map_ofNat]
      rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
    have hbd : ∀ b ∈ stripHalf, Real.exp (-alphaWeight * |b.re|) *
        ‖S ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
          S ![0, b + 2 * Real.pi, 0, 0] 1‖ ≤ 960 * C0 * ε * Mφ := by
      intro b hb
      let p0 : Fin 4 → ℂ := ![0, b + 2 * Real.pi, 0, 0]
      let p1 : Fin 4 → ℂ := ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), 0]
      let p2 : Fin 4 → ℂ := ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)]
      have hp0 : p0 ∈ slabD 4 1 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb)
        zero_mem_stripHalf zero_mem_stripHalf, fun j hj => by fin_cases j <;> dsimp [p0]; simp [Real.pi_pos.le]; exact absurd rfl hj; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]⟩
      have hp1 : p1 ∈ slabD 4 1 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb)
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi)) zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [p1]; simp [Real.pi_pos.le]; exact absurd rfl hj; simpa [Complex.mul_re] using hR_s2; simp [Real.pi_pos.le]⟩
      have hp2 : p2 ∈ slabD 4 1 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb)
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi)),
        fun j hj => by fin_cases j <;> dsimp [p2]; simp [Real.pi_pos.le]; exact absurd rfl hj; simpa [Complex.mul_re] using hR_s2; simpa [Complex.mul_re] using hR_s2⟩
      have hst1 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * Mφ) hs.1
        1 1 2 (by decide) (by decide) (hs.2.2 1) hp0 hp1 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
        (by simp [p0]) (by simp [p1])
      have hst2 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * Mφ) hs.1
        1 1 3 (by decide) (by decide) (hs.2.2 1) hp1 hp2 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
        (by simp [p1]) (by simp [p2])
      have hd1 : |(p1 2).re - (p0 2).re| = Real.sqrt 2 * Real.pi := by
        dsimp only [p1, p0]
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.zero_re, sub_zero,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        exact abs_of_pos sqrt2_pi_pos
      have hd2 : |(p2 3).re - (p1 3).re| = Real.sqrt 2 * Real.pi := by
        dsimp only [p2, p1]
        simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.zero_re, sub_zero,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        exact abs_of_pos sqrt2_pi_pos
      rw [hd1] at hst1; rw [hd2] at hst2
      have hcomb : Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) * ‖S p2 1 - S p0 1‖ ≤ 480 * C0 * ε * Mφ := by
        have htri : ‖S p2 1 - S p0 1‖ ≤ ‖S p2 1 - S p1 1‖ + ‖S p1 1 - S p0 1‖ := by
          rw [show S p2 1 - S p0 1 = (S p2 1 - S p1 1) + (S p1 1 - S p0 1) by ring]; exact norm_add_le _ _
        have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |(b + 2 * Real.pi).re|)).le
        have hlen := two_sqrt2_pi_le_10
        have hce : 0 ≤ C0 * ε * Mφ := by positivity
        dsimp only [p0, p1] at hst1 hst2
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hst1 hst2
        change Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) * ‖S p1 1 - S p0 1‖ ≤
          3 * C0 * ε * (16 * Mφ) * (Real.sqrt 2 * Real.pi) at hst1
        change Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) * ‖S p2 1 - S p1 1‖ ≤
          3 * C0 * ε * (16 * Mφ) * (Real.sqrt 2 * Real.pi) at hst2
        nlinarith only [hm, hst1, hst2, hlen, hce]
      have hshift_exp : Real.exp (-alphaWeight * |b.re|) ≤ 2 * Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) := by
        have htri : |(b + 2 * Real.pi).re| ≤ |b.re| + 2 * Real.pi := by
          rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          simpa [abs_of_pos Real.pi_pos] using abs_add_le b.re (2 * Real.pi)
        have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
        have h1 : -alphaWeight * |b.re| ≤ alphaWeight * (2 * Real.pi) + (-alphaWeight * |(b + 2 * Real.pi).re|) := by
          nlinarith only [hα, htri]
        calc Real.exp (-alphaWeight * |b.re|)
            ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |(b + 2 * Real.pi).re|)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) := by gcongr; exact exp_alpha_two_pi_le_two_n4
      have hm := mul_le_mul_of_nonneg_right hshift_exp (norm_nonneg (S p2 1 - S p0 1))
      linarith only [hm, hcomb]
    let GA := mkHInftyAlpha (fun b => S ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
      S ![0, b + 2 * Real.pi, 0, 0] 1) hholo hreal ⟨960 * C0 * ε * Mφ, hbd⟩
    exact ⟨GA, fun b hb => mkHInftyAlpha_apply hb,
      HInftyAlpha.weightedNorm_le GA (fun b hb => by rw [mkHInftyAlpha_apply hb]; exact hbd b hb)⟩
  · -- GB
    have hholo : DifferentiableOn ℂ (fun c =>
        S ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
        S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) stripHalf := by
      have h1 : DifferentiableOn ℂ (fun c =>
          S ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2) stripHalf := by
        intro c hc
        have hm := mem_stripD4 zero_mem_stripHalf (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
          (add_sqrt2_pi_mem_stripHalf hc) (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        have hmap : DifferentiableAt ℂ (fun w : ℂ =>
            (![0, (2 * Real.pi : ℂ), w + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ)) c := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_const _
          · exact differentiableAt_const _
          · exact differentiableAt_id.add (differentiableAt_const _)
          · exact differentiableAt_const _
        exact ((hs.1.1 2).differentiableAt (hUopen.mem_nhds hm) |>.comp c hmap).differentiableWithinAt
      have h2 : DifferentiableOn ℂ (fun c => S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) stripHalf := by
        intro c hc
        have hm := mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf (add_sqrt2_pi_mem_stripHalf hc) zero_mem_stripHalf
        have hmap : DifferentiableAt ℂ (fun w : ℂ => (![0, 0, w + Real.sqrt 2 * Real.pi, 0] : Fin 4 → ℂ)) c := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_const _
          · exact differentiableAt_const _
          · exact differentiableAt_id.add (differentiableAt_const _)
          · exact differentiableAt_const _
        exact ((hs.1.1 2).differentiableAt (hUopen.mem_nhds hm) |>.comp c hmap).differentiableWithinAt
      exact h1.sub h2
    have hreal : ∀ c ∈ stripHalf,
        starRingEnd ℂ (S ![0, (2 * Real.pi : ℂ), starRingEnd ℂ c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
          S ![0, 0, starRingEnd ℂ c + Real.sqrt 2 * Real.pi, 0] 2) =
        S ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
          S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2 := by
      intro c hc
      have hm1 := mem_stripD4 zero_mem_stripHalf (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
        (add_sqrt2_pi_mem_stripHalf hc) (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
      have hm2 := mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf (add_sqrt2_pi_mem_stripHalf hc) zero_mem_stripHalf
      have hc1 := hsym.1 _ hm1 2
      have hc2 := hsym.1 _ hm2 2
      have hv1 : (fun k => starRingEnd ℂ ((![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k)) =
          ![0, (2 * Real.pi : ℂ), starRingEnd ℂ c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] := by
        ext k; fin_cases k <;> simp [map_add, map_mul, map_ofNat]
      have hv2 : (fun k => starRingEnd ℂ ((![0, 0, c + Real.sqrt 2 * Real.pi, 0] : Fin 4 → ℂ) k)) =
          ![0, 0, starRingEnd ℂ c + Real.sqrt 2 * Real.pi, 0] := by
        ext k; fin_cases k <;> simp [map_add, map_mul]
      rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
    have hbd : ∀ c ∈ stripHalf, Real.exp (-alphaWeight * |c.re|) *
        ‖S ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
          S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2‖ ≤ 1152 * C0 * ε * Mφ := by
      intro c hc
      let p0 : Fin 4 → ℂ := ![0, 0, c + Real.sqrt 2 * Real.pi, 0]
      let p1 : Fin 4 → ℂ := ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, 0]
      let p2 : Fin 4 → ℂ := ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)]
      have hp0 : p0 ∈ slabD 4 2 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf
        (add_sqrt2_pi_mem_stripHalf hc) zero_mem_stripHalf, fun j hj => by fin_cases j <;> dsimp [p0]; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]; exact absurd rfl hj; simp [Real.pi_pos.le]⟩
      have hp1 : p1 ∈ slabD 4 2 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf
        (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
        (add_sqrt2_pi_mem_stripHalf hc) zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [p1]; simp [Real.pi_pos.le]; simp [Complex.mul_re]; exact absurd rfl hj; simp [Real.pi_pos.le]⟩
      have hp2 : p2 ∈ slabD 4 2 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf
        (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
        (add_sqrt2_pi_mem_stripHalf hc) (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi)),
        fun j hj => by fin_cases j <;> dsimp [p2]; simp [Real.pi_pos.le]; simp [Complex.mul_re]; exact absurd rfl hj; simpa [Complex.mul_re] using hR_s2⟩
      have hst1 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * Mφ) hs.1
        2 2 1 (by decide) (by decide) (hs.2.2 2) hp0 hp1 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
        (by simp [p0]) (by simp [p1])
      have hst2 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * Mφ) hs.1
        2 2 3 (by decide) (by decide) (hs.2.2 2) hp1 hp2 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl)
        (by simp [p1]) (by simp [p2])
      have hd1 : |(p1 1).re - (p0 1).re| = 2 * Real.pi := by
        dsimp only [p1, p0]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.zero_re, sub_zero,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        exact abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
      have hd2 : |(p2 3).re - (p1 3).re| = Real.sqrt 2 * Real.pi := by
        dsimp only [p2, p1]
        simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.zero_re, sub_zero,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        exact abs_of_pos sqrt2_pi_pos
      rw [hd1] at hst1; rw [hd2] at hst2
      have hcomb : Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) * ‖S p2 2 - S p0 2‖ ≤ 576 * C0 * ε * Mφ := by
        have htri : ‖S p2 2 - S p0 2‖ ≤ ‖S p2 2 - S p1 2‖ + ‖S p1 2 - S p0 2‖ := by
          rw [show S p2 2 - S p0 2 = (S p2 2 - S p1 2) + (S p1 2 - S p0 2) by ring]; exact norm_add_le _ _
        have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|)).le
        have hlen := two_pi_add_sqrt2_pi_le_12
        have hce : 0 ≤ C0 * ε * Mφ := by positivity
        dsimp only [p0, p1] at hst1 hst2
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hst1 hst2
        change Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) * ‖S p1 2 - S p0 2‖ ≤
          3 * C0 * ε * (16 * Mφ) * (2 * Real.pi) at hst1
        change Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) * ‖S p2 2 - S p1 2‖ ≤
          3 * C0 * ε * (16 * Mφ) * (Real.sqrt 2 * Real.pi) at hst2
        nlinarith only [hm, hst1, hst2, hlen, hce]
      have hshift_exp : Real.exp (-alphaWeight * |c.re|) ≤
          2 * Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := by
        have htri : |(c + Real.sqrt 2 * Real.pi).re| ≤ |c.re| + Real.sqrt 2 * Real.pi := by
          rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          simpa [abs_of_pos sqrt2_pi_pos] using abs_add_le c.re (Real.sqrt 2 * Real.pi)
        have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
        have h1 : -alphaWeight * |c.re| ≤ alphaWeight * (Real.sqrt 2 * Real.pi) +
            (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := by nlinarith only [hα, htri]
        calc Real.exp (-alphaWeight * |c.re|)
            ≤ Real.exp (alphaWeight * (Real.sqrt 2 * Real.pi) +
                (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (alphaWeight * (Real.sqrt 2 * Real.pi)) *
                Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := by gcongr; exact exp_alpha_sqrt2_pi_le_two_n4
      have hm := mul_le_mul_of_nonneg_right hshift_exp (norm_nonneg (S p2 2 - S p0 2))
      linarith only [hm, hcomb]
    let GB := mkHInftyAlpha (fun c => S ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
      S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) hholo hreal ⟨1152 * C0 * ε * Mφ, hbd⟩
    exact ⟨GB, fun c hc => mkHInftyAlpha_apply hc,
      HInftyAlpha.weightedNorm_le GB (fun c hc => by rw [mkHInftyAlpha_apply hc]; exact hbd c hc)⟩

private noncomputable def G4AOf (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (n4_GA_GB_mk B hM gA gB hgA hgB hε0 hεM h33 p).1

private noncomputable def G4BOf (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (n4_GA_GB_mk B hM gA gB hgA hgB hε0 hεM h33 p).2

private lemma G4AOf_spec (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ b ∈ stripHalf, G4AOf B hM gA gB hgA hgB hε0 hεM h33 p b =
      lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
        ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
      lift4Of B hM gA gB hgA hgB hε0 hεM h33 p ![0, b + 2 * Real.pi, 0, 0] 1) ∧
    (G4AOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      960 * C0OfN4 B M * ε * max p.1.weightedNorm p.2.weightedNorm :=
  Classical.choose_spec (n4_GA_GB_mk B hM gA gB hgA hgB hε0 hεM h33 p).1

private lemma G4BOf_spec (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ c ∈ stripHalf, G4BOf B hM gA gB hgA hgB hε0 hεM h33 p c =
      lift4Of B hM gA gB hgA hgB hε0 hεM h33 p
        ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
      lift4Of B hM gA gB hgA hgB hε0 hεM h33 p ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) ∧
    (G4BOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      1152 * C0OfN4 B M * ε * max p.1.weightedNorm p.2.weightedNorm :=
  Classical.choose_spec (n4_GA_GB_mk B hM gA gB hgA hgB hε0 hεM h33 p).2

private noncomputable def G4AsymOf (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (mk_symmetrized_HInftyAlpha (G4AOf B hM gA gB hgA hgB hε0 hεM h33 p)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) exp_alpha_two_pi_le_two_n4)

private noncomputable def G4BsymOf (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha :=
  Classical.choose (mk_symmetrized_HInftyAlpha (G4BOf B hM gA gB hgA hgB hε0 hεM h33 p)
    sqrt2_pi_pos.le exp_alpha_sqrt2_pi_le_two_n4)

private lemma G4AsymOf_spec (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ z ∈ stripHalf, G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 p z =
      (1 / 2 : ℂ) * (G4AOf B hM gA gB hgA hgB hε0 hεM h33 p z +
        G4AOf B hM gA gB hgA hgB hε0 hεM h33 p (-z - (2 * Real.pi : ℂ)))) ∧
    (∀ z ∈ stripHalf, G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 p (-z - (2 * Real.pi : ℂ)) =
      G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 p z) ∧
    (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      1440 * C0OfN4 B M * ε * max p.1.weightedNorm p.2.weightedNorm := by
  have hs := Classical.choose_spec (mk_symmetrized_HInftyAlpha (G4AOf B hM gA gB hgA hgB hε0 hεM h33 p)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) exp_alpha_two_pi_le_two_n4)
  refine ⟨fun z hz => by simpa only [G4AsymOf, Complex.ofReal_mul, Complex.ofReal_ofNat] using hs.1 z hz,
    fun z hz => by simpa only [G4AsymOf, Complex.ofReal_mul, Complex.ofReal_ofNat] using hs.2.1 z hz,
    hs.2.2.trans ?_⟩
  linarith only [(G4AOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).2]

private lemma G4BsymOf_spec (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) :
    (∀ z ∈ stripHalf, G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 p z =
      (1 / 2 : ℂ) * (G4BOf B hM gA gB hgA hgB hε0 hεM h33 p z +
        G4BOf B hM gA gB hgA hgB hε0 hεM h33 p (-z - (Real.sqrt 2 * Real.pi : ℂ)))) ∧
    (∀ z ∈ stripHalf, G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 p (-z - (Real.sqrt 2 * Real.pi : ℂ)) =
      G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 p z) ∧
    (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 p).weightedNorm ≤
      1728 * C0OfN4 B M * ε * max p.1.weightedNorm p.2.weightedNorm := by
  have hs := Classical.choose_spec (mk_symmetrized_HInftyAlpha (G4BOf B hM gA gB hgA hgB hε0 hεM h33 p)
    sqrt2_pi_pos.le exp_alpha_sqrt2_pi_le_two_n4)
  refine ⟨fun z hz => by simpa only [G4BsymOf, Complex.ofReal_mul] using hs.1 z hz,
    fun z hz => by simpa only [G4BsymOf, Complex.ofReal_mul] using hs.2.1 z hz,
    hs.2.2.trans ?_⟩
  linarith only [(G4BOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).2]

private noncomputable def L4Of (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (p : HInftyAlpha × HInftyAlpha) : HInftyAlpha × HInftyAlpha :=
  (subHInfty phi0HInfty (diffInverseOddHInfty (2 * Real.pi) (by positivity) (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 p)),
   subHInfty phi0HInfty (diffInverseOddHInfty (Real.sqrt 2 * Real.pi) sqrt2_pi_pos (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 p)))

private lemma L4Of_props (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h34560 : 34560 * C0OfN4 B M * ε ≤ 1) :
    have h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2 := by
      have : 0 ≤ C0OfN4 B M * ε := mul_nonneg (C0OfN4_pos B hM.le).le hε0; linarith
    let L4 := L4Of B hM gA gB hgA hgB hε0 hεM h33
    (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L4 p).1 ∧ IsOddOnStrip (L4 p).2) ∧
    (∀ p q, max (weightedDiffNorm (L4 p).1 (L4 q).1) (weightedDiffNorm (L4 p).2 (L4 q).2) ≤
      17280 * C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
    (∃ φA φB : HInftyAlpha,
      IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L4 (φA, φB) = (φA, φB) ∧
      (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L4 p = p → p = (φA, φB)) ∧
      max (weightedDiffNorm φA phi0HInfty) (weightedDiffNorm φB phi0HInfty) ≤
        34560 * C0OfN4 B M * ε * phi0HInfty.weightedNorm) := by
  have h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2 := by
    have : 0 ≤ C0OfN4 B M * ε := mul_nonneg (C0OfN4_pos B hM.le).le hε0; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hphi0_odd : IsOddOnStrip phi0HInfty := fun z hz => by
    rw [phi0HInfty, mkHInftyAlpha_apply (neg_mem_stripHalf hz), mkHInftyAlpha_apply hz]; rfl
  have hodd : ∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
      IsOddOnStrip (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).1 ∧
      IsOddOnStrip (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).2 := fun _ _ _ =>
    ⟨subHInfty_isOdd hphi0_odd (fun z hz => by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply (neg_mem_stripHalf hz),
        mkHInftyAlpha_apply hz, diffInverseOddOp, neg_neg]; ring),
     subHInfty_isOdd hphi0_odd (fun z hz => by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply (neg_mem_stripHalf hz),
        mkHInftyAlpha_apply hz, diffInverseOddOp, neg_neg]; ring)⟩
  have hlip : ∀ p q,
      max (weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).1 (L4Of B hM gA gB hgA hgB hε0 hεM h33 q).1)
          (weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).2 (L4Of B hM gA gB hgA hgB hε0 hεM h33 q).2) ≤
        17280 * C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by
    intro p q
    let d := (subHInfty p.1 q.1, subHInfty p.2 q.2)
    have hd_max : max d.1.weightedNorm d.2.weightedNorm = max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by
      simp only [d, subHInfty_weightedNorm]
    have hGA_sub : ∀ z ∈ stripHalf, G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 d z =
        G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 p z - G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 q z := by
      intro z hz
      have hpt : ∀ w ∈ stripHalf, G4AOf B hM gA gB hgA hgB hε0 hεM h33 d w =
          G4AOf B hM gA gB hgA hgB hε0 hεM h33 p w - G4AOf B hM gA gB hgA hgB hε0 hεM h33 q w := by
        intro w hw
        rw [(G4AOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 w hw,
          (G4AOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 w hw,
          (G4AOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 w hw]
        have hm1 := mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hw)
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        have hm2 := mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hw) zero_mem_stripHalf zero_mem_stripHalf
        rw [lift4Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q hm1,
          lift4Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q hm2]; ring
      have hz2 := sub_two_pi_mem_stripHalf_n4 (neg_mem_stripHalf hz)
      rw [(G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 z hz,
        (G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 z hz,
        (G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 z hz, hpt z hz, hpt _ hz2]; ring
    have hGB_sub : ∀ z ∈ stripHalf, G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 d z =
        G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 p z - G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 q z := by
      intro z hz
      have hpt : ∀ w ∈ stripHalf, G4BOf B hM gA gB hgA hgB hε0 hεM h33 d w =
          G4BOf B hM gA gB hgA hgB hε0 hεM h33 p w - G4BOf B hM gA gB hgA hgB hε0 hεM h33 q w := by
        intro w hw
        rw [(G4BOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 w hw,
          (G4BOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 w hw,
          (G4BOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 w hw]
        have hm1 := mem_stripD4 zero_mem_stripHalf
          (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
          (add_sqrt2_pi_mem_stripHalf hw) (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        have hm2 := mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf (add_sqrt2_pi_mem_stripHalf hw) zero_mem_stripHalf
        rw [lift4Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q hm1,
          lift4Of_sub B hM gA gB hgA hgB hε0 hεM h33 p q hm2]; ring
      have hz2 := sub_sqrt2_pi_mem_stripHalf (neg_mem_stripHalf hz)
      rw [(G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).1 z hz,
        (G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 p).1 z hz,
        (G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 q).1 z hz, hpt z hz, hpt _ hz2]; ring
    apply max_le
    · apply weightedDiffNorm_le; intro z hz
      have hdiff : (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).1 z - (L4Of B hM gA gB hgA hgB hε0 hεM h33 q).1 z =
          -(diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 d) z) := by
        simp only [L4Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
        rw [diffInverseOddOp_sub_eq_n4 hT_two_pi_n4 _ _ _ hGA_sub hz]; ring
      rw [hdiff, norm_neg]
      have h1 := (diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 d)).exp_mul_norm_le_weightedNorm hz
      have h2 := diffInverseOddHInfty_weightedNorm_le h2pi_pos (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 d)
      have h4 := (G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).2.2
      rw [hd_max] at h4
      have hnn := (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm_nonneg
      have hce : 0 ≤ C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) :=
        mul_nonneg (mul_nonneg (C0OfN4_pos B hM.le).le hε0) (le_trans (weightedDiffNorm_nonneg p.1 q.1) (le_max_left _ _))
      calc _ ≤ diffInverseConst (2 * Real.pi) * (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm := h1.trans h2
        _ ≤ 8 * (1440 * C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) :=
            mul_le_mul diffInverseConst_le_8 h4 hnn (by norm_num)
        _ ≤ 17280 * C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by linarith only [hce]
    · apply weightedDiffNorm_le; intro z hz
      have hdiff : (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).2 z - (L4Of B hM gA gB hgA hgB hε0 hεM h33 q).2 z =
          -(diffInverseOddHInfty (Real.sqrt 2 * Real.pi) sqrt2_pi_pos (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 d) z) := by
        simp only [L4Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
        rw [diffInverseOddOp_sub_eq_n4 hT_sqrt2_pi_n4 _ _ _ hGB_sub hz]; ring
      rw [hdiff, norm_neg]
      have h1 := (diffInverseOddHInfty (Real.sqrt 2 * Real.pi) sqrt2_pi_pos (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 d)).exp_mul_norm_le_weightedNorm hz
      have h2 := diffInverseOddHInfty_weightedNorm_le sqrt2_pi_pos (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 d)
      have h4 := (G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 d).2.2
      rw [hd_max] at h4
      have hnn := (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm_nonneg
      calc _ ≤ diffInverseConst (Real.sqrt 2 * Real.pi) * (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 d).weightedNorm := h1.trans h2
        _ ≤ 10 * (1728 * C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) :=
            mul_le_mul diffInverseConst_le_10 h4 hnn (by norm_num)
        _ = 17280 * C0OfN4 B M * ε * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := by ring
  refine ⟨hodd, hlip, ?_⟩
  have hhalf : ∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
      max (weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).1 (L4Of B hM gA gB hgA hgB hε0 hεM h33 q).1)
          (weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 p).2 (L4Of B hM gA gB hgA hgB hε0 hεM h33 q).2) ≤
        (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2) := fun p q _ _ _ _ =>
    (hlip p q).trans (mul_le_mul_of_nonneg_right (by linarith only [h34560])
      (le_trans (weightedDiffNorm_nonneg p.1 q.1) (le_max_left _ _)))
  obtain ⟨φA, φB, hoA, hoB, hfix, huniq, hdist⟩ :=
    exists_unique_fixedPoint_HInftyOdd_prod (L4Of B hM gA gB hgA hgB hε0 hεM h33) hodd hhalf phi0HInfty hphi0_odd
  refine ⟨φA, φB, hoA, hoB, hfix, huniq, hdist.trans ?_⟩
  have hL0A : weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).1 phi0HInfty ≤
      17280 * C0OfN4 B M * ε * phi0HInfty.weightedNorm := by
    apply weightedDiffNorm_le; intro z hz
    simp only [L4Of, subHInfty_apply _ _ hz, sub_sub_cancel_left, norm_neg]
    have h1 := (diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le h2pi_pos (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))
    have h4 := (G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).2.2
    rw [max_self] at h4
    have hce : 0 ≤ C0OfN4 B M * ε * phi0HInfty.weightedNorm :=
      mul_nonneg (mul_nonneg (C0OfN4_pos B hM.le).le hε0) phi0HInfty.weightedNorm_nonneg
    calc _ ≤ diffInverseConst (2 * Real.pi) * (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm := h1.trans h2
      _ ≤ 8 * (1440 * C0OfN4 B M * ε * phi0HInfty.weightedNorm) :=
          mul_le_mul diffInverseConst_le_8 h4 (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm_nonneg (by norm_num)
      _ ≤ 17280 * C0OfN4 B M * ε * phi0HInfty.weightedNorm := by linarith only [hce]
  have hL0B : weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).2 phi0HInfty ≤
      17280 * C0OfN4 B M * ε * phi0HInfty.weightedNorm := by
    apply weightedDiffNorm_le; intro z hz
    simp only [L4Of, subHInfty_apply _ _ hz, sub_sub_cancel_left, norm_neg]
    have h1 := (diffInverseOddHInfty (Real.sqrt 2 * Real.pi) sqrt2_pi_pos (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le sqrt2_pi_pos (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty))
    have h4 := (G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).2.2
    rw [max_self] at h4
    calc _ ≤ diffInverseConst (Real.sqrt 2 * Real.pi) * (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm := h1.trans h2
      _ ≤ 10 * (1728 * C0OfN4 B M * ε * phi0HInfty.weightedNorm) :=
          mul_le_mul diffInverseConst_le_10 h4 (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).weightedNorm_nonneg (by norm_num)
      _ = 17280 * C0OfN4 B M * ε * phi0HInfty.weightedNorm := by ring
  have hmax : max (weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).1 phi0HInfty)
      (weightedDiffNorm (L4Of B hM gA gB hgA hgB hε0 hεM h33 (phi0HInfty, phi0HInfty)).2 phi0HInfty) ≤
      17280 * C0OfN4 B M * ε * phi0HInfty.weightedNorm := max_le hL0A hL0B
  linarith only [hmax]

/-! ### 5. Proposition 5.2 (simultaneous central-inversion zero-defect proof) & stability -/

private lemma n4_prop52_D1 (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h34560 : 34560 * C0OfN4 B M * ε ≤ 1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (hfix : L4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) = (φA, φB)) :
    let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
    let φang : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m ζ => B.φNF m (eval4 gA gB ε ζ)
    ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      S ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
        S ξ i = (2 * Real.pi : ℂ) * Complex.cos (φang i ξ) := by
  let C0 := C0OfN4 B M
  let sys := mkSys4 B hM.le gA gB hgA hgB hε0 hεM
  let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let φang : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m ζ => B.φNF m (eval4 gA gB ε ζ)
  have hC0_pos : 0 < C0 := C0OfN4_pos B hM.le
  have hs := lift4Of_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hsym := lift4Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hsyms := mkSys4_symmetries B hM.le gA gB hgA hgB hε0 hεM
  have hEv_maps : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval4_mem_closed B gA gB hgA hgB hε0 hεM hζ
  have hEv_open : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ζ hζ)
  have hφ_holo : ∀ i, DifferentiableOn ℂ (φang i) (stripD 4) := fun i =>
    (B.φ_holo i).comp (eval4_diff_on gA gB ε) hEv_open
  have hsin_ne : ∀ i j, i ≠ j → ∀ ζ ∈ stripD 4, Complex.sin (φang j ζ - φang i ζ) ≠ 0 := by
    intro i j hij ζ hζ hz
    have hlo := B.sin_lower i j hij (eval4 gA gB ε ζ) (hEv_maps ζ hζ)
    rw [show B.φNF j (eval4 gA gB ε ζ) - B.φNF i (eval4 gA gB ε ζ) = φang j ζ - φang i ζ from rfl,
      hz, norm_zero] at hlo
    linarith
  have hUopen : IsOpen (stripD 4) := by
    have heq : stripD 4 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  -- Affine solutions U1 = 2π cos φ, U2 = 2π sin φ
  let U1fun : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun ζ i => (2 * Real.pi : ℂ) * Complex.cos (φang i ζ)
  let U2fun : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun ζ i => (2 * Real.pi : ℂ) * Complex.sin (φang i ζ)
  have hU1_sol : IsTSSolution sys U1fun := by
    have h := affine_isTSSolution sys φang hφ_holo hsin_ne (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (2 * Real.pi : ℂ)
    convert h using 1; funext ζ i; simp [U1fun]
  let τ1 : Fin 4 → ℝ := ![0, 2 * Real.pi, Real.sqrt 2 * Real.pi, Real.sqrt 2 * Real.pi]
  let D1S : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun ζ i => S (fun k => ζ k + (τ1 k : ℂ)) i - S ζ i - U1fun ζ i
  have hD1_sol : IsTSSolution sys D1S :=
    isTSSolution_sub (isTSSolution_sub
      (isTSSolution_shift hs.1 τ1
        (fun i j hij ζ hζ => by simpa [τ1] using (hsyms.1 0 1 1 1 i j hij ζ hζ).1)
        (fun i j hij ζ hζ => by simpa [τ1] using (hsyms.1 0 1 1 1 i j hij ζ hζ).2))
      hs.1) hU1_sol
  -- Axis angle identities from D4_sym:
  -- On (a, 0, 0, 0) (or shifted by periods): R_2 = R_3 → φ_0 = π/2, φ_1 = 0
  -- On (0, 0, c, 0) / (0, 0, 0, d) (or shifted by periods): R_0 = R_1 → φ_2 = -π/4, φ_3 = π/4
  have hφ_ax_R23 : ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1, R 2 = R 3 →
      B.φNF 0 R = (Real.pi / 2 : ℂ) ∧ B.φNF 1 R = 0 := by
    intro R hR h23
    have hR2 : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ R hR2
    have hd := B.D4_sym R hR
    have hmat : (![R 0, R 1, R 3, R 2] : Fin 4 → ℂ) = R := by
      ext k; fin_cases k <;> simp [h23]
    have hθ0 : B.θNF 0 R = -B.θNF 0 R := by simpa [hmat] using hd.2.2.1
    have hθ1 : B.θNF 1 R = (Real.pi : ℝ) - B.θNF 1 R := by simpa [hmat] using hd.2.2.2.1
    constructor
    · rw [hφeq.1]; push_cast; linear_combination (1 / 2 : ℂ) * hθ0
    · rw [hφeq.2.1]; push_cast; linear_combination (1 / 2 : ℂ) * hθ1
  have hφ_ax_R01 : ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1, R 0 = R 1 →
      B.φNF 2 R = -(Real.pi / 4 : ℂ) ∧ B.φNF 3 R = (Real.pi / 4 : ℂ) := by
    intro R hR h01
    have hR2 : R ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) := fun j => (hR j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ R hR2
    have hd := B.D4_sym R hR
    have hmat : (![R 1, R 0, R 2, R 3] : Fin 4 → ℂ) = R := by
      ext k; fin_cases k <;> simp [h01]
    have hθ2 : B.θNF 2 R = (Real.pi / 2 : ℝ) - B.θNF 2 R := by simpa [hmat] using hd.2.2.2.2.2.2.2.2.1
    have hθ3 : B.θNF 3 R = (3 * Real.pi / 2 : ℝ) - B.θNF 3 R := by simpa [hmat] using hd.2.2.2.2.2.2.2.2.2
    constructor
    · rw [hφeq.2.2.1]; push_cast at hθ2 ⊢; linear_combination (1 / 2 : ℂ) * hθ2
    · rw [hφeq.2.2.2]; push_cast at hθ3 ⊢; linear_combination (1 / 2 : ℂ) * hθ3
  have hgpA : gA (-(2 * Real.pi : ℂ)) = gA 0 := by
    have := admissible_int_periodic gA (-1) (by simp [stripOne] : (0 : ℂ) ∈ stripOne); simpa using this
  have hgpA_pos : gA ((2 * Real.pi : ℂ)) = gA 0 := by
    have := admissible_int_periodic gA 1 (by simp [stripOne] : (0 : ℂ) ∈ stripOne); simpa using this
  have hgpB : gB ((Real.sqrt 2 : ℂ) * (-(Real.sqrt 2 * Real.pi : ℂ))) = gB 0 := by
    have hs2 : (Real.sqrt 2 : ℂ) * (-(Real.sqrt 2 * Real.pi : ℂ)) = -(2 * Real.pi : ℂ) := by
      have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      linear_combination -(Real.pi : ℂ) * h
    rw [hs2]
    have := admissible_int_periodic gB (-1) (by simp [stripOne] : (0 : ℂ) ∈ stripOne); simpa using this
  -- U1 values on axes and shifted points
  have hU1_0 : ∀ a ∈ stripHalf, U1fun ![a, 0, 0, 0] 0 = 0 := fun a ha => by
    have hm := mem_stripD4 ha zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf
    have hφ := (hφ_ax_R23 _ (hEv_maps _ hm) (by simp [eval4])).1
    dsimp only [U1fun, φang]; rw [hφ]
    simp only [← Complex.ofReal_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_cos,
      Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero]
  have hU1_0_sh : ∀ a ∈ stripHalf,
      U1fun ![a, -(2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] 0 = 0 := fun a ha => by
    have hm := mem_stripD4 ha (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
    have hφ := (hφ_ax_R23 _ (hEv_maps _ hm) (by simp [eval4])).1
    dsimp only [U1fun, φang]; rw [hφ]
    simp only [← Complex.ofReal_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_cos,
      Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero]
  have hU1_1 : ∀ b ∈ stripHalf, U1fun ![0, b, 0, 0] 1 = (2 * Real.pi : ℂ) := fun b hb => by
    have hm := mem_stripD4 zero_mem_stripHalf hb zero_mem_stripHalf zero_mem_stripHalf
    have hφ := (hφ_ax_R23 _ (hEv_maps _ hm) (by simp [eval4])).2
    simp [U1fun, φang, hφ]
  have hU1_1_sh : ∀ b ∈ stripHalf,
      U1fun ![0, b, -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] 1 = (2 * Real.pi : ℂ) := fun b hb => by
    have hm := mem_stripD4 zero_mem_stripHalf hb
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
    have hφ := (hφ_ax_R23 _ (hEv_maps _ hm) (by simp [eval4])).2
    simp [U1fun, φang, hφ]
  have hcos_pi4 : (2 * Real.pi : ℂ) * Complex.cos (-(Real.pi / 4 : ℂ)) = (Real.sqrt 2 * Real.pi : ℂ) := by
    rw [Complex.cos_neg, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; ring
  have hcos_pi4' : (2 * Real.pi : ℂ) * Complex.cos ((Real.pi / 4 : ℂ)) = (Real.sqrt 2 * Real.pi : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; ring
  have hU1_2 : ∀ c ∈ stripHalf, U1fun ![0, 0, c, 0] 2 = (Real.sqrt 2 * Real.pi : ℂ) := fun c hc => by
    have hm := mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf hc zero_mem_stripHalf
    have hφ := (hφ_ax_R01 _ (hEv_maps _ hm) (by simp [eval4])).1
    simp only [U1fun, φang, hφ, hcos_pi4]
  have hU1_2_sh : ∀ c ∈ stripHalf,
      U1fun ![0, -(2 * Real.pi : ℂ), c, -(Real.sqrt 2 * Real.pi : ℂ)] 2 = (Real.sqrt 2 * Real.pi : ℂ) := fun c hc => by
    have hm := mem_stripD4 zero_mem_stripHalf
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
      hc (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
    have hφ := (hφ_ax_R01 _ (hEv_maps _ hm) (by simp [eval4, hgpA])).1
    simp only [U1fun, φang, hφ, hcos_pi4]
  have hU1_3 : ∀ d ∈ stripHalf, U1fun ![0, 0, 0, d] 3 = (Real.sqrt 2 * Real.pi : ℂ) := fun d hd => by
    have hm := mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf hd
    have hφ := (hφ_ax_R01 _ (hEv_maps _ hm) (by simp [eval4])).2
    simp only [U1fun, φang, hφ, hcos_pi4']
  -- Fixed-point equations for φA and φB
  have hFA : ∀ b ∈ stripHalf, φA (b + 2 * Real.pi) - φA b =
      (2 * Real.pi : ℂ) - G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) b := by
    intro b hb
    have hb2 := add_two_pi_mem_stripHalf_n4 hb
    have hfix1 : (L4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 = φA := congrArg Prod.fst hfix
    have h1 := congrArg (fun F : HInftyAlpha => F b) hfix1.symm
    have h2 := congrArg (fun F : HInftyAlpha => F (b + 2 * Real.pi)) hfix1.symm
    rw [h2, h1]
    simp only [L4Of, subHInfty_apply _ _ hb2, subHInfty_apply _ _ hb,
      phi0HInfty, mkHInftyAlpha_apply hb2, mkHInftyAlpha_apply hb, id_eq, diffInverseOddHInfty]
    obtain ⟨_, Iodd, _, hIodd_eq, _, _, _, _, _, _, _, htele⟩ :=
      (lemma_3_1_difference_inverse_proved (2 * Real.pi) hT_two_pi_n4).2.2
        (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    have hsym_G : ∀ z ∈ stripHalf, G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (-z - ((2 * Real.pi : ℝ) : ℂ)) =
        G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) z := fun z hz => by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using (G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2.1 z hz
    have ht := htele hsym_G b hb
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at ht
    rw [hIodd_eq (b + 2 * Real.pi) hb2, hIodd_eq b hb] at ht
    linear_combination -ht
  have hFB : ∀ c ∈ stripHalf, φB (c + Real.sqrt 2 * Real.pi) - φB c =
      (Real.sqrt 2 * Real.pi : ℂ) - G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) c := by
    intro c hc
    have hc2 := add_sqrt2_pi_mem_stripHalf hc
    have hfix2 : (L4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2 = φB := congrArg Prod.snd hfix
    have h1 := congrArg (fun F : HInftyAlpha => F c) hfix2.symm
    have h2 := congrArg (fun F : HInftyAlpha => F (c + Real.sqrt 2 * Real.pi)) hfix2.symm
    rw [h2, h1]
    simp only [L4Of, subHInfty_apply _ _ hc2, subHInfty_apply _ _ hc,
      phi0HInfty, mkHInftyAlpha_apply hc2, mkHInftyAlpha_apply hc, id_eq, diffInverseOddHInfty]
    obtain ⟨_, Iodd, _, hIodd_eq, _, _, _, _, _, _, _, htele⟩ :=
      (lemma_3_1_difference_inverse_proved (Real.sqrt 2 * Real.pi) hT_sqrt2_pi_n4).2.2
        (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    have hsym_G : ∀ z ∈ stripHalf, G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) (-z - ((Real.sqrt 2 * Real.pi : ℝ) : ℂ)) =
        G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) z := fun z hz => by
      simpa [Complex.ofReal_mul] using (G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).2.1 z hz
    have ht := htele hsym_G c hc
    simp only [Complex.ofReal_mul] at ht
    rw [hIodd_eq (c + Real.sqrt 2 * Real.pi) hc2, hIodd_eq c hc] at ht
    linear_combination -ht
  -- Construct HInftyAlpha defects E1, δA, δB
  have hE1_mk : ∃ E1 : HInftyAlpha, ∀ a ∈ stripHalf, E1 a = D1S ![a, 0, 0, 0] 0 := by
    have hholo : DifferentiableOn ℂ (fun a => S ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 0 -
        S ![a, 0, 0, 0] 0) stripHalf := by
      have h1 : DifferentiableOn ℂ (fun a => S ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 0) stripHalf := by
        intro a ha
        have hm := mem_stripD4 ha (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ)) a := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_id
          · exact differentiableAt_const _
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        exact ((hs.1.1 0).differentiableAt (hUopen.mem_nhds hm) |>.comp a hmap).differentiableWithinAt
      have h2 : DifferentiableOn ℂ (fun a => S ![a, 0, 0, 0] 0) stripHalf := by
        intro a ha
        have hm := mem_stripD4 ha zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf
        have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w, 0, 0, 0] : Fin 4 → ℂ)) a := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_id
          · exact differentiableAt_const _
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        exact ((hs.1.1 0).differentiableAt (hUopen.mem_nhds hm) |>.comp a hmap).differentiableWithinAt
      exact h1.sub h2
    have hreal : ∀ a ∈ stripHalf,
        starRingEnd ℂ (S ![starRingEnd ℂ a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 0 -
          S ![starRingEnd ℂ a, 0, 0, 0] 0) =
        S ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 0 - S ![a, 0, 0, 0] 0 := by
      intro a ha
      have hc1 := hsym.1 _ (mem_stripD4 ha (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))) 0
      have hc2 := hsym.1 _ (mem_stripD4 ha zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf) 0
      have hv1 : (fun k => starRingEnd ℂ ((![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k)) =
          ![starRingEnd ℂ a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by
        ext k; fin_cases k <;> simp [map_mul, map_ofNat]
      have hv2 : (fun k => starRingEnd ℂ ((![a, 0, 0, 0] : Fin 4 → ℂ) k)) = ![starRingEnd ℂ a, 0, 0, 0] := by
        ext k; fin_cases k <;> simp
      rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
    have hbdd : ∃ C : ℝ, ∀ a ∈ stripHalf, Real.exp (-alphaWeight * |a.re|) *
        ‖S ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 0 - S ![a, 0, 0, 0] 0‖ ≤ C := by
      refine ⟨32 * max φA.weightedNorm φB.weightedNorm, fun a ha => ?_⟩
      have hR_s2 : |(Real.sqrt 2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by rw [abs_of_pos sqrt2_pi_pos]; exact sqrt2_pi_le_two_pi
      have hs1 : (![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) ∈ slabD 4 0 (2 * Real.pi) := by
        refine ⟨mem_stripD4 ha (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
          (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi)), fun i hi => ?_⟩
        fin_cases i <;> dsimp
        · exact absurd rfl hi
        · simp [abs_of_pos Real.pi_pos]
        · simpa [Complex.mul_re] using hR_s2
        · simpa [Complex.mul_re] using hR_s2
      have hs2 : (![a, 0, 0, 0] : Fin 4 → ℂ) ∈ slabD 4 0 (2 * Real.pi) := by
        refine ⟨mem_stripD4 ha zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf, fun i hi => ?_⟩
        fin_cases i <;> dsimp; exact absurd rfl hi; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]
      have h1 := hs.2.2 0 _ hs1 0; have h2 := hs.2.2 0 _ hs2 0
      simp only [Matrix.cons_val_zero] at h1 h2
      have hm := mul_le_mul_of_nonneg_left
        (norm_sub_le (S ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 0)
          (S ![a, 0, 0, 0] 0))
        (Real.exp_pos (-alphaWeight * |a.re|)).le
      dsimp only [S] at hm
      linarith only [h1, h2, hm]
    refine ⟨mkHInftyAlpha _ hholo hreal hbdd, fun a ha => ?_⟩
    rw [mkHInftyAlpha_apply ha]
    have hsh : (fun k => (![a, 0, 0, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by
      ext k; fin_cases k <;> simp [τ1]
    simp only [D1S, hsh, hU1_0 a ha, sub_zero]
  obtain ⟨E1, hE1_eq⟩ := hE1_mk
  let δA : HInftyAlpha := subHInfty (G4AOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    (G4AsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  let δB : HInftyAlpha := subHInfty (G4BOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
    (G4BsymOf B hM gA gB hgA hgB hε0 hεM h33 (φA, φB))
  have hD1_ax1 : ∀ b ∈ stripHalf, D1S ![0, b, 0, 0] 1 = δA b := by
    intro b hb
    have hsh : (fun k => (![0, b, 0, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by
      ext k; fin_cases k <;> simp [τ1]
    have hax1 : S ![0, b, 0, 0] 1 = φA b := by
      have hv : (![0, b, 0, 0] : Fin 4 → ℂ) = Pi.single 1 b := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 b hb).2.1
    have hax2 : S ![0, b + 2 * Real.pi, 0, 0] 1 = φA (b + 2 * Real.pi) := by
      have hv : (![0, b + 2 * Real.pi, 0, 0] : Fin 4 → ℂ) = Pi.single 1 (b + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_two_pi_mem_stripHalf_n4 hb)).2.1
    have hG := (G4AOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 b hb
    have hfa := hFA b hb
    simp only [D1S, hsh, hU1_1 b hb, δA, subHInfty_apply _ _ hb]
    dsimp only [S] at hax1 hax2 ⊢
    linear_combination -hG + hfa + hax2 - hax1
  have hD1_ax2 : ∀ c ∈ stripHalf, D1S ![0, 0, c, 0] 2 = δB c := by
    intro c hc
    have hsh : (fun k => (![0, 0, c, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] := by
      ext k; fin_cases k <;> simp [τ1]
    have hax1 : S ![0, 0, c, 0] 2 = φB c := by
      have hv : (![0, 0, c, 0] : Fin 4 → ℂ) = Pi.single 2 c := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 c hc).2.2.1
    have hax2 : S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2 = φB (c + Real.sqrt 2 * Real.pi) := by
      have hv : (![0, 0, c + Real.sqrt 2 * Real.pi, 0] : Fin 4 → ℂ) = Pi.single 2 (c + Real.sqrt 2 * Real.pi) := by
        ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_sqrt2_pi_mem_stripHalf hc)).2.2.1
    have hG := (G4BOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 c hc
    have hfb := hFB c hc
    simp only [D1S, hsh, hU1_2 c hc, δB, subHInfty_apply _ _ hc]
    dsimp only [S] at hax1 hax2 ⊢
    linear_combination -hG + hfb + hax2 - hax1
  -- By S_y symmetry: D1S ![0, 0, 0, d] 3 = δB d and E1 (-a) = -E1 a
  have hD1_ax3 : ∀ d ∈ stripHalf, D1S ![0, 0, 0, d] 3 = δB d := by
    intro d hd
    have hsh2 : (fun k => (![0, 0, d, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![0, (2 * Real.pi : ℂ), d + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] := by
      ext k; fin_cases k <;> simp [τ1]
    have hsh3 : (fun k => (![0, 0, 0, d] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![0, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), d + Real.sqrt 2 * Real.pi] := by
      ext k; fin_cases k <;> simp [τ1]
    have hSy1 := hsym.2.2.1 hoA _ (mem_stripD4 zero_mem_stripHalf
      (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
      (add_sqrt2_pi_mem_stripHalf hd) (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))) 2
    have hSy2 := hsym.2.2.1 hoA _ (mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf hd zero_mem_stripHalf) 2
    have hv1 : (fun k => (sSy4 (permSy4.symm k) : ℂ) *
        (![0, (2 * Real.pi : ℂ), d + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) (permSy4.symm k)) =
        ![0, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), d + Real.sqrt 2 * Real.pi] := by
      ext k; fin_cases k <;> simp [sSy4, permSy4]
    have hv2 : (fun k => (sSy4 (permSy4.symm k) : ℂ) * (![0, 0, d, 0] : Fin 4 → ℂ) (permSy4.symm k)) =
        ![0, 0, 0, d] := by ext k; fin_cases k <;> simp [sSy4, permSy4]
    rw [hv1, show permSy4 2 = 3 from rfl, show sSy4 2 = 1 from rfl, Complex.ofReal_one, one_mul] at hSy1
    rw [hv2, show permSy4 2 = 3 from rfl, show sSy4 2 = 1 from rfl, Complex.ofReal_one, one_mul] at hSy2
    have h2 := hD1_ax2 d hd
    simp only [D1S, hsh2, hU1_2 d hd] at h2
    simp only [D1S, hsh3, hU1_3 d hd]
    dsimp only [S] at hSy1 hSy2 h2 ⊢
    rw [hSy1, hSy2]; exact h2
  have hE1_odd : ∀ a ∈ stripHalf, E1 (-a) = -E1 a := by
    intro a ha
    have hSy1 := hsym.2.2.1 hoA _ (mem_stripD4 ha
      (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
      (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
      (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))) 0
    have hSy2 := hsym.2.2.1 hoA _ (mem_stripD4 ha zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf) 0
    have hv1 : (fun k => (sSy4 (permSy4.symm k) : ℂ) *
        (![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) (permSy4.symm k)) =
        ![-a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by
      ext k; fin_cases k <;> simp [sSy4, permSy4]
    have hv2 : (fun k => (sSy4 (permSy4.symm k) : ℂ) * (![a, 0, 0, 0] : Fin 4 → ℂ) (permSy4.symm k)) =
        ![-a, 0, 0, 0] := by ext k; fin_cases k <;> simp [sSy4, permSy4]
    rw [hv1, show permSy4 0 = 0 from rfl, show sSy4 0 = -1 from rfl, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hSy1
    rw [hv2, show permSy4 0 = 0 from rfl, show sSy4 0 = -1 from rfl, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hSy2
    have hsh_a : (fun k => (![a, 0, 0, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp [τ1]
    have hsh_na : (fun k => (![-a, 0, 0, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![-a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp [τ1]
    rw [hE1_eq (-a) (neg_mem_stripHalf ha), hE1_eq a ha]
    simp only [D1S, hsh_na, hsh_a, hU1_0 (-a) (neg_mem_stripHalf ha), hU1_0 a ha, sub_zero]
    dsimp only [S] at hSy1 hSy2 ⊢
    linear_combination -hSy1 + hSy2
  -- Global slab bound `16 M_def` on `D1S` via `lemma_3_2_part2`
  let M_def : ℝ := max E1.weightedNorm (max δA.weightedNorm δB.weightedNorm)
  have hMdef_nn : 0 ≤ M_def := le_trans E1.weightedNorm_nonneg (le_max_left _ _)
  have hD1_slab : ∀ k : Fin 4, ∀ ξ ∈ slabD 4 k (2 * Real.pi), ∀ m : Fin 4,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖D1S ξ m‖ ≤ 16 * M_def := by
    obtain ⟨D1', hD1'_sol, hD1'_ax, hD1'_bd⟩ :=
      (lemma_3_2_part2_global_volterra_lift_proved (d := 4) (by omega)
        C0 ε (2 * Real.pi) hC0_pos.le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩ h33 sys ![E1, δA, δB, δB]).1
    have heq : ∀ ζ ∈ stripD 4, D1S ζ = D1' ζ :=
      lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hD1_sol hD1'_sol (fun m z hz => by
        rw [hD1'_ax m z hz]
        fin_cases m <;> dsimp
        · have hv : (Pi.single 0 z : Fin 4 → ℂ) = ![z, 0, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hE1_eq z hz]
        · have hv : (Pi.single 1 z : Fin 4 → ℂ) = ![0, z, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax1 z hz]
        · have hv : (Pi.single 2 z : Fin 4 → ℂ) = ![0, 0, z, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax2 z hz]
        · have hv : (Pi.single 3 z : Fin 4 → ℂ) = ![0, 0, 0, z] := by ext k; fin_cases k <;> simp
          rw [hv, hD1_ax3 z hz])
    intro k ξ hξ m
    rw [heq ξ hξ.1]
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin 4 => ((![E1, δA, δB, δB] : Fin 4 → HInftyAlpha) j).weightedNorm) ≤ M_def := by
      apply Finset.sup'_le; intro j _; fin_cases j <;> dsimp [M_def]
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin 4 => ((![E1, δA, δB, δB] : Fin 4 → HInftyAlpha) j).weightedNorm) :=
      le_trans E1.weightedNorm_nonneg (Finset.le_sup' (f := fun j : Fin 4 => ((![E1, δA, δB, δB] : Fin 4 → HInftyAlpha) j).weightedNorm) (Finset.mem_univ (0 : Fin 4)))
    exact (hD1'_bd k ξ hξ m).trans (mul_le_mul A4_two_pi_le_16 hsup hnn (by norm_num))
  -- Three central-inversion defect identities
  have hCI1 : ∀ a ∈ stripHalf, D1S ![a, -(2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] 0 = -E1 a := by
    intro a ha
    have hsh : (fun k => (![a, -(2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![a, 0, 0, 0] := by ext k; fin_cases k <;> simp [τ1]
    have hodd1 := hsym.2.1 hoA hoB _ (mem_stripD4 (neg_mem_stripHalf ha)
      (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
      (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
      (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))) 0
    have hodd2 := hsym.2.1 hoA hoB _ (mem_stripD4 (neg_mem_stripHalf ha) zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf) 0
    have hv1 : (fun k => -((![-a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k)) =
        ![a, -(2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] := by
      ext k; fin_cases k <;> simp
    have hv2 : (fun k => -((![-a, 0, 0, 0] : Fin 4 → ℂ) k)) = ![a, 0, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hEna := hE1_eq (-a) (neg_mem_stripHalf ha)
    have hsh_na : (fun k => (![-a, 0, 0, 0] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![-a, (2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp [τ1]
    simp only [D1S, hsh_na, hU1_0 (-a) (neg_mem_stripHalf ha), sub_zero] at hEna
    simp only [D1S, hsh, hU1_0_sh a ha, sub_zero]
    rw [← hE1_odd a ha]
    dsimp only [S] at hodd1 hodd2 hEna ⊢
    linear_combination hodd2 - hodd1 - hEna
  have hCI2 : ∀ b ∈ stripHalf, D1S ![0, b, -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] 1 = -δA b := by
    intro b hb
    have hsh : (fun k => (![0, b, -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![0, b + 2 * Real.pi, 0, 0] := by ext k; fin_cases k <;> simp [τ1]
    have hax1 : S ![0, b, 0, 0] 1 = φA b := by
      have hv : (![0, b, 0, 0] : Fin 4 → ℂ) = Pi.single 1 b := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 b hb).2.1
    have hax2 : S ![0, b + 2 * Real.pi, 0, 0] 1 = φA (b + 2 * Real.pi) := by
      have hv : (![0, b + 2 * Real.pi, 0, 0] : Fin 4 → ℂ) = Pi.single 1 (b + 2 * Real.pi) := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_two_pi_mem_stripHalf_n4 hb)).2.1
    have hb_neg := sub_two_pi_mem_stripHalf_n4 (neg_mem_stripHalf hb)
    have hGneg := (G4AOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 (-b - 2 * Real.pi) hb_neg
    have hodd1 := hsym.2.1 hoA hoB _ (mem_stripD4 zero_mem_stripHalf hb
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))) 1
    have hodd2 := hsym.2.1 hoA hoB _ (mem_stripD4 zero_mem_stripHalf hb zero_mem_stripHalf zero_mem_stripHalf) 1
    have hv1 : (fun k => -((![0, b, -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k)) =
        ![0, -b, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp
    have hv2 : (fun k => -((![0, b, 0, 0] : Fin 4 → ℂ) k)) = ![0, -b, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hv_a : (![0, -b - 2 * Real.pi + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) =
        ![0, -b, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp
    have hv_b : (![0, -b - 2 * Real.pi + 2 * Real.pi, 0, 0] : Fin 4 → ℂ) = ![0, -b, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv_a, hv_b] at hGneg
    have hsym_eq := (G4AsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 b hb
    have hfa := hFA b hb
    simp only [D1S, hsh, hU1_1_sh b hb, δA, subHInfty_apply _ _ hb]
    dsimp only [S] at hax1 hax2 hodd1 hodd2 ⊢
    linear_combination hax2 - hax1 + hfa - hGneg - hodd1 + hodd2 - 2 * hsym_eq
  have hCI3 : ∀ c ∈ stripHalf, D1S ![0, -(2 * Real.pi : ℂ), c, -(Real.sqrt 2 * Real.pi : ℂ)] 2 = -δB c := by
    intro c hc
    have hsh : (fun k => (![0, -(2 * Real.pi : ℂ), c, -(Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k + (τ1 k : ℂ)) =
        ![0, 0, c + Real.sqrt 2 * Real.pi, 0] := by ext k; fin_cases k <;> simp [τ1]
    have hax1 : S ![0, 0, c, 0] 2 = φB c := by
      have hv : (![0, 0, c, 0] : Fin 4 → ℂ) = Pi.single 2 c := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 c hc).2.2.1
    have hax2 : S ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2 = φB (c + Real.sqrt 2 * Real.pi) := by
      have hv : (![0, 0, c + Real.sqrt 2 * Real.pi, 0] : Fin 4 → ℂ) = Pi.single 2 (c + Real.sqrt 2 * Real.pi) := by ext k; fin_cases k <;> simp
      rw [hv]; exact (hs.2.1 _ (add_sqrt2_pi_mem_stripHalf hc)).2.2.1
    have hc_neg := sub_sqrt2_pi_mem_stripHalf (neg_mem_stripHalf hc)
    have hGneg := (G4BOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 (-c - Real.sqrt 2 * Real.pi) hc_neg
    have hodd1 := hsym.2.1 hoA hoB _ (mem_stripD4 zero_mem_stripHalf
      (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
      hc (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))) 2
    have hodd2 := hsym.2.1 hoA hoB _ (mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf hc zero_mem_stripHalf) 2
    have hv1 : (fun k => -((![0, -(2 * Real.pi : ℂ), c, -(Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) k)) =
        ![0, (2 * Real.pi : ℂ), -c, (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp
    have hv2 : (fun k => -((![0, 0, c, 0] : Fin 4 → ℂ) k)) = ![0, 0, -c, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hv_a : (![0, (2 * Real.pi : ℂ), -c - Real.sqrt 2 * Real.pi + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) =
        ![0, (2 * Real.pi : ℂ), -c, (Real.sqrt 2 * Real.pi : ℂ)] := by ext k; fin_cases k <;> simp
    have hv_b : (![0, 0, -c - Real.sqrt 2 * Real.pi + Real.sqrt 2 * Real.pi, 0] : Fin 4 → ℂ) = ![0, 0, -c, 0] := by ext k; fin_cases k <;> simp
    rw [hv_a, hv_b] at hGneg
    have hsym_eq := (G4BsymOf_spec B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)).1 c hc
    have hfb := hFB c hc
    simp only [D1S, hsh, hU1_2_sh c hc, δB, subHInfty_apply _ _ hc]
    dsimp only [S] at hax1 hax2 hodd1 hodd2 ⊢
    linear_combination hax2 - hax1 + hfb - hGneg - hodd1 + hodd2 - 2 * hsym_eq
  -- Simultaneous piecewise-axis integration: 2 M_def ≤ 768 C0 ε M_def → M_def = 0
  have hR_neg2pi : |-(2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by rw [abs_neg, abs_of_pos (by positivity)]
  have hR_negs2 : |-(Real.sqrt 2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by rw [abs_neg, abs_of_pos sqrt2_pi_pos]; exact sqrt2_pi_le_two_pi
  have h2E1 : 2 * E1.weightedNorm ≤ 768 * C0 * ε * M_def := by
    have hle : E1.weightedNorm ≤ 384 * C0 * ε * M_def := by
      apply HInftyAlpha.weightedNorm_le E1; intro a ha
      let q0 : Fin 4 → ℂ := ![a, 0, 0, 0]
      let q1 : Fin 4 → ℂ := ![a, -(2 * Real.pi : ℂ), 0, 0]
      let q2 : Fin 4 → ℂ := ![a, -(2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ), 0]
      let q3 : Fin 4 → ℂ := ![a, -(2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)]
      have hq0 : q0 ∈ slabD 4 0 (2 * Real.pi) := ⟨mem_stripD4 ha zero_mem_stripHalf zero_mem_stripHalf zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [q0]; exact absurd rfl hj; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]⟩
      have hq1 : q1 ∈ slabD 4 0 (2 * Real.pi) := ⟨mem_stripD4 ha (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
        zero_mem_stripHalf zero_mem_stripHalf, fun j hj => by fin_cases j <;> dsimp [q1]; exact absurd rfl hj; simp [Complex.mul_re]; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]⟩
      have hq2 : q2 ∈ slabD 4 0 (2 * Real.pi) := ⟨mem_stripD4 ha (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi))) zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [q2]; exact absurd rfl hj; simp [Complex.mul_re]; simpa [Complex.mul_re] using hR_negs2; simp [Real.pi_pos.le]⟩
      have hq3 : q3 ∈ slabD 4 0 (2 * Real.pi) := ⟨mem_stripD4 ha (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi))),
        fun j hj => by fin_cases j <;> dsimp [q3]; exact absurd rfl hj; simp [Complex.mul_re]; simpa [Complex.mul_re] using hR_negs2; simpa [Complex.mul_re] using hR_negs2⟩
      have hs1 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        0 0 1 (by decide) (by decide) (hD1_slab 0) hq0 hq1 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q0]) (by simp [q1])
      have hs2 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        0 0 2 (by decide) (by decide) (hD1_slab 0) hq1 hq2 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q1]) (by simp [q2])
      have hs3 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        0 0 3 (by decide) (by decide) (hD1_slab 0) hq2 hq3 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q2]) (by simp [q3])
      have h2eq : ‖D1S q3 0 - D1S q0 0‖ = 2 * ‖E1 a‖ := by
        rw [show D1S q3 0 = -E1 a from hCI1 a ha, show D1S q0 0 = E1 a from (hE1_eq a ha).symm,
          show -E1 a - E1 a = -(2 : ℂ) * E1 a by ring, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have htri : ‖D1S q3 0 - D1S q0 0‖ ≤ ‖D1S q3 0 - D1S q2 0‖ + ‖D1S q2 0 - D1S q1 0‖ + ‖D1S q1 0 - D1S q0 0‖ := by
        rw [show D1S q3 0 - D1S q0 0 = (D1S q3 0 - D1S q2 0) + (D1S q2 0 - D1S q1 0) + (D1S q1 0 - D1S q0 0) by ring]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [h2eq] at htri
      have hd1 : |(q1 1).re - (q0 1).re| = 2 * Real.pi := by simp [q1, q0, abs_of_pos Real.pi_pos]
      have hd2 : |(q2 2).re - (q1 2).re| = Real.sqrt 2 * Real.pi := by simp [q2, q1, abs_of_pos sqrt2_pi_pos]
      have hd3 : |(q3 3).re - (q2 3).re| = Real.sqrt 2 * Real.pi := by simp [q3, q2, abs_of_pos sqrt2_pi_pos]
      rw [hd1] at hs1; rw [hd2] at hs2; rw [hd3] at hs3
      simp only [q0, q1, q2, Matrix.cons_val_zero] at hs1 hs2 hs3
      have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |a.re|)).le
      have hlen := two_pi_add_two_sqrt2_pi_le_16
      have hce : 0 ≤ C0 * ε * M_def := by positivity
      nlinarith only [hm, hs1, hs2, hs3, hlen, hce]
    linarith only [hle]
  have h2δA : 2 * δA.weightedNorm ≤ 480 * C0 * ε * M_def := by
    have hle : δA.weightedNorm ≤ 240 * C0 * ε * M_def := by
      apply HInftyAlpha.weightedNorm_le δA; intro b hb
      let q0 : Fin 4 → ℂ := ![0, b, 0, 0]
      let q1 : Fin 4 → ℂ := ![0, b, -(Real.sqrt 2 * Real.pi : ℂ), 0]
      let q2 : Fin 4 → ℂ := ![0, b, -(Real.sqrt 2 * Real.pi : ℂ), -(Real.sqrt 2 * Real.pi : ℂ)]
      have hq0 : q0 ∈ slabD 4 1 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf hb zero_mem_stripHalf zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [q0]; simp [Real.pi_pos.le]; exact absurd rfl hj; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]⟩
      have hq1 : q1 ∈ slabD 4 1 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf hb
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi))) zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [q1]; simp [Real.pi_pos.le]; exact absurd rfl hj; simpa [Complex.mul_re] using hR_negs2; simp [Real.pi_pos.le]⟩
      have hq2 : q2 ∈ slabD 4 1 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf hb
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi)))
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi))),
        fun j hj => by fin_cases j <;> dsimp [q2]; simp [Real.pi_pos.le]; exact absurd rfl hj; simpa [Complex.mul_re] using hR_negs2; simpa [Complex.mul_re] using hR_negs2⟩
      have hs1 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        1 1 2 (by decide) (by decide) (hD1_slab 1) hq0 hq1 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q0]) (by simp [q1])
      have hs2 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        1 1 3 (by decide) (by decide) (hD1_slab 1) hq1 hq2 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q1]) (by simp [q2])
      have h2eq : ‖D1S q2 1 - D1S q0 1‖ = 2 * ‖δA b‖ := by
        rw [show D1S q2 1 = -δA b from hCI2 b hb, show D1S q0 1 = δA b from hD1_ax1 b hb,
          show -δA b - δA b = -(2 : ℂ) * δA b by ring, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have htri : ‖D1S q2 1 - D1S q0 1‖ ≤ ‖D1S q2 1 - D1S q1 1‖ + ‖D1S q1 1 - D1S q0 1‖ := by
        rw [show D1S q2 1 - D1S q0 1 = (D1S q2 1 - D1S q1 1) + (D1S q1 1 - D1S q0 1) by ring]; exact norm_add_le _ _
      rw [h2eq] at htri
      have hd1 : |(q1 2).re - (q0 2).re| = Real.sqrt 2 * Real.pi := by simp [q1, q0, abs_of_pos sqrt2_pi_pos]
      have hd2 : |(q2 3).re - (q1 3).re| = Real.sqrt 2 * Real.pi := by simp [q2, q1, abs_of_pos sqrt2_pi_pos]
      rw [hd1] at hs1; rw [hd2] at hs2
      dsimp only [q0, q1] at hs1 hs2
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hs1 hs2
      change Real.exp (-alphaWeight * |b.re|) * ‖D1S q1 1 - D1S q0 1‖ ≤
        3 * C0 * ε * (16 * M_def) * (Real.sqrt 2 * Real.pi) at hs1
      change Real.exp (-alphaWeight * |b.re|) * ‖D1S q2 1 - D1S q1 1‖ ≤
        3 * C0 * ε * (16 * M_def) * (Real.sqrt 2 * Real.pi) at hs2
      have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |b.re|)).le
      have hlen := two_sqrt2_pi_le_10
      have hce : 0 ≤ C0 * ε * M_def := by positivity
      nlinarith only [hm, hs1, hs2, hlen, hce]
    linarith only [hle]
  have h2δB : 2 * δB.weightedNorm ≤ 576 * C0 * ε * M_def := by
    have hle : δB.weightedNorm ≤ 288 * C0 * ε * M_def := by
      apply HInftyAlpha.weightedNorm_le δB; intro c hc
      let q0 : Fin 4 → ℂ := ![0, 0, c, 0]
      let q1 : Fin 4 → ℂ := ![0, -(2 * Real.pi : ℂ), c, 0]
      let q2 : Fin 4 → ℂ := ![0, -(2 * Real.pi : ℂ), c, -(Real.sqrt 2 * Real.pi : ℂ)]
      have hq0 : q0 ∈ slabD 4 2 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf zero_mem_stripHalf hc zero_mem_stripHalf,
        fun j hj => by fin_cases j <;> dsimp [q0]; simp [Real.pi_pos.le]; simp [Real.pi_pos.le]; exact absurd rfl hj; simp [Real.pi_pos.le]⟩
      have hq1 : q1 ∈ slabD 4 2 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
        hc zero_mem_stripHalf, fun j hj => by fin_cases j <;> dsimp [q1]; simp [Real.pi_pos.le]; simp [Complex.mul_re]; exact absurd rfl hj; simp [Real.pi_pos.le]⟩
      have hq2 : q2 ∈ slabD 4 2 (2 * Real.pi) := ⟨mem_stripD4 zero_mem_stripHalf
        (by simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (-(2 * Real.pi)))
        hc (by simpa [Complex.ofReal_neg, Complex.ofReal_mul] using real_mem_stripHalf (-(Real.sqrt 2 * Real.pi))),
        fun j hj => by fin_cases j <;> dsimp [q2]; simp [Real.pi_pos.le]; simp [Complex.mul_re]; exact absurd rfl hj; simpa [Complex.mul_re] using hR_negs2⟩
      have hs1 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        2 2 1 (by decide) (by decide) (hD1_slab 2) hq0 hq1 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q0]) (by simp [q1])
      have hs2 := norm_sub_ts_along_axis hC0_pos.le hε0 (by positivity : 0 ≤ 16 * M_def) hD1_sol
        2 2 3 (by decide) (by decide) (hD1_slab 2) hq1 hq2 (fun m hm => by fin_cases m <;> first | exact absurd rfl hm | rfl) (by simp [q1]) (by simp [q2])
      have h2eq : ‖D1S q2 2 - D1S q0 2‖ = 2 * ‖δB c‖ := by
        rw [show D1S q2 2 = -δB c from hCI3 c hc, show D1S q0 2 = δB c from hD1_ax2 c hc,
          show -δB c - δB c = -(2 : ℂ) * δB c by ring, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have htri : ‖D1S q2 2 - D1S q0 2‖ ≤ ‖D1S q2 2 - D1S q1 2‖ + ‖D1S q1 2 - D1S q0 2‖ := by
        rw [show D1S q2 2 - D1S q0 2 = (D1S q2 2 - D1S q1 2) + (D1S q1 2 - D1S q0 2) by ring]; exact norm_add_le _ _
      rw [h2eq] at htri
      have hd1 : |(q1 1).re - (q0 1).re| = 2 * Real.pi := by simp [q1, q0, abs_of_pos Real.pi_pos]
      have hd2 : |(q2 3).re - (q1 3).re| = Real.sqrt 2 * Real.pi := by simp [q2, q1, abs_of_pos sqrt2_pi_pos]
      rw [hd1] at hs1; rw [hd2] at hs2
      dsimp only [q0, q1] at hs1 hs2
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hs1 hs2
      change Real.exp (-alphaWeight * |c.re|) * ‖D1S q1 2 - D1S q0 2‖ ≤
        3 * C0 * ε * (16 * M_def) * (2 * Real.pi) at hs1
      change Real.exp (-alphaWeight * |c.re|) * ‖D1S q2 2 - D1S q1 2‖ ≤
        3 * C0 * ε * (16 * M_def) * (Real.sqrt 2 * Real.pi) at hs2
      have hm := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-alphaWeight * |c.re|)).le
      have hlen := two_pi_add_sqrt2_pi_le_12
      have hce : 0 ≤ C0 * ε * M_def := by positivity
      nlinarith only [hm, hs1, hs2, hlen, hce]
    linarith only [hle]
  have hMdef_zero : M_def = 0 := by
    have hce : 0 ≤ C0 * ε * M_def := by positivity
    have h2M : 2 * M_def ≤ 768 * C0 * ε * M_def := by
      have h1 : E1.weightedNorm ≤ 384 * C0 * ε * M_def := by linarith only [h2E1]
      have h2 : δA.weightedNorm ≤ 384 * C0 * ε * M_def := by linarith only [h2δA, hce]
      have h3 : δB.weightedNorm ≤ 384 * C0 * ε * M_def := by linarith only [h2δB, hce]
      have hmax : M_def ≤ 384 * C0 * ε * M_def := max_le h1 (max_le h2 h3)
      linarith only [hmax]
    have h768 : 768 * C0 * ε ≤ 1 := by linarith only [h34560, mul_nonneg hC0_pos.le hε0]
    nlinarith only [h2M, h768, hMdef_nn]
  have hzero_of_le : ∀ F : HInftyAlpha, F.weightedNorm ≤ M_def → ∀ z ∈ stripHalf, F z = 0 := by
    intro F hF z hz
    have h1 := (F.exp_mul_norm_le_weightedNorm hz).trans (hF.trans hMdef_zero.le)
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (norm_nonneg _))
  have hE1_z := hzero_of_le E1 (le_max_left _ _)
  have hδA_z := hzero_of_le δA ((le_max_left _ _).trans (le_max_right _ _))
  have hδB_z := hzero_of_le δB ((le_max_right _ _).trans (le_max_right _ _))
  -- D1S ≡ 0 identically on stripD 4
  have hD1_zero : ∀ ζ ∈ stripD 4, D1S ζ = 0 :=
    lift4Of_uniq B hM gA gB hgA hgB hε0 hεM h33 hD1_sol (isTSSolution_zero sys) (fun m z hz => by
      fin_cases m <;> dsimp
      · have hv : (Pi.single 0 z : Fin 4 → ℂ) = ![z, 0, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, ← hE1_eq z hz, hE1_z z hz]
      · have hv : (Pi.single 1 z : Fin 4 → ℂ) = ![0, z, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax1 z hz, hδA_z z hz]
      · have hv : (Pi.single 2 z : Fin 4 → ℂ) = ![0, 0, z, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax2 z hz, hδB_z z hz]
      · have hv : (Pi.single 3 z : Fin 4 → ℂ) = ![0, 0, 0, z] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax3 z hz, hδB_z z hz])
  dsimp only
  intro ξ hξ i
  have h1 := congrFun (hD1_zero ξ hξ) i
  have hv : (fun k => ξ k + (τ1 k : ℂ)) =
      ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] := by
    ext k; fin_cases k <;> simp [τ1]
  simp only [D1S, hv, U1fun, Pi.zero_apply] at h1
  exact sub_eq_zero.mp h1

private lemma n4_prop52_qp (B : Psi4BaseData) {M : ℝ} (hM : 0 < M)
    (gA gB : AdmissibleProfile)
    (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M) (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h34560 : 34560 * C0OfN4 B M * ε ≤ 1)
    (φA φB : HInftyAlpha) (hoA : IsOddOnStrip φA) (hoB : IsOddOnStrip φB)
    (h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2)
    (hfix : L4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB) = (φA, φB)) :
    let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
    let φang : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m ζ => B.φNF m (eval4 gA gB ε ζ)
    ∀ ξ ∈ stripD 4, ∀ i : Fin 4,
      S ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
        S ξ i = (2 * Real.pi : ℂ) * Complex.cos (φang i ξ) ∧
      S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
        S ξ i = (2 * Real.pi : ℂ) * Complex.sin (φang i ξ) := by
  have hD1 := n4_prop52_D1 B hM gA gB hgA hgB hε0 hεM h34560 φA φB hoA hoB h33 hfix
  let S := lift4Of B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  let φang : Fin 4 → (Fin 4 → ℂ) → ℂ := fun m ζ => B.φNF m (eval4 gA gB ε ζ)
  have hsym := lift4Of_symmetries B hM gA gB hgA hgB hε0 hεM h33 (φA, φB)
  have hEv_maps : ∀ ζ ∈ stripD 4, eval4 gA gB ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval4_mem_closed B gA gB hgA hgB hε0 hεM hζ
  dsimp only
  intro ξ hξ i
  refine ⟨hD1 ξ hξ i, ?_⟩
  let ξ' : Fin 4 → ℂ := fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)
  have hξ'_strip : ξ' ∈ stripD 4 := fun k => by
    fin_cases k <;> dsimp [ξ', sSxy4, permSxy4]
    · simp only [one_mul]; exact hξ 1
    · simp only [one_mul]; exact hξ 0
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; exact neg_mem_stripHalf (hξ 2)
    · simp only [one_mul]; exact hξ 3
  have hD1_ξ' := hD1 ξ' hξ'_strip (permSxy4 i)
  have hξ2_strip : (![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] : Fin 4 → ℂ) ∈ stripD 4 :=
    mem_stripD4 (add_two_pi_mem_stripHalf_n4 (hξ 0)) (hξ 1) (sub_sqrt2_pi_mem_stripHalf (hξ 2)) (add_sqrt2_pi_mem_stripHalf (hξ 3))
  have hSxy_sh : (fun k => (sSxy4 (permSxy4.symm k) : ℂ) *
      (![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] : Fin 4 → ℂ) (permSxy4.symm k)) =
      ![ξ' 0, ξ' 1 + 2 * Real.pi, ξ' 2 + Real.sqrt 2 * Real.pi, ξ' 3 + Real.sqrt 2 * Real.pi] := by
    ext k; fin_cases k <;> simp [ξ', sSxy4, permSxy4]; ring
  have hS1 := hsym.2.2.2 hoB _ hξ2_strip i
  rw [hSxy_sh] at hS1
  have hS2 := hsym.2.2.2 hoB _ hξ i
  have hEv_Sxy : eval4 gA gB ε ξ' = ![eval4 gA gB ε ξ 1, eval4 gA gB ε ξ 0, eval4 gA gB ε ξ 2, eval4 gA gB ε ξ 3] := by
    ext k; fin_cases k <;> dsimp [eval4, ξ', sSxy4, permSxy4]
    · simp
    · simp
    · have hscB := admissible_scaled_bounds gB hM.le hgB (s := Real.sqrt 2) (r := 1 / 4)
        (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
      simp [mul_neg, gB.even _ (hscB.1 (ξ 2) (hξ 2))]
    · simp
  have hcos_to_sin : (sSxy4 i : ℂ) * Complex.cos (φang (permSxy4 i) ξ') = Complex.sin (φang i ξ) := by
    have hR := hEv_maps ξ hξ
    have hR2 : eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hR j).trans (by linarith [B.hδ1_pos])
    have hRSxy2 : eval4 gA gB ε ξ' ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξ' hξ'_strip j).trans (by linarith [B.hδ1_pos])
    have hφ1 := B.φ_eq_θ _ hR2
    have hφ2 := B.φ_eq_θ _ hRSxy2
    have hd := B.D4_sym _ hR
    simp only [φang]
    fin_cases i <;> dsimp [sSxy4, permSxy4]
    · rw [hφ2.2.1, hφ1.1, hEv_Sxy, hd.2.2.2.2.2.2.2.1]
      rw [show ((Real.pi / 2 : ℝ) : ℂ) - B.θNF 0 (eval4 gA gB ε ξ) - ((Real.pi / 2 : ℝ) : ℂ) =
          (Real.pi : ℂ) / 2 - (B.θNF 0 (eval4 gA gB ε ξ) + ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.cos_pi_div_two_sub]; simp
    · rw [hφ2.1, hφ1.2.1, hEv_Sxy, hd.2.2.2.2.2.2.1]
      rw [show ((Real.pi / 2 : ℝ) : ℂ) - B.θNF 1 (eval4 gA gB ε ξ) + ((Real.pi / 2 : ℝ) : ℂ) =
          (Real.pi : ℂ) / 2 - (B.θNF 1 (eval4 gA gB ε ξ) - ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.cos_pi_div_two_sub]; simp
    · rw [hφ2.2.2.1, hφ1.2.2.1, hEv_Sxy, hd.2.2.2.2.2.2.2.2.1]
      rw [show ((Real.pi / 2 : ℝ) : ℂ) - B.θNF 2 (eval4 gA gB ε ξ) - ((Real.pi / 2 : ℝ) : ℂ) =
          ((Real.pi : ℂ) / 2 - (B.θNF 2 (eval4 gA gB ε ξ) - ((Real.pi / 2 : ℝ) : ℂ))) - (Real.pi : ℂ) by push_cast; ring,
        Complex.cos_sub_pi, Complex.cos_pi_div_two_sub]; simp
    · rw [hφ2.2.2.2, hφ1.2.2.2, hEv_Sxy, hd.2.2.2.2.2.2.2.2.2]
      rw [show ((3 * Real.pi / 2 : ℝ) : ℂ) - B.θNF 3 (eval4 gA gB ε ξ) - ((Real.pi / 2 : ℝ) : ℂ) =
          (Real.pi : ℂ) / 2 - (B.θNF 3 (eval4 gA gB ε ξ) - ((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.cos_pi_div_two_sub]; simp
  have hs_mul := congrArg (fun x => (sSxy4 i : ℂ) * x) hD1_ξ'
  simp only [mul_sub] at hs_mul
  linear_combination hs_mul - hS1 + hS2 + (2 * Real.pi : ℂ) * hcos_to_sin

private lemma complex_trig_lip_stripOne_n4 {w₁ w₂ : ℂ} (hw₁ : |w₁.im| ≤ 1) (hw₂ : |w₂.im| ≤ 1) :
    ‖Complex.cos w₁ - Complex.cos w₂‖ ≤ Real.exp 1 * ‖w₁ - w₂‖ ∧
    ‖Complex.sin w₁ - Complex.sin w₂‖ ≤ Real.exp 1 * ‖w₁ - w₂‖ := by
  let S_strip : Set ℂ := {w | |w.im| ≤ 1}
  have hconv : Convex ℝ S_strip := by
    intro x hx y hy a b ha hb hab
    show |(a • x + b • y).im| ≤ 1
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exact hx; exact hy
      _ = 1 := by linarith
  have hsin_bd : ∀ w ∈ S_strip, ‖Complex.sin w‖ ≤ Real.exp 1 := by
    intro w hw; have hw' : |w.im| ≤ 1 := hw; rw [Complex.sin]
    have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub, neg_neg]
      exact Real.exp_le_exp.mpr (abs_le.mp hw').2
    have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw').1])
    have hnum : ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I‖ ≤ 2 * Real.exp 1 := by
      rw [norm_mul, Complex.norm_I, mul_one]; exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; linarith
  have hcos_bd : ∀ w ∈ S_strip, ‖Complex.cos w‖ ≤ Real.exp 1 := by
    intro w hw; have hw' : |w.im| ≤ 1 := hw; rw [Complex.cos]
    have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw').1])
    have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub, neg_neg]
      exact Real.exp_le_exp.mpr (abs_le.mp hw').2
    rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hnum := (norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))).trans (add_le_add h1 h2)
    linarith
  constructor
  · refine hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (Complex.differentiableAt_cos).restrictScalars ℝ)
      (fun w hw => ?_) hw₂ hw₁
    have heq : fderiv ℝ Complex.cos w = (fderiv ℂ Complex.cos w).restrictScalars ℝ :=
      (Complex.differentiableAt_cos.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [heq]; refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos 1).le (fun v => ?_)
    have hfd : fderiv ℂ Complex.cos w v = -Complex.sin w * v := by
      rw [(Complex.hasDerivAt_cos w).hasFDerivAt.fderiv]; simp [mul_comm]
    change ‖fderiv ℂ Complex.cos w v‖ ≤ _; rw [hfd, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hsin_bd w hw) (norm_nonneg v)
  · refine hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (Complex.differentiableAt_sin).restrictScalars ℝ)
      (fun w hw => ?_) hw₂ hw₁
    have heq : fderiv ℝ Complex.sin w = (fderiv ℂ Complex.sin w).restrictScalars ℝ :=
      (Complex.differentiableAt_sin.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [heq]; refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos 1).le (fun v => ?_)
    have hfd : fderiv ℂ Complex.sin w v = Complex.cos w * v := by
      rw [(Complex.hasDerivAt_sin w).hasFDerivAt.fderiv]; simp [mul_comm]
    change ‖fderiv ℂ Complex.sin w v‖ ≤ _; rw [hfd, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcos_bd w hw) (norm_nonneg v)

private lemma n4_lipschitz_props (B : Psi4BaseData) {M : ℝ} (hM : 0 < M) :
    let C0 : ℝ := C0OfN4 B M
    let ε0 : ℝ := min (B.δ1 / M) (1 / (34560 * C0))
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ∀ (gA₁ gB₁ gA₂ gB₂ : AdmissibleProfile)
        (hgA₁ : ∀ z ∈ stripOne, ‖gA₁ z‖ ≤ M) (hgB₁ : ∀ z ∈ stripOne, ‖gB₁ z‖ ≤ M)
        (hgA₂ : ∀ z ∈ stripOne, ‖gA₂ z‖ ≤ M) (hgB₂ : ∀ z ∈ stripOne, ‖gB₂ z‖ ≤ M)
        (Δg : ℝ), 0 ≤ Δg →
        (∀ z ∈ stripOne, ‖gA₁ z - gA₂ z‖ ≤ Δg) →
        (∀ z ∈ stripOne, ‖gB₁ z - gB₂ z‖ ≤ Δg) →
        ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0)
          (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0 * ε ≤ 1 / 2)
          (p1 p2 : HInftyAlpha × HInftyAlpha),
          L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM h33 p1 = p1 →
          L4Of B hM gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM h33 p2 = p2 →
          max (weightedDiffNorm p2.1 phi0HInfty) (weightedDiffNorm p2.2 phi0HInfty) ≤
            34560 * C0 * ε * phi0HInfty.weightedNorm →
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
            ‖(mkSys4 B hM.le gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM).Γcoef i j ξ -
             (mkSys4 B hM.le gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM).Γcoef i j ξ‖ ≤ K_lip * ε * Δg ∧
            ‖(mkSys4 B hM.le gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM).cCoef i j ξ -
             (mkSys4 B hM.le gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM).cCoef i j ξ‖ ≤ K_lip * ε * Δg) ∧
          max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) ≤ K_lip * ε * Δg := by
  intro C0 ε0
  have hC0_pos : 0 < C0 := C0OfN4_pos B hM.le
  have hε0_pos : 0 < ε0 := lt_min (div_pos B.hδ1_pos hM) (by positivity)
  have h34560 : 34560 * C0 * ε0 ≤ 1 := by
    have hle : ε0 ≤ 1 / (34560 * C0) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 34560 * C0)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let K_c : ℝ := 2 * Real.exp 1 * B.Kφ
  let K_Γ : ℝ := 2 * (6 * B.Mφ_der + 6 * M * B.Kφ_der * ε0) + 24 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0
  let M_phi_bd : ℝ := 2 * phi0HInfty.weightedNorm
  let M_S2 : ℝ := 16 * M_phi_bd
  let K_G : ℝ := 2 * (2 * (3 * (2 * Real.pi + 1 / 2) + 11) * (3 * K_Γ + C0 * ε0 * K_c) * M_S2)
  let K_φ : ℝ := 30 * K_G
  let K_lip : ℝ := max (max K_Γ K_c) K_φ
  have hKc_nn : 0 ≤ K_c := by have := B.hKφ_nonneg; positivity
  have hKΓ_nn : 0 ≤ K_Γ := by have := B.hMφ_der_nonneg; have := B.hKφ_der_nonneg; have := B.hKφ_nonneg; positivity
  have hKG_nn : 0 ≤ K_G := by have := phi0HInfty.weightedNorm_nonneg; positivity
  have hKφ_nn : 0 ≤ K_φ := by positivity
  refine ⟨K_lip, le_trans hKφ_nn (le_max_right _ _), ?_⟩
  intro gA₁ gB₁ gA₂ gB₂ hgA₁ hgB₁ hgA₂ hgB₂ Δg hΔg hdiffA hdiffB ε hε hεM h33 p1 p2 hfix1 hfix2 hdist2
  let sys₁ := mkSys4 B hM.le gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM
  let sys₂ := mkSys4 B hM.le gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM
  have hεnn : 0 ≤ ε := hε.1.le
  have hEv₁ : ∀ ξ ∈ stripD 4, eval4 gA₁ gB₁ ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval4_mem_closed B gA₁ gB₁ hgA₁ hgB₁ hεnn hεM hξ
  have hEv₂ : ∀ ξ ∈ stripD 4, eval4 gA₂ gB₂ ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval4_mem_closed B gA₂ gB₂ hgA₂ hgB₂ hεnn hεM hξ
  have hderA_diff := holo_stripOne_diff_scaled_deriv_bound gA₁.holo gA₂.holo hΔg hdiffA
    (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hderB_diff := holo_stripOne_diff_scaled_deriv_bound gB₁.holo gB₂.holo hΔg hdiffB
    (s := Real.sqrt 2) (r := 1 / 4) (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
  have hscA₂ := admissible_scaled_bounds gA₂ hM.le hgA₂ (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hscB₂ := admissible_scaled_bounds gB₂ hM.le hgB₂ (s := Real.sqrt 2) (r := 1 / 4)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) sqrt2_half_add_quarter_lt_one
  have hEv_diff : ∀ ξ ∈ stripD 4, ‖eval4 gA₁ gB₁ ε ξ - eval4 gA₂ gB₂ ε ξ‖ ≤ ε * Δg := by
    intro ξ hξ; rw [pi_norm_le_iff_of_nonneg (mul_nonneg hεnn hΔg)]; intro j
    by_cases hj : (j : ℕ) < 2
    · have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num)
      have heq : (eval4 gA₁ gB₁ ε ξ - eval4 gA₂ gB₂ ε ξ) j = (ε : ℂ) * (gA₁ (ξ j) - gA₂ (ξ j)) := by
        simp [eval4, hj]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      exact mul_le_mul_of_nonneg_left (hdiffA _ hj1) hεnn
    · have heq : (eval4 gA₁ gB₁ ε ξ - eval4 gA₂ gB₂ ε ξ) j =
          (ε : ℂ) * (gB₁ ((Real.sqrt 2 : ℂ) * ξ j) - gB₂ ((Real.sqrt 2 : ℂ) * ξ j)) := by
        simp [eval4, hj]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      exact mul_le_mul_of_nonneg_left (hderB_diff.1 (ξ j) (hξ j)) hεnn
  have hΔ_coeffs : ∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
      ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_Γ * ε * Δg ∧
      ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_c * ε * Δg := by
    intro i j hij ξ hξ
    have hφ_im : ∀ (gA' gB' : AdmissibleProfile)
        (hgA' : ∀ z ∈ stripOne, ‖gA' z‖ ≤ M) (hgB' : ∀ z ∈ stripOne, ‖gB' z‖ ≤ M) (m : Fin 4),
        |(B.φNF m (eval4 gA' gB' ε ξ)).im| ≤ 1 / 2 := by
      intro gA' gB' hgA' hgB' m
      have hcl := B.φ_close m (eval4 gA' gB' ε ξ) (eval4_mem_closed B gA' gB' hgA' hgB' hεnn hεM hξ)
      have h1 : |(B.φNF m (eval4 gA' gB' ε ξ)).im| = |(B.φNF m (eval4 gA' gB' ε ξ) - (phi0Base4 m : ℂ)).im| := by simp
      rw [h1]
      linarith only [Complex.abs_im_le_norm (B.φNF m (eval4 gA' gB' ε ξ) - (phi0Base4 m : ℂ)), hcl, Real.pi_lt_four]
    have hw₁ : |(B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₁ gB₁ ε ξ)).im| ≤ 1 := by
      rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith only [hφ_im gA₁ gB₁ hgA₁ hgB₁ j, hφ_im gA₁ gB₁ hgA₁ hgB₁ i])
    have hw₂ : |(B.φNF j (eval4 gA₂ gB₂ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ)).im| ≤ 1 := by
      rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith only [hφ_im gA₂ gB₂ hgA₂ hgB₂ j, hφ_im gA₂ gB₂ hgA₂ hgB₂ i])
    have hφ_diff : ∀ m, ‖B.φNF m (eval4 gA₁ gB₁ ε ξ) - B.φNF m (eval4 gA₂ gB₂ ε ξ)‖ ≤ B.Kφ * (ε * Δg) := fun m =>
      (B.φ_lip m _ (hEv₁ ξ hξ) _ (hEv₂ ξ hξ)).trans (mul_le_mul_of_nonneg_left (hEv_diff ξ hξ) B.hKφ_nonneg)
    have harg_diff : ‖(B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₁ gB₁ ε ξ)) -
        (B.φNF j (eval4 gA₂ gB₂ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ))‖ ≤ 2 * B.Kφ * (ε * Δg) := by
      rw [show (B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₁ gB₁ ε ξ)) -
          (B.φNF j (eval4 gA₂ gB₂ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ)) =
          (B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF j (eval4 gA₂ gB₂ ε ξ)) -
          (B.φNF i (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ)) by ring]
      exact (norm_sub_le _ _).trans (by linarith only [hφ_diff j, hφ_diff i])
    have htl := complex_trig_lip_stripOne_n4 hw₁ hw₂
    have hc_bound : ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_c * ε * Δg := by
      change ‖Complex.cos (B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₁ gB₁ ε ξ)) -
        Complex.cos (B.φNF j (eval4 gA₂ gB₂ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ))‖ ≤ _
      calc _ ≤ Real.exp 1 * (2 * B.Kφ * (ε * Δg)) :=
            htl.1.trans (mul_le_mul_of_nonneg_left harg_diff (Real.exp_pos 1).le)
        _ = K_c * ε * Δg := by simp only [K_c]; ring
    have hsin_bound : ‖Complex.sin (B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₁ gB₁ ε ξ)) -
        Complex.sin (B.φNF j (eval4 gA₂ gB₂ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ))‖ ≤
        (2 * Real.exp 1 * B.Kφ) * (ε * Δg) :=
      (htl.2.trans (mul_le_mul_of_nonneg_left harg_diff (Real.exp_pos 1).le)).trans (le_of_eq (by ring))
    have hfd1 := fderiv_comp_eval4 (B.φ_holo i) gA₁ gB₁ ε hξ (closedComplexPolydisk_subset_open B.hδ1_lt (hEv₁ ξ hξ)) j
    have hfd2 := fderiv_comp_eval4 (B.φ_holo i) gA₂ gB₂ ε hξ (closedComplexPolydisk_subset_open B.hδ1_lt (hEv₂ ξ hξ)) j
    let N1 := fderiv ℂ (fun η => B.φNF i (eval4 gA₁ gB₁ ε η)) ξ (Pi.single j 1)
    let N2 := fderiv ℂ (fun η => B.φNF i (eval4 gA₂ gB₂ ε η)) ξ (Pi.single j 1)
    let D1 := Complex.sin (B.φNF j (eval4 gA₁ gB₁ ε ξ) - B.φNF i (eval4 gA₁ gB₁ ε ξ))
    let D2 := Complex.sin (B.φNF j (eval4 gA₂ gB₂ ε ξ) - B.φNF i (eval4 gA₂ gB₂ ε ξ))
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hcd_diff : ‖eval4CoordDeriv gA₁ gB₁ ε j (ξ j) - eval4CoordDeriv gA₂ gB₂ ε j (ξ j)‖ ≤ 6 * (ε * Δg) := by
      by_cases hj : (j : ℕ) < 2
      · simp only [eval4CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h), ← mul_sub,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have h := hderA_diff.2 (ξ j) (hξ j); simp only [Complex.ofReal_one, one_mul] at h
        have h' : ‖deriv gA₁ (ξ j) - deriv gA₂ (ξ j)‖ ≤ 6 * Δg := by linarith only [h, hΔg]
        calc ε * ‖deriv gA₁ (ξ j) - deriv gA₂ (ξ j)‖ ≤ ε * (6 * Δg) := mul_le_mul_of_nonneg_left h' hεnn
          _ = 6 * (ε * Δg) := by ring
      · simp only [eval4CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj), ← mul_sub,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have h := hderB_diff.2 (ξ j) (hξ j)
        have h' : ‖deriv (fun w => gB₁ ((Real.sqrt 2 : ℂ) * w)) (ξ j) -
            deriv (fun w => gB₂ ((Real.sqrt 2 : ℂ) * w)) (ξ j)‖ ≤ 6 * Δg := by nlinarith only [h, hs2_lt, hΔg]
        calc ε * _ ≤ ε * (6 * Δg) := mul_le_mul_of_nonneg_left h' hεnn
          _ = 6 * (ε * Δg) := by ring
    have hcd2_bd : ‖eval4CoordDeriv gA₂ gB₂ ε j (ξ j)‖ ≤ 6 * M * ε := by
      by_cases hj : (j : ℕ) < 2
      · simp only [eval4CoordDeriv, ite_eq_left_iff.mpr (fun h => absurd hj h),
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have h := hscA₂.2.2.2 (ξ j) (hξ j); simp only [Complex.ofReal_one, one_mul] at h
        have h' : ‖deriv gA₂ (ξ j)‖ ≤ 6 * M := by linarith only [h, hM]
        calc ε * ‖deriv gA₂ (ξ j)‖ ≤ ε * (6 * M) := mul_le_mul_of_nonneg_left h' hεnn
          _ = 6 * M * ε := by ring
      · simp only [eval4CoordDeriv, ite_eq_right_iff.mpr (fun h => absurd h hj),
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have h := hscB₂.2.2.2 (ξ j) (hξ j)
        have h' : ‖deriv (fun w => gB₂ ((Real.sqrt 2 : ℂ) * w)) (ξ j)‖ ≤ 6 * M := by nlinarith only [h, hs2_lt, hM]
        calc ε * _ ≤ ε * (6 * M) := mul_le_mul_of_nonneg_left h' hεnn
          _ = 6 * M * ε := by ring
    have hM1 := B.hMφ_der_nonneg
    have hK1 := B.hKφ_der_nonneg
    have hKφn := B.hKφ_nonneg
    have hN1_sub_N2 : ‖N1 - N2‖ ≤ (6 * B.Mφ_der + 6 * M * B.Kφ_der * ε0) * (ε * Δg) := by
      have hsplit : N1 - N2 =
          fderiv ℂ (B.φNF i) (eval4 gA₁ gB₁ ε ξ) (Pi.single j 1) *
            (eval4CoordDeriv gA₁ gB₁ ε j (ξ j) - eval4CoordDeriv gA₂ gB₂ ε j (ξ j)) +
          (fderiv ℂ (B.φNF i) (eval4 gA₁ gB₁ ε ξ) (Pi.single j 1) -
            fderiv ℂ (B.φNF i) (eval4 gA₂ gB₂ ε ξ) (Pi.single j 1)) * eval4CoordDeriv gA₂ gB₂ ε j (ξ j) := by
        simp only [N1, N2, hfd1, hfd2]; ring
      rw [hsplit]
      have h1 : ‖fderiv ℂ (B.φNF i) (eval4 gA₁ gB₁ ε ξ) (Pi.single j 1) *
          (eval4CoordDeriv gA₁ gB₁ ε j (ξ j) - eval4CoordDeriv gA₂ gB₂ ε j (ξ j))‖ ≤ 6 * B.Mφ_der * (ε * Δg) := by
        rw [norm_mul]
        have hbd := B.φ_der_bound i j (eval4 gA₁ gB₁ ε ξ) (hEv₁ ξ hξ)
        calc _ ≤ B.Mφ_der * (6 * (ε * Δg)) := by gcongr
          _ = 6 * B.Mφ_der * (ε * Δg) := by ring
      have h2 : ‖(fderiv ℂ (B.φNF i) (eval4 gA₁ gB₁ ε ξ) (Pi.single j 1) -
          fderiv ℂ (B.φNF i) (eval4 gA₂ gB₂ ε ξ) (Pi.single j 1)) * eval4CoordDeriv gA₂ gB₂ ε j (ξ j)‖ ≤
          6 * M * B.Kφ_der * ε0 * (ε * Δg) := by
        rw [norm_mul]
        have hdl := (B.φ_der_lip i j _ (hEv₁ ξ hξ) _ (hEv₂ ξ hξ)).trans
          (mul_le_mul_of_nonneg_left (hEv_diff ξ hξ) hK1)
        calc _ ≤ (B.Kφ_der * (ε * Δg)) * (6 * M * ε) := by gcongr
          _ = 6 * M * B.Kφ_der * ε * (ε * Δg) := by ring
          _ ≤ 6 * M * B.Kφ_der * ε0 * (ε * Δg) := by
              have : 0 ≤ 6 * M * B.Kφ_der * (ε * Δg) := by positivity
              nlinarith only [hε.2, this]
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    have hN2_bd : ‖N2‖ ≤ 6 * M * B.Mφ_der * ε := by
      rw [show N2 = fderiv ℂ (B.φNF i) (eval4 gA₂ gB₂ ε ξ) (Pi.single j 1) * eval4CoordDeriv gA₂ gB₂ ε j (ξ j) from hfd2, norm_mul]
      have hbd := B.φ_der_bound i j (eval4 gA₂ gB₂ ε ξ) (hEv₂ ξ hξ)
      calc _ ≤ B.Mφ_der * (6 * M * ε) := by gcongr
        _ = 6 * M * B.Mφ_der * ε := by ring
    have hD1_lo : (1 / 2 : ℝ) ≤ ‖D1‖ := B.sin_lower i j hij (eval4 gA₁ gB₁ ε ξ) (hEv₁ ξ hξ)
    have hD2_lo : (1 / 2 : ℝ) ≤ ‖D2‖ := B.sin_lower i j hij (eval4 gA₂ gB₂ ε ξ) (hEv₂ ξ hξ)
    have hD1_ne : D1 ≠ 0 := fun h => by rw [h, norm_zero] at hD1_lo; linarith
    have hD2_ne : D2 ≠ 0 := fun h => by rw [h, norm_zero] at hD2_lo; linarith
    have hΓ_bound : ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_Γ * ε * Δg := by
      change ‖N1 / D1 - N2 / D2‖ ≤ _
      have hdiv : N1 / D1 - N2 / D2 = (N1 - N2) / D1 - N2 * (D1 - D2) / (D1 * D2) := by
        field_simp [hD1_ne, hD2_ne]; ring
      rw [hdiv]
      have ht1 : ‖(N1 - N2) / D1‖ ≤ 2 * (6 * B.Mφ_der + 6 * M * B.Kφ_der * ε0) * (ε * Δg) := by
        rw [norm_div]
        calc ‖N1 - N2‖ / ‖D1‖ ≤ ((6 * B.Mφ_der + 6 * M * B.Kφ_der * ε0) * (ε * Δg)) / (1 / 2 : ℝ) := by gcongr
          _ = 2 * (6 * B.Mφ_der + 6 * M * B.Kφ_der * ε0) * (ε * Δg) := by ring
      have ht2 : ‖N2 * (D1 - D2) / (D1 * D2)‖ ≤
          24 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0 * (ε * Δg) := by
        rw [norm_div, norm_mul, norm_mul]
        have hden : (1 / 4 : ℝ) ≤ ‖D1‖ * ‖D2‖ := by nlinarith only [hD1_lo, hD2_lo]
        calc ‖N2‖ * ‖D1 - D2‖ / (‖D1‖ * ‖D2‖)
            ≤ (6 * M * B.Mφ_der * ε * ((2 * Real.exp 1 * B.Kφ) * (ε * Δg))) / (1 / 4 : ℝ) := by gcongr
          _ = 24 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε * (ε * Δg) := by ring
          _ ≤ 24 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0 * (ε * Δg) := by
              have : 0 ≤ 24 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * (ε * Δg) := by positivity
              nlinarith only [hε.2, this]
      calc _ ≤ ‖(N1 - N2) / D1‖ + ‖N2 * (D1 - D2) / (D1 * D2)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add ht1 ht2
        _ = K_Γ * ε * Δg := by simp only [K_Γ]; ring
    exact ⟨hΓ_bound, hc_bound⟩
  -- Perturbation bound on lift4Of p2 on slabs k = 1, 2
  have hp2_bd : max p2.1.weightedNorm p2.2.weightedNorm ≤ M_phi_bd := by
    have htri : ∀ F : HInftyAlpha, F.weightedNorm ≤ weightedDiffNorm F phi0HInfty + phi0HInfty.weightedNorm := by
      intro F; apply HInftyAlpha.weightedNorm_le F; intro z hz
      have h1 := exp_mul_norm_sub_le_weightedDiffNorm F phi0HInfty hz
      have h2 := phi0HInfty.exp_mul_norm_le_weightedNorm hz
      have ht : ‖F z‖ ≤ ‖F z - phi0HInfty z‖ + ‖phi0HInfty z‖ := by
        simpa using norm_add_le (F z - phi0HInfty z) (phi0HInfty z)
      have hm := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-alphaWeight * |z.re|)).le
      linarith only [h1, h2, hm]
    have h34560' : 34560 * C0 * ε ≤ 1 := by nlinarith only [hε.2, h34560, hC0_pos]
    have hmul : 34560 * C0 * ε * phi0HInfty.weightedNorm ≤ phi0HInfty.weightedNorm := by
      nlinarith only [h34560', phi0HInfty.weightedNorm_nonneg]
    have hA : p2.1.weightedNorm ≤ M_phi_bd := by
      have := (le_max_left (weightedDiffNorm p2.1 phi0HInfty) (weightedDiffNorm p2.2 phi0HInfty)).trans hdist2
      simp only [M_phi_bd]; linarith only [htri p2.1, this, hmul]
    have hB : p2.2.weightedNorm ≤ M_phi_bd := by
      have := (le_max_right (weightedDiffNorm p2.1 phi0HInfty) (weightedDiffNorm p2.2 phi0HInfty)).trans hdist2
      simp only [M_phi_bd]; linarith only [htri p2.2, this, hmul]
    exact max_le hA hB
  have hs1_p2 := lift4Of_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2
  have hs2_p2 := lift4Of_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2
  have hsmall_pert : 3 * C0 * ε * (((4 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11) ≤ 1 / 2 := by
    have h1 : 34560 * C0 * ε ≤ 1 := by nlinarith only [hε.2, h34560, hC0_pos]
    have hprod : 0 ≤ C0 * ε := mul_nonneg hC0_pos.le hεnn
    have h2 : ((4 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11 ≤ 40 := by linarith only [Real.pi_lt_four]
    nlinarith only [h1, hprod, h2]
  have hpert : ∀ k : Fin 4, ∀ ξ ∈ slabD 4 k (2 * Real.pi), ∀ m : Fin 4,
      Real.exp (-alphaWeight * |(ξ k).re|) *
        ‖lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ξ m -
         lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ξ m‖ ≤
        2 * (((4 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11) *
          (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2 := by
    intro k
    refine ts_solution_perturbation_bound (d := 4) (by omega) hC0_pos.le hεnn h2pi_pos.le
      (by positivity : 0 ≤ K_Γ * ε * Δg) (by positivity : 0 ≤ K_c * ε * Δg)
      (by have := phi0HInfty.weightedNorm_nonneg; positivity : 0 ≤ M_S2)
      hs1_p2.1 hs2_p2.1 (fun m z hz => by
        fin_cases m <;> dsimp
        · rw [(hs1_p2.2.1 z hz).1, (hs2_p2.2.1 z hz).1]
        · rw [(hs1_p2.2.1 z hz).2.1, (hs2_p2.2.1 z hz).2.1]
        · rw [(hs1_p2.2.1 z hz).2.2.1, (hs2_p2.2.1 z hz).2.2.1]
        · rw [(hs1_p2.2.1 z hz).2.2.2, (hs2_p2.2.1 z hz).2.2.2])
      k ⟨_, hs1_p2.2.2 k⟩
      (fun ξ hξ m => (hs2_p2.2.2 k ξ hξ m).trans (mul_le_mul_of_nonneg_left hp2_bd (by norm_num)))
      (fun i j hij ξ hξ => (hΔ_coeffs i j hij ξ hξ).1)
      (fun i j hij ξ hξ => (hΔ_coeffs i j hij ξ hξ).2)
      (by simpa using hsmall_pert)
  have hstep_c : 3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg) ≤ (3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg) := by
    have hnn : 0 ≤ C0 * K_c * (ε * Δg) := by positivity
    nlinarith only [hε.2, hnn]
  have hMnn : 0 ≤ M_S2 := by have := phi0HInfty.weightedNorm_nonneg; positivity
  have hcoef_nn : 0 ≤ 2 * (3 * (2 * Real.pi + 1 / 2) + 11) := by positivity
  have hR_s2 : |(Real.sqrt 2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by rw [abs_of_pos sqrt2_pi_pos]; exact sqrt2_pi_le_two_pi
  have hR_2pi : |(2 * Real.pi : ℝ)| ≤ 2 * Real.pi := by rw [abs_of_pos h2pi_pos]
  have hGA_diff : weightedDiffNorm (G4AOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2)
      (G4AOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) ≤ K_G * ε * Δg := by
    apply weightedDiffNorm_le; intro b hb
    rw [(G4AOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 b hb,
      (G4AOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 b hb]
    have hax : lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, 0, 0] 1 =
        lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, 0, 0] 1 := by
      have hv : (![0, b + 2 * Real.pi, 0, 0] : Fin 4 → ℂ) = Pi.single 1 (b + 2 * Real.pi) := by ext k; fin_cases k <;> simp
      rw [hv, (hs1_p2.2.1 _ (add_two_pi_mem_stripHalf_n4 hb)).2.1, (hs2_p2.2.1 _ (add_two_pi_mem_stripHalf_n4 hb)).2.1]
    rw [show (lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
          lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, 0, 0] 1) -
        (lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
          lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, 0, 0] 1) =
        lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
          lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 by
      rw [hax]; ring]
    have hslab : (![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) ∈ slabD 4 1 (2 * Real.pi) := by
      refine ⟨mem_stripD4 zero_mem_stripHalf (add_two_pi_mem_stripHalf_n4 hb)
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi))
        (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi)), fun i hi => ?_⟩
      fin_cases i <;> dsimp; simp [Real.pi_pos.le]; exact absurd rfl hi; simpa [Complex.mul_re] using hR_s2; simpa [Complex.mul_re] using hR_s2
    have hp := hpert 1 _ hslab 1; simp only [Matrix.cons_val_one] at hp
    have hshift_exp : Real.exp (-alphaWeight * |b.re|) ≤ 2 * Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) := by
      have htri : |(b + 2 * Real.pi).re| ≤ |b.re| + 2 * Real.pi := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simpa [abs_of_pos Real.pi_pos] using abs_add_le b.re (2 * Real.pi)
      have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
      have h1 : -alphaWeight * |b.re| ≤ alphaWeight * (2 * Real.pi) + (-alphaWeight * |(b + 2 * Real.pi).re|) := by nlinarith only [hα, htri]
      calc _ ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |(b + 2 * Real.pi).re|)) := Real.exp_le_exp.mpr h1
        _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) := by gcongr; exact exp_alpha_two_pi_le_two_n4
    calc _ ≤ 2 * (Real.exp (-alphaWeight * |(b + 2 * Real.pi).re|) *
          ‖lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
           lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1‖) := by
          have hm := mul_le_mul_of_nonneg_right hshift_exp
            (norm_nonneg (lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
              lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1))
          linarith only [hm]
      _ ≤ 2 * (2 * (((4 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11) * (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2 * (2 * (3 * (2 * Real.pi + 1 / 2) + 11) * ((3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg)) * M_S2) := by
          rw [show ((4 : ℝ) - 1) = 3 by norm_num]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_c hcoef_nn) hMnn) (by norm_num)
      _ = K_G * ε * Δg := by simp only [K_G]; ring
  have hGB_diff : weightedDiffNorm (G4BOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2)
      (G4BOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) ≤ K_G * ε * Δg := by
    apply weightedDiffNorm_le; intro c hc
    rw [(G4BOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 c hc,
      (G4BOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 c hc]
    have hax : lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2 =
        lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2 := by
      have hv : (![0, 0, c + Real.sqrt 2 * Real.pi, 0] : Fin 4 → ℂ) = Pi.single 2 (c + Real.sqrt 2 * Real.pi) := by ext k; fin_cases k <;> simp
      rw [hv, (hs1_p2.2.1 _ (add_sqrt2_pi_mem_stripHalf hc)).2.2.1, (hs2_p2.2.1 _ (add_sqrt2_pi_mem_stripHalf hc)).2.2.1]
    rw [show (lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
          lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) -
        (lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
          lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2) =
        lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
          lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 by
      rw [hax]; ring]
    have hslab : (![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] : Fin 4 → ℂ) ∈ slabD 4 2 (2 * Real.pi) := by
      refine ⟨mem_stripD4 zero_mem_stripHalf (by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using real_mem_stripHalf (2 * Real.pi))
        (add_sqrt2_pi_mem_stripHalf hc) (by simpa [Complex.ofReal_mul] using real_mem_stripHalf (Real.sqrt 2 * Real.pi)), fun i hi => ?_⟩
      fin_cases i <;> dsimp; simp [Real.pi_pos.le]; simp [Complex.mul_re]; exact absurd rfl hi; simpa [Complex.mul_re] using hR_s2
    have hp := hpert 2 _ hslab 2; simp only [Matrix.cons_val_two] at hp
    have hshift_exp : Real.exp (-alphaWeight * |c.re|) ≤ 2 * Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := by
      have htri : |(c + Real.sqrt 2 * Real.pi).re| ≤ |c.re| + Real.sqrt 2 * Real.pi := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simpa [abs_of_pos sqrt2_pi_pos] using abs_add_le c.re (Real.sqrt 2 * Real.pi)
      have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
      have h1 : -alphaWeight * |c.re| ≤ alphaWeight * (Real.sqrt 2 * Real.pi) +
          (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := by nlinarith only [hα, htri]
      calc _ ≤ Real.exp (alphaWeight * (Real.sqrt 2 * Real.pi) + (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|)) := Real.exp_le_exp.mpr h1
        _ = Real.exp (alphaWeight * (Real.sqrt 2 * Real.pi)) * Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) := by gcongr; exact exp_alpha_sqrt2_pi_le_two_n4
    calc _ ≤ 2 * (Real.exp (-alphaWeight * |(c + Real.sqrt 2 * Real.pi).re|) *
          ‖lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
           lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2‖) := by
          have hm := mul_le_mul_of_nonneg_right hshift_exp
            (norm_nonneg (lift4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
              lift4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2 ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2))
          linarith only [hm]
      _ ≤ 2 * (2 * (((4 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11) * (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2 * (2 * (3 * (2 * Real.pi + 1 / 2) + 11) * ((3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg)) * M_S2) := by
          rw [show ((4 : ℝ) - 1) = 3 by norm_num]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_c hcoef_nn) hMnn) (by norm_num)
      _ = K_G * ε * Δg := by simp only [K_G]; ring
  -- Bound `L4₁(p2) - L4₂(p2)` in max-norm by `15 * K_G * ε * Δg`
  have hsym_diff : ∀ (T : ℝ) (hT_pos : 0 < T) (heT : Real.exp (alphaWeight * T) ≤ 2)
      (F₁ F₂ S₁ S₂ : HInftyAlpha),
      weightedDiffNorm F₁ F₂ ≤ K_G * ε * Δg →
      (∀ z ∈ stripHalf, S₁ z = (1 / 2 : ℂ) * (F₁ z + F₁ (-z - (T : ℂ)))) →
      (∀ z ∈ stripHalf, S₂ z = (1 / 2 : ℂ) * (F₂ z + F₂ (-z - (T : ℂ)))) →
      (subHInfty S₁ S₂).weightedNorm ≤ (3 / 2 : ℝ) * (K_G * ε * Δg) := by
    intro T hT_pos heT F₁ F₂ S₁ S₂ hF hS1 hS2
    apply HInftyAlpha.weightedNorm_le (subHInfty S₁ S₂); intro z hz
    rw [subHInfty_apply _ _ hz, hS1 z hz, hS2 z hz]
    have hz2 := sub_real_mem_stripHalf (neg_mem_stripHalf hz) T
    have h1 := (exp_mul_norm_sub_le_weightedDiffNorm F₁ F₂ hz).trans hF
    have h2 := (exp_mul_norm_sub_le_weightedDiffNorm F₁ F₂ hz2).trans hF
    have hshift_exp : Real.exp (-alphaWeight * |z.re|) ≤ 2 * Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) := by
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
            mul_le_mul_of_nonneg_right hshift_exp (norm_nonneg _)
        _ = 2 * (Real.exp (-alphaWeight * |(-z - (T : ℂ)).re|) * ‖F₁ (-z - (T : ℂ)) - F₂ (-z - (T : ℂ))‖) := by ring
        _ ≤ 2 * (K_G * ε * Δg) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hm := mul_le_mul_of_nonneg_left ht hexp
    linarith only [h1, h2', hm]
  have hL_diff_1 : weightedDiffNorm (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1
      (L4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 ≤ 15 * K_G * ε * Δg := by
    let ΔGA := subHInfty (G4AsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) (G4AsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2)
    have hΔ := hsym_diff (2 * Real.pi) h2pi_pos exp_alpha_two_pi_le_two_n4 _ _ _ _ hGA_diff
      (fun z hz => by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using (G4AsymOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 z hz)
      (fun z hz => by simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using (G4AsymOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 z hz)
    apply weightedDiffNorm_le; intro z hz
    simp only [L4Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
    have heq := diffInverseOddOp_sub_eq_n4 hT_two_pi_n4 _ _ ΔGA (fun w hw => subHInfty_apply _ _ hw) hz
    rw [show (phi0HInfty z - diffInverseOddOp (2 * Real.pi) (G4AsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) z) -
        (phi0HInfty z - diffInverseOddOp (2 * Real.pi) (G4AsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) z) =
        -(diffInverseOddHInfty (2 * Real.pi) h2pi_pos ΔGA z) by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; rw [heq]; ring, norm_neg]
    have h1 := (diffInverseOddHInfty (2 * Real.pi) h2pi_pos ΔGA).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le h2pi_pos ΔGA
    have hKGεΔ : 0 ≤ K_G * ε * Δg := by positivity
    calc _ ≤ diffInverseConst (2 * Real.pi) * ΔGA.weightedNorm := h1.trans h2
      _ ≤ 8 * ((3 / 2 : ℝ) * (K_G * ε * Δg)) := mul_le_mul diffInverseConst_le_8 hΔ ΔGA.weightedNorm_nonneg (by norm_num)
      _ ≤ 15 * K_G * ε * Δg := by linarith only [hKGεΔ]
  have hL_diff_2 : weightedDiffNorm (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).2
      (L4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).2 ≤ 15 * K_G * ε * Δg := by
    let ΔGB := subHInfty (G4BsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) (G4BsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2)
    have hΔ := hsym_diff (Real.sqrt 2 * Real.pi) sqrt2_pi_pos exp_alpha_sqrt2_pi_le_two_n4 _ _ _ _ hGB_diff
      (fun z hz => by simpa [Complex.ofReal_mul] using (G4BsymOf_spec B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 z hz)
      (fun z hz => by simpa [Complex.ofReal_mul] using (G4BsymOf_spec B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 z hz)
    apply weightedDiffNorm_le; intro z hz
    simp only [L4Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
    have heq := diffInverseOddOp_sub_eq_n4 hT_sqrt2_pi_n4 _ _ ΔGB (fun w hw => subHInfty_apply _ _ hw) hz
    rw [show (phi0HInfty z - diffInverseOddOp (Real.sqrt 2 * Real.pi) (G4BsymOf B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2) z) -
        (phi0HInfty z - diffInverseOddOp (Real.sqrt 2 * Real.pi) (G4BsymOf B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2) z) =
        -(diffInverseOddHInfty (Real.sqrt 2 * Real.pi) sqrt2_pi_pos ΔGB z) by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; rw [heq]; ring, norm_neg]
    have h1 := (diffInverseOddHInfty (Real.sqrt 2 * Real.pi) sqrt2_pi_pos ΔGB).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le sqrt2_pi_pos ΔGB
    calc _ ≤ diffInverseConst (Real.sqrt 2 * Real.pi) * ΔGB.weightedNorm := h1.trans h2
      _ ≤ 10 * ((3 / 2 : ℝ) * (K_G * ε * Δg)) := mul_le_mul diffInverseConst_le_10 hΔ ΔGB.weightedNorm_nonneg (by norm_num)
      _ = 15 * K_G * ε * Δg := by ring
  have h34560_ε : 34560 * C0 * ε ≤ 1 := by nlinarith only [hε.2, h34560, hC0_pos]
  have hL1_lip := (L4Of_props B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h34560_ε).2.1 p1 p2
  have hhalf : max (weightedDiffNorm (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p1).1 (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1)
      (weightedDiffNorm (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p1).2 (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).2) ≤
      (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) :=
    hL1_lip.trans (mul_le_mul_of_nonneg_right (by linarith only [h34560_ε])
      (le_trans (weightedDiffNorm_nonneg p1.1 p2.1) (le_max_left _ _)))
  have hfix1_1 : (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p1).1 = p1.1 := congrArg Prod.fst hfix1
  have hfix1_2 : (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p1).2 = p1.2 := congrArg Prod.snd hfix1
  have hfix2_1 : (L4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).1 = p2.1 := congrArg Prod.fst hfix2
  have hfix2_2 : (L4Of B hM gA₂ gB₂ hgA₂ hgB₂ hεnn hεM h33 p2).2 = p2.2 := congrArg Prod.snd hfix2
  rw [hfix1_1, hfix1_2] at hhalf
  rw [hfix2_1] at hL_diff_1; rw [hfix2_2] at hL_diff_2
  have htri1 := weightedDiffNorm_triangle p1.1 (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 p2.1
  have htri2 := weightedDiffNorm_triangle p1.2 (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).2 p2.2
  have hhalf1 : weightedDiffNorm p1.1 (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).1 ≤
      (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) := (le_max_left _ _).trans hhalf
  have hhalf2 : weightedDiffNorm p1.2 (L4Of B hM gA₁ gB₁ hgA₁ hgB₁ hεnn hεM h33 p2).2 ≤
      (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) := (le_max_right _ _).trans hhalf
  have hmax_p : max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) ≤ K_φ * ε * Δg := by
    have h1 : weightedDiffNorm p1.1 p2.1 ≤ (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) + 15 * K_G * ε * Δg := by
      linarith only [htri1, hhalf1, hL_diff_1]
    have h2 : weightedDiffNorm p1.2 p2.2 ≤ (1 / 2 : ℝ) * max (weightedDiffNorm p1.1 p2.1) (weightedDiffNorm p1.2 p2.2) + 15 * K_G * ε * Δg := by
      linarith only [htri2, hhalf2, hL_diff_2]
    have hm := max_le h1 h2
    simp only [K_φ]; rw [show 30 * K_G * ε * Δg = 2 * (15 * K_G * ε * Δg) by ring]
    linarith only [hm]
  have hεΔ : 0 ≤ ε * Δg := mul_nonneg hεnn hΔg
  refine ⟨fun i j hij ξ hξ => ⟨?_, ?_⟩, ?_⟩
  · exact (hΔ_coeffs i j hij ξ hξ).1.trans (by
      have hle : K_Γ ≤ K_lip := (le_max_left _ _).trans (le_max_left _ _); nlinarith only [hle, hεΔ])
  · exact (hΔ_coeffs i j hij ξ hξ).2.trans (by
      have hle : K_c ≤ K_lip := (le_max_right _ _).trans (le_max_left _ _); nlinarith only [hle, hεΔ])
  · exact hmax_p.trans (by have hle : K_φ ≤ K_lip := le_max_right _ _; nlinarith only [hle, hεΔ])

/-- Uniform quartic (`n = 4`) quasiperiodicity, coupled contraction, `D_4` symmetries, and
Lipschitz stability in `(gA, gB)` across any bounded family `‖gA‖, ‖gB‖ ≤ M`. -/
theorem quasiperiodicity_n4_uniform (B : Psi4BaseData) (M : ℝ) (hM : 0 < M) :
    let C0 : ℝ := C0OfN4 B M
    let ε0 : ℝ := min (B.δ1 / M) (1 / (34560 * C0))
    0 < ε0 ∧ 0 < C0 ∧ 34560 * C0 * ε0 ≤ 1 ∧
    ∃ (K_lip : ℝ) (_ : 0 ≤ K_lip),
      ∃ (L4of : (gA gB : AdmissibleProfile) → (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
            (ε : ℝ) → ε ∈ Set.Ioc 0 ε0 → HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
        (φOf : (gA gB : AdmissibleProfile) → (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
            (ε : ℝ) → ε ∈ Set.Ioc 0 ε0 → HInftyAlpha × HInftyAlpha)
        (Sof : (gA gB : AdmissibleProfile) → (∀ z ∈ stripOne, ‖gA z‖ ≤ M) → (∀ z ∈ stripOne, ‖gB z‖ ≤ M) →
            (ε : ℝ) → ε ∈ Set.Ioc 0 ε0 → (Fin 4 → ℂ) → (Fin 4 → ℂ)),
        (∀ (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M)
            (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0),
          let hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
          let sys := mkSys4 B hM.le gA gB hgA hgB hε.1.le hεM
          let L4 := L4of gA gB hgA hgB ε hε
          let φA := (φOf gA gB hgA hgB ε hε).1
          let φB := (φOf gA gB hgA hgB ε hε).2
          let S := Sof gA gB hgA hgB ε hε
          let φang : Fin 4 → (Fin 4 → ℂ) → ℂ := fun i ξ => B.φNF i (eval4 gA gB ε ξ)
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L4 p).1 ∧ IsOddOnStrip (L4 p).2) ∧
          (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
            max (weightedDiffNorm (L4 p).1 (L4 q).1) (weightedDiffNorm (L4 p).2 (L4 q).2) ≤
              (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
          IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L4 (φA, φB) = (φA, φB) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L4 p = p → p = (φA, φB)) ∧
          max (weightedDiffNorm φA phi0HInfty) (weightedDiffNorm φB phi0HInfty) ≤
            34560 * C0 * ε * phi0HInfty.weightedNorm ∧
          IsTSSolution sys S ∧
          (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                            S (Pi.single 2 z) 2 = φB z ∧ S (Pi.single 3 z) 3 = φB z) ∧
          (∀ ξ ∈ stripD 4, ∀ i : Fin 4,
            S ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
              S ξ i = (2 * Real.pi : ℂ) * Complex.cos (φang i ξ) ∧
            S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
              S ξ i = (2 * Real.pi : ℂ) * Complex.sin (φang i ξ)) ∧
          (∀ ξ ∈ stripD 4, ∀ i : Fin 4,
            starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i ∧
            S (fun k => -ξ k) i = -S ξ i ∧
            (sSy4 i : ℂ) * S (fun k => (sSy4 (permSy4.symm k) : ℂ) * ξ (permSy4.symm k)) (permSy4 i) = S ξ i ∧
            (sSxy4 i : ℂ) * S (fun k => (sSxy4 (permSxy4.symm k) : ℂ) * ξ (permSxy4.symm k)) (permSxy4 i) = S ξ i)) ∧
        (∀ (gA₁ gB₁ gA₂ gB₂ : AdmissibleProfile)
            (hgA₁ : ∀ z ∈ stripOne, ‖gA₁ z‖ ≤ M) (hgB₁ : ∀ z ∈ stripOne, ‖gB₁ z‖ ≤ M)
            (hgA₂ : ∀ z ∈ stripOne, ‖gA₂ z‖ ≤ M) (hgB₂ : ∀ z ∈ stripOne, ‖gB₂ z‖ ≤ M) (Δg : ℝ),
            0 ≤ Δg → (∀ z ∈ stripOne, ‖gA₁ z - gA₂ z‖ ≤ Δg) → (∀ z ∈ stripOne, ‖gB₁ z - gB₂ z‖ ≤ Δg) →
            ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0),
              let hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
              let sys₁ := mkSys4 B hM.le gA₁ gB₁ hgA₁ hgB₁ hε.1.le hεM
              let sys₂ := mkSys4 B hM.le gA₂ gB₂ hgA₂ hgB₂ hε.1.le hεM
              (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
                ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_lip * ε * Δg ∧
                ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_lip * ε * Δg) ∧
              max (weightedDiffNorm (φOf gA₁ gB₁ hgA₁ hgB₁ ε hε).1 (φOf gA₂ gB₂ hgA₂ hgB₂ ε hε).1)
                  (weightedDiffNorm (φOf gA₁ gB₁ hgA₁ hgB₁ ε hε).2 (φOf gA₂ gB₂ hgA₂ hgB₂ ε hε).2) ≤
                K_lip * ε * Δg) := by
  intro C0 ε0
  have hC0_pos : 0 < C0 := C0OfN4_pos B hM.le
  have hε0_pos : 0 < ε0 := lt_min (div_pos B.hδ1_pos hM) (by positivity)
  have h34560 : 34560 * C0 * ε0 ≤ 1 := by
    have hle : ε0 ≤ 1 / (34560 * C0) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 34560 * C0)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have hεM_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε0 → ε * M ≤ B.δ1 := fun {ε} hε =>
    (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h34560_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε0 → 34560 * C0 * ε ≤ 1 := fun {ε} hε => by
    nlinarith only [hε.2, h34560, hC0_pos]
  have h33_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε0 → 33 * C0 * ε ≤ 1 / 2 := fun {ε} hε => by
    have := h34560_of hε; linarith only [this, mul_nonneg hC0_pos.le hε.1.le]
  obtain ⟨K_lip, hKlip_nn, hKlip⟩ := n4_lipschitz_props B hM
  let L4of (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M)
      (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    L4Of B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε)
  let φAOf (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M)
      (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    Classical.choose (L4Of_props B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h34560_of hε)).2.2
  let φBOf (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M)
      (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    Classical.choose (Classical.choose_spec (L4Of_props B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h34560_of hε)).2.2)
  let φOf (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M)
      (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    (φAOf gA gB hgA hgB ε hε, φBOf gA gB hgA hgB ε hε)
  let Sof (gA gB : AdmissibleProfile) (hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M)
      (hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    lift4Of B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε) (φOf gA gB hgA hgB ε hε)
  refine ⟨hε0_pos, hC0_pos, h34560, K_lip, hKlip_nn, L4of, φOf, Sof, ?_, ?_⟩
  · intro gA gB hgA hgB ε hε
    have hLp := L4Of_props B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h34560_of hε)
    have hfp := Classical.choose_spec (Classical.choose_spec hLp.2.2)
    have hs := lift4Of_spec B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε) (φOf gA gB hgA hgB ε hε)
    have hsym := lift4Of_symmetries B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h33_of hε) (φOf gA gB hgA hgB ε hε)
    have hqp := n4_prop52_qp B hM gA gB hgA hgB hε.1.le (hεM_of hε) (h34560_of hε)
      (φAOf gA gB hgA hgB ε hε) (φBOf gA gB hgA hgB ε hε) hfp.1 hfp.2.1 (h33_of hε) hfp.2.2.1
    refine ⟨hLp.1, fun p q _ _ _ _ => (hLp.2.1 p q).trans
        (mul_le_mul_of_nonneg_right (by linarith only [h34560_of hε])
          (le_trans (weightedDiffNorm_nonneg p.1 q.1) (le_max_left _ _))),
      hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2, hs.1, hs.2.1, hqp,
      fun ξ hξ i => ⟨hsym.1 ξ hξ i, hsym.2.1 hfp.1 hfp.2.1 ξ hξ i,
        hsym.2.2.1 hfp.1 ξ hξ i, hsym.2.2.2 hfp.2.1 ξ hξ i⟩⟩
  · intro gA₁ gB₁ gA₂ gB₂ hgA₁ hgB₁ hgA₂ hgB₂ Δg hΔg hdA hdB ε hε
    have hfp1 := Classical.choose_spec (Classical.choose_spec (L4Of_props B hM gA₁ gB₁ hgA₁ hgB₁ hε.1.le (hεM_of hε) (h34560_of hε)).2.2)
    have hfp2 := Classical.choose_spec (Classical.choose_spec (L4Of_props B hM gA₂ gB₂ hgA₂ hgB₂ hε.1.le (hεM_of hε) (h34560_of hε)).2.2)
    exact hKlip gA₁ gB₁ gA₂ gB₂ hgA₁ hgB₁ hgA₂ hgB₂ Δg hΔg hdA hdB ε hε (hεM_of hε) (h33_of hε)
      (φOf gA₁ gB₁ hgA₁ hgB₁ ε hε) (φOf gA₂ gB₂ hgA₂ hgB₂ ε hε) hfp1.2.2.1 hfp2.2.2.1 hfp2.2.2.2.2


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

/-! ### 6. Frozen Paper Theorem `sec5_2_contraction_and_prop_5_2_quasiperiodicity_n4_proved` -/

/-- Section 5.2 & Proposition 5.2 (quartic `n = 4` coupled contraction and `Γ_sq`-quasiperiodicity). -/
theorem sec5_2_contraction_and_prop_5_2_quasiperiodicity_n4_proved
    (gA gB : AdmissibleProfile) :
    ∃ (ε0 C0 : ℝ) (_ : 0 < ε0) (_ : 0 < C0) (_ : 34560 * C0 * ε0 ≤ 1),
      ∀ ε ∈ Set.Ioc 0 ε0,
        ∃ (sys : CompatibleTS 4 C0 ε)
          (L4 : HInftyAlpha × HInftyAlpha → HInftyAlpha × HInftyAlpha)
          (φA φB : HInftyAlpha)
          (S : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (w0Inv uInv vInv ΛInv : (Fin 4 → ℂ) → ℂ)
          (φang : Fin 4 → (Fin 4 → ℂ) → ℂ),
          let φ0base : Fin 4 → ℝ := ![Real.pi / 2, 0, -(Real.pi / 4), Real.pi / 4]
          DifferentiableOn ℂ w0Inv (stripD 4) ∧
          DifferentiableOn ℂ uInv (stripD 4) ∧
          DifferentiableOn ℂ vInv (stripD 4) ∧
          DifferentiableOn ℂ ΛInv (stripD 4) ∧
          (∀ i, DifferentiableOn ℂ (φang i) (stripD 4)) ∧
          (∀ i, ∀ ξ ∈ stripD 4, ‖φang i ξ - (φ0base i : ℂ)‖ < Real.pi / 12) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4, Complex.sin (φang j ξ - φang i ξ) ≠ 0) ∧
          (∀ ξ ∈ stripD 4, ∀ i : Fin 4,
            let θi := if i = 0 then φang 0 ξ - (Real.pi / 2 : ℝ) else φang i ξ + (Real.pi / 2 : ℝ)
            deriv (g4Profile (w0Inv ξ) (uInv ξ) (vInv ξ)) θi = 0) ∧
          (∀ ξ : Fin 4 → ℝ,
            let ξc : Fin 4 → ℂ := fun j => (ξ j : ℂ)
            (ΛInv ξc).im = 0 ∧ 1 / 2 < (ΛInv ξc).re ∧
            ((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 0 ξc - (Real.pi / 2 : ℝ))).re =
              1 + ε * (gA (ξ 0)).re ∧
            ((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 1 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (gA (ξ 1)).re ∧
            -((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 2 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (gB (Real.sqrt 2 * ξ 2)).re ∧
            -((ΛInv ξc).re) ^ 2 * (g4Profile (w0Inv ξc) (uInv ξc) (vInv ξc) (φang 3 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (gB (Real.sqrt 2 * ξ 3)).re) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 4,
            sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ) ∧
            sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip (L4 p).1 ∧ IsOddOnStrip (L4 p).2) ∧
          (∀ p q, IsOddOnStrip p.1 → IsOddOnStrip p.2 → IsOddOnStrip q.1 → IsOddOnStrip q.2 →
            max (weightedDiffNorm (L4 p).1 (L4 q).1) (weightedDiffNorm (L4 p).2 (L4 q).2) ≤
              (1 / 2 : ℝ) * max (weightedDiffNorm p.1 q.1) (weightedDiffNorm p.2 q.2)) ∧
          (∀ p : HInftyAlpha × HInftyAlpha, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
            ∃ Sp : (Fin 4 → ℂ) → (Fin 4 → ℂ),
              IsTSSolution sys Sp ∧
              (∀ z ∈ stripHalf, Sp (Pi.single 0 z) 0 = p.1 z ∧ Sp (Pi.single 1 z) 1 = p.1 z ∧
                                Sp (Pi.single 2 z) 2 = p.2 z ∧ Sp (Pi.single 3 z) 3 = p.2 z) ∧
              (∀ z ∈ stripHalf,
                let GA (b : ℂ) := Sp ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
                                  Sp ![0, b + 2 * Real.pi, 0, 0] 1
                let GB (c : ℂ) := Sp ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
                                  Sp ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2
                (L4 p).1 (z + 2 * Real.pi) - (L4 p).1 z =
                  (2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (GA z + GA (-z - 2 * Real.pi)) ∧
                (L4 p).2 (z + (Real.sqrt 2 * Real.pi : ℂ)) - (L4 p).2 z =
                  (Real.sqrt 2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (GB z + GB (-z - (Real.sqrt 2 * Real.pi : ℂ))))) ∧
          IsOddOnStrip φA ∧ IsOddOnStrip φB ∧ L4 (φA, φB) = (φA, φB) ∧
          (∀ p, IsOddOnStrip p.1 → IsOddOnStrip p.2 → L4 p = p → p = (φA, φB)) ∧
          (∃ φ0 : HInftyAlpha, (∀ z ∈ stripHalf, φ0 z = z) ∧
            max (weightedDiffNorm φA φ0) (weightedDiffNorm φB φ0) ≤ 34560 * C0 * ε * φ0.weightedNorm) ∧
          IsTSSolution sys S ∧
          (∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φA z ∧ S (Pi.single 1 z) 1 = φA z ∧
                            S (Pi.single 2 z) 2 = φB z ∧ S (Pi.single 3 z) 3 = φB z) ∧
          (∀ ξ ∈ stripD 4, ∀ i : Fin 4,
            S ![ξ 0, ξ 1 + 2 * Real.pi, ξ 2 + Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
              S ξ i = (2 * Real.pi : ℂ) * Complex.cos (φang i ξ) ∧
            S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - Real.sqrt 2 * Real.pi, ξ 3 + Real.sqrt 2 * Real.pi] i -
              S ξ i = (2 * Real.pi : ℂ) * Complex.sin (φang i ξ)) := by
  obtain ⟨B⟩ := exists_psi4BaseData
  obtain ⟨MA, hMA⟩ := gA.bounded
  obtain ⟨MB, hMB⟩ := gB.bounded
  let M : ℝ := max (max MA MB) 1
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hgA : ∀ z ∈ stripOne, ‖gA z‖ ≤ M := fun z hz => (hMA z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgB : ∀ z ∈ stripOne, ‖gB z‖ ≤ M := fun z hz => (hMB z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hε0, hC0, h34560, _, _, _, _, _, _, _⟩ := quasiperiodicity_n4_uniform B M hM
  refine ⟨min (B.δ1 / M) (1 / (34560 * C0OfN4 B M)), C0OfN4 B M, hε0, hC0, h34560, fun ε hε => ?_⟩
  have hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h34560ε : 34560 * C0OfN4 B M * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (34560 * C0OfN4 B M) := hε.2.trans (min_le_right _ _)
    have hden : 0 < 34560 * C0OfN4 B M := by positivity
    have := (le_div_iff₀ hden).mp h1
    linarith
  have h33 : 33 * C0OfN4 B M * ε ≤ 1 / 2 := by
    have : 0 ≤ C0OfN4 B M * ε := mul_nonneg hC0.le hε.1.le
    linarith
  have hEv_maps : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval4_mem_closed B gA gB hgA hgB hε.1.le hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 4, eval4 gA gB ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hLp := L4Of_props B hM gA gB hgA hgB hε.1.le hεM h34560ε
  obtain ⟨φA, φB, hfpA_odd, hfpB_odd, hfp_fix, hfp_uniq, hfp_est⟩ := hLp.2.2
  have hs := lift4Of_spec B hM gA gB hgA hgB hε.1.le hεM h33 (φA, φB)
  have hqp := n4_prop52_qp B hM gA gB hgA hgB hε.1.le hεM h34560ε φA φB hfpA_odd hfpB_odd h33 hfp_fix
  have hL4_pin : ∀ p : HInftyAlpha × HInftyAlpha, IsOddOnStrip p.1 → IsOddOnStrip p.2 →
      ∃ Sp : (Fin 4 → ℂ) → (Fin 4 → ℂ),
        IsTSSolution (mkSys4 B hM.le gA gB hgA hgB hε.1.le hεM) Sp ∧
        (∀ z ∈ stripHalf, Sp (Pi.single 0 z) 0 = p.1 z ∧ Sp (Pi.single 1 z) 1 = p.1 z ∧
                          Sp (Pi.single 2 z) 2 = p.2 z ∧ Sp (Pi.single 3 z) 3 = p.2 z) ∧
        (∀ z ∈ stripHalf,
          let GA (b : ℂ) := Sp ![0, b + 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ), (Real.sqrt 2 * Real.pi : ℂ)] 1 -
                            Sp ![0, b + 2 * Real.pi, 0, 0] 1
          let GB (c : ℂ) := Sp ![0, (2 * Real.pi : ℂ), c + Real.sqrt 2 * Real.pi, (Real.sqrt 2 * Real.pi : ℂ)] 2 -
                            Sp ![0, 0, c + Real.sqrt 2 * Real.pi, 0] 2
          (L4Of B hM gA gB hgA hgB hε.1.le hεM h33 p).1 (z + 2 * Real.pi) -
            (L4Of B hM gA gB hgA hgB hε.1.le hεM h33 p).1 z =
            (2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (GA z + GA (-z - 2 * Real.pi)) ∧
          (L4Of B hM gA gB hgA hgB hε.1.le hεM h33 p).2 (z + (Real.sqrt 2 * Real.pi : ℂ)) -
            (L4Of B hM gA gB hgA hgB hε.1.le hεM h33 p).2 z =
            (Real.sqrt 2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (GB z + GB (-z - (Real.sqrt 2 * Real.pi : ℂ)))) := by
    intro p _ _
    have hls := lift4Of_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGA := G4AOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGB := G4BOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGAs := G4AsymOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    have hGBs := G4BsymOf_spec B hM gA gB hgA hgB hε.1.le hεM h33 p
    refine ⟨lift4Of B hM gA gB hgA hgB hε.1.le hεM h33 p, hls.1, hls.2.1, fun z hz => ⟨?_, ?_⟩⟩
    · have hmzT : -z - 2 * Real.pi ∈ stripHalf := by simpa [stripHalf, abs_neg] using hz
      have hdiff := subPhi0_diffInverseOddHInfty_diff_pin (T := 2 * Real.pi) (by positivity)
        (G4AsymOf B hM gA gB hgA hgB hε.1.le hεM h33 p)
        (fun w hw => by simpa [Complex.ofReal_mul] using hGAs.2.1 w hw) hz
      rw [hGAs.1 z hz, hGA.1 z hz, hGA.1 (-z - 2 * Real.pi) hmzT] at hdiff
      simpa [L4Of, Complex.ofReal_mul] using hdiff
    · have hmzT : -z - (Real.sqrt 2 * Real.pi : ℂ) ∈ stripHalf := by simpa [stripHalf, abs_neg] using hz
      have hdiff := subPhi0_diffInverseOddHInfty_diff_pin (T := Real.sqrt 2 * Real.pi) sqrt2_pi_pos
        (G4BsymOf B hM gA gB hgA hgB hε.1.le hεM h33 p)
        (fun w hw => by simpa [Complex.ofReal_mul] using hGBs.2.1 w hw) hz
      rw [hGBs.1 z hz, hGB.1 z hz, hGB.1 (-z - (Real.sqrt 2 * Real.pi : ℂ)) hmzT] at hdiff
      simpa [L4Of, Complex.ofReal_mul] using hdiff
  refine ⟨mkSys4 B hM.le gA gB hgA hgB hε.1.le hεM, L4Of B hM gA gB hgA hgB hε.1.le hεM h33,
    φA, φB, lift4Of B hM gA gB hgA hgB hε.1.le hεM h33 (φA, φB),
    fun ξ => B.w0NF (eval4 gA gB ε ξ), fun ξ => B.uNF (eval4 gA gB ε ξ),
    fun ξ => B.vNF (eval4 gA gB ε ξ), fun ξ => B.ΛNF (eval4 gA gB ε ξ),
    fun i ξ => B.φNF i (eval4 gA gB ε ξ),
    B.w0_holo.comp (eval4_diff_on gA gB ε) hEv_open,
    B.u_holo.comp (eval4_diff_on gA gB ε) hEv_open,
    B.v_holo.comp (eval4_diff_on gA gB ε) hEv_open,
    B.Λ_holo.comp (eval4_diff_on gA gB ε) hEv_open,
    fun i => (B.φ_holo i).comp (eval4_diff_on gA gB ε) hEv_open,
    fun i ξ hξ => B.φ_close i (eval4 gA gB ε ξ) (hEv_maps ξ hξ),
    fun i j hij ξ hξ hz => by
      have hlo := B.sin_lower i j hij (eval4 gA gB ε ξ) (hEv_maps ξ hξ)
      rw [hz, norm_zero] at hlo; linarith,
    ?_, ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    hLp.1, fun p q _ _ _ _ => (hLp.2.1 p q).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h34560ε])
        (le_trans (weightedDiffNorm_nonneg p.1 q.1) (le_max_left _ _))),
    hL4_pin,
    hfpA_odd, hfpB_odd, hfp_fix, hfp_uniq,
    ⟨phi0HInfty, fun z hz => mkHInftyAlpha_apply hz, hfp_est⟩,
    hs.1, hs.2.1, hqp⟩
  · intro ξ hξ i
    have h2cl : eval4 gA gB ε ξ ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξ hξ j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ (eval4 gA gB ε ξ) h2cl
    have hθ : (if i = 0 then B.φNF 0 (eval4 gA gB ε ξ) - (Real.pi / 2 : ℝ)
        else B.φNF i (eval4 gA gB ε ξ) + (Real.pi / 2 : ℝ)) = B.θNF i (eval4 gA gB ε ξ) := by
      fin_cases i <;> dsimp
      · simp [hφeq.1]
      · simp [hφeq.2.1]
      · simp [hφeq.2.2.1]
      · simp [hφeq.2.2.2]
    dsimp only; rw [hθ]; exact B.crit (eval4 gA gB ε ξ) h2cl i
  · intro ξ; dsimp only
    let ξc : Fin 4 → ℂ := fun j => (ξ j : ℂ)
    have hξc_strip : ξc ∈ stripD 4 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    let R : Fin 4 → ℝ := fun j =>
      if (j : ℕ) < 2 then 1 + ε * (gA (ξ j)).re else 1 + ε * (gB (Real.sqrt 2 * ξ j)).re
    have hRc_eq : eval4 gA gB ε ξc = fun j => (R j : ℂ) := by
      ext j; by_cases hj : (j : ℕ) < 2
      · have hgx : gA (ξ j : ℂ) = ((gA (ξ j : ℂ)).re : ℂ) := Complex.ext (by simp) (by simp [gA.real_on_real (ξ j)])
        dsimp only [eval4, ξc, R]
        rw [ite_eq_left_iff.mpr (fun h => absurd hj h), ite_eq_left_iff.mpr (fun h => absurd hj h), hgx]
        push_cast; rfl
      · have hgx : gB ((Real.sqrt 2 * ξ j : ℝ) : ℂ) = ((gB ((Real.sqrt 2 * ξ j : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa [Complex.ofReal_mul] using gB.real_on_real (Real.sqrt 2 * ξ j))
        dsimp only [eval4, ξc, R]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hj), ite_eq_right_iff.mpr (fun h => absurd h hj),
          show (Real.sqrt 2 : ℂ) * (ξ j : ℂ) = ((Real.sqrt 2 * ξ j : ℝ) : ℂ) by push_cast; rfl, hgx]
        push_cast; rfl
    have hR_bd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := by
      intro j; have h := hEv_maps ξc hξc_strip j; rw [hRc_eq] at h
      have h1 : |R j - 1| ≤ B.δ1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
      linarith [B.hδ1_pos]
    have hre := B.real_eqs R hR_bd
    have h2cl : eval4 gA gB ε ξc ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξc hξc_strip j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ (eval4 gA gB ε ξc) h2cl
    have hθ0 : B.φNF 0 (eval4 gA gB ε ξc) - (Real.pi / 2 : ℝ) = B.θNF 0 (eval4 gA gB ε ξc) := by rw [hφeq.1]; ring
    have hθ1 : B.φNF 1 (eval4 gA gB ε ξc) + (Real.pi / 2 : ℝ) = B.θNF 1 (eval4 gA gB ε ξc) := by rw [hφeq.2.1]; ring
    have hθ2 : B.φNF 2 (eval4 gA gB ε ξc) + (Real.pi / 2 : ℝ) = B.θNF 2 (eval4 gA gB ε ξc) := by rw [hφeq.2.2.1]; ring
    have hθ3 : B.φNF 3 (eval4 gA gB ε ξc) + (Real.pi / 2 : ℝ) = B.θNF 3 (eval4 gA gB ε ξc) := by rw [hφeq.2.2.2]; ring
    rw [hθ0, hθ1, hθ2, hθ3, hRc_eq]
    have hR0 : R 0 = 1 + ε * (gA (ξ 0)).re := by simp [R]
    have hR1 : R 1 = 1 + ε * (gA (ξ 1)).re := by simp [R]
    have hR2 : R 2 = 1 + ε * (gB (Real.sqrt 2 * ξ 2)).re := by simp [R]
    have hR3 : R 3 = 1 + ε * (gB (Real.sqrt 2 * ξ 3)).re := by simp [R]
    rw [← hR0, ← hR1, ← hR2, ← hR3]
    exact ⟨hre.2.2.2.1, hre.2.2.2.2.1, hre.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2.1,
      hre.2.2.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2.2.2⟩

end BKFTorus.Proofs
