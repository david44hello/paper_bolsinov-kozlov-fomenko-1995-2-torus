module

/-
BKFTorus/Proofs/QuasiperiodicityN3.lean — Section 4.2 & Proposition 4.2:
Cubic (n = 3) unfolded (TS_3) system on S_{1/2}^{(3)}, strict 1/2-contraction L on
H^{∞,odd}_{1/10} (4608 C₀ ε₀ ≤ 1), exact global Γ_hex-quasiperiodicity, D_6 symmetries,
and uniform Lipschitz stability in the input profile g.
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

/-! ### 1. Shrunk local `Ψ₃⁻¹` normal-form package (independent of `g` and `ε`) -/

/-- Base normal-form angles `(0, 2π/3, 4π/3)` for `n = 3`. -/
noncomputable def phi0Base3 : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]

/-- Bundled shrunk normal-form inverse `Ψ₃⁻¹` on `closedComplexPolydisk (fun _ => 1) δ1`
together with all `C¹`/Lipschitz bounds, Tsarev hypotheses, reality, and `D_6` symmetries. -/
structure Psi3BaseData where
  δ0 : ℝ
  δ1 : ℝ
  hδ1_pos : 0 < δ1
  hδ1_lt : δ1 < δ0
  h2δ1_lt : 2 * δ1 < δ0
  hδ0_lt : δ0 < 1 / 4
  uNF : (Fin 3 → ℂ) → ℂ
  vNF : (Fin 3 → ℂ) → ℂ
  ΛNF : (Fin 3 → ℂ) → ℂ
  θNF : Fin 3 → (Fin 3 → ℂ) → ℂ
  φNF : Fin 3 → (Fin 3 → ℂ) → ℂ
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
  u_holo : DifferentiableOn ℂ uNF (complexPolydisk (fun _ => 1) δ0)
  v_holo : DifferentiableOn ℂ vNF (complexPolydisk (fun _ => 1) δ0)
  Λ_holo : DifferentiableOn ℂ ΛNF (complexPolydisk (fun _ => 1) δ0)
  θ_holo : ∀ i, DifferentiableOn ℂ (θNF i) (complexPolydisk (fun _ => 1) δ0)
  φ_holo : ∀ i, DifferentiableOn ℂ (φNF i) (complexPolydisk (fun _ => 1) δ0)
  base_vals : uNF (fun _ => 1) = 0 ∧ vNF (fun _ => 1) = 0 ∧ ΛNF (fun _ => 1) = 1
  θ_base : θNF 0 (fun _ => 1) = (Real.pi / 2 : ℝ) ∧
           θNF 1 (fun _ => 1) = (Real.pi / 6 : ℝ) ∧
           θNF 2 (fun _ => 1) = (5 * Real.pi / 6 : ℝ)
  crit : ∀ R ∈ closedComplexPolydisk (fun _ => 1) (2 * δ1), ∀ i : Fin 3,
    deriv (g3Profile (uNF R) (vNF R)) (θNF i R) = 0
  real_eqs : ∀ R : Fin 3 → ℝ, (∀ j, |R j - 1| ≤ 2 * δ1) →
    let rc : Fin 3 → ℂ := fun j => (R j : ℂ)
    (uNF rc).im = 0 ∧ (vNF rc).im = 0 ∧ (ΛNF rc).im = 0 ∧ 1 / 2 < (ΛNF rc).re ∧
    (∀ i : Fin 3, (θNF i rc).im = 0 ∧ (φNF i rc).im = 0) ∧
    ((ΛNF rc).re) ^ (3 / 2 : ℝ) * (g3Profile (uNF rc) (vNF rc) (θNF 0 rc)).re = R 0 ∧
    -((ΛNF rc).re) ^ (3 / 2 : ℝ) * (g3Profile (uNF rc) (vNF rc) (θNF 1 rc)).re = R 1 ∧
    -((ΛNF rc).re) ^ (3 / 2 : ℝ) * (g3Profile (uNF rc) (vNF rc) (θNF 2 rc)).re = R 2
  φ_eq_θ : ∀ R ∈ closedComplexPolydisk (fun _ => 1) (2 * δ1),
    φNF 0 R = θNF 0 R - (Real.pi / 2 : ℝ) ∧
    φNF 1 R = θNF 1 R + (Real.pi / 2 : ℝ) ∧
    φNF 2 R = θNF 2 R + (Real.pi / 2 : ℝ)
  Λ_quad : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖ΛNF R - (1 + (2 / 9 : ℂ) * ((R 0 - 1) + (R 1 - 1) + (R 2 - 1)))‖ ≤
      Cquad * (‖R 0 - 1‖ + ‖R 1 - 1‖ + ‖R 2 - 1‖) ^ 2
  φ_close : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖φNF i R - (phi0Base3 i : ℂ)‖ < Real.pi / 12
  sin_lower : ∀ i j, i ≠ j → ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    (1 / 2 : ℝ) ≤ ‖Complex.sin (φNF j R - φNF i R)‖
  cos_upper : ∀ i j, i ≠ j → ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖Complex.cos (φNF j R - φNF i R)‖ ≤ 2
  sin_θ_ne : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk (fun _ => 1) (2 * δ1),
    Complex.sin (θNF j R - θNF i R) ≠ 0
  Λ_real_der_ne : ∀ i : Fin 3, ∀ R ∈ realPolydisk (fun _ => 1) (2 * δ1),
    fderiv ℝ (fun X : Fin 3 → ℝ => (ΛNF (fun j => (X j : ℂ))).re) R (Pi.single i 1) ≠ 0
  g3_second_deriv_ne : ∀ i : Fin 3, ∀ R ∈ realPolydisk (fun _ => 1) (2 * δ1),
    let rc : Fin 3 → ℂ := fun j => (R j : ℂ)
    let gR : ℝ → ℝ := tsarevNormalG 3 Complex.I ⟨(vNF rc).re, -(uNF rc).re⟩ 0
    deriv (deriv gR) (θNF i rc).re ≠ 0
  Λ_S3 : ∀ σ : Equiv.Perm (Fin 3), ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ΛNF (R ∘ σ) = ΛNF R
  φ_D6 : ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    φNF 0 ![R 0, R 2, R 1] = -φNF 0 R ∧
    φNF 1 R = φNF 0 ![R 1, R 2, R 0] + (2 * Real.pi / 3 : ℝ) ∧
    φNF 2 R = φNF 0 ![R 2, R 0, R 1] + (4 * Real.pi / 3 : ℝ)
  φ_conj : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    starRingEnd ℂ (φNF i (fun j => starRingEnd ℂ (R j))) = φNF i R
  φ_der_bound : ∀ i j : Fin 3, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖fderiv ℂ (φNF i) R (Pi.single j 1)‖ ≤ Mφ_der
  φ_lip : ∀ i : Fin 3, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1, ‖φNF i R₁ - φNF i R₂‖ ≤ Kφ * ‖R₁ - R₂‖
  φ_der_lip : ∀ i j : Fin 3, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ‖fderiv ℂ (φNF i) R₁ (Pi.single j 1) - fderiv ℂ (φNF i) R₂ (Pi.single j 1)‖ ≤ Kφ_der * ‖R₁ - R₂‖
  Λ_lip : ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1,
    ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1, ‖ΛNF R₁ - ΛNF R₂‖ ≤ KΛ * ‖R₁ - R₂‖

private lemma tsarevNormalG_eq_g3Profile_re (u v t : ℝ) :
    tsarevNormalG 3 Complex.I ⟨v, -u⟩ 0 t = (g3Profile (u : ℂ) (v : ℂ) (t : ℂ)).re := by
  unfold tsarevNormalG tsarevNormalF g3Profile
  have hpow3 : (⟨Real.cos t, Real.sin t⟩ : ℂ) ^ 3 = ⟨Real.cos (3 * t), Real.sin (3 * t)⟩ := by
    have h1 : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
    rw [h1, ← Complex.exp_nat_mul,
      show (3 : ℕ) * ((t : ℂ) * Complex.I) = ((3 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring
  rw [hpow3]
  have hcos : Complex.cos (t : ℂ) = (Real.cos t : ℂ) := (Complex.ofReal_cos t).symm
  have hsin : Complex.sin (t : ℂ) = (Real.sin t : ℂ) := (Complex.ofReal_sin t).symm
  have hsin3 : Complex.sin (3 * (t : ℂ)) = (Real.sin (3 * t) : ℂ) := by
    rw [show (3 : ℂ) * (t : ℂ) = ((3 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  rw [hcos, hsin, hsin3]
  have hc2 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero,
    hc2, show ¬(4 ≤ 3) by decide, ↓reduceIte]
  ring

private lemma deriv_g3_real (u v t : ℝ) :
    HasDerivAt (fun x : ℝ => tsarevNormalG 3 Complex.I ⟨v, -u⟩ 0 x)
      (-v * Real.sin t + u * Real.cos t - 3 * Real.cos (3 * t)) t := by
  have heq : (fun x : ℝ => tsarevNormalG 3 Complex.I ⟨v, -u⟩ 0 x) =
      (fun x : ℝ => v * Real.cos x + u * Real.sin x - Real.sin (3 * x)) := by
    funext x
    rw [tsarevNormalG_eq_g3Profile_re]
    unfold g3Profile
    rw [show (3 : ℂ) * (x : ℂ) = ((3 * x : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ => v * Real.cos x) (v * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul v
  have h2 : HasDerivAt (fun x : ℝ => u * Real.sin x) (u * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul u
  have h3 : HasDerivAt (fun x : ℝ => Real.sin (3 * x)) (Real.cos (3 * t) * 3) t := by
    have ha : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    exact (Real.hasDerivAt_sin (3 * t)).comp t ha
  convert (h1.add h2).sub h3 using 1; ring

private lemma deriv_g3Profile_complex (u v θ : ℂ) :
    deriv (g3Profile u v) θ = -v * Complex.sin θ + u * Complex.cos θ - 3 * Complex.cos (3 * θ) := by
  have h1 : HasDerivAt (fun w : ℂ => v * Complex.cos w) (v * (-Complex.sin θ)) θ :=
    (Complex.hasDerivAt_cos θ).const_mul v
  have h2 : HasDerivAt (fun w : ℂ => u * Complex.sin w) (u * Complex.cos θ) θ :=
    (Complex.hasDerivAt_sin θ).const_mul u
  have h3 : HasDerivAt (fun w : ℂ => Complex.sin (3 * w)) (Complex.cos (3 * θ) * 3) θ := by
    have ha : HasDerivAt (fun w : ℂ => 3 * w) 3 θ := by simpa using (hasDerivAt_id θ).const_mul (3 : ℂ)
    exact (Complex.hasDerivAt_sin (3 * θ)).comp θ ha
  have h : HasDerivAt (g3Profile u v) (v * (-Complex.sin θ) + u * Complex.cos θ - Complex.cos (3 * θ) * 3) θ :=
    (h1.add h2).sub h3
  rw [h.deriv]; ring

private lemma deriv2_g3_real (u v t : ℝ) :
    deriv (deriv (fun x : ℝ => tsarevNormalG 3 Complex.I ⟨v, -u⟩ 0 x)) t =
      -v * Real.cos t - u * Real.sin t + 9 * Real.sin (3 * t) := by
  have hd1 : deriv (fun x : ℝ => tsarevNormalG 3 Complex.I ⟨v, -u⟩ 0 x) =
      (fun x : ℝ => -v * Real.sin x + u * Real.cos x - 3 * Real.cos (3 * x)) :=
    funext (fun x => (deriv_g3_real u v x).deriv)
  rw [hd1]
  have h1 : HasDerivAt (fun x : ℝ => -v * Real.sin x) (-v * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul (-v)
  have h2 : HasDerivAt (fun x : ℝ => u * Real.cos x) (u * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul u
  have h3 : HasDerivAt (fun x : ℝ => 3 * Real.cos (3 * x)) (3 * (-Real.sin (3 * t) * 3)) t := by
    have ha : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    exact ((Real.hasDerivAt_cos (3 * t)).comp t ha).const_mul (3 : ℝ)
  have h : HasDerivAt (fun x : ℝ => -v * Real.sin x + u * Real.cos x - 3 * Real.cos (3 * x))
      (-v * Real.cos t + u * (-Real.sin t) - 3 * (-Real.sin (3 * t) * 3)) t :=
    (h1.add h2).sub h3
  rw [h.deriv]; ring

/-- Existence of the shrunk `Ψ₃⁻¹` normal-form package `Psi3BaseData`. -/
lemma exists_psi3BaseData : Nonempty Psi3BaseData := by
  obtain ⟨δ0, ⟨hδ0_pos, hδ0_lt⟩, uInv, vInv, ΛInv, θInv, φInv,
    _hdet, hJ3, hbase, hθbase, hcrit, hreal, hφeq,
    hu_holo, hv_holo, hΛ_holo, hθφ_holo, ⟨Cquad, hCquad⟩,
    hsin_lo, hΛ_S3, hφ_D6⟩ := lemma_4_1_psi3_inversion_proved
  have hQopen : IsOpen (complexPolydisk (fun _ : Fin 3 => (1 : ℝ)) δ0) :=
    isOpen_complexPolydisk _ _
  have h1_mem : (fun _ : Fin 3 => (1 : ℂ)) ∈ complexPolydisk (fun _ : Fin 3 => (1 : ℝ)) δ0 := by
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
  have hφ_base : ∀ i : Fin 3, φInv i (fun _ => 1) = (phi0Base3 i : ℂ) := by
    have h1_QC : (fun _ : Fin 3 => (1 : ℂ)) ∈ {R : Fin 3 → ℂ | ∀ j, ‖R j - 1‖ ≤ δ0} :=
      fun _ => by simp [hδ0_pos.le]
    have hφ1 := hφeq (fun _ => 1) h1_QC
    intro i; fin_cases i <;> dsimp
    · rw [hφ1.1, hθbase.1]; simp [phi0Base3]
    · rw [hφ1.2.1, hθbase.2.1]; simp [phi0Base3]; ring
    · rw [hφ1.2.2, hθbase.2.2]; simp [phi0Base3]; ring
  have hΛ_der_base : ∀ i : Fin 3, fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1) = (2 / 9 : ℂ) := by
    intro i
    have hJ := hJ3 (Pi.single i 1)
    let w0 := fderiv ℂ (fun R => ![uInv R, vInv R, ΛInv R]) (fun _ => 1) (Pi.single i 1)
    have hΛw : w0 2 = fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1) := by
      have hproj : HasFDerivAt (fun v : Fin 3 → ℂ => v 2) (ContinuousLinearMap.proj (R := ℂ) 2)
          (![uInv (fun _ => 1), vInv (fun _ => 1), ΛInv (fun _ => 1)]) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).hasFDerivAt
      have hvec : DifferentiableAt ℂ (fun R => ![uInv R, vInv R, ΛInv R]) (fun _ => 1) := by
        rw [differentiableAt_pi]
        intro j; fin_cases j
        · exact hu_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hv_holo.differentiableAt (hQopen.mem_nhds h1_mem)
        · exact hΛ_holo.differentiableAt (hQopen.mem_nhds h1_mem)
      have hcomp := (hproj.comp (fun _ => 1) hvec.hasFDerivAt).fderiv
      have heq : ((fun v : Fin 3 → ℂ => v 2) ∘ fun R => ![uInv R, vInv R, ΛInv R]) = ΛInv := by
        funext R; simp
      rw [heq] at hcomp
      exact (congrArg (fun L => L (Pi.single i 1)) hcomp).symm
    have h0 := congrFun hJ 0
    have h1 := congrFun hJ 1
    have h2 := congrFun hJ 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map] at h0 h1 h2
    have hsum : (Pi.single i (1 : ℂ) : Fin 3 → ℂ) 0 + (Pi.single i (1 : ℂ) : Fin 3 → ℂ) 1 +
        (Pi.single i (1 : ℂ) : Fin 3 → ℂ) 2 = 1 := by
      fin_cases i <;> simp
    have hadd : (9 / 2 : ℂ) * w0 2 = 1 := by
      have hlin := congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2
      rw [hsum] at hlin
      dsimp only [w0]
      linear_combination hlin
    rw [← hΛw]
    linear_combination (2 / 9 : ℂ) * hadd
  have hcond_open : ∀ᶠ R in nhds (fun _ : Fin 3 => (1 : ℂ)),
      (∀ i : Fin 3, ‖φInv i R - (phi0Base3 i : ℂ)‖ < Real.pi / 12) ∧
      (∀ i j : Fin 3, i ≠ j → ‖Complex.cos (φInv j R - φInv i R)‖ ≤ 2) ∧
      (∀ i : Fin 3, (1 / 9 : ℝ) < (fderiv ℂ ΛInv R (Pi.single i 1)).re) ∧
      (∀ i : Fin 3,
        1 < |-(vInv R).re * Real.cos (θInv i R).re - (uInv R).re * Real.sin (θInv i R).re +
          9 * Real.sin (3 * (θInv i R).re)|) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · rw [Filter.eventually_all]
      intro i
      have h : ContinuousAt (fun R => ‖φInv i R - (phi0Base3 i : ℂ)‖) (fun _ => 1) :=
        ((hφ_cont i).sub continuousAt_const).norm
      have h0 : ‖φInv i (fun _ => 1) - (phi0Base3 i : ℂ)‖ < Real.pi / 12 := by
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
    · rw [Filter.eventually_all]
      intro i
      have h := Complex.continuous_re.continuousAt.comp
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).continuous.continuousAt.comp hΛ_fd_cont)
      have h0 : (1 / 9 : ℝ) < (fderiv ℂ ΛInv (fun _ => 1) (Pi.single i 1)).re := by
        rw [hΛ_der_base i]; norm_num
      exact h.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
    · rw [Filter.eventually_all]
      intro i
      let expr : (Fin 3 → ℂ) → ℝ := fun R =>
        |-(vInv R).re * Real.cos (θInv i R).re - (uInv R).re * Real.sin (θInv i R).re +
          9 * Real.sin (3 * (θInv i R).re)|
      have hcont_e : ContinuousAt expr (fun _ => 1) := by
        have hv' := Complex.continuous_re.continuousAt.comp hv_cont
        have hu' := Complex.continuous_re.continuousAt.comp hu_cont
        have hθ' := Complex.continuous_re.continuousAt.comp (hθ_cont i)
        exact (((hv'.neg.mul (Real.continuous_cos.continuousAt.comp hθ')).sub
          (hu'.mul (Real.continuous_sin.continuousAt.comp hθ'))).add
          (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hθ')))).abs
      have h0 : 1 < expr (fun _ => 1) := by
        dsimp only [expr]
        rw [hbase.1, hbase.2.1]
        simp only [Complex.zero_re, neg_zero, zero_mul, sub_zero, zero_add]
        fin_cases i <;> dsimp
        · rw [hθbase.1]; simp only [Complex.ofReal_re]
          rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
          norm_num
        · rw [hθbase.2.1]; simp only [Complex.ofReal_re]
          rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          norm_num
        · rw [hθbase.2.2]; simp only [Complex.ofReal_re]
          rw [show 3 * (5 * Real.pi / 6) = Real.pi / 2 + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_pi_div_two]
          norm_num
      exact hcont_e.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hcond_open
  obtain ⟨ρ, hρ_pos, hρ⟩ := hcond_open
  let δ1 : ℝ := min (δ0 / 4) (ρ / 4)
  have hδ1_pos : 0 < δ1 := lt_min (by linarith) (by linarith)
  have h2δ1_lt : 2 * δ1 < δ0 := by
    have : δ1 ≤ δ0 / 4 := min_le_left _ _
    linarith
  have hδ1_lt : δ1 < δ0 := by linarith
  have h2δ1_lt_ρ : 2 * δ1 < ρ := by
    have : δ1 ≤ ρ / 4 := min_le_right _ _
    linarith
  have hsub_ρ : ∀ R ∈ complexPolydisk (fun _ : Fin 3 => (1 : ℝ)) (2 * δ1),
      dist R (fun _ => 1) < ρ := by
    intro R hR
    rw [dist_eq_norm, pi_norm_lt_iff hρ_pos]
    intro j
    exact (hR j).trans h2δ1_lt_ρ
  have hclosed_in_2δ1 : closedComplexPolydisk (fun _ : Fin 3 => (1 : ℝ)) δ1 ⊆
      complexPolydisk (fun _ : Fin 3 => (1 : ℝ)) (2 * δ1) :=
    closedComplexPolydisk_subset_open (by linarith)
  have h2closed_in_QC : ∀ R ∈ closedComplexPolydisk (fun _ : Fin 3 => (1 : ℝ)) (2 * δ1),
      ∀ j, ‖R j - 1‖ ≤ δ0 := fun R hR j => (hR j).trans h2δ1_lt.le
  have hclosed_in_QC : ∀ R ∈ closedComplexPolydisk (fun _ : Fin 3 => (1 : ℝ)) δ1,
      ∀ j, ‖R j - 1‖ ≤ δ0 := fun R hR j => (hR j).trans hδ1_lt.le
  obtain ⟨_, KΛ, _, _, _, hKΛ_nn, _, _, _, hΛ_lip, _, _⟩ :=
    polydisk_holo_bounds_and_lipschitz hδ1_pos hδ1_lt hΛ_holo
  have hφ_bds : ∀ i : Fin 3, ∃ Kφ M1 K1 : ℝ, 0 ≤ Kφ ∧ 0 ≤ M1 ∧ 0 ≤ K1 ∧
      (∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖φInv i R₁ - φInv i R₂‖ ≤ Kφ * ‖R₁ - R₂‖) ∧
      (∀ j : Fin 3, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖fderiv ℂ (φInv i) R (Pi.single j 1)‖ ≤ M1) ∧
      (∀ j : Fin 3, ∀ R₁ ∈ closedComplexPolydisk (fun _ => 1) δ1, ∀ R₂ ∈ closedComplexPolydisk (fun _ => 1) δ1,
        ‖fderiv ℂ (φInv i) R₁ (Pi.single j 1) - fderiv ℂ (φInv i) R₂ (Pi.single j 1)‖ ≤ K1 * ‖R₁ - R₂‖) := by
    intro i
    obtain ⟨_, K, M1, K1, _, hK, hM1, hK1, _, hlip, hder, hdlip⟩ :=
      polydisk_holo_bounds_and_lipschitz hδ1_pos hδ1_lt (hθφ_holo i).2
    exact ⟨K, M1, K1, hK, hM1, hK1, hlip, hder, hdlip⟩
  choose Kφ_f M1_f K1_f hKφ_f hM1_f hK1_f hφ_lip_f hφ_der_f hφ_dlip_f using hφ_bds
  let Kφ : ℝ := max (Kφ_f 0) (max (Kφ_f 1) (Kφ_f 2))
  let Mφ_der : ℝ := max (M1_f 0) (max (M1_f 1) (M1_f 2))
  let Kφ_der : ℝ := max (K1_f 0) (max (K1_f 1) (K1_f 2))
  have hKφ_le : ∀ i, Kφ_f i ≤ Kφ := fun i => by fin_cases i <;> simp [Kφ]
  have hM1_le : ∀ i, M1_f i ≤ Mφ_der := fun i => by fin_cases i <;> simp [Mφ_der]
  have hK1_le : ∀ i, K1_f i ≤ Kφ_der := fun i => by fin_cases i <;> simp [Kφ_der]
  have hφ_conj : ∀ i, ∀ R ∈ closedComplexPolydisk (fun _ => 1) δ1,
      starRingEnd ℂ (φInv i (fun j => starRingEnd ℂ (R j))) = φInv i R := by
    intro i R hR
    refine holo_conj_of_real_on_polydisk hδ0_pos (hθφ_holo i).2 ?_ R
      (closedComplexPolydisk_subset_open hδ1_lt hR)
    intro X hX
    exact ((hreal X (fun j => (hX j).le)).2.2.2.2.1 i).2
  have hΛ_an_re := analyticOnNhd_re_of_holo_realPolydisk hδ0_pos hΛ_holo
    (fun X hX => (hreal X (fun j => (hX j).le)).2.2.1)
  refine ⟨{
    δ0 := δ0
    δ1 := δ1
    hδ1_pos := hδ1_pos
    hδ1_lt := hδ1_lt
    h2δ1_lt := h2δ1_lt
    hδ0_lt := hδ0_lt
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
        · rw [hφR.1, hφR.2.1, show θInv 1 R + (Real.pi / 2 : ℝ) - (θInv 0 R - (Real.pi / 2 : ℝ)) =
            (θInv 1 R - θInv 0 R) + Real.pi by push_cast; ring, Complex.sin_add_pi, norm_neg]
        · rw [hφR.1, hφR.2.2, show θInv 2 R + (Real.pi / 2 : ℝ) - (θInv 0 R - (Real.pi / 2 : ℝ)) =
            (θInv 2 R - θInv 0 R) + Real.pi by push_cast; ring, Complex.sin_add_pi, norm_neg]
        · rw [hφR.1, hφR.2.1, show θInv 0 R - (Real.pi / 2 : ℝ) - (θInv 1 R + (Real.pi / 2 : ℝ)) =
            (θInv 0 R - θInv 1 R) - Real.pi by push_cast; ring, Complex.sin_sub_pi, norm_neg]
        · exact absurd rfl hij
        · rw [hφR.2.1, hφR.2.2, show θInv 2 R + (Real.pi / 2 : ℝ) - (θInv 1 R + (Real.pi / 2 : ℝ)) =
            θInv 2 R - θInv 1 R by ring]
        · rw [hφR.1, hφR.2.2, show θInv 0 R - (Real.pi / 2 : ℝ) - (θInv 2 R + (Real.pi / 2 : ℝ)) =
            (θInv 0 R - θInv 2 R) - Real.pi by push_cast; ring, Complex.sin_sub_pi, norm_neg]
        · rw [hφR.2.1, hφR.2.2, show θInv 1 R + (Real.pi / 2 : ℝ) - (θInv 2 R + (Real.pi / 2 : ℝ)) =
            θInv 1 R - θInv 2 R by ring]
        · exact absurd rfl hij
      intro hzero
      rw [hzero, norm_zero] at hdiff_sin
      linarith
    Λ_real_der_ne := by
      intro i R hR
      have hR0 : R ∈ realPolydisk (fun _ => 1) δ0 := fun j => (hR j).trans h2δ1_lt
      rw [hΛ_an_re.2 R hR0 i]
      have hRc : (fun j => (R j : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * δ1) := by
        intro j
        show ‖(R j : ℂ) - ((1 : ℝ) : ℂ)‖ < 2 * δ1
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hR j
      have hpos := (hρ (hsub_ρ _ hRc)).2.2.1 i
      linarith
    g3_second_deriv_ne := by
      intro i R hR
      dsimp only
      rw [deriv2_g3_real]
      have hRc : (fun j => (R j : ℂ)) ∈ complexPolydisk (fun _ => 1) (2 * δ1) := by
        intro j
        show ‖(R j : ℂ) - ((1 : ℝ) : ℂ)‖ < 2 * δ1
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hR j
      have hgt := (hρ (hsub_ρ _ hRc)).2.2.2 i
      intro hz
      rw [hz, abs_zero] at hgt
      linarith
    Λ_S3 := fun σ R hR => hΛ_S3 σ R (hclosed_in_QC R hR)
    φ_D6 := fun R hR => hφ_D6 R (hclosed_in_QC R hR)
    φ_conj := hφ_conj
    φ_der_bound := fun i j R hR => (hφ_der_f i j R hR).trans (hM1_le i)
    φ_lip := fun i R₁ h1 R₂ h2 =>
      (hφ_lip_f i R₁ h1 R₂ h2).trans (mul_le_mul_of_nonneg_right (hKφ_le i) (norm_nonneg _))
    φ_der_lip := fun i j R₁ h1 R₂ h2 =>
      (hφ_dlip_f i j R₁ h1 R₂ h2).trans (mul_le_mul_of_nonneg_right (hK1_le i) (norm_nonneg _))
    Λ_lip := hΛ_lip
  }⟩

/-! ### 2. Unfolded `(TS_3)` system `mkSys3` and its symmetries + stability in `g` -/

/-- Uniform `(TS_3)` constant `C0` depending ONLY on `Psi3BaseData` and profile bound `M`. -/
noncomputable def C0OfN3 (B : Psi3BaseData) (M : ℝ) : ℝ :=
  8 * B.Mφ_der * M + 1

lemma C0OfN3_pos (B : Psi3BaseData) {M : ℝ} (hM : 0 ≤ M) : 0 < C0OfN3 B M := by
  unfold C0OfN3; have := B.hMφ_der_nonneg; positivity

/-- Unfolded Riemann-invariant map `ξ ↦ (1 + ε g(ξ_0), 1 + ε g(ξ_1), 1 + ε g(ξ_2))`. -/
def eval3 (g : AdmissibleProfile) (ε : ℝ) (ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => 1 + (ε : ℂ) * g (ξ j)

lemma eval3_mem_closed (B : Psi3BaseData) {M : ℝ} (g : AdmissibleProfile)
    (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1)
    {ξ : Fin 3 → ℂ} (hξ : ξ ∈ stripD 3) :
    eval3 g ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
  intro j
  have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num : (1 / 2 : ℝ) < 1)
  simp only [eval3, Complex.ofReal_one, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left (hgM _ hj1) hε).trans hεM

lemma eval3_diff_on (g : AdmissibleProfile) (ε : ℝ) :
    DifferentiableOn ℂ (eval3 g ε) (stripD 3) := by
  intro ξ hξ
  rw [differentiableWithinAt_pi]
  intro j
  have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num : (1 / 2 : ℝ) < 1)
  have hg_at : DifferentiableAt ℂ g (ξ j) := g.holo.differentiableAt (isOpen_stripOne.mem_nhds hj1)
  have hproj : DifferentiableAt ℂ (fun η : Fin 3 → ℂ => η j) ξ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).differentiableAt
  exact ((differentiableAt_const (1 : ℂ)).add
    ((differentiableAt_const (ε : ℂ)).mul (hg_at.comp ξ hproj))).differentiableWithinAt

lemma fderiv_comp_eval3 {f : (Fin 3 → ℂ) → ℂ} {δ0 : ℝ}
    (hf : DifferentiableOn ℂ f (complexPolydisk (fun _ => 1) δ0))
    (g : AdmissibleProfile) (ε : ℝ) {ξ : Fin 3 → ℂ} (hξ : ξ ∈ stripD 3)
    (hmaps : eval3 g ε ξ ∈ complexPolydisk (fun _ => 1) δ0) (j : Fin 3) :
    fderiv ℂ (fun η => f (eval3 g ε η)) ξ (Pi.single j 1) =
      fderiv ℂ f (eval3 g ε ξ) (Pi.single j 1) * ((ε : ℂ) * deriv g (ξ j)) := by
  have hQopen : IsOpen (complexPolydisk (fun _ : Fin 3 => (1 : ℝ)) δ0) :=
    isOpen_complexPolydisk _ _
  have hf_at : DifferentiableAt ℂ f (eval3 g ε ξ) := hf.differentiableAt (hQopen.mem_nhds hmaps)
  have hEv_fderiv : HasFDerivAt (eval3 g ε)
      (ContinuousLinearMap.pi fun m =>
        ((ε : ℂ) * deriv g (ξ m)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m) ξ := by
    rw [hasFDerivAt_pi]
    intro m
    have hm1 : ξ m ∈ stripOne := lt_trans (hξ m) (by norm_num : (1 / 2 : ℝ) < 1)
    have hg_at : HasDerivAt g (deriv g (ξ m)) (ξ m) :=
      (g.holo.differentiableAt (isOpen_stripOne.mem_nhds hm1)).hasDerivAt
    have hproj : HasFDerivAt (fun η : Fin 3 → ℂ => η m)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m).hasFDerivAt
    have h1 : HasFDerivAt (fun η : Fin 3 → ℂ => g (η m))
        (deriv g (ξ m) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m) ξ := by
      have hc : HasFDerivAt (fun η : Fin 3 → ℂ => g (η m))
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g (ξ m))).comp
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m)) ξ :=
        hg_at.hasFDerivAt.comp ξ hproj
      convert hc using 1
      ext v; simp [mul_comm]
    have h2 := h1.const_mul (ε : ℂ)
    have h3 := h2.const_add (1 : ℂ)
    convert h3 using 1
    · funext x; rfl
    · rw [mul_smul]
  have hcomp := (hf_at.hasFDerivAt.comp ξ hEv_fderiv).fderiv
  have hval := congrArg (fun L => L (Pi.single j 1)) hcomp
  rw [show fderiv ℂ (fun η => f (eval3 g ε η)) ξ (Pi.single j 1) =
    (fderiv ℂ f (eval3 g ε ξ) ∘L ContinuousLinearMap.pi fun m =>
      ((ε : ℂ) * deriv g (ξ m)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m)
    (Pi.single j 1) from hval]
  have hvec : (ContinuousLinearMap.pi fun m =>
      ((ε : ℂ) * deriv g (ξ m)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m)
      (Pi.single j 1) = ((ε : ℂ) * deriv g (ξ j)) • (Pi.single j (1 : ℂ) : Fin 3 → ℂ) := by
    ext m; by_cases hm : m = j <;> simp [hm]
  simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul]
  ring

/-- Build the `CompatibleTS 3 (C0OfN3 B M) ε` system for any admissible profile `g` bounded by `M`. -/
noncomputable def mkSys3 (B : Psi3BaseData) {M : ℝ} (hM : 0 ≤ M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    CompatibleTS 3 (C0OfN3 B M) ε where
  Γcoef := fun i j ξ =>
    fderiv ℂ (fun η => B.φNF i (eval3 g ε η)) ξ (Pi.single j 1) /
      Complex.sin (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ))
  cCoef := fun i j ξ =>
    Complex.cos (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ))
  holo_Γ := by
    intro i j hij
    let φ : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m ξ => B.φNF m (eval3 g ε ξ)
    have hUopen : IsOpen (stripD 3) := by
      have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ξ hξ => eval3_mem_closed B g hgM hε hεM hξ
    have hEv_open : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
      fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
    have hφ_holo : ∀ m, DifferentiableOn ℂ (φ m) (stripD 3) := fun m =>
      (B.φ_holo m).comp (eval3_diff_on g ε) hEv_open
    have hAn : AnalyticOnNhd ℂ (φ i) (stripD 3) :=
      analyticOnNhd_of_differentiableOn_fin hUopen (hφ_holo i)
    have hcd1 : ContDiffOn ℂ 1 (fderiv ℂ (φ i)) (stripD 3) :=
      (hAn.contDiffOn hUopen.uniqueDiffOn : ContDiffOn ℂ 2 (φ i) (stripD 3)).fderiv_of_isOpen
        hUopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hnum : DifferentiableOn ℂ (fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1)) (stripD 3) := by
      intro ξ hξ
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin 3 → ℂ)).differentiableAt.comp ξ
        ((hcd1.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds hξ))).differentiableWithinAt
    have hden : DifferentiableOn ℂ (fun ξ => Complex.sin (φ j ξ - φ i ξ)) (stripD 3) :=
      Complex.differentiable_sin.comp_differentiableOn ((hφ_holo j).sub (hφ_holo i))
    have hdiv_eq : (fun ξ => fderiv ℂ (fun η => B.φNF i (eval3 g ε η)) ξ (Pi.single j 1) /
        Complex.sin (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ))) =
        fun ξ => fderiv ℂ (φ i) ξ (Pi.single j 1) * (Complex.sin (φ j ξ - φ i ξ))⁻¹ := by
      funext ξ; exact div_eq_mul_inv _ _
    rw [hdiv_eq]
    refine hnum.mul (hden.inv (fun ξ hξ hzero => ?_))
    have hlo := B.sin_lower i j hij (eval3 g ε ξ) (hEv_maps ξ hξ)
    rw [show B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ) = φ j ξ - φ i ξ from rfl,
      hzero, norm_zero] at hlo
    linarith
  holo_c := by
    intro i j _
    have hEv_open : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
      fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (eval3_mem_closed B g hgM hε hεM hξ)
    have hφ_holo : ∀ m, DifferentiableOn ℂ (fun ξ => B.φNF m (eval3 g ε ξ)) (stripD 3) := fun m =>
      (B.φ_holo m).comp (eval3_diff_on g ε) hEv_open
    exact Complex.differentiable_cos.comp_differentiableOn ((hφ_holo j).sub (hφ_holo i))
  bound_Γ := by
    intro i j hij ξ hξ
    have hEv_maps := eval3_mem_closed B g hgM hε hεM hξ
    have hEv_open := closedComplexPolydisk_subset_open B.hδ1_lt hEv_maps
    have hsc := admissible_scaled_bounds g hM hgM (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have hfd := fderiv_comp_eval3 (B.φ_holo i) g ε hξ hEv_open j
    have hnum : ‖fderiv ℂ (fun η => B.φNF i (eval3 g ε η)) ξ (Pi.single j 1)‖ ≤ B.Mφ_der * (4 * M * ε) := by
      rw [hfd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
      have h1 := B.φ_der_bound i j (eval3 g ε ξ) hEv_maps
      have h2 : ‖deriv g (ξ j)‖ ≤ 4 * M := by
        have h2' := hsc.2.2.2 (ξ j) (hξ j)
        have heq : (fun w : ℂ => g ((1 : ℝ) * w)) = g := by funext w; simp
        simp only [Complex.ofReal_one, one_mul] at h2'
        linarith
      have hM1 := B.hMφ_der_nonneg
      calc ‖fderiv ℂ (B.φNF i) (eval3 g ε ξ) (Pi.single j 1)‖ * (ε * ‖deriv g (ξ j)‖)
          ≤ B.Mφ_der * (ε * (4 * M)) := by gcongr
        _ = B.Mφ_der * (4 * M * ε) := by ring
    have hden : (1 / 2 : ℝ) ≤ ‖Complex.sin (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ))‖ :=
      B.sin_lower i j hij (eval3 g ε ξ) hEv_maps
    rw [norm_div]
    have hM1 := B.hMφ_der_nonneg
    calc ‖fderiv ℂ (fun η => B.φNF i (eval3 g ε η)) ξ (Pi.single j 1)‖ /
          ‖Complex.sin (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ))‖
        ≤ (B.Mφ_der * (4 * M * ε)) / (1 / 2 : ℝ) := by gcongr
      _ = (8 * B.Mφ_der * M) * ε := by ring
      _ ≤ (8 * B.Mφ_der * M + 1) * ε := by nlinarith
  bound_c := fun i j hij ξ hξ => B.cos_upper i j hij (eval3 g ε ξ) (eval3_mem_closed B g hgM hε hεM hξ)
  compat_offdiag := by
    intro i j k hij hik hjk ξ hξ
    let φ : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m η => B.φNF m (eval3 g ε η)
    let Γcoef : Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ := fun a b η =>
      fderiv ℂ (φ a) η (Pi.single b 1) / Complex.sin (φ b η - φ a η)
    let cCoef : Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ := fun a b η =>
      Complex.cos (φ b η - φ a η)
    have hUopen : IsOpen (stripD 3) := by
      have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ζ hζ => eval3_mem_closed B g hgM hε hεM hζ
    let R0 : Fin 3 → ℝ := fun _ => 1
    let δ : ℝ := 2 * B.δ1
    have hδ_pos : 0 < δ := by have := B.hδ1_pos; positivity
    have hδ_sub : complexPolydisk R0 δ ⊆ complexPolydisk R0 B.δ0 := fun _ hR m => (hR m).trans B.h2δ1_lt
    have hΛ_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.Λ_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.1)).1
    have hu_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.u_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).1)).1
    have hv_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.v_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.1)).1
    let Ap : (Fin 3 → ℝ) → ℂ := fun R => ⟨(B.vNF (fun m => (R m : ℂ))).re, -(B.uNF (fun m => (R m : ℂ))).re⟩
    have hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ) := by
      have heq : Ap = fun R =>
          Complex.ofRealCLM ((B.vNF (fun m => (R m : ℂ))).re) +
          (Complex.I * Complex.ofRealCLM (-(B.uNF (fun m => (R m : ℂ))).re)) := by
        funext R; apply Complex.ext <;> simp [Ap]
      rw [heq]
      have h1 : AnalyticOnNhd ℝ (fun R => Complex.ofRealCLM ((B.vNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => (Complex.ofRealCLM.analyticAt _).comp (hv_an R hR)
      have h2 : AnalyticOnNhd ℝ (fun R => Complex.I * Complex.ofRealCLM (-(B.uNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hu_an.neg R hR))
      exact h1.add h2
    have hRunf_holo : ∀ m : Fin 3, DifferentiableOn ℂ (fun z => 1 + (ε : ℂ) * g z) stripHalf := fun _ =>
      (differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_const (ε : ℂ)).mul (g.holo.mono (fun z (hz : |z.im| < 1 / 2) =>
          show |z.im| < 1 by linarith)))
    have hRunf_maps : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ complexPolydisk R0 δ := fun ζ hζ m =>
      (hEv_maps ζ hζ m).trans_lt (by linarith [B.hδ1_pos])
    let hsnorm : Fin 3 → ℝ := ![-1, 1, 1]
    have hφ_eq_snorm : ∀ m : Fin 3, ∀ ζ ∈ stripD 3,
        φ m ζ = B.θNF m (eval3 g ε ζ) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by
      intro m ζ hζ
      have h := B.φ_eq_θ (eval3 g ε ζ) (fun l => (hEv_maps ζ hζ l).trans (by linarith [B.hδ1_pos]))
      fin_cases m <;> dsimp
      · simp only [φ, hsnorm, Matrix.cons_val_zero, h.1]; push_cast; ring
      · simp only [φ, hsnorm, Matrix.cons_val_one, h.2.1]; push_cast; ring
      · simp only [φ, hsnorm, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h.2.2]; push_cast; ring
    have hL22 := lemma_2_2_tsarev_compatibility_part2_proved
      (n := 3) (by omega) Complex.I Complex.I_ne_zero R0 δ hδ_pos
      (fun R => (B.ΛNF (fun m => (R m : ℂ))).re) Ap (fun _ _ => 0)
      hΛ_an (fun R hR => by linarith [(B.real_eqs R (fun m => (hR m).le)).2.2.2.1])
      B.Λ_real_der_ne hAp_an (fun _ => analyticOnNhd_const)
      ![1, -1, -1] (fun m => by fin_cases m <;> simp)
      B.θNF (fun m => (B.θ_holo m).mono hδ_sub)
      (fun m R hR => ((B.real_eqs R (fun l => (hR l).le)).2.2.2.2.1 m).1)
      B.sin_θ_ne
      (by
        intro R hR m
        have hre := B.real_eqs R (fun l => (hR l).le)
        have hrc_closed : (fun l => (R l : ℂ)) ∈ closedComplexPolydisk R0 δ := fun l => by
          show ‖(R l : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ δ
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hR l).le
        have hu_eq : B.uNF (fun l => (R l : ℂ)) = ((B.uNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.1])
        have hv_eq : B.vNF (fun l => (R l : ℂ)) = ((B.vNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.2.1])
        have hθ_eq : B.θNF m (fun l => (R l : ℂ)) = ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [(hre.2.2.2.2.1 m).1])
        refine ⟨?_, B.g3_second_deriv_ne m R hR, ?_⟩
        · have hc := B.crit (fun l => (R l : ℂ)) hrc_closed m
          rw [deriv_g3Profile_complex, hu_eq, hv_eq, hθ_eq] at hc
          change deriv (fun x => tsarevNormalG 3 Complex.I (Ap R) 0 x) (B.θNF m (fun l => (R l : ℂ))).re = 0
          rw [(deriv_g3_real _ _ _).deriv]
          have hre_zero := congrArg Complex.re hc
          rw [show (3 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
              ((3 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring] at hre_zero
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            mul_zero, sub_zero] at hre_zero
          simpa using hre_zero
        · have hg_eq : tsarevNormalG 3 Complex.I (Ap R) (fun _ => 0) (B.θNF m (fun l => (R l : ℂ))).re =
              (g3Profile (B.uNF (fun l => (R l : ℂ))) (B.vNF (fun l => (R l : ℂ)))
                (B.θNF m (fun l => (R l : ℂ)))).re := by
            rw [hu_eq, hv_eq, hθ_eq]; exact tsarevNormalG_eq_g3Profile_re _ _ _
          rw [hg_eq]; fin_cases m <;> dsimp
          · simpa using hre.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2)
      hsnorm (fun m => by fin_cases m <;> simp [hsnorm])
      (fun _ z => 1 + (ε : ℂ) * g z) hRunf_holo hRunf_maps
    let φ2 : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m η =>
      B.θNF m (eval3 g ε η) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
    have hΓ_ev : ∀ a b, Γcoef a b =ᶠ[nhds ξ]
        (fun η => fderiv ℂ (φ2 a) η (Pi.single b 1) / Complex.sin (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      have hfd_eq : fderiv ℂ (φ a) η = fderiv ℂ (φ2 a) η :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨stripD 3, hUopen.mem_nhds hη, fun ζ hζ => hφ_eq_snorm a ζ hζ⟩)
      simp only [Γcoef, hfd_eq, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
    have hc_ev : ∀ a b, cCoef a b =ᶠ[nhds ξ] (fun η => Complex.cos (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      simp only [cCoef, hφ_eq_snorm a η hη, hφ_eq_snorm b η hη, φ2]
    have hres := (hL22 i j k hij hik hjk ξ hξ).1
    change fderiv ℂ (Γcoef i j) ξ (Pi.single k 1) =
      Γcoef i k ξ * Γcoef k j ξ + Γcoef i j ξ * Γcoef j k ξ * cCoef j k ξ -
      Γcoef i j ξ * Γcoef i k ξ * cCoef i k ξ
    rw [(hΓ_ev i j).fderiv_eq, (hΓ_ev i k).eq_of_nhds, (hΓ_ev k j).eq_of_nhds,
      (hΓ_ev i j).eq_of_nhds, (hΓ_ev j k).eq_of_nhds, (hc_ev j k).eq_of_nhds, (hc_ev i k).eq_of_nhds]
    exact hres
  compat_diag := by
    intro i j k hij hik hjk ξ hξ
    let φ : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m η => B.φNF m (eval3 g ε η)
    let Γcoef : Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ := fun a b η =>
      fderiv ℂ (φ a) η (Pi.single b 1) / Complex.sin (φ b η - φ a η)
    let cCoef : Fin 3 → Fin 3 → (Fin 3 → ℂ) → ℂ := fun a b η =>
      Complex.cos (φ b η - φ a η)
    have hUopen : IsOpen (stripD 3) := by
      have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ζ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hEv_maps : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
      fun ζ hζ => eval3_mem_closed B g hgM hε hεM hζ
    let R0 : Fin 3 → ℝ := fun _ => 1
    let δ : ℝ := 2 * B.δ1
    have hδ_pos : 0 < δ := by have := B.hδ1_pos; positivity
    have hδ_sub : complexPolydisk R0 δ ⊆ complexPolydisk R0 B.δ0 := fun _ hR m => (hR m).trans B.h2δ1_lt
    have hΛ_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.Λ_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.2.1)).1
    have hu_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.u_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).1)).1
    have hv_an := (analyticOnNhd_re_of_holo_realPolydisk hδ_pos (B.v_holo.mono hδ_sub)
      (fun X hX => (B.real_eqs X (fun m => (hX m).le)).2.1)).1
    let Ap : (Fin 3 → ℝ) → ℂ := fun R => ⟨(B.vNF (fun m => (R m : ℂ))).re, -(B.uNF (fun m => (R m : ℂ))).re⟩
    have hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ) := by
      have heq : Ap = fun R =>
          Complex.ofRealCLM ((B.vNF (fun m => (R m : ℂ))).re) +
          (Complex.I * Complex.ofRealCLM (-(B.uNF (fun m => (R m : ℂ))).re)) := by
        funext R; apply Complex.ext <;> simp [Ap]
      rw [heq]
      have h1 : AnalyticOnNhd ℝ (fun R => Complex.ofRealCLM ((B.vNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => (Complex.ofRealCLM.analyticAt _).comp (hv_an R hR)
      have h2 : AnalyticOnNhd ℝ (fun R => Complex.I * Complex.ofRealCLM (-(B.uNF (fun m => (R m : ℂ))).re)) (realPolydisk R0 δ) :=
        fun R hR => analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hu_an.neg R hR))
      exact h1.add h2
    have hRunf_holo : ∀ m : Fin 3, DifferentiableOn ℂ (fun z => 1 + (ε : ℂ) * g z) stripHalf := fun _ =>
      (differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_const (ε : ℂ)).mul (g.holo.mono (fun z (hz : |z.im| < 1 / 2) =>
          show |z.im| < 1 by linarith)))
    have hRunf_maps : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ complexPolydisk R0 δ := fun ζ hζ m =>
      (hEv_maps ζ hζ m).trans_lt (by linarith [B.hδ1_pos])
    let hsnorm : Fin 3 → ℝ := ![-1, 1, 1]
    have hφ_eq_snorm : ∀ m : Fin 3, ∀ ζ ∈ stripD 3,
        φ m ζ = B.θNF m (eval3 g ε ζ) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by
      intro m ζ hζ
      have h := B.φ_eq_θ (eval3 g ε ζ) (fun l => (hEv_maps ζ hζ l).trans (by linarith [B.hδ1_pos]))
      fin_cases m <;> dsimp
      · simp only [φ, hsnorm, Matrix.cons_val_zero, h.1]; push_cast; ring
      · simp only [φ, hsnorm, Matrix.cons_val_one, h.2.1]; push_cast; ring
      · simp only [φ, hsnorm, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h.2.2]; push_cast; ring
    have hL22 := lemma_2_2_tsarev_compatibility_part2_proved
      (n := 3) (by omega) Complex.I Complex.I_ne_zero R0 δ hδ_pos
      (fun R => (B.ΛNF (fun m => (R m : ℂ))).re) Ap (fun _ _ => 0)
      hΛ_an (fun R hR => by linarith [(B.real_eqs R (fun m => (hR m).le)).2.2.2.1])
      B.Λ_real_der_ne hAp_an (fun _ => analyticOnNhd_const)
      ![1, -1, -1] (fun m => by fin_cases m <;> simp)
      B.θNF (fun m => (B.θ_holo m).mono hδ_sub)
      (fun m R hR => ((B.real_eqs R (fun l => (hR l).le)).2.2.2.2.1 m).1)
      B.sin_θ_ne
      (by
        intro R hR m
        have hre := B.real_eqs R (fun l => (hR l).le)
        have hrc_closed : (fun l => (R l : ℂ)) ∈ closedComplexPolydisk R0 δ := fun l => by
          show ‖(R l : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ δ
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact (hR l).le
        have hu_eq : B.uNF (fun l => (R l : ℂ)) = ((B.uNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.1])
        have hv_eq : B.vNF (fun l => (R l : ℂ)) = ((B.vNF (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [hre.2.1])
        have hθ_eq : B.θNF m (fun l => (R l : ℂ)) = ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) :=
          Complex.ext (by simp) (by simp [(hre.2.2.2.2.1 m).1])
        refine ⟨?_, B.g3_second_deriv_ne m R hR, ?_⟩
        · have hc := B.crit (fun l => (R l : ℂ)) hrc_closed m
          rw [deriv_g3Profile_complex, hu_eq, hv_eq, hθ_eq] at hc
          change deriv (fun x => tsarevNormalG 3 Complex.I (Ap R) 0 x) (B.θNF m (fun l => (R l : ℂ))).re = 0
          rw [(deriv_g3_real _ _ _).deriv]
          have hre_zero := congrArg Complex.re hc
          rw [show (3 : ℂ) * ((B.θNF m (fun l => (R l : ℂ))).re : ℂ) =
              ((3 * (B.θNF m (fun l => (R l : ℂ))).re : ℝ) : ℂ) by push_cast; ring] at hre_zero
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
            mul_zero, sub_zero] at hre_zero
          simpa using hre_zero
        · have hg_eq : tsarevNormalG 3 Complex.I (Ap R) (fun _ => 0) (B.θNF m (fun l => (R l : ℂ))).re =
              (g3Profile (B.uNF (fun l => (R l : ℂ))) (B.vNF (fun l => (R l : ℂ)))
                (B.θNF m (fun l => (R l : ℂ)))).re := by
            rw [hu_eq, hv_eq, hθ_eq]; exact tsarevNormalG_eq_g3Profile_re _ _ _
          rw [hg_eq]; fin_cases m <;> dsimp
          · simpa using hre.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.1
          · simpa using hre.2.2.2.2.2.2.2)
      hsnorm (fun m => by fin_cases m <;> simp [hsnorm])
      (fun _ z => 1 + (ε : ℂ) * g z) hRunf_holo hRunf_maps
    let φ2 : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m η =>
      B.θNF m (eval3 g ε η) + (hsnorm m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
    have hΓ_ev : ∀ a b, Γcoef a b =ᶠ[nhds ξ]
        (fun η => fderiv ℂ (φ2 a) η (Pi.single b 1) / Complex.sin (φ2 b η - φ2 a η)) := by
      intro a b
      filter_upwards [hUopen.mem_nhds hξ] with η hη
      have hfd_eq : fderiv ℂ (φ a) η = fderiv ℂ (φ2 a) η :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨stripD 3, hUopen.mem_nhds hη, fun ζ hζ => hφ_eq_snorm a ζ hζ⟩)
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

/-! ### 3. Symmetries of `mkSys3` (`2π`-periodicity, reality, `-I`, `S_y`, `C_3`) -/

/-- `S_y` permutation `1 ↔ 2` on `Fin 3`. -/
def permSy3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- `C_3` permutation `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` on `Fin 3` (so `π⁻¹(0)=1, π⁻¹(1)=2, π⁻¹(2)=0`). -/
def permC3_3 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

lemma mkSys3_symmetries (B : Psi3BaseData) {M : ℝ} (hM : 0 ≤ M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) :
    let sys := mkSys3 B hM g hgM hε hεM
    -- (1) `2π`-periodicity under any integer multiples of `2π`
    (∀ (n0 n1 n2 : ℤ) (i j : Fin 3), i ≠ j → ∀ ξ ∈ stripD 3,
      let τ : Fin 3 → ℝ := ![(n0 : ℝ) * (2 * Real.pi), (n1 : ℝ) * (2 * Real.pi), (n2 : ℝ) * (2 * Real.pi)]
      sys.Γcoef i j (fun k => ξ k + (τ k : ℂ)) = sys.Γcoef i j ξ ∧
      sys.cCoef i j (fun k => ξ k + (τ k : ℂ)) = sys.cCoef i j ξ) ∧
    -- (2) Schwarz reality
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
      starRingEnd ℂ (sys.Γcoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.Γcoef i j ξ ∧
      starRingEnd ℂ (sys.cCoef i j (fun k => starRingEnd ℂ (ξ k))) = sys.cCoef i j ξ) ∧
    -- (3) Central inversion `-I`
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
      sys.Γcoef i j (fun k => -ξ k) = -sys.Γcoef i j ξ ∧
      sys.cCoef i j (fun k => -ξ k) = sys.cCoef i j ξ) ∧
    -- (4) `S_y` reflection (`b ↔ c`)
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
      sys.Γcoef (permSy3 i) (permSy3 j) (fun k => ξ (permSy3.symm k)) = sys.Γcoef i j ξ ∧
      sys.cCoef (permSy3 i) (permSy3 j) (fun k => ξ (permSy3.symm k)) = sys.cCoef i j ξ) ∧
    -- (5) `C_3` cyclic rotation (`(a,b,c) ↦ (b,c,a)`)
    (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
      sys.Γcoef (permC3_3 i) (permC3_3 j) (fun k => ξ (permC3_3.symm k)) = sys.Γcoef i j ξ ∧
      sys.cCoef (permC3_3 i) (permC3_3 j) (fun k => ξ (permC3_3.symm k)) = sys.cCoef i j ξ) := by
  let sys := mkSys3 B hM g hgM hε hεM
  let φ : Fin 3 → (Fin 3 → ℂ) → ℂ := fun i ξ => B.φNF i (eval3 g ε ξ)
  have hEv_maps : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval3_mem_closed B g hgM hε hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hφ_holo : ∀ i, DifferentiableOn ℂ (φ i) (stripD 3) := fun i =>
    (B.φ_holo i).comp (eval3_diff_on g ε) hEv_open
  have hUopen : IsOpen (stripD 3) := by
    have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hper_z : ∀ (n : ℤ) (z : ℂ), z ∈ stripOne → g (z + (n : ℝ) * (2 * Real.pi)) = g z := by
    intro n
    induction n using Int.induction_on with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have hz' : z + ((k : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
        show |(z + ((k : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
        have him : (z + ((k : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by
          simp [Complex.add_im, Complex.mul_im]
        rw [him]; exact hz
      have heq : z + ((((k : ℤ) + 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) =
          (z + ((k : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq, g.periodic _ hz']
      simpa using ih z hz
    | pred k ih =>
      intro z hz
      have hz' : z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi) ∈ stripOne := by
        show |(z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im| < 1
        have him : (z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)).im = z.im := by
          simp [Complex.add_im, Complex.mul_im]
        rw [him]; exact hz
      have hstep := g.periodic _ hz'
      have heq : (z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi =
          z + (((-(k : ℤ) : ℤ) : ℝ) : ℂ) * (2 * Real.pi) := by push_cast; ring
      rw [heq] at hstep
      rw [← hstep]
      exact ih z hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 2π-periodicity
    intro n0 n1 n2 i j _ ξ hξ
    let τ : Fin 3 → ℝ := ![(n0 : ℝ) * (2 * Real.pi), (n1 : ℝ) * (2 * Real.pi), (n2 : ℝ) * (2 * Real.pi)]
    have hshift_eval : ∀ η ∈ stripD 3, eval3 g ε (fun k => η k + (τ k : ℂ)) = eval3 g ε η := by
      intro η hη; ext k
      have hk1 : η k ∈ stripOne := lt_trans (hη k) (by norm_num)
      simp only [eval3]
      congr 2
      fin_cases k
      · simpa [τ] using hper_z n0 (η 0) hk1
      · simpa [τ] using hper_z n1 (η 1) hk1
      · simpa [τ] using hper_z n2 (η 2) hk1
    have hφ_shift : ∀ m, ∀ η ∈ stripD 3, φ m (fun k => η k + (τ k : ℂ)) = φ m η := fun m η hη => by
      simp only [φ, hshift_eval η hη]
    have hfd_shift : fderiv ℂ (φ i) (fun k => ξ k + (τ k : ℂ)) (Pi.single j 1) =
        fderiv ℂ (φ i) ξ (Pi.single j 1) := by
      have htr : HasFDerivAt (fun η : Fin 3 → ℂ => fun k => η k + (τ k : ℂ))
          (ContinuousLinearMap.id ℂ (Fin 3 → ℂ)) ξ := by
        have h1 : (fun η : Fin 3 → ℂ => fun k => η k + (τ k : ℂ)) =
            (fun η => η + (fun k => (τ k : ℂ))) := rfl
        rw [h1]; exact (hasFDerivAt_id ξ).add_const _
      have hξτ : (fun k => ξ k + (τ k : ℂ)) ∈ stripD 3 := fun k => by simpa using hξ k
      have hdiff := (hφ_holo i).differentiableAt (hUopen.mem_nhds hξτ)
      have hcomp := (hdiff.hasFDerivAt.comp ξ htr).fderiv
      have hev : (φ i ∘ fun η => fun k => η k + (τ k : ℂ)) =ᶠ[nhds ξ] φ i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨stripD 3, hUopen.mem_nhds hξ, fun η hη => hφ_shift i η hη⟩
      rw [← hev.fderiv_eq] at *
      have hval := congrArg (fun L => L (Pi.single j 1)) hcomp
      simpa using hval.symm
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
        have hev_conj : eval3 g ε (fun k => starRingEnd ℂ (ξ k)) =
            fun k => starRingEnd ℂ (eval3 g ε ξ k) := by
          ext k
          have hk1 : ξ k ∈ stripOne := lt_trans (hξ k) (by norm_num)
          have hgr := admissible_real_sym g (ξ k) hk1
          have hg2 : g (starRingEnd ℂ (ξ k)) = starRingEnd ℂ (g (ξ k)) := by
            have := congrArg (starRingEnd ℂ) hgr; simpa using this
          simp [eval3, hg2]
        simp only [φ, hev_conj]
        exact B.φ_conj i (eval3 g ε ξ) (hEv_maps ξ hξ))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    exact fun i j hij ξ hξ => ⟨hconj.1 i j hij ξ hξ, hconj.2 i j hij ξ hξ⟩
  · -- (3) Central inversion -I
    have hneg_id : ∀ ξ : Fin 3 → ℂ,
        (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 3))) k)) = fun k => -ξ k := by
      intro ξ; funext k
      have hk : (Equiv.symm (1 : Equiv.Perm (Fin 3))) k = k := rfl
      rw [hk]; simp
    have hev_neg : ∀ ξ ∈ stripD 3, eval3 g ε (fun k => -ξ k) = eval3 g ε ξ := by
      intro ξ hξ; ext k
      have hk1 : ξ k ∈ stripOne := lt_trans (hξ k) (by norm_num)
      simp only [eval3, g.even _ hk1]
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      1 (fun _ => (-1 : ℝ)) (fun _ => Or.inr rfl) 1 (Or.inl rfl)
      (fun i => ⟨0, fun ξ hξ => by
        rw [hneg_id]
        show φ i (fun k => -ξ k) = ((1 : ℝ) : ℂ) * φ i ξ + 0
        simp only [φ, hev_neg ξ hξ, Complex.ofReal_one, one_mul, add_zero]⟩)
      (fun i j _ ξ hξ => by
        rw [hneg_id]
        show Complex.sin (φ j (fun k => -ξ k) - φ i (fun k => -ξ k)) =
          ((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * Complex.sin (φ j ξ - φ i ξ)
        simp only [φ, hev_neg ξ hξ, Complex.ofReal_one, Complex.ofReal_neg]; ring)
      (fun i j _ ξ hξ => by
        rw [hneg_id]
        show Complex.cos (φ j (fun k => -ξ k) - φ i (fun k => -ξ k)) =
          ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * Complex.cos (φ j ξ - φ i ξ)
        simp only [φ, hev_neg ξ hξ, Complex.ofReal_one, Complex.ofReal_neg]; ring)
    intro i j hij ξ hξ
    have h1 := hsym.1 i j hij ξ hξ
    have h2 := hsym.2 i j hij ξ hξ
    rw [hneg_id] at h1 h2
    exact ⟨by simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h1,
           by simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_neg, one_mul] using h2⟩
  · -- (4) S_y reflection
    have hφ_Sy : ∀ i : Fin 3, ∃ α : ℂ, (α = 0 ∨ α = (2 * Real.pi : ℂ)) ∧
        ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
          B.φNF (permSy3 i) (fun k => R (permSy3.symm k)) = -B.φNF i R + α := by
      intro i
      have hvec : ∀ R : Fin 3 → ℂ, (fun k => R (permSy3.symm k)) = ![R 0, R 2, R 1] := by
        intro R; ext k; fin_cases k <;> rfl
      fin_cases i <;> dsimp
      · refine ⟨0, Or.inl rfl, fun R hR => ?_⟩
        rw [hvec, show permSy3 0 = 0 from rfl, (B.φ_D6 R hR).1, add_zero]
      · refine ⟨(2 * Real.pi : ℂ), Or.inr rfl, fun R hR => ?_⟩
        rw [hvec, show permSy3 1 = 2 from rfl]
        have hR' : ![R 0, R 2, R 1] ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
          intro k; fin_cases k; exact hR 0; exact hR 2; exact hR 1
        have hR1 : ![R 1, R 2, R 0] ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
          intro k; fin_cases k; exact hR 1; exact hR 2; exact hR 0
        have h2 := (B.φ_D6 ![R 0, R 2, R 1] hR').2.2
        have h1 := (B.φ_D6 R hR).2.1
        have h0 := (B.φ_D6 ![R 1, R 2, R 0] hR1).1
        have hmat : (![R 1, R 0, R 2] : Fin 3 → ℂ) = ![(![R 1, R 2, R 0] : Fin 3 → ℂ) 0,
            (![R 1, R 2, R 0] : Fin 3 → ℂ) 2, (![R 1, R 2, R 0] : Fin 3 → ℂ) 1] := by
          ext k; fin_cases k <;> rfl
        have hmat2 : (![(![R 0, R 2, R 1] : Fin 3 → ℂ) 2, (![R 0, R 2, R 1] : Fin 3 → ℂ) 0,
            (![R 0, R 2, R 1] : Fin 3 → ℂ) 1] : Fin 3 → ℂ) = ![R 1, R 0, R 2] := by
          ext k; fin_cases k <;> rfl
        rw [hmat2, hmat, h0] at h2
        rw [h2, h1]; push_cast; ring
      · refine ⟨(2 * Real.pi : ℂ), Or.inr rfl, fun R hR => ?_⟩
        rw [hvec, show permSy3 2 = 1 from rfl]
        have hR' : ![R 0, R 2, R 1] ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
          intro k; fin_cases k; exact hR 0; exact hR 2; exact hR 1
        have hR2 : ![R 2, R 0, R 1] ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
          intro k; fin_cases k; exact hR 2; exact hR 0; exact hR 1
        have h1 := (B.φ_D6 ![R 0, R 2, R 1] hR').2.1
        have h2 := (B.φ_D6 R hR).2.2
        have h0 := (B.φ_D6 ![R 2, R 0, R 1] hR2).1
        have hmat : (![R 2, R 1, R 0] : Fin 3 → ℂ) = ![(![R 2, R 0, R 1] : Fin 3 → ℂ) 0,
            (![R 2, R 0, R 1] : Fin 3 → ℂ) 2, (![R 2, R 0, R 1] : Fin 3 → ℂ) 1] := by
          ext k; fin_cases k <;> rfl
        have hmat2 : (![(![R 0, R 2, R 1] : Fin 3 → ℂ) 1, (![R 0, R 2, R 1] : Fin 3 → ℂ) 2,
            (![R 0, R 2, R 1] : Fin 3 → ℂ) 0] : Fin 3 → ℂ) = ![R 2, R 1, R 0] := by
          ext k; fin_cases k <;> rfl
        rw [hmat2, hmat, h0] at h1
        rw [h1, h2]; push_cast; ring
    choose αSy hαSy_val hαSy_eq using hφ_Sy
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      permSy3 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl) (-1) (Or.inr rfl)
      (fun i => ⟨αSy i, fun ξ hξ => by
        have hev : eval3 g ε (fun k => ((1 : ℝ) : ℂ) * ξ (permSy3.symm k)) =
            fun k => eval3 g ε ξ (permSy3.symm k) := by ext k; simp [eval3]
        simp only [φ, hev, hαSy_eq i (eval3 g ε ξ) (hEv_maps ξ hξ)]; push_cast; ring⟩)
      (fun i j _ ξ hξ => by
        have hev : eval3 g ε (fun k => ((1 : ℝ) : ℂ) * ξ (permSy3.symm k)) =
            fun k => eval3 g ε ξ (permSy3.symm k) := by ext k; simp [eval3]
        simp only [φ, hev, hαSy_eq i (eval3 g ε ξ) (hEv_maps ξ hξ),
          hαSy_eq j (eval3 g ε ξ) (hEv_maps ξ hξ)]
        rcases hαSy_val i with hi | hi <;> rcases hαSy_val j with hj | hj <;> rw [hi, hj]
        · rw [show -B.φNF j (eval3 g ε ξ) + 0 - (-B.φNF i (eval3 g ε ξ) + 0) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) by ring, Complex.sin_neg]; simp
        · rw [show -B.φNF j (eval3 g ε ξ) + 2 * Real.pi - (-B.φNF i (eval3 g ε ξ) + 0) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) + 2 * Real.pi by ring,
            Complex.sin_add_two_pi, Complex.sin_neg]; simp
        · rw [show -B.φNF j (eval3 g ε ξ) + 0 - (-B.φNF i (eval3 g ε ξ) + 2 * Real.pi) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) - 2 * Real.pi by ring,
            Complex.sin_sub_two_pi, Complex.sin_neg]; simp
        · rw [show -B.φNF j (eval3 g ε ξ) + 2 * Real.pi - (-B.φNF i (eval3 g ε ξ) + 2 * Real.pi) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) by ring, Complex.sin_neg]; simp)
      (fun i j _ ξ hξ => by
        have hev : eval3 g ε (fun k => ((1 : ℝ) : ℂ) * ξ (permSy3.symm k)) =
            fun k => eval3 g ε ξ (permSy3.symm k) := by ext k; simp [eval3]
        simp only [φ, hev, hαSy_eq i (eval3 g ε ξ) (hEv_maps ξ hξ),
          hαSy_eq j (eval3 g ε ξ) (hEv_maps ξ hξ)]
        rcases hαSy_val i with hi | hi <;> rcases hαSy_val j with hj | hj <;> rw [hi, hj]
        · rw [show -B.φNF j (eval3 g ε ξ) + 0 - (-B.φNF i (eval3 g ε ξ) + 0) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) by ring, Complex.cos_neg]; simp
        · rw [show -B.φNF j (eval3 g ε ξ) + 2 * Real.pi - (-B.φNF i (eval3 g ε ξ) + 0) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) + 2 * Real.pi by ring,
            Complex.cos_add_two_pi, Complex.cos_neg]; simp
        · rw [show -B.φNF j (eval3 g ε ξ) + 0 - (-B.φNF i (eval3 g ε ξ) + 2 * Real.pi) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) - 2 * Real.pi by ring,
            Complex.cos_sub_two_pi, Complex.cos_neg]; simp
        · rw [show -B.φNF j (eval3 g ε ξ) + 2 * Real.pi - (-B.φNF i (eval3 g ε ξ) + 2 * Real.pi) =
            -(B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) by ring, Complex.cos_neg]; simp)
    intro i j hij ξ hξ
    simpa using And.intro (hsym.1 i j hij ξ hξ) (hsym.2 i j hij ξ hξ)
  · -- (5) C_3 cyclic rotation
    have hφ_C3 : ∀ i : Fin 3, ∃ α : ℂ, (α = (4 * Real.pi / 3 : ℂ) ∨ α = -(2 * Real.pi / 3 : ℂ)) ∧
        ∀ R ∈ closedComplexPolydisk (fun _ => 1) B.δ1,
          B.φNF (permC3_3 i) (fun k => R (permC3_3.symm k)) = B.φNF i R + α := by
      intro i
      have hvec : ∀ R : Fin 3 → ℂ, (fun k => R (permC3_3.symm k)) = ![R 1, R 2, R 0] := by
        intro R; ext k; fin_cases k <;> rfl
      fin_cases i <;> dsimp
      · refine ⟨(4 * Real.pi / 3 : ℂ), Or.inl rfl, fun R hR => ?_⟩
        rw [hvec, show permC3_3 0 = 2 from rfl]
        have hR' : ![R 1, R 2, R 0] ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
          intro k; fin_cases k; exact hR 1; exact hR 2; exact hR 0
        have h2 := (B.φ_D6 ![R 1, R 2, R 0] hR').2.2
        have hmat : (![(![R 1, R 2, R 0] : Fin 3 → ℂ) 2, (![R 1, R 2, R 0] : Fin 3 → ℂ) 0,
            (![R 1, R 2, R 0] : Fin 3 → ℂ) 1] : Fin 3 → ℂ) = R := by
          ext k; fin_cases k <;> rfl
        rw [hmat] at h2; rw [h2]; push_cast; ring
      · refine ⟨-(2 * Real.pi / 3 : ℂ), Or.inr rfl, fun R hR => ?_⟩
        rw [hvec, show permC3_3 1 = 0 from rfl]
        have h1 := (B.φ_D6 R hR).2.1
        rw [h1]; push_cast; ring
      · refine ⟨-(2 * Real.pi / 3 : ℂ), Or.inr rfl, fun R hR => ?_⟩
        rw [hvec, show permC3_3 2 = 1 from rfl]
        have hR' : ![R 1, R 2, R 0] ∈ closedComplexPolydisk (fun _ => 1) B.δ1 := by
          intro k; fin_cases k; exact hR 1; exact hR 2; exact hR 0
        have h1 := (B.φ_D6 ![R 1, R 2, R 0] hR').2.1
        have h2 := (B.φ_D6 R hR).2.2
        have hmat : (![(![R 1, R 2, R 0] : Fin 3 → ℂ) 1, (![R 1, R 2, R 0] : Fin 3 → ℂ) 2,
            (![R 1, R 2, R 0] : Fin 3 → ℂ) 0] : Fin 3 → ℂ) = ![R 2, R 0, R 1] := by
          ext k; fin_cases k <;> rfl
        rw [hmat] at h1; rw [h1, h2]; push_cast; ring
    choose αC3 hαC3_val hαC3_eq using hφ_C3
    have hsym := ts_coeff_symm_of_angle_symm sys φ hφ_holo
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      permC3_3 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl) 1 (Or.inl rfl)
      (fun i => ⟨αC3 i, fun ξ hξ => by
        have hev : eval3 g ε (fun k => ((1 : ℝ) : ℂ) * ξ (permC3_3.symm k)) =
            fun k => eval3 g ε ξ (permC3_3.symm k) := by ext k; simp [eval3]
        simp only [φ, hev, hαC3_eq i (eval3 g ε ξ) (hEv_maps ξ hξ)]; push_cast; ring⟩)
      (fun i j _ ξ hξ => by
        have hev : eval3 g ε (fun k => ((1 : ℝ) : ℂ) * ξ (permC3_3.symm k)) =
            fun k => eval3 g ε ξ (permC3_3.symm k) := by ext k; simp [eval3]
        simp only [φ, hev, hαC3_eq i (eval3 g ε ξ) (hEv_maps ξ hξ),
          hαC3_eq j (eval3 g ε ξ) (hEv_maps ξ hξ)]
        rcases hαC3_val i with hi | hi <;> rcases hαC3_val j with hj | hj <;> rw [hi, hj]
        · simp
        · rw [show B.φNF j (eval3 g ε ξ) + -(2 * Real.pi / 3) - (B.φNF i (eval3 g ε ξ) + 4 * Real.pi / 3) =
            (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) - 2 * Real.pi by ring,
            Complex.sin_sub_two_pi]; simp
        · rw [show B.φNF j (eval3 g ε ξ) + 4 * Real.pi / 3 - (B.φNF i (eval3 g ε ξ) + -(2 * Real.pi / 3)) =
            (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) + 2 * Real.pi by ring,
            Complex.sin_add_two_pi]; simp
        · simp)
      (fun i j _ ξ hξ => by
        have hev : eval3 g ε (fun k => ((1 : ℝ) : ℂ) * ξ (permC3_3.symm k)) =
            fun k => eval3 g ε ξ (permC3_3.symm k) := by ext k; simp [eval3]
        simp only [φ, hev, hαC3_eq i (eval3 g ε ξ) (hEv_maps ξ hξ),
          hαC3_eq j (eval3 g ε ξ) (hEv_maps ξ hξ)]
        rcases hαC3_val i with hi | hi <;> rcases hαC3_val j with hj | hj <;> rw [hi, hj]
        · simp
        · rw [show B.φNF j (eval3 g ε ξ) + -(2 * Real.pi / 3) - (B.φNF i (eval3 g ε ξ) + 4 * Real.pi / 3) =
            (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) - 2 * Real.pi by ring,
            Complex.cos_sub_two_pi]; simp
        · rw [show B.φNF j (eval3 g ε ξ) + 4 * Real.pi / 3 - (B.φNF i (eval3 g ε ξ) + -(2 * Real.pi / 3)) =
            (B.φNF j (eval3 g ε ξ) - B.φNF i (eval3 g ε ξ)) + 2 * Real.pi by ring,
            Complex.cos_add_two_pi]; simp
        · simp)
    intro i j hij ξ hξ
    simpa using And.intro (hsym.1 i j hij ξ hξ) (hsym.2 i j hij ξ hξ)

/-! ### 4. 2D Darboux slice FTC bound and `n = 3` contraction `L3` + Prop 4.2 -/

private lemma norm_sub_ts3_slice {C0 ε : ℝ} (hC0 : 0 ≤ C0) (hε : 0 ≤ ε)
    (hsmall : 33 * C0 * ε ≤ 1 / 2)
    (sys : CompatibleTS 3 C0 ε) {S : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hS : IsTSSolution sys S) (φ₁ φ₃ : HInftyAlpha)
    (hax0 : ∀ z ∈ stripHalf, S (Pi.single 0 z) 0 = φ₁ z)
    (hax2 : ∀ z ∈ stripHalf, S (Pi.single 2 z) 2 = φ₃ z)
    (hbdd : ∃ M : ℝ, ∀ p ∈ omega2Pi,
      Real.exp (-alphaWeight * |p.1.re|) * max ‖S ![p.1, 0, p.2] 0‖ ‖S ![p.1, 0, p.2] 2‖ ≤ M)
    {a : ℂ} (ha : a ∈ stripHalf) {c₁ c₂ : ℝ}
    (hc₁ : |c₁| ≤ 2 * Real.pi) (hc₂ : |c₂| ≤ 2 * Real.pi) :
    Real.exp (-alphaWeight * |a.re|) * ‖S ![a, 0, (c₂ : ℂ)] 0 - S ![a, 0, (c₁ : ℂ)] 0‖ ≤
      12 * C0 * ε * max φ₁.weightedNorm φ₃.weightedNorm * |c₂ - c₁| := by
  have h2d := ts3_darboux_slice_bound hC0 hε hsmall sys hS φ₁ φ₃ hax0 hax2 hbdd
  let M0 : ℝ := max φ₁.weightedNorm φ₃.weightedNorm
  have hM0_nn : 0 ≤ M0 := le_trans φ₁.weightedNorm_nonneg (le_max_left _ _)
  have hUopen : IsOpen (stripD 3) := by
    have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  let γ : ℝ → Fin 3 → ℂ := fun t => ![a, 0, ((c₁ + t * (c₂ - c₁) : ℝ) : ℂ)]
  have hγ_om : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a, ((c₁ + t * (c₂ - c₁) : ℝ) : ℂ)) ∈ omega2Pi := by
    intro t ht
    refine ⟨ha, by simp, ?_⟩
    simp only [Complex.ofReal_re]
    have hcomb : c₁ + t * (c₂ - c₁) = (1 - t) * c₁ + t * c₂ := by ring
    rw [hcomb]
    calc |(1 - t) * c₁ + t * c₂| ≤ |(1 - t) * c₁| + |t * c₂| := abs_add_le _ _
      _ = (1 - t) * |c₁| + t * |c₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * (2 * Real.pi) + t * (2 * Real.pi) := by
          gcongr; linarith [ht.2]; exact ht.1
      _ = 2 * Real.pi := by ring
  have hγ_strip : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ stripD 3 := by
    intro t _ i; fin_cases i <;> dsimp [γ]
    · exact ha
    · show |(0 : ℂ).im| < 1 / 2; simp
    · show |(((c₁ + t * (c₂ - c₁) : ℝ) : ℂ)).im| < 1 / 2; simp
  let h : ℝ → ℂ := fun t => S (γ t) 0
  let h' : ℝ → ℂ := fun t => fderiv ℂ (fun η => S η 0) (γ t) (Pi.single 2 1) * ((c₂ - c₁ : ℝ) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hS_diff : DifferentiableAt ℂ (fun η => S η 0) (γ t) :=
      (hS.1 0).differentiableAt (hUopen.mem_nhds (hγ_strip t ht))
    have hγ_deriv : HasDerivAt γ (Pi.single 2 ((c₂ - c₁ : ℝ) : ℂ)) t := by
      have hfd : HasFDerivAt (fun u i => γ u i)
          (ContinuousLinearMap.pi fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((Pi.single 2 ((c₂ - c₁ : ℝ) : ℂ) : Fin 3 → ℂ) i)) t := by
        rw [hasFDerivAt_pi]
        intro i; fin_cases i <;> dsimp [γ]
        · simpa using (hasDerivAt_const t a).hasFDerivAt
        · simpa using (hasDerivAt_const t (0 : ℂ)).hasFDerivAt
        · have h0 : HasDerivAt (fun u : ℝ => (c₁ : ℂ) + (u : ℂ) * ((c₂ - c₁ : ℝ) : ℂ))
              (1 * ((c₂ - c₁ : ℝ) : ℂ)) t :=
            (Complex.ofRealCLM.hasDerivAt.mul_const ((c₂ - c₁ : ℝ) : ℂ)).const_add (c₁ : ℂ)
          have h1 : HasDerivAt (fun u : ℝ => ((c₁ + u * (c₂ - c₁) : ℝ) : ℂ)) ((c₂ - c₁ : ℝ) : ℂ) t := by
            simpa [Complex.ofReal_add, Complex.ofReal_mul] using h0
          convert h1.hasFDerivAt using 1
          ext; simp
      convert hfd.hasDerivAt using 1
      ext i; simp
    have hcomp := (hS_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ_deriv
    have hfun : h = (fun η => S η 0) ∘ γ := rfl
    rw [hfun]
    convert hcomp using 1
    have hlin : (Pi.single 2 ((c₂ - c₁ : ℝ) : ℂ) : Fin 3 → ℂ) =
        ((c₂ - c₁ : ℝ) : ℂ) • (Pi.single 2 (1 : ℂ) : Fin 3 → ℂ) := by
      ext i; fin_cases i <;> simp
    rw [hlin]
    change fderiv ℂ (fun η => S η 0) (γ t) (Pi.single 2 1) * ((c₂ - c₁ : ℝ) : ℂ) =
      fderiv ℂ (fun η => S η 0) (γ t) (((c₂ - c₁ : ℝ) : ℂ) • Pi.single 2 1)
    rw [map_smul, smul_eq_mul]; ring
  have hcont_h' : ContinuousOn h' (Set.Icc 0 1) := by
    have hAn : AnalyticOnNhd ℂ (fun η => S η 0) (stripD 3) :=
      analyticOnNhd_of_differentiableOn_fin hUopen (hS.1 0)
    have hfd_cont : ContinuousOn (fderiv ℂ (fun η => S η 0)) (stripD 3) :=
      (hAn.contDiffOn hUopen.uniqueDiffOn : ContDiffOn ℂ 1 (fun η => S η 0) (stripD 3)).continuousOn_fderiv_of_isOpen
        hUopen (by norm_num)
    have hγ_cont : Continuous γ := continuous_pi (fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const)))
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single 2 (1 : ℂ))).continuous.comp_continuousOn
      (hfd_cont.comp hγ_cont.continuousOn (fun t ht => hγ_strip t ht))).mul continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_h'.intervalIntegrable_of_Icc (by norm_num))
  have h1 : h 1 = S ![a, 0, (c₂ : ℂ)] 0 := by simp [h, γ]
  have h0 : h 0 = S ![a, 0, (c₁ : ℂ)] 0 := by simp [h, γ]
  rw [← h1, ← h0, ← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖h' t‖ ≤ 12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) * |c₂ - c₁| := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hp := h2d (a, ((c₁ + t * (c₂ - c₁) : ℝ) : ℂ)) (hγ_om t ht')
    have hpos := Real.exp_pos (alphaWeight * |a.re|)
    have hmax_le : max ‖S (γ t) 0‖ ‖S (γ t) 2‖ ≤ 4 * M0 * Real.exp (alphaWeight * |a.re|) := by
      have hm := mul_le_mul_of_nonneg_right hp hpos.le
      rw [mul_right_comm, ← Real.exp_add] at hm
      simpa [γ, neg_mul] using hm
    have hS0 : ‖S (γ t) 0‖ ≤ 4 * M0 * Real.exp (alphaWeight * |a.re|) := (le_max_left _ _).trans hmax_le
    have hS2 : ‖S (γ t) 2‖ ≤ 4 * M0 * Real.exp (alphaWeight * |a.re|) := (le_max_right _ _).trans hmax_le
    have hfd := hS.2 0 2 (by decide) (γ t) (hγ_strip t ht')
    have hΓ := sys.bound_Γ 0 2 (by decide) (γ t) (hγ_strip t ht')
    have hc := sys.bound_c 0 2 (by decide) (γ t) (hγ_strip t ht')
    have hnorm_fd : ‖fderiv ℂ (fun η => S η 0) (γ t) (Pi.single 2 1)‖ ≤
        12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) := by
      rw [hfd, norm_mul]
      have hsub : ‖S (γ t) 2 - sys.cCoef 0 2 (γ t) * S (γ t) 0‖ ≤
          12 * M0 * Real.exp (alphaWeight * |a.re|) := by
        calc ‖S (γ t) 2 - sys.cCoef 0 2 (γ t) * S (γ t) 0‖
            ≤ ‖S (γ t) 2‖ + ‖sys.cCoef 0 2 (γ t)‖ * ‖S (γ t) 0‖ := by
              simpa [norm_mul] using norm_sub_le (S (γ t) 2) (sys.cCoef 0 2 (γ t) * S (γ t) 0)
          _ ≤ 4 * M0 * Real.exp (alphaWeight * |a.re|) + 2 * (4 * M0 * Real.exp (alphaWeight * |a.re|)) := by gcongr
          _ = 12 * M0 * Real.exp (alphaWeight * |a.re|) := by ring
      calc ‖sys.Γcoef 0 2 (γ t)‖ * ‖S (γ t) 2 - sys.cCoef 0 2 (γ t) * S (γ t) 0‖
          ≤ (C0 * ε) * (12 * M0 * Real.exp (alphaWeight * |a.re|)) := by gcongr
        _ = 12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) := by ring
    rw [show ‖h' t‖ = ‖fderiv ℂ (fun η => S η 0) (γ t) (Pi.single 2 1)‖ * |c₂ - c₁| by
      simp only [h', norm_mul, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_right hnorm_fd (abs_nonneg _)
  have hint_le : ‖∫ t in (0 : ℝ)..1, h' t‖ ≤
      12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) * |c₂ - c₁| := by
    calc ‖∫ t in (0 : ℝ)..1, h' t‖
        ≤ (12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) * |c₂ - c₁|) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = 12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) * |c₂ - c₁| := by norm_num
  have hex : Real.exp (-alphaWeight * |a.re|) * Real.exp (alphaWeight * |a.re|) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-alphaWeight * |a.re|) * ‖∫ t in (0 : ℝ)..1, h' t‖
      ≤ Real.exp (-alphaWeight * |a.re|) *
          (12 * C0 * ε * M0 * Real.exp (alphaWeight * |a.re|) * |c₂ - c₁|) :=
            mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = 12 * C0 * ε * M0 * |c₂ - c₁| *
          (Real.exp (-alphaWeight * |a.re|) * Real.exp (alphaWeight * |a.re|)) := by ring
    _ = 12 * C0 * ε * M0 * |c₂ - c₁| := by rw [hex, mul_one]

private lemma diffInverseOddOp_sub_eq {T : ℝ} (hT : 2 * Real.pi / Real.sqrt 3 ≤ T ∧ T ≤ 2 * Real.pi)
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

private lemma add_two_pi_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) :
    z + 2 * Real.pi ∈ stripHalf := by
  have h := add_real_mem_stripHalf hz (2 * Real.pi)
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma sub_two_pi_mem_stripHalf {z : ℂ} (hz : z ∈ stripHalf) :
    z - 2 * Real.pi ∈ stripHalf := by
  have h := sub_real_mem_stripHalf hz (2 * Real.pi)
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma exp_alpha_two_pi_le_two : Real.exp (alphaWeight * (2 * Real.pi)) ≤ 2 := by
  have h := (lemma_3_2_part2_global_volterra_lift_proved (d := 3) (by omega) 0 0 (2 * Real.pi)
    le_rfl le_rfl ⟨le_rfl, by linarith [Real.pi_pos]⟩ (by norm_num)
    ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => differentiableOn_const 0,
     fun _ _ _ => differentiableOn_const 0, fun _ _ _ _ _ => by simp,
     fun _ _ _ _ _ => by norm_num, fun _ _ _ _ _ _ _ _ => by simp,
     fun _ _ _ _ _ _ _ _ => by simp⟩ (fun _ => phi0HInfty)).2.2.1
  linarith

private lemma two_pi_le_eight : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]


/-! ### 5. Modular cubic (`n = 3`) lift, contraction `L`, Prop 4.2, and `g`-Lipschitz stability -/

private lemma mem_stripD3 {a b c : ℂ} (ha : a ∈ stripHalf) (hb : b ∈ stripHalf) (hc : c ∈ stripHalf) :
    (![a, b, c] : Fin 3 → ℂ) ∈ stripD 3 := by
  intro i; fin_cases i <;> dsimp
  · exact ha
  · exact hb
  · exact hc

private lemma neg_two_pi_mem_stripHalf : (-(2 * Real.pi : ℂ)) ∈ stripHalf := by
  show |(-(2 * (Real.pi : ℂ))).im| < 1 / 2; simp

private lemma two_pi_mem_stripHalf : ((2 * Real.pi : ℂ)) ∈ stripHalf := by
  show |(2 * (Real.pi : ℂ)).im| < 1 / 2; simp

private lemma hT_two_pi : 2 * Real.pi / Real.sqrt 3 ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ 2 * Real.pi :=
  ⟨div_le_self (by positivity) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num), le_rfl⟩

/-- Canonical `n = 3` equal-axis global Volterra lift `S[φ]`. -/
private noncomputable def lift3Of (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) : (Fin 3 → ℂ) → (Fin 3 → ℂ) :=
  Classical.choose (lemma_3_2_part2_global_volterra_lift_proved (d := 3) (by omega)
    (C0OfN3 B M) ε (2 * Real.pi) (C0OfN3_pos B hM.le).le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    h33 (mkSys3 B hM.le g hgM hε0 hεM) (fun _ => φ)).1

private lemma lift3Of_spec (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) :
    let sys := mkSys3 B hM.le g hgM hε0 hεM
    let S := lift3Of B hM g hgM hε0 hεM h33 φ
    IsTSSolution sys S ∧
    (∀ m : Fin 3, ∀ z ∈ stripHalf, S (Pi.single m z) m = φ z) ∧
    (∀ k : Fin 3, ∀ ξ ∈ slabD 3 k (2 * Real.pi), ∀ m : Fin 3,
      Real.exp (-alphaWeight * |(ξ k).re|) * ‖S ξ m‖ ≤
        ((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi))) * φ.weightedNorm) := by
  have hs := Classical.choose_spec (lemma_3_2_part2_global_volterra_lift_proved (d := 3) (by omega)
    (C0OfN3 B M) ε (2 * Real.pi) (C0OfN3_pos B hM.le).le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    h33 (mkSys3 B hM.le g hgM hε0 hεM) (fun _ => φ)).1
  refine ⟨hs.1, hs.2.1, fun k ξ hξ m => ?_⟩
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun _ : Fin 3 => φ.weightedNorm) =
      φ.weightedNorm := le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_rfl))
    (Finset.le_sup' (fun _ : Fin 3 => φ.weightedNorm) (Finset.mem_univ (0 : Fin 3)))
  have h := hs.2.2 k ξ hξ m
  exact h.trans (le_of_eq (by rw [hsup]))

private lemma lift3Of_uniq (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    {S₁ S₂ : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (h1 : IsTSSolution (mkSys3 B hM.le g hgM hε0 hεM) S₁)
    (h2 : IsTSSolution (mkSys3 B hM.le g hgM hε0 hεM) S₂)
    (hax : ∀ m : Fin 3, ∀ z ∈ stripHalf, S₁ (Pi.single m z) m = S₂ (Pi.single m z) m) :
    ∀ ξ ∈ stripD 3, S₁ ξ = S₂ ξ :=
  (lemma_3_2_part2_global_volterra_lift_proved (d := 3) (by omega)
    (C0OfN3 B M) ε (2 * Real.pi) (C0OfN3_pos B hM.le).le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩
    h33 (mkSys3 B hM.le g hgM hε0 hεM) (fun _ => phi0HInfty)).2.1 S₁ S₂ h1 h2 hax

private lemma lift3Of_symmetries (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) :
    let S := lift3Of B hM g hgM hε0 hεM h33 φ
    (∀ ξ ∈ stripD 3, ∀ i : Fin 3, starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i) ∧
    (IsOddOnStrip φ → ∀ ξ ∈ stripD 3, ∀ i : Fin 3, S (fun k => -ξ k) i = -S ξ i) ∧
    (∀ ξ ∈ stripD 3, ∀ i : Fin 3, S (fun k => ξ (permSy3.symm k)) (permSy3 i) = S ξ i) ∧
    (∀ ξ ∈ stripD 3, ∀ i : Fin 3, S (fun k => ξ (permC3_3.symm k)) (permC3_3 i) = S ξ i) := by
  let sys := mkSys3 B hM.le g hgM hε0 hεM
  let S := lift3Of B hM g hgM hε0 hεM h33 φ
  have hs := lift3Of_spec B hM g hgM hε0 hεM h33 φ
  have hsyms := mkSys3_symmetries B hM.le g hgM hε0 hεM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hSc : IsTSSolution sys (fun ξ i => starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i)) :=
      isTSSolution_conj hs.1 (fun i j hij ξ hξ => (hsyms.2.1 i j hij ξ hξ).1)
        (fun i j hij ξ hξ => (hsyms.2.1 i j hij ξ hξ).2)
    have heq := lift3Of_uniq B hM g hgM hε0 hεM h33 hSc hs.1 (fun m z hz => by
      have hsing : (fun k => starRingEnd ℂ ((Pi.single m z : Fin 3 → ℂ) k)) =
          Pi.single m (starRingEnd ℂ z) := by ext k; by_cases hk : k = m <;> simp [hk]
      dsimp only [S]
      rw [hsing, hs.2.1 m _ (conj_mem_stripHalf hz), hs.2.1 m z hz, φ.real_sym z hz])
    exact fun ξ hξ i => congrFun (heq ξ hξ) i
  · intro hodd
    have hSn : IsTSSolution sys (fun ξ i => ((-1 : ℝ) : ℂ) * S (fun k => ((-1 : ℝ) : ℂ) * ξ k) i) :=
      isTSSolution_signed_perm hs.1 1 (fun _ => (-1 : ℝ)) (fun _ => Or.inr rfl)
        (fun i j hij ξ hξ => by
          have h := (hsyms.2.2.1 i j hij ξ hξ).1
          have hfun : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 3))) k)) = fun k => -ξ k := by
            funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 3))) k = k := rfl; rw [hk]; simp
          rw [hfun]
          simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using h)
        (fun i j hij ξ hξ => by
          have h := (hsyms.2.2.1 i j hij ξ hξ).2
          have hfun : (fun k => ((-1 : ℝ) : ℂ) * ξ ((Equiv.symm (1 : Equiv.Perm (Fin 3))) k)) = fun k => -ξ k := by
            funext k; have hk : (Equiv.symm (1 : Equiv.Perm (Fin 3))) k = k := rfl; rw [hk]; simp
          rw [hfun]
          simpa only [Equiv.Perm.coe_one, id_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_neg, one_mul] using h)
    have heq := lift3Of_uniq B hM g hgM hε0 hεM h33 hSn hs.1 (fun m z hz => by
      have hsing : (fun k => ((-1 : ℝ) : ℂ) * (Pi.single m z : Fin 3 → ℂ) k) = Pi.single m (-z) := by
        ext k; by_cases hk : k = m <;> simp [hk]
      dsimp only [S]
      rw [hsing, hs.2.1 m _ (neg_mem_stripHalf hz), hs.2.1 m z hz, hodd z hz]; push_cast; ring)
    intro ξ hξ i
    have h1 := congrFun (heq ξ hξ) i
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h1
    linear_combination -h1
  · have hSy : IsTSSolution sys (fun ξ i => ((1 : ℝ) : ℂ) * S (fun k => ((1 : ℝ) : ℂ) * ξ (permSy3.symm k)) (permSy3 i)) :=
      isTSSolution_signed_perm hs.1 permSy3 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl)
        (fun i j hij ξ hξ => by simpa using (hsyms.2.2.2.1 i j hij ξ hξ).1)
        (fun i j hij ξ hξ => by simpa using (hsyms.2.2.2.1 i j hij ξ hξ).2)
    have heq := lift3Of_uniq B hM g hgM hε0 hεM h33 hSy hs.1 (fun m z hz => by
      have hsing : (fun k => ((1 : ℝ) : ℂ) * (Pi.single m z : Fin 3 → ℂ) (permSy3.symm k)) =
          Pi.single (permSy3 m) z := by
        ext k; by_cases hk : k = permSy3 m
        · subst hk; simp
        · have hne : permSy3.symm k ≠ m := fun h => hk (by rw [← h]; simp)
          simp [hk, hne]
      dsimp only [S]
      rw [hsing, hs.2.1 _ z hz, hs.2.1 m z hz]; simp)
    intro ξ hξ i
    simpa using congrFun (heq ξ hξ) i
  · have hC3 : IsTSSolution sys (fun ξ i => ((1 : ℝ) : ℂ) * S (fun k => ((1 : ℝ) : ℂ) * ξ (permC3_3.symm k)) (permC3_3 i)) :=
      isTSSolution_signed_perm hs.1 permC3_3 (fun _ => (1 : ℝ)) (fun _ => Or.inl rfl)
        (fun i j hij ξ hξ => by simpa using (hsyms.2.2.2.2 i j hij ξ hξ).1)
        (fun i j hij ξ hξ => by simpa using (hsyms.2.2.2.2 i j hij ξ hξ).2)
    have heq := lift3Of_uniq B hM g hgM hε0 hεM h33 hC3 hs.1 (fun m z hz => by
      have hsing : (fun k => ((1 : ℝ) : ℂ) * (Pi.single m z : Fin 3 → ℂ) (permC3_3.symm k)) =
          Pi.single (permC3_3 m) z := by
        ext k; by_cases hk : k = permC3_3 m
        · subst hk; simp
        · have hne : permC3_3.symm k ≠ m := fun h => hk (by rw [← h]; simp)
          simp [hk, hne]
      dsimp only [S]
      rw [hsing, hs.2.1 _ z hz, hs.2.1 m z hz]; simp)
    intro ξ hξ i
    simpa using congrFun (heq ξ hξ) i

private lemma lift3Of_sub (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ₁ φ₂ : HInftyAlpha) {ξ : Fin 3 → ℂ} (hξ : ξ ∈ stripD 3) :
    lift3Of B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂) ξ =
      fun i => lift3Of B hM g hgM hε0 hεM h33 φ₁ ξ i - lift3Of B hM g hgM hε0 hεM h33 φ₂ ξ i := by
  have h1 := lift3Of_spec B hM g hgM hε0 hεM h33 φ₁
  have h2 := lift3Of_spec B hM g hgM hε0 hεM h33 φ₂
  have h12 := lift3Of_spec B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂)
  exact lift3Of_uniq B hM g hgM hε0 hεM h33 h12.1 (isTSSolution_sub h1.1 h2.1) (fun m z hz => by
    rw [h12.2.1 m z hz, h1.2.1 m z hz, h2.2.1 m z hz, subHInfty_apply φ₁ φ₂ hz]) ξ hξ

private lemma n3_G_mk (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) :
    ∃ G : HInftyAlpha,
      (∀ a ∈ stripHalf, G a =
        lift3Of B hM g hgM hε0 hεM h33 φ ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
        lift3Of B hM g hgM hε0 hεM h33 φ ![a + 2 * Real.pi, 0, 0] 0) ∧
      G.weightedNorm ≤ 192 * C0OfN3 B M * ε * φ.weightedNorm := by
  let C0 := C0OfN3 B M
  let sys := mkSys3 B hM.le g hgM hε0 hεM
  let S := lift3Of B hM g hgM hε0 hεM h33 φ
  have hC0_pos : 0 < C0 := C0OfN3_pos B hM.le
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs := lift3Of_spec B hM g hgM hε0 hεM h33 φ
  have hsym := lift3Of_symmetries B hM g hgM hε0 hεM h33 φ
  have hUopen : IsOpen (stripD 3) := by
    have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
    rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
  have hholo : DifferentiableOn ℂ (fun a => S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
      S ![a + 2 * Real.pi, 0, 0] 0) stripHalf := by
    have h1 : DifferentiableOn ℂ (fun a => S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0) stripHalf := by
      intro a ha
      have hm := mem_stripD3 (add_two_pi_mem_stripHalf ha) zero_mem_stripHalf neg_two_pi_mem_stripHalf
      have hS_at := (hs.1.1 0).differentiableAt (hUopen.mem_nhds hm)
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w + 2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℂ)) a := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
        · exact differentiableAt_id.add (differentiableAt_const _)
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact (hS_at.comp a hmap).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun a => S ![a + 2 * Real.pi, 0, 0] 0) stripHalf := by
      intro a ha
      have hm := mem_stripD3 (add_two_pi_mem_stripHalf ha) zero_mem_stripHalf zero_mem_stripHalf
      have hS_at := (hs.1.1 0).differentiableAt (hUopen.mem_nhds hm)
      have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w + 2 * Real.pi, 0, 0] : Fin 3 → ℂ)) a := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
        · exact differentiableAt_id.add (differentiableAt_const _)
        · exact differentiableAt_const _
        · exact differentiableAt_const _
      exact (hS_at.comp a hmap).differentiableWithinAt
    exact h1.sub h2
  have hreal_G : ∀ a ∈ stripHalf,
      starRingEnd ℂ (S ![starRingEnd ℂ a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
        S ![starRingEnd ℂ a + 2 * Real.pi, 0, 0] 0) =
      S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0 := by
    intro a ha
    have hm1 := mem_stripD3 (add_two_pi_mem_stripHalf ha) zero_mem_stripHalf neg_two_pi_mem_stripHalf
    have hm2 := mem_stripD3 (add_two_pi_mem_stripHalf ha) zero_mem_stripHalf zero_mem_stripHalf
    have hc1 := hsym.1 _ hm1 0
    have hc2 := hsym.1 _ hm2 0
    have hv1 : (fun k => starRingEnd ℂ ((![a + 2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℂ) k)) =
        ![starRingEnd ℂ a + 2 * Real.pi, 0, -(2 * Real.pi)] := by
      ext k; fin_cases k <;> simp [map_add, map_mul, map_neg, map_ofNat]
    have hv2 : (fun k => starRingEnd ℂ ((![a + 2 * Real.pi, 0, 0] : Fin 3 → ℂ) k)) =
        ![starRingEnd ℂ a + 2 * Real.pi, 0, 0] := by
      ext k; fin_cases k <;> simp [map_add, map_mul, map_ofNat]
    rw [hv1] at hc1; rw [hv2] at hc2
    rw [map_sub, hc1, hc2]
  have hbd_G : ∀ a ∈ stripHalf,
      Real.exp (-alphaWeight * |a.re|) *
        ‖S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0‖ ≤
        192 * C0 * ε * φ.weightedNorm := by
    intro a ha
    have hbdd_om : ∃ M1 : ℝ, ∀ p ∈ omega2Pi,
        Real.exp (-alphaWeight * |p.1.re|) * max ‖S ![p.1, 0, p.2] 0‖ ‖S ![p.1, 0, p.2] 2‖ ≤ M1 := by
      refine ⟨((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi))) * φ.weightedNorm, fun p hp => ?_⟩
      have hslab : (![p.1, 0, p.2] : Fin 3 → ℂ) ∈ slabD 3 0 (2 * Real.pi) := by
        refine ⟨mem_stripD3 hp.1 zero_mem_stripHalf hp.2.1, fun i hi => ?_⟩
        fin_cases i <;> dsimp
        · exact absurd rfl hi
        · simp [Real.pi_pos.le]
        · exact hp.2.2
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      exact max_le (by simpa using hs.2.2 0 _ hslab 0) (by simpa using hs.2.2 0 _ hslab 2)
    have hsl := norm_sub_ts3_slice hC0_pos.le hε0 h33 sys hs.1 φ φ
      (hs.2.1 0) (hs.2.1 2) hbdd_om (add_two_pi_mem_stripHalf ha)
      (by show |(0 : ℝ)| ≤ 2 * Real.pi; simp [Real.pi_pos.le])
      (by show |-(2 * Real.pi)| ≤ 2 * Real.pi; rw [abs_neg, abs_of_pos h2pi_pos])
    simp only [max_self, Complex.ofReal_neg, Complex.ofReal_zero, sub_zero, abs_neg,
      abs_of_pos h2pi_pos, Complex.ofReal_mul, Complex.ofReal_ofNat] at hsl
    have hshift_exp : Real.exp (-alphaWeight * |a.re|) ≤
        2 * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) := by
      have htri : |(a + 2 * Real.pi).re| ≤ |a.re| + 2 * Real.pi := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simpa [abs_of_pos Real.pi_pos] using abs_add_le a.re (2 * Real.pi)
      have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
      have h1 : -alphaWeight * |a.re| ≤ alphaWeight * (2 * Real.pi) + (-alphaWeight * |(a + 2 * Real.pi).re|) := by
        nlinarith
      calc Real.exp (-alphaWeight * |a.re|)
          ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |(a + 2 * Real.pi).re|)) :=
            Real.exp_le_exp.mpr h1
        _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) :=
            Real.exp_add _ _
        _ ≤ 2 * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) := by gcongr; exact exp_alpha_two_pi_le_two
    have hnn := norm_nonneg (S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0)
    have hφnn := φ.weightedNorm_nonneg
    have hpi := two_pi_le_eight
    calc Real.exp (-alphaWeight * |a.re|) *
          ‖S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0‖
        ≤ (2 * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|)) *
            ‖S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0‖ :=
          mul_le_mul_of_nonneg_right hshift_exp hnn
      _ = 2 * (Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) *
            ‖S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0‖) := by ring
      _ ≤ 2 * (12 * C0 * ε * φ.weightedNorm * (2 * Real.pi)) := by gcongr
      _ ≤ 2 * (12 * C0 * ε * φ.weightedNorm * 8) := by
          have : 0 ≤ 12 * C0 * ε * φ.weightedNorm := by positivity
          nlinarith
      _ = 192 * C0 * ε * φ.weightedNorm := by ring
  let G : HInftyAlpha := mkHInftyAlpha
    (fun a => S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a + 2 * Real.pi, 0, 0] 0)
    hholo hreal_G ⟨192 * C0 * ε * φ.weightedNorm, hbd_G⟩
  refine ⟨G, fun a ha => mkHInftyAlpha_apply ha, HInftyAlpha.weightedNorm_le G (fun a ha => ?_)⟩
  rw [mkHInftyAlpha_apply ha]; exact hbd_G a ha

/-- `G₃(φ)` in `H^∞_{1/10}`. -/
private noncomputable def G3Of (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) : HInftyAlpha :=
  Classical.choose (n3_G_mk B hM g hgM hε0 hεM h33 φ)

private lemma G3Of_spec (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) :
    (∀ a ∈ stripHalf, G3Of B hM g hgM hε0 hεM h33 φ a =
      lift3Of B hM g hgM hε0 hεM h33 φ ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
      lift3Of B hM g hgM hε0 hεM h33 φ ![a + 2 * Real.pi, 0, 0] 0) ∧
    (G3Of B hM g hgM hε0 hεM h33 φ).weightedNorm ≤ 192 * C0OfN3 B M * ε * φ.weightedNorm :=
  Classical.choose_spec (n3_G_mk B hM g hgM hε0 hεM h33 φ)

/-- Symmetrized `G_{3,sym}(φ)` in `H^∞_{1/10}`. -/
private noncomputable def G3symOf (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) : HInftyAlpha :=
  Classical.choose (mk_symmetrized_HInftyAlpha (G3Of B hM g hgM hε0 hεM h33 φ)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) exp_alpha_two_pi_le_two)

private lemma G3symOf_spec (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) :
    (∀ z ∈ stripHalf, G3symOf B hM g hgM hε0 hεM h33 φ z =
      (1 / 2 : ℂ) * (G3Of B hM g hgM hε0 hεM h33 φ z +
        G3Of B hM g hgM hε0 hεM h33 φ (-z - (2 * Real.pi : ℂ)))) ∧
    (∀ z ∈ stripHalf, G3symOf B hM g hgM hε0 hεM h33 φ (-z - (2 * Real.pi : ℂ)) =
      G3symOf B hM g hgM hε0 hεM h33 φ z) ∧
    (G3symOf B hM g hgM hε0 hεM h33 φ).weightedNorm ≤ 288 * C0OfN3 B M * ε * φ.weightedNorm := by
  have hs := Classical.choose_spec (mk_symmetrized_HInftyAlpha (G3Of B hM g hgM hε0 hεM h33 φ)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) exp_alpha_two_pi_le_two)
  have h1 : ∀ z ∈ stripHalf, G3symOf B hM g hgM hε0 hεM h33 φ z =
      (1 / 2 : ℂ) * (G3Of B hM g hgM hε0 hεM h33 φ z +
        G3Of B hM g hgM hε0 hεM h33 φ (-z - (2 * Real.pi : ℂ))) := fun z hz => by
    have := hs.1 z hz
    simpa only [G3symOf, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
  have h2 : ∀ z ∈ stripHalf, G3symOf B hM g hgM hε0 hεM h33 φ (-z - (2 * Real.pi : ℂ)) =
      G3symOf B hM g hgM hε0 hεM h33 φ z := fun z hz => by
    have := hs.2.1 z hz
    simpa only [G3symOf, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
  refine ⟨h1, h2, hs.2.2.trans ?_⟩
  linarith [(G3Of_spec B hM g hgM hε0 hεM h33 φ).2]

/-- Contraction operator `L₃(φ) = φ₀ - I_{odd}^{(2π)}(G_{3,sym}(φ))`. -/
private noncomputable def L3Of (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (φ : HInftyAlpha) : HInftyAlpha :=
  subHInfty phi0HInfty (diffInverseOddHInfty (2 * Real.pi) (by positivity) (G3symOf B hM g hgM hε0 hεM h33 φ))

private lemma L3Of_props (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h4608 : 4608 * C0OfN3 B M * ε ≤ 1) :
    have h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2 := by
      have : 0 ≤ C0OfN3 B M * ε := mul_nonneg (C0OfN3_pos B hM.le).le hε0
      linarith
    let L := L3Of B hM g hgM hε0 hεM h33
    (∀ φ : HInftyAlpha, IsOddOnStrip φ → IsOddOnStrip (L φ)) ∧
    (∀ φ₁ φ₂ : HInftyAlpha, weightedDiffNorm (L φ₁) (L φ₂) ≤ 2304 * C0OfN3 B M * ε * weightedDiffNorm φ₁ φ₂) ∧
    (∃ φstar : HInftyAlpha,
      IsOddOnStrip φstar ∧ L φstar = φstar ∧
      (∀ ψ : HInftyAlpha, IsOddOnStrip ψ → L ψ = ψ → ψ = φstar) ∧
      weightedDiffNorm φstar phi0HInfty ≤ 4608 * C0OfN3 B M * ε * phi0HInfty.weightedNorm) := by
  have h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2 := by
    have : 0 ≤ C0OfN3 B M * ε := mul_nonneg (C0OfN3_pos B hM.le).le hε0
    linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hphi0_odd : IsOddOnStrip phi0HInfty := fun z hz => by
    rw [phi0HInfty, mkHInftyAlpha_apply (neg_mem_stripHalf hz), mkHInftyAlpha_apply hz]; rfl
  have hodd : ∀ φ : HInftyAlpha, IsOddOnStrip φ → IsOddOnStrip (L3Of B hM g hgM hε0 hεM h33 φ) := fun _ _ =>
    subHInfty_isOdd hphi0_odd (fun z hz => by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply (neg_mem_stripHalf hz),
        mkHInftyAlpha_apply hz, diffInverseOddOp, neg_neg]; ring)
  have hlip : ∀ φ₁ φ₂ : HInftyAlpha,
      weightedDiffNorm (L3Of B hM g hgM hε0 hεM h33 φ₁) (L3Of B hM g hgM hε0 hεM h33 φ₂) ≤
        2304 * C0OfN3 B M * ε * weightedDiffNorm φ₁ φ₂ := by
    intro φ₁ φ₂
    have hG_sub : ∀ z ∈ stripHalf,
        G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂) z =
        G3symOf B hM g hgM hε0 hεM h33 φ₁ z - G3symOf B hM g hgM hε0 hεM h33 φ₂ z := by
      intro z hz
      have hG_pt : ∀ w ∈ stripHalf,
          G3Of B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂) w =
          G3Of B hM g hgM hε0 hεM h33 φ₁ w - G3Of B hM g hgM hε0 hεM h33 φ₂ w := by
        intro w hw
        rw [(G3Of_spec B hM g hgM hε0 hεM h33 _).1 w hw,
          (G3Of_spec B hM g hgM hε0 hεM h33 φ₁).1 w hw,
          (G3Of_spec B hM g hgM hε0 hεM h33 φ₂).1 w hw]
        have hm1 := mem_stripD3 (add_two_pi_mem_stripHalf hw) zero_mem_stripHalf neg_two_pi_mem_stripHalf
        have hm2 := mem_stripD3 (add_two_pi_mem_stripHalf hw) zero_mem_stripHalf zero_mem_stripHalf
        rw [lift3Of_sub B hM g hgM hε0 hεM h33 φ₁ φ₂ hm1, lift3Of_sub B hM g hgM hε0 hεM h33 φ₁ φ₂ hm2]
        ring
      have hz2 : -z - (2 * Real.pi : ℂ) ∈ stripHalf := sub_two_pi_mem_stripHalf (neg_mem_stripHalf hz)
      rw [(G3symOf_spec B hM g hgM hε0 hεM h33 _).1 z hz,
        (G3symOf_spec B hM g hgM hε0 hεM h33 φ₁).1 z hz,
        (G3symOf_spec B hM g hgM hε0 hεM h33 φ₂).1 z hz, hG_pt z hz, hG_pt _ hz2]
      ring
    apply weightedDiffNorm_le
    intro z hz
    have hdiff : L3Of B hM g hgM hε0 hεM h33 φ₁ z - L3Of B hM g hgM hε0 hεM h33 φ₂ z =
        -(diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂)) z) := by
      simp only [L3Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
      rw [diffInverseOddOp_sub_eq hT_two_pi _ _ _ hG_sub hz]; ring
    rw [hdiff, norm_neg]
    have h1 := (diffInverseOddHInfty (2 * Real.pi) h2pi_pos
      (G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂))).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le h2pi_pos (G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂))
    have h3 := diffInverseConst_le_8
    have h4 := (G3symOf_spec B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂)).2.2
    rw [subHInfty_weightedNorm] at h4
    calc Real.exp (-alphaWeight * |z.re|) *
            ‖diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂)) z‖
        ≤ diffInverseConst (2 * Real.pi) * (G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂)).weightedNorm :=
          h1.trans h2
      _ ≤ 8 * (288 * C0OfN3 B M * ε * weightedDiffNorm φ₁ φ₂) :=
          mul_le_mul h3 h4 (G3symOf B hM g hgM hε0 hεM h33 (subHInfty φ₁ φ₂)).weightedNorm_nonneg (by norm_num)
      _ = 2304 * C0OfN3 B M * ε * weightedDiffNorm φ₁ φ₂ := by ring
  refine ⟨hodd, hlip, ?_⟩
  have hhalf : ∀ φ₁ φ₂ : HInftyAlpha, IsOddOnStrip φ₁ → IsOddOnStrip φ₂ →
      weightedDiffNorm (L3Of B hM g hgM hε0 hεM h33 φ₁) (L3Of B hM g hgM hε0 hεM h33 φ₂) ≤
        (1 / 2 : ℝ) * weightedDiffNorm φ₁ φ₂ := fun φ₁ φ₂ _ _ =>
    (hlip φ₁ φ₂).trans (mul_le_mul_of_nonneg_right (by linarith) (weightedDiffNorm_nonneg φ₁ φ₂))
  obtain ⟨φstar, ho, hfix, huniq, hdist⟩ :=
    exists_unique_fixedPoint_HInftyOdd (L3Of B hM g hgM hε0 hεM h33) hodd hhalf phi0HInfty hphi0_odd
  refine ⟨φstar, ho, hfix, huniq, hdist.trans ?_⟩
  have hL0 : weightedDiffNorm (L3Of B hM g hgM hε0 hεM h33 phi0HInfty) phi0HInfty ≤
      2304 * C0OfN3 B M * ε * phi0HInfty.weightedNorm := by
    apply weightedDiffNorm_le; intro z hz
    simp only [L3Of, subHInfty_apply _ _ hz, sub_sub_cancel_left, norm_neg]
    have h1 := (diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G3symOf B hM g hgM hε0 hεM h33 phi0HInfty)).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le h2pi_pos (G3symOf B hM g hgM hε0 hεM h33 phi0HInfty)
    have h3 := diffInverseConst_le_8
    have h4 := (G3symOf_spec B hM g hgM hε0 hεM h33 phi0HInfty).2.2
    calc Real.exp (-alphaWeight * |z.re|) *
            ‖diffInverseOddHInfty (2 * Real.pi) h2pi_pos (G3symOf B hM g hgM hε0 hεM h33 phi0HInfty) z‖
        ≤ diffInverseConst (2 * Real.pi) * (G3symOf B hM g hgM hε0 hεM h33 phi0HInfty).weightedNorm :=
          h1.trans h2
      _ ≤ 8 * (288 * C0OfN3 B M * ε * phi0HInfty.weightedNorm) :=
          mul_le_mul h3 h4 (G3symOf B hM g hgM hε0 hεM h33 phi0HInfty).weightedNorm_nonneg (by norm_num)
      _ = 2304 * C0OfN3 B M * ε * phi0HInfty.weightedNorm := by ring
  linarith

private lemma n3_prop42_qp (B : Psi3BaseData) {M : ℝ} (hM : 0 < M)
    (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεM : ε * M ≤ B.δ1) (h4608 : 4608 * C0OfN3 B M * ε ≤ 1)
    (φstar : HInftyAlpha) (hodd : IsOddOnStrip φstar)
    (h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2)
    (hfix : L3Of B hM g hgM hε0 hεM h33 φstar = φstar) :
    let S := lift3Of B hM g hgM hε0 hεM h33 φstar
    let φang : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m ζ => B.φNF m (eval3 g ε ζ)
    ∀ ξ ∈ stripD 3, ∀ i : Fin 3,
      let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) +
                (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ)
      let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) +
                (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)
      S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - 2 * Real.pi] i - S ξ i = U1 ∧
      S ![ξ 0 + 2 * Real.pi, ξ 1 - 2 * Real.pi, ξ 2] i - S ξ i = U2 := by
  let C0 := C0OfN3 B M
  let sys := mkSys3 B hM.le g hgM hε0 hεM
  let S := lift3Of B hM g hgM hε0 hεM h33 φstar
  let φang : Fin 3 → (Fin 3 → ℂ) → ℂ := fun m ζ => B.φNF m (eval3 g ε ζ)
  have hC0_pos : 0 < C0 := C0OfN3_pos B hM.le
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs := lift3Of_spec B hM g hgM hε0 hεM h33 φstar
  have hsym := lift3Of_symmetries B hM g hgM hε0 hεM h33 φstar
  have hsyms := mkSys3_symmetries B hM.le g hgM hε0 hεM
  have hEv_maps : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ζ hζ => eval3_mem_closed B g hgM hε0 hεM hζ
  have hEv_open : ∀ ζ ∈ stripD 3, eval3 g ε ζ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ζ hζ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ζ hζ)
  have hφ_holo : ∀ i, DifferentiableOn ℂ (φang i) (stripD 3) := fun i =>
    (B.φ_holo i).comp (eval3_diff_on g ε) hEv_open
  have hsin_ne : ∀ i j, i ≠ j → ∀ ζ ∈ stripD 3, Complex.sin (φang j ζ - φang i ζ) ≠ 0 := by
    intro i j hij ζ hζ hz
    have hlo := B.sin_lower i j hij (eval3 g ε ζ) (hEv_maps ζ hζ)
    rw [show B.φNF j (eval3 g ε ζ) - B.φNF i (eval3 g ε ζ) = φang j ζ - φang i ζ from rfl,
      hz, norm_zero] at hlo
    linarith
  let U1fun : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun ζ i =>
    (GammaHex.e1.re : ℂ) * Complex.cos (φang i ζ) + (GammaHex.e1.im : ℂ) * Complex.sin (φang i ζ)
  let U2fun : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun ζ i =>
    (GammaHex.e2.re : ℂ) * Complex.cos (φang i ζ) + (GammaHex.e2.im : ℂ) * Complex.sin (φang i ζ)
  have hU1_sol : IsTSSolution sys U1fun :=
    affine_isTSSolution sys φang hφ_holo hsin_ne (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) GammaHex.e1
  have hU2_sol : IsTSSolution sys U2fun :=
    affine_isTSSolution sys φang hφ_holo hsin_ne (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) GammaHex.e2
  let τ1 : Fin 3 → ℝ := ![2 * Real.pi, 0, -(2 * Real.pi)]
  let τ2 : Fin 3 → ℝ := ![2 * Real.pi, -(2 * Real.pi), 0]
  let D1S : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun ζ i => S (fun k => ζ k + (τ1 k : ℂ)) i - S ζ i - U1fun ζ i
  let D2S : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun ζ i => S (fun k => ζ k + (τ2 k : ℂ)) i - S ζ i - U2fun ζ i
  have hSsh1_sol : IsTSSolution sys (fun ζ m => S (fun k => ζ k + (τ1 k : ℂ)) m) :=
    isTSSolution_shift hs.1 τ1
      (fun i j hij ζ hζ => by simpa [τ1] using (hsyms.1 1 0 (-1) i j hij ζ hζ).1)
      (fun i j hij ζ hζ => by simpa [τ1] using (hsyms.1 1 0 (-1) i j hij ζ hζ).2)
  have hSsh2_sol : IsTSSolution sys (fun ζ m => S (fun k => ζ k + (τ2 k : ℂ)) m) :=
    isTSSolution_shift hs.1 τ2
      (fun i j hij ζ hζ => by simpa [τ2] using (hsyms.1 1 (-1) 0 i j hij ζ hζ).1)
      (fun i j hij ζ hζ => by simpa [τ2] using (hsyms.1 1 (-1) 0 i j hij ζ hζ).2)
  have hD1_sol : IsTSSolution sys D1S := isTSSolution_sub (isTSSolution_sub hSsh1_sol hs.1) hU1_sol
  have hD2_sol : IsTSSolution sys D2S := isTSSolution_sub (isTSSolution_sub hSsh2_sol hs.1) hU2_sol
  -- Axis angle values
  have hφ0_eq_zero : ∀ r0 r1 : ℂ, (![r0, r1, r1] : Fin 3 → ℂ) ∈ closedComplexPolydisk (fun _ => 1) B.δ1 →
      B.φNF 0 ![r0, r1, r1] = 0 := by
    intro r0 r1 hR
    have h := (B.φ_D6 ![r0, r1, r1] hR).1
    have hmat : (![(![r0, r1, r1] : Fin 3 → ℂ) 0, (![r0, r1, r1] : Fin 3 → ℂ) 2,
        (![r0, r1, r1] : Fin 3 → ℂ) 1] : Fin 3 → ℂ) = ![r0, r1, r1] := by ext k; fin_cases k <;> rfl
    rw [hmat] at h; linear_combination (1 / 2 : ℂ) * h
  have hφ0_ax : ∀ a ∈ stripHalf, φang 0 ![a, 0, 0] = 0 := fun a ha => by
    have hm := mem_stripD3 ha zero_mem_stripHalf zero_mem_stripHalf
    have hev : eval3 g ε ![a, 0, 0] = ![1 + (ε : ℂ) * g a, 1 + (ε : ℂ) * g 0, 1 + (ε : ℂ) * g 0] := by
      ext i; fin_cases i <;> rfl
    have hR := hEv_maps _ hm; rw [hev] at hR
    simp only [φang, hev]; exact hφ0_eq_zero _ _ hR
  have hφ0_2pi : ∀ a ∈ stripHalf, φang 0 ![a, 0, (2 * Real.pi : ℂ)] = 0 := fun a ha => by
    have hm := mem_stripD3 ha zero_mem_stripHalf two_pi_mem_stripHalf
    have hgp : g (2 * Real.pi : ℂ) = g 0 := by simpa using g.periodic 0 (by simp [stripOne])
    have hev : eval3 g ε ![a, 0, (2 * Real.pi : ℂ)] =
        ![1 + (ε : ℂ) * g a, 1 + (ε : ℂ) * g 0, 1 + (ε : ℂ) * g 0] := by
      ext i; fin_cases i <;> simp [eval3, hgp]
    have hR := hEv_maps _ hm; rw [hev] at hR
    simp only [φang, hev]; exact hφ0_eq_zero _ _ hR
  have hφ1_ax : ∀ b ∈ stripHalf, φang 1 ![0, b, 0] = (2 * Real.pi / 3 : ℝ) := fun b hb => by
    have hm := mem_stripD3 zero_mem_stripHalf hb zero_mem_stripHalf
    have hR := hEv_maps _ hm
    have h1 := (B.φ_D6 _ hR).2.1
    have hmat : (![eval3 g ε ![0, b, 0] 1, eval3 g ε ![0, b, 0] 2, eval3 g ε ![0, b, 0] 0] : Fin 3 → ℂ) =
        ![1 + (ε : ℂ) * g b, 1 + (ε : ℂ) * g 0, 1 + (ε : ℂ) * g 0] := by ext i; fin_cases i <;> rfl
    have hR' : (![1 + (ε : ℂ) * g b, 1 + (ε : ℂ) * g 0, 1 + (ε : ℂ) * g 0] : Fin 3 → ℂ) ∈
        closedComplexPolydisk (fun _ => 1) B.δ1 := by
      intro i; fin_cases i <;> dsimp; exact hR 1; exact hR 2; exact hR 0
    simp only [φang, h1, hmat, hφ0_eq_zero _ _ hR', zero_add]
  have hφ2_ax : ∀ c ∈ stripHalf, φang 2 ![0, 0, c] = (4 * Real.pi / 3 : ℝ) := fun c hc => by
    have hm := mem_stripD3 zero_mem_stripHalf zero_mem_stripHalf hc
    have hR := hEv_maps _ hm
    have h2 := (B.φ_D6 _ hR).2.2
    have hmat : (![eval3 g ε ![0, 0, c] 2, eval3 g ε ![0, 0, c] 0, eval3 g ε ![0, 0, c] 1] : Fin 3 → ℂ) =
        ![1 + (ε : ℂ) * g c, 1 + (ε : ℂ) * g 0, 1 + (ε : ℂ) * g 0] := by ext i; fin_cases i <;> rfl
    have hR' : (![1 + (ε : ℂ) * g c, 1 + (ε : ℂ) * g 0, 1 + (ε : ℂ) * g 0] : Fin 3 → ℂ) ∈
        closedComplexPolydisk (fun _ => 1) B.δ1 := by
      intro i; fin_cases i <;> dsimp; exact hR 2; exact hR 0; exact hR 1
    simp only [φang, h2, hmat, hφ0_eq_zero _ _ hR', zero_add]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  have hU1_0 : ∀ a ∈ stripHalf, U1fun ![a, 0, 0] 0 = (2 * Real.pi : ℂ) := fun a ha => by
    simp [U1fun, GammaHex, hφ0_ax a ha]
  have hU1_0_2pi : ∀ a ∈ stripHalf, U1fun ![a, 0, (2 * Real.pi : ℂ)] 0 = (2 * Real.pi : ℂ) := fun a ha => by
    simp [U1fun, GammaHex, hφ0_2pi a ha]
  have hU2_0 : ∀ a ∈ stripHalf, U2fun ![a, 0, 0] 0 = (2 * Real.pi : ℂ) := fun a ha => by
    simp [U2fun, GammaHex, hφ0_ax a ha]
  have hU2_0_2pi : ∀ a ∈ stripHalf, U2fun ![a, 0, (2 * Real.pi : ℂ)] 0 = (2 * Real.pi : ℂ) := fun a ha => by
    simp [U2fun, GammaHex, hφ0_2pi a ha]
  have hU1_1 : ∀ b ∈ stripHalf, U1fun ![0, b, 0] 1 = 0 := fun b hb => by
    simp only [U1fun, GammaHex, hφ1_ax b hb]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; field_simp [hs3]; ring
  have hU1_2 : ∀ c ∈ stripHalf, U1fun ![0, 0, c] 2 = -(2 * Real.pi : ℂ) := fun c hc => by
    simp only [U1fun, GammaHex, hφ2_ax c hc]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; field_simp [hs3]; ring
  have hU2_1 : ∀ b ∈ stripHalf, U2fun ![0, b, 0] 1 = -(2 * Real.pi : ℂ) := fun b hb => by
    simp only [U2fun, GammaHex, hφ1_ax b hb]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; field_simp [hs3]; ring
  have hU2_2 : ∀ c ∈ stripHalf, U2fun ![0, 0, c] 2 = 0 := fun c hc => by
    simp only [U2fun, GammaHex, hφ2_ax c hc]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; field_simp [hs3]; ring
  -- Fixed-point equation (F1)
  have hF1 : ∀ a ∈ stripHalf,
      φstar (a + 2 * Real.pi) - φstar a = (2 * Real.pi : ℂ) - G3symOf B hM g hgM hε0 hεM h33 φstar a := by
    intro a ha
    have ha2 := add_two_pi_mem_stripHalf ha
    have hfix_a : φstar a = L3Of B hM g hgM hε0 hεM h33 φstar a := congrArg (fun F : HInftyAlpha => F a) hfix.symm
    have hfix_a2 : φstar (a + 2 * Real.pi) = L3Of B hM g hgM hε0 hεM h33 φstar (a + 2 * Real.pi) :=
      congrArg (fun F : HInftyAlpha => F (a + 2 * Real.pi)) hfix.symm
    rw [hfix_a2, hfix_a]
    simp only [L3Of, subHInfty_apply _ _ ha2, subHInfty_apply _ _ ha,
      phi0HInfty, mkHInftyAlpha_apply ha2, mkHInftyAlpha_apply ha, id_eq, diffInverseOddHInfty]
    obtain ⟨_, Iodd, _, hIodd_eq, _, _, _, _, _, _, _, htele⟩ :=
      (lemma_3_1_difference_inverse_proved (2 * Real.pi) hT_two_pi).2.2 (G3symOf B hM g hgM hε0 hεM h33 φstar)
    have hsym_G : ∀ z ∈ stripHalf, G3symOf B hM g hgM hε0 hεM h33 φstar (-z - ((2 * Real.pi : ℝ) : ℂ)) =
        G3symOf B hM g hgM hε0 hεM h33 φstar z := fun z hz => by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using (G3symOf_spec B hM g hgM hε0 hεM h33 φstar).2.1 z hz
    have ht := htele hsym_G a ha
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at ht
    rw [hIodd_eq (a + 2 * Real.pi) ha2, hIodd_eq a ha] at ht
    linear_combination -ht
  -- Step 1 setup: `δ := subHInfty G3 G3sym`
  let δ : HInftyAlpha := subHInfty (G3Of B hM g hgM hε0 hεM h33 φstar) (G3symOf B hM g hgM hε0 hεM h33 φstar)
  have hD1_ax0 : ∀ a ∈ stripHalf, D1S ![a, 0, 0] 0 = δ a := by
    intro a ha
    have hshift : (fun k => (![a, 0, 0] : Fin 3 → ℂ) k + (τ1 k : ℂ)) = ![a + 2 * Real.pi, 0, -(2 * Real.pi)] := by
      ext k; fin_cases k <;> simp [τ1]
    have hax_a : S ![a, 0, 0] 0 = φstar a := by
      have hv : (![a, 0, 0] : Fin 3 → ℂ) = Pi.single 0 a := by ext k; fin_cases k <;> simp
      rw [hv]; exact hs.2.1 0 a ha
    have hax_a2 : S ![a + 2 * Real.pi, 0, 0] 0 = φstar (a + 2 * Real.pi) := by
      have hv : (![a + 2 * Real.pi, 0, 0] : Fin 3 → ℂ) = Pi.single 0 (a + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp
      rw [hv]; exact hs.2.1 0 _ (add_two_pi_mem_stripHalf ha)
    have hG := (G3Of_spec B hM g hgM hε0 hεM h33 φstar).1 a ha
    have hf1 := hF1 a ha
    simp only [D1S, hshift, hU1_0 a ha, δ, subHInfty_apply _ _ ha]
    change S ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - S ![a, 0, 0] 0 - 2 * Real.pi =
      G3Of B hM g hgM hε0 hεM h33 φstar a - G3symOf B hM g hgM hε0 hεM h33 φstar a
    dsimp only [S] at hax_a hax_a2 ⊢
    linear_combination -hG + hf1 + hax_a2 - hax_a
  have hD1_2pi : ∀ a ∈ stripHalf, D1S ![a, 0, (2 * Real.pi : ℂ)] 0 = -δ a := by
    intro a ha
    have hshift : (fun k => (![a, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) k + (τ1 k : ℂ)) = ![a + 2 * Real.pi, 0, 0] := by
      ext k; fin_cases k <;> simp [τ1]
    have hax_a : S ![a, 0, 0] 0 = φstar a := by
      have hv : (![a, 0, 0] : Fin 3 → ℂ) = Pi.single 0 a := by ext k; fin_cases k <;> simp
      rw [hv]; exact hs.2.1 0 a ha
    have hax_a2 : S ![a + 2 * Real.pi, 0, 0] 0 = φstar (a + 2 * Real.pi) := by
      have hv : (![a + 2 * Real.pi, 0, 0] : Fin 3 → ℂ) = Pi.single 0 (a + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp
      rw [hv]; exact hs.2.1 0 _ (add_two_pi_mem_stripHalf ha)
    have ha_neg : -a - (2 * Real.pi : ℂ) ∈ stripHalf := sub_two_pi_mem_stripHalf (neg_mem_stripHalf ha)
    have hGneg := (G3Of_spec B hM g hgM hε0 hεM h33 φstar).1 (-a - (2 * Real.pi : ℂ)) ha_neg
    have hodd_S : S ![-a, 0, -(2 * Real.pi)] 0 = -S ![a, 0, (2 * Real.pi : ℂ)] 0 := by
      have hm := mem_stripD3 ha zero_mem_stripHalf two_pi_mem_stripHalf
      have h := hsym.2.1 hodd _ hm 0
      have hv : (fun k => -((![a, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) k)) = ![-a, 0, -(2 * Real.pi)] := by
        ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hodd_S0 : S ![-a, 0, 0] 0 = -S ![a, 0, 0] 0 := by
      have hm := mem_stripD3 ha zero_mem_stripHalf zero_mem_stripHalf
      have h := hsym.2.1 hodd _ hm 0
      have hv : (fun k => -((![a, 0, 0] : Fin 3 → ℂ) k)) = ![-a, 0, 0] := by ext k; fin_cases k <;> simp
      rwa [hv] at h
    have hGneg' : G3Of B hM g hgM hε0 hεM h33 φstar (-a - (2 * Real.pi : ℂ)) =
        -(S ![a, 0, (2 * Real.pi : ℂ)] 0 - S ![a, 0, 0] 0) := by
      have hv1 : (![-a - 2 * Real.pi + 2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℂ) = ![-a, 0, -(2 * Real.pi)] := by
        ext k; fin_cases k <;> simp
      have hv2 : (![-a - 2 * Real.pi + 2 * Real.pi, 0, 0] : Fin 3 → ℂ) = ![-a, 0, 0] := by
        ext k; fin_cases k <;> simp
      rw [hv1, hv2] at hGneg
      dsimp only [S] at hodd_S hodd_S0 ⊢
      linear_combination hGneg + hodd_S - hodd_S0
    have hsym_eq := (G3symOf_spec B hM g hgM hε0 hεM h33 φstar).1 a ha
    have hf1 := hF1 a ha
    simp only [D1S, hshift, hU1_0_2pi a ha, δ, subHInfty_apply _ _ ha]
    dsimp only [S] at hax_a hax_a2 hGneg' ⊢
    linear_combination hax_a2 - hax_a + hf1 - hGneg' - 2 * hsym_eq
  -- Swap (0 2) symmetry on S
  have hS_swap02 : ∀ ξ ∈ stripD 3, S ![ξ 2, ξ 1, ξ 0] 2 = S ξ 0 := by
    intro ξ hξ
    have hm1 := mem_stripD3 (hξ 2) (hξ 1) (hξ 0)
    have hSy1 := hsym.2.2.1 _ hm1 2
    have hvSy : (fun k => (![ξ 2, ξ 1, ξ 0] : Fin 3 → ℂ) (permSy3.symm k)) = ![ξ 2, ξ 0, ξ 1] := by
      ext k; fin_cases k <;> rfl
    rw [hvSy, show permSy3 2 = 1 from rfl] at hSy1
    have hm2 := mem_stripD3 (hξ 2) (hξ 0) (hξ 1)
    have hC3_2 := hsym.2.2.2 _ hm2 1
    have hvC3 : (fun k => (![ξ 2, ξ 0, ξ 1] : Fin 3 → ℂ) (permC3_3.symm k)) = ξ := by ext k; fin_cases k <;> rfl
    rw [hvC3, show permC3_3 1 = 0 from rfl] at hC3_2
    dsimp only [S] at hSy1 hC3_2 ⊢
    rw [← hSy1, ← hC3_2]
  have hD1_ax2 : ∀ c ∈ stripHalf, D1S ![0, 0, c] 2 = negNegHInfty δ c := by
    intro c hc
    have hshift : (fun k => (![0, 0, c] : Fin 3 → ℂ) k + (τ1 k : ℂ)) =
        (![(2 * Real.pi : ℂ), 0, c - 2 * Real.pi] : Fin 3 → ℂ) := by
      ext k; fin_cases k <;> simp [τ1, sub_eq_add_neg]
    have hsw1 := hS_swap02 _ (mem_stripD3 (sub_two_pi_mem_stripHalf hc) zero_mem_stripHalf two_pi_mem_stripHalf)
    have hsw2 := hS_swap02 _ (mem_stripD3 hc zero_mem_stripHalf zero_mem_stripHalf)
    have hodd1 := hsym.2.1 hodd _ (mem_stripD3 (add_two_pi_mem_stripHalf (neg_mem_stripHalf hc)) zero_mem_stripHalf neg_two_pi_mem_stripHalf) 0
    have hodd2 := hsym.2.1 hodd _ (mem_stripD3 (neg_mem_stripHalf hc) zero_mem_stripHalf zero_mem_stripHalf) 0
    have hv1 : (fun k => -((![-c + 2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℂ) k)) =
        ![c - 2 * Real.pi, 0, 2 * Real.pi] := by ext k; fin_cases k <;> simp; ring
    have hv2 : (fun k => -((![-c, 0, 0] : Fin 3 → ℂ) k)) = ![c, 0, 0] := by ext k; fin_cases k <;> simp
    rw [hv1] at hodd1; rw [hv2] at hodd2
    have hD1_negc := hD1_ax0 (-c) (neg_mem_stripHalf hc)
    have hsh_negc : (fun k => (![-c, 0, 0] : Fin 3 → ℂ) k + (τ1 k : ℂ)) = ![-c + 2 * Real.pi, 0, -(2 * Real.pi)] := by
      ext k; fin_cases k <;> simp [τ1]
    simp only [D1S, hsh_negc, hU1_0 (-c) (neg_mem_stripHalf hc)] at hD1_negc
    simp only [D1S, hshift, hU1_2 c hc, negNegHInfty_apply δ hc]
    have hv_sw1 : (![(![c - 2 * Real.pi, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) 2,
        (![c - 2 * Real.pi, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) 1,
        (![c - 2 * Real.pi, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) 0] : Fin 3 → ℂ) =
        (![(2 * Real.pi : ℂ), 0, c - 2 * Real.pi] : Fin 3 → ℂ) := by ext k; fin_cases k <;> rfl
    have hv_sw2 : (![(![c, 0, 0] : Fin 3 → ℂ) 2, (![c, 0, 0] : Fin 3 → ℂ) 1,
        (![c, 0, 0] : Fin 3 → ℂ) 0] : Fin 3 → ℂ) = ![0, 0, c] := by ext k; fin_cases k <;> rfl
    rw [hv_sw1] at hsw1; rw [hv_sw2] at hsw2
    dsimp only [S] at hsw1 hsw2 hodd1 hodd2 hD1_negc ⊢
    linear_combination hsw1 - hsw2 + hodd1 - hodd2 - hD1_negc
  -- Slab bound on omega2Pi for any `(2πℤ)`-shifted defect `D = S(· + τ) - S - U_v`
  have hD_bdd : ∀ (τ : Fin 3 → ℝ) (hτ_le : ∀ j, |τ j| ≤ 2 * Real.pi)
      (hSsh_sol : IsTSSolution sys (fun ζ m => S (fun k => ζ k + (τ k : ℂ)) m)) (v : ℂ),
      ∃ M1 : ℝ, ∀ p ∈ omega2Pi,
        let D (ζ : Fin 3 → ℂ) (m : Fin 3) :=
          S (fun k => ζ k + (τ k : ℂ)) m - S ζ m -
            ((v.re : ℂ) * Complex.cos (φang m ζ) + (v.im : ℂ) * Complex.sin (φang m ζ))
        Real.exp (-alphaWeight * |p.1.re|) * max ‖D ![p.1, 0, p.2] 0‖ ‖D ![p.1, 0, p.2] 2‖ ≤ M1 := by
    intro τ hτ_le hSsh_sol v
    let Ssh : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun ζ m => S (fun k => ζ k + (τ k : ℂ)) m
    have hUopen : IsOpen (stripD 3) := by
      have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    let M_S : ℝ := ((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi))) * φstar.weightedNorm
    have hax_mk : ∀ m : Fin 3, ∃ ψ : HInftyAlpha, (∀ z ∈ stripHalf, ψ z = Ssh (Pi.single m z) m) := by
      intro m
      have hholo : DifferentiableOn ℂ (fun z => Ssh (Pi.single m z) m) stripHalf := by
        intro z hz
        have hmem : (fun k => (Pi.single m z : Fin 3 → ℂ) k + (τ k : ℂ)) ∈ stripD 3 := fun k => by
          dsimp only
          by_cases hk : k = m
          · subst hk; rw [Pi.single_eq_same]; exact add_real_mem_stripHalf hz (τ k)
          · rw [Pi.single_eq_of_ne hk, zero_add]; show |((τ k : ℂ)).im| < 1 / 2; simp
        have hmap : DifferentiableAt ℂ (fun w : ℂ => fun k : Fin 3 =>
            (Pi.single m w : Fin 3 → ℂ) k + (τ k : ℂ)) z := by
          rw [differentiableAt_pi]; intro k; by_cases hk : k = m
          · subst hk; simp only [Pi.single_eq_same]
            exact (differentiableAt_id : DifferentiableAt ℂ (fun w : ℂ => w) z).add (differentiableAt_const (τ k : ℂ))
          · simp only [Pi.single_eq_of_ne hk, zero_add]; exact differentiableAt_const (τ k : ℂ)
        exact ((hs.1.1 m).differentiableAt (hUopen.mem_nhds hmem) |>.comp z hmap).differentiableWithinAt
      have hreal_ψ : ∀ z ∈ stripHalf,
          starRingEnd ℂ (Ssh (Pi.single m (starRingEnd ℂ z)) m) = Ssh (Pi.single m z) m := by
        intro z hz
        have hmem : (fun k => (Pi.single m z : Fin 3 → ℂ) k + (τ k : ℂ)) ∈ stripD 3 := fun k => by
          dsimp only
          by_cases hk : k = m
          · subst hk; rw [Pi.single_eq_same]; exact add_real_mem_stripHalf hz (τ k)
          · rw [Pi.single_eq_of_ne hk, zero_add]; show |((τ k : ℂ)).im| < 1 / 2; simp
        have hc := hsym.1 _ hmem m
        have hv : (fun k => starRingEnd ℂ ((Pi.single m z : Fin 3 → ℂ) k + (τ k : ℂ))) =
            (fun k => (Pi.single m (starRingEnd ℂ z) : Fin 3 → ℂ) k + (τ k : ℂ)) := by
          ext k; by_cases hk : k = m <;> simp [hk]
        rwa [hv] at hc
      have hbd_ψ : ∀ z ∈ stripHalf, Real.exp (-alphaWeight * |z.re|) * ‖Ssh (Pi.single m z) m‖ ≤ 2 * M_S := by
        intro z hz
        have hslab : (fun k => (Pi.single m z : Fin 3 → ℂ) k + (τ k : ℂ)) ∈ slabD 3 m (2 * Real.pi) := by
          refine ⟨fun k => ?_, fun k hkm => ?_⟩
          · dsimp only
            by_cases hk : k = m
            · subst hk; rw [Pi.single_eq_same]; exact add_real_mem_stripHalf hz (τ k)
            · rw [Pi.single_eq_of_ne hk, zero_add]; show |((τ k : ℂ)).im| < 1 / 2; simp
          · simpa [hkm] using hτ_le k
        have hb := hs.2.2 m _ hslab m
        have hre_m : ((Pi.single m z : Fin 3 → ℂ) m + (τ m : ℂ)).re = z.re + τ m := by simp
        rw [hre_m] at hb
        have hshift : Real.exp (-alphaWeight * |z.re|) ≤ 2 * Real.exp (-alphaWeight * |z.re + τ m|) := by
          have htri : |z.re + τ m| ≤ |z.re| + 2 * Real.pi :=
            (abs_add_le _ _).trans (by linarith [hτ_le m])
          have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
          have h1 : -alphaWeight * |z.re| ≤ alphaWeight * (2 * Real.pi) + (-alphaWeight * |z.re + τ m|) := by nlinarith
          calc Real.exp (-alphaWeight * |z.re|)
              ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |z.re + τ m|)) := Real.exp_le_exp.mpr h1
            _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |z.re + τ m|) := Real.exp_add _ _
            _ ≤ 2 * Real.exp (-alphaWeight * |z.re + τ m|) := by gcongr; exact exp_alpha_two_pi_le_two
        calc Real.exp (-alphaWeight * |z.re|) * ‖Ssh (Pi.single m z) m‖
            ≤ (2 * Real.exp (-alphaWeight * |z.re + τ m|)) * ‖Ssh (Pi.single m z) m‖ :=
              mul_le_mul_of_nonneg_right hshift (norm_nonneg _)
          _ = 2 * (Real.exp (-alphaWeight * |z.re + τ m|) * ‖Ssh (Pi.single m z) m‖) := by ring
          _ ≤ 2 * M_S := by gcongr
      exact ⟨mkHInftyAlpha (fun z => Ssh (Pi.single m z) m) hholo hreal_ψ ⟨2 * M_S, hbd_ψ⟩,
        fun z hz => mkHInftyAlpha_apply hz⟩
    choose ψax hψax_eq using hax_mk
    obtain ⟨Ssh', hSsh'_sol, hSsh'_ax, hSsh'_bd⟩ :=
      (lemma_3_2_part2_global_volterra_lift_proved (d := 3) (by omega)
        C0 ε (2 * Real.pi) hC0_pos.le hε0 ⟨le_rfl, by linarith [Real.pi_pos]⟩ h33 sys ψax).1
    have hSsh_eq : ∀ ζ ∈ stripD 3, Ssh ζ = Ssh' ζ :=
      lift3Of_uniq B hM g hgM hε0 hεM h33 hSsh_sol hSsh'_sol
        (fun m z hz => by rw [hSsh'_ax m z hz, hψax_eq m z hz])
    let M_sh : ℝ := ((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi))) *
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => (ψax j).weightedNorm))
    have hUv_bd : ∀ ζ ∈ stripD 3, ∀ m : Fin 3,
        ‖(v.re : ℂ) * Complex.cos (φang m ζ) + (v.im : ℂ) * Complex.sin (φang m ζ)‖ ≤
          (|v.re| + |v.im|) * Real.exp 1 := by
      intro ζ hζ m
      have hclose := B.φ_close m (eval3 g ε ζ) (hEv_maps ζ hζ)
      have him : |(φang m ζ).im| < 1 := by
        have h1 : |(φang m ζ).im| = |(φang m ζ - (phi0Base3 m : ℂ)).im| := by simp [φang]
        rw [h1]
        have h2 := Complex.abs_im_le_norm (φang m ζ - (phi0Base3 m : ℂ))
        linarith [Real.pi_lt_four]
      have hcos_le : ‖Complex.cos (φang m ζ)‖ ≤ Real.exp 1 := by
        rw [Complex.cos]
        have h1 : ‖Complex.exp (φang m ζ * Complex.I)‖ ≤ Real.exp 1 := by
          rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp him.le).1])
        have h2 : ‖Complex.exp (-φang m ζ * Complex.I)‖ ≤ Real.exp 1 := by
          rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub, neg_neg]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp him.le).2])
        rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        have htri := (norm_add_le (Complex.exp (φang m ζ * Complex.I)) (Complex.exp (-φang m ζ * Complex.I))).trans (add_le_add h1 h2)
        linarith
      have hsin_le : ‖Complex.sin (φang m ζ)‖ ≤ Real.exp 1 := by
        rw [Complex.sin]
        have h1 : ‖Complex.exp (-φang m ζ * Complex.I)‖ ≤ Real.exp 1 := by
          rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub, neg_neg]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp him.le).2])
        have h2 : ‖Complex.exp (φang m ζ * Complex.I)‖ ≤ Real.exp 1 := by
          rw [Complex.norm_exp]; simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp him.le).1])
        have hnum : ‖(Complex.exp (-φang m ζ * Complex.I) - Complex.exp (φang m ζ * Complex.I)) * Complex.I‖ ≤
            2 * Real.exp 1 := by
          rw [norm_mul, Complex.norm_I, mul_one]; exact (norm_sub_le _ _).trans (by linarith)
        rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; linarith
      calc ‖(v.re : ℂ) * Complex.cos (φang m ζ) + (v.im : ℂ) * Complex.sin (φang m ζ)‖
          ≤ ‖(v.re : ℂ) * Complex.cos (φang m ζ)‖ + ‖(v.im : ℂ) * Complex.sin (φang m ζ)‖ := norm_add_le _ _
        _ = |v.re| * ‖Complex.cos (φang m ζ)‖ + |v.im| * ‖Complex.sin (φang m ζ)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |v.re| * Real.exp 1 + |v.im| * Real.exp 1 := by gcongr
        _ = (|v.re| + |v.im|) * Real.exp 1 := by ring
    refine ⟨M_sh + M_S + (|v.re| + |v.im|) * Real.exp 1, fun p hp => ?_⟩
    have hslab : (![p.1, 0, p.2] : Fin 3 → ℂ) ∈ slabD 3 0 (2 * Real.pi) := by
      refine ⟨mem_stripD3 hp.1 zero_mem_stripHalf hp.2.1, fun i hi => ?_⟩
      fin_cases i <;> dsimp
      · exact absurd rfl hi
      · simp [Real.pi_pos.le]
      · exact hp.2.2
    have hcoord : ∀ m : Fin 3,
        Real.exp (-alphaWeight * |p.1.re|) *
          ‖Ssh ![p.1, 0, p.2] m - S ![p.1, 0, p.2] m -
            ((v.re : ℂ) * Complex.cos (φang m ![p.1, 0, p.2]) +
             (v.im : ℂ) * Complex.sin (φang m ![p.1, 0, p.2]))‖ ≤
          M_sh + M_S + (|v.re| + |v.im|) * Real.exp 1 := by
      intro m
      have h1 : Real.exp (-alphaWeight * |p.1.re|) * ‖Ssh ![p.1, 0, p.2] m‖ ≤ M_sh := by
        rw [hSsh_eq _ hslab.1]
        have hb := hSsh'_bd 0 _ hslab m
        simpa only [Matrix.cons_val_zero] using hb
      have h2 : Real.exp (-alphaWeight * |p.1.re|) * ‖S ![p.1, 0, p.2] m‖ ≤ M_S := by
        have hb := hs.2.2 0 _ hslab m
        simpa only [Matrix.cons_val_zero] using hb
      have h3 : Real.exp (-alphaWeight * |p.1.re|) *
          ‖(v.re : ℂ) * Complex.cos (φang m ![p.1, 0, p.2]) +
           (v.im : ℂ) * Complex.sin (φang m ![p.1, 0, p.2])‖ ≤ (|v.re| + |v.im|) * Real.exp 1 := by
        have hex_le : Real.exp (-alphaWeight * |p.1.re|) ≤ 1 := by
          rw [Real.exp_le_one_iff]; unfold alphaWeight; nlinarith [abs_nonneg p.1.re]
        calc _ ≤ 1 * ((|v.re| + |v.im|) * Real.exp 1) :=
              mul_le_mul hex_le (hUv_bd _ hslab.1 m) (norm_nonneg _) (by positivity)
          _ = (|v.re| + |v.im|) * Real.exp 1 := one_mul _
      have hexp : 0 ≤ Real.exp (-alphaWeight * |p.1.re|) := (Real.exp_pos _).le
      have htri : ‖Ssh ![p.1, 0, p.2] m - S ![p.1, 0, p.2] m -
          ((v.re : ℂ) * Complex.cos (φang m ![p.1, 0, p.2]) +
           (v.im : ℂ) * Complex.sin (φang m ![p.1, 0, p.2]))‖ ≤
          ‖Ssh ![p.1, 0, p.2] m‖ + ‖S ![p.1, 0, p.2] m‖ +
          ‖(v.re : ℂ) * Complex.cos (φang m ![p.1, 0, p.2]) +
           (v.im : ℂ) * Complex.sin (φang m ![p.1, 0, p.2])‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hm := mul_le_mul_of_nonneg_left htri hexp
      linarith
    dsimp only
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    exact max_le (hcoord 0) (hcoord 2)
  have hD1_bdd := hD_bdd τ1 (fun j => by fin_cases j <;> simp [τ1, abs_of_pos Real.pi_pos, Real.pi_pos.le]) hSsh1_sol GammaHex.e1
  have hD2_bdd := hD_bdd τ2 (fun j => by fin_cases j <;> simp [τ2, abs_of_pos Real.pi_pos, Real.pi_pos.le]) hSsh2_sol GammaHex.e2
  -- Conclude Step 1: `δ = 0`
  have hδ_zero : ∀ a ∈ stripHalf, δ a = 0 := by
    have hnorm_le : δ.weightedNorm ≤ 48 * C0 * ε * δ.weightedNorm := by
      apply HInftyAlpha.weightedNorm_le δ
      intro a ha
      have hsl := norm_sub_ts3_slice hC0_pos.le hε0 h33 sys hD1_sol δ (negNegHInfty δ)
        (fun z hz => by
          have hv : (Pi.single 0 z : Fin 3 → ℂ) = ![z, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv]; exact hD1_ax0 z hz)
        (fun z hz => by
          have hv : (Pi.single 2 z : Fin 3 → ℂ) = ![0, 0, z] := by ext k; fin_cases k <;> simp
          rw [hv]; exact hD1_ax2 z hz)
        hD1_bdd ha
        (by show |(0 : ℝ)| ≤ 2 * Real.pi; simp [Real.pi_pos.le])
        (by show |2 * Real.pi| ≤ 2 * Real.pi; rw [abs_of_pos h2pi_pos])
      rw [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
        hD1_2pi a ha, hD1_ax0 a ha] at hsl
      have hmax : max δ.weightedNorm (negNegHInfty δ).weightedNorm = δ.weightedNorm :=
        max_eq_left (negNegHInfty_weightedNorm δ)
      rw [hmax, sub_zero, abs_of_pos h2pi_pos,
        show -δ a - δ a = -(2 : ℂ) * δ a by ring, norm_mul, norm_neg,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hsl
      have hδnn := δ.weightedNorm_nonneg
      have hpi := two_pi_le_eight
      have h96 : 12 * C0 * ε * δ.weightedNorm * (2 * Real.pi) ≤ 96 * C0 * ε * δ.weightedNorm := by
        have : 0 ≤ 12 * C0 * ε * δ.weightedNorm := by positivity
        nlinarith
      linarith
    have hδ0 : δ.weightedNorm = 0 := by
      have : 48 * C0 * ε ≤ 1 / 2 := by linarith
      nlinarith [δ.weightedNorm_nonneg]
    intro a ha
    have h1 := δ.exp_mul_norm_le_weightedNorm ha
    rw [hδ0] at h1
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (norm_nonneg _))
  -- Step 2: `E(a) = S ![a, -2π, 2π] 0 - S ![a, 0, 0] 0 = 0`
  have hE_mk : ∃ E : HInftyAlpha, ∀ a ∈ stripHalf,
      E a = S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0 - S ![a, 0, 0] 0 := by
    have hUopen : IsOpen (stripD 3) := by
      have heq : stripD 3 = Set.pi Set.univ (fun _ => stripHalf) := by ext ξ; simp [stripD, stripHalf]
      rw [heq]; exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_stripHalf)
    have hholo : DifferentiableOn ℂ (fun a => S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0 - S ![a, 0, 0] 0) stripHalf := by
      have h1 : DifferentiableOn ℂ (fun a => S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0) stripHalf := by
        intro a ha
        have hm := mem_stripD3 ha neg_two_pi_mem_stripHalf two_pi_mem_stripHalf
        have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w, -(2 * Real.pi), (2 * Real.pi : ℂ)] : Fin 3 → ℂ)) a := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_id
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        exact ((hs.1.1 0).differentiableAt (hUopen.mem_nhds hm) |>.comp a hmap).differentiableWithinAt
      have h2 : DifferentiableOn ℂ (fun a => S ![a, 0, 0] 0) stripHalf := by
        intro a ha
        have hm := mem_stripD3 ha zero_mem_stripHalf zero_mem_stripHalf
        have hmap : DifferentiableAt ℂ (fun w : ℂ => (![w, 0, 0] : Fin 3 → ℂ)) a := by
          rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp
          · exact differentiableAt_id
          · exact differentiableAt_const _
          · exact differentiableAt_const _
        exact ((hs.1.1 0).differentiableAt (hUopen.mem_nhds hm) |>.comp a hmap).differentiableWithinAt
      exact h1.sub h2
    have hreal_E : ∀ a ∈ stripHalf,
        starRingEnd ℂ (S ![starRingEnd ℂ a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0 - S ![starRingEnd ℂ a, 0, 0] 0) =
        S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0 - S ![a, 0, 0] 0 := by
      intro a ha
      have hc1 := hsym.1 _ (mem_stripD3 ha neg_two_pi_mem_stripHalf two_pi_mem_stripHalf) 0
      have hc2 := hsym.1 _ (mem_stripD3 ha zero_mem_stripHalf zero_mem_stripHalf) 0
      have hv1 : (fun k => starRingEnd ℂ ((![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] : Fin 3 → ℂ) k)) =
          ![starRingEnd ℂ a, -(2 * Real.pi), (2 * Real.pi : ℂ)] := by
        ext k; fin_cases k <;> simp [map_neg, map_mul, map_ofNat]
      have hv2 : (fun k => starRingEnd ℂ ((![a, 0, 0] : Fin 3 → ℂ) k)) = ![starRingEnd ℂ a, 0, 0] := by
        ext k; fin_cases k <;> simp
      rw [hv1] at hc1; rw [hv2] at hc2; rw [map_sub, hc1, hc2]
    have hbdd_E : ∃ C : ℝ, ∀ a ∈ stripHalf,
        Real.exp (-alphaWeight * |a.re|) * ‖S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0 - S ![a, 0, 0] 0‖ ≤ C := by
      refine ⟨2 * (((2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi))) * φstar.weightedNorm), fun a ha => ?_⟩
      have hs1 : (![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] : Fin 3 → ℂ) ∈ slabD 3 0 (2 * Real.pi) := by
        refine ⟨mem_stripD3 ha neg_two_pi_mem_stripHalf two_pi_mem_stripHalf, fun i hi => ?_⟩
        fin_cases i <;> dsimp
        · exact absurd rfl hi
        · simp [abs_of_pos Real.pi_pos]
        · simp [abs_of_pos Real.pi_pos]
      have hs2 : (![a, 0, 0] : Fin 3 → ℂ) ∈ slabD 3 0 (2 * Real.pi) := by
        refine ⟨mem_stripD3 ha zero_mem_stripHalf zero_mem_stripHalf, fun i hi => ?_⟩
        fin_cases i <;> dsimp
        · exact absurd rfl hi
        · simp [Real.pi_pos.le]
        · simp [Real.pi_pos.le]
      have h1 := hs.2.2 0 _ hs1 0
      have h2 := hs.2.2 0 _ hs2 0
      simp only [Matrix.cons_val_zero] at h1 h2
      have hm := mul_le_mul_of_nonneg_left (norm_sub_le (S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0) (S ![a, 0, 0] 0))
        (Real.exp_pos (-alphaWeight * |a.re|)).le
      linarith
    exact ⟨mkHInftyAlpha (fun a => S ![a, -(2 * Real.pi), (2 * Real.pi : ℂ)] 0 - S ![a, 0, 0] 0)
      hholo hreal_E hbdd_E, fun a ha => mkHInftyAlpha_apply ha⟩
  obtain ⟨E, hE_eq⟩ := hE_mk
  have hD2_ax0 : ∀ a ∈ stripHalf, D2S ![a, 0, 0] 0 = 0 := by
    intro a ha
    have hsh1 : (fun k => (![a, 0, 0] : Fin 3 → ℂ) k + (τ1 k : ℂ)) = ![a + 2 * Real.pi, 0, -(2 * Real.pi)] := by
      ext k; fin_cases k <;> simp [τ1]
    have hsh2 : (fun k => (![a, 0, 0] : Fin 3 → ℂ) k + (τ2 k : ℂ)) = ![a + 2 * Real.pi, -(2 * Real.pi), 0] := by
      ext k; fin_cases k <;> simp [τ2]
    have hSy := hsym.2.2.1 _ (mem_stripD3 (add_two_pi_mem_stripHalf ha) zero_mem_stripHalf neg_two_pi_mem_stripHalf) 0
    have hvSy : (fun k => (![a + 2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℂ) (permSy3.symm k)) =
        ![a + 2 * Real.pi, -(2 * Real.pi), 0] := by ext k; fin_cases k <;> rfl
    rw [hvSy, show permSy3 0 = 0 from rfl] at hSy
    have hd1 := hD1_ax0 a ha
    rw [hδ_zero a ha] at hd1
    simp only [D1S, hsh1, hU1_0 a ha] at hd1
    simp only [D2S, hsh2, hU2_0 a ha]
    dsimp only [S] at hSy hd1 ⊢
    rw [hSy]; exact hd1
  have hD2_ax2 : ∀ c ∈ stripHalf, D2S ![0, 0, c] 2 = E c := by
    intro c hc
    have hsh2 : (fun k => (![0, 0, c] : Fin 3 → ℂ) k + (τ2 k : ℂ)) =
        (![(2 * Real.pi : ℂ), -(2 * Real.pi), c] : Fin 3 → ℂ) := by
      ext k; fin_cases k <;> simp [τ2]
    have hsw1 := hS_swap02 _ (mem_stripD3 hc neg_two_pi_mem_stripHalf two_pi_mem_stripHalf)
    have hsw2 := hS_swap02 _ (mem_stripD3 hc zero_mem_stripHalf zero_mem_stripHalf)
    have hv1 : (![(![c, -(2 * Real.pi), (2 * Real.pi : ℂ)] : Fin 3 → ℂ) 2,
        (![c, -(2 * Real.pi), (2 * Real.pi : ℂ)] : Fin 3 → ℂ) 1,
        (![c, -(2 * Real.pi), (2 * Real.pi : ℂ)] : Fin 3 → ℂ) 0] : Fin 3 → ℂ) =
        (![(2 * Real.pi : ℂ), -(2 * Real.pi), c] : Fin 3 → ℂ) := by ext k; fin_cases k <;> rfl
    have hv2 : (![(![c, 0, 0] : Fin 3 → ℂ) 2, (![c, 0, 0] : Fin 3 → ℂ) 1,
        (![c, 0, 0] : Fin 3 → ℂ) 0] : Fin 3 → ℂ) = ![0, 0, c] := by ext k; fin_cases k <;> rfl
    rw [hv1] at hsw1; rw [hv2] at hsw2
    simp only [D2S, hsh2, hU2_2 c hc, sub_zero, hE_eq c hc]
    dsimp only [S] at hsw1 hsw2 ⊢
    rw [hsw1, hsw2]
  have hD2_2pi : ∀ a ∈ stripHalf, D2S ![a, 0, (2 * Real.pi : ℂ)] 0 = E (a + 2 * Real.pi) := by
    intro a ha
    have hsh1 : (fun k => (![a, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) k + (τ1 k : ℂ)) = ![a + 2 * Real.pi, 0, 0] := by
      ext k; fin_cases k <;> simp [τ1]
    have hsh2 : (fun k => (![a, 0, (2 * Real.pi : ℂ)] : Fin 3 → ℂ) k + (τ2 k : ℂ)) =
        ![a + 2 * Real.pi, -(2 * Real.pi), 2 * Real.pi] := by ext k; fin_cases k <;> simp [τ2]
    have hd1 := hD1_2pi a ha
    rw [hδ_zero a ha, neg_zero] at hd1
    simp only [D1S, hsh1, hU1_0_2pi a ha] at hd1
    simp only [D2S, hsh2, hU2_0_2pi a ha, hE_eq (a + 2 * Real.pi) (add_two_pi_mem_stripHalf ha)]
    dsimp only [S] at hd1 ⊢
    linear_combination hd1
  have hE_zero : ∀ a ∈ stripHalf, E a = 0 := by
    let zeroH : HInftyAlpha := subHInfty phi0HInfty phi0HInfty
    have hzero_eq : ∀ z ∈ stripHalf, zeroH z = 0 := fun z hz => by simp [zeroH, subHInfty_apply _ _ hz]
    have hzero_norm : zeroH.weightedNorm = 0 :=
      le_antisymm (HInftyAlpha.weightedNorm_le zeroH (fun z hz => by simp [hzero_eq z hz])) zeroH.weightedNorm_nonneg
    have hnorm_le : E.weightedNorm ≤ 192 * C0 * ε * E.weightedNorm := by
      apply HInftyAlpha.weightedNorm_le E
      intro a ha
      have ha' := sub_two_pi_mem_stripHalf ha
      have hsl := norm_sub_ts3_slice hC0_pos.le hε0 h33 sys hD2_sol zeroH E
        (fun z hz => by
          have hv : (Pi.single 0 z : Fin 3 → ℂ) = ![z, 0, 0] := by ext k; fin_cases k <;> simp
          rw [hv, hzero_eq z hz]; exact hD2_ax0 z hz)
        (fun z hz => by
          have hv : (Pi.single 2 z : Fin 3 → ℂ) = ![0, 0, z] := by ext k; fin_cases k <;> simp
          rw [hv]; exact hD2_ax2 z hz)
        hD2_bdd ha'
        (by show |(0 : ℝ)| ≤ 2 * Real.pi; simp [Real.pi_pos.le])
        (by show |2 * Real.pi| ≤ 2 * Real.pi; rw [abs_of_pos h2pi_pos])
      rw [Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
        hD2_2pi _ ha', hD2_ax0 _ ha', sub_zero, sub_add_cancel, hzero_norm,
        max_eq_right E.weightedNorm_nonneg, sub_zero, abs_of_pos h2pi_pos] at hsl
      have hshift_exp : Real.exp (-alphaWeight * |a.re|) ≤
          2 * Real.exp (-alphaWeight * |(a - 2 * Real.pi).re|) := by
        have htri : |(a - 2 * Real.pi).re| ≤ |a.re| + 2 * Real.pi := by
          rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          simpa [abs_of_pos Real.pi_pos] using abs_sub a.re (2 * Real.pi)
        have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
        have h1 : -alphaWeight * |a.re| ≤ alphaWeight * (2 * Real.pi) + (-alphaWeight * |(a - 2 * Real.pi).re|) := by nlinarith
        calc Real.exp (-alphaWeight * |a.re|)
            ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |(a - 2 * Real.pi).re|)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |(a - 2 * Real.pi).re|) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-alphaWeight * |(a - 2 * Real.pi).re|) := by gcongr; exact exp_alpha_two_pi_le_two
      have hpi := two_pi_le_eight
      have hEnn := E.weightedNorm_nonneg
      calc Real.exp (-alphaWeight * |a.re|) * ‖E a‖
          ≤ (2 * Real.exp (-alphaWeight * |(a - 2 * Real.pi).re|)) * ‖E a‖ :=
            mul_le_mul_of_nonneg_right hshift_exp (norm_nonneg _)
        _ = 2 * (Real.exp (-alphaWeight * |(a - 2 * Real.pi).re|) * ‖E a‖) := by ring
        _ ≤ 2 * (12 * C0 * ε * E.weightedNorm * (2 * Real.pi)) := by gcongr
        _ ≤ 2 * (12 * C0 * ε * E.weightedNorm * 8) := by
            have : 0 ≤ 12 * C0 * ε * E.weightedNorm := by positivity
            nlinarith
        _ = 192 * C0 * ε * E.weightedNorm := by ring
    have hE0 : E.weightedNorm = 0 := by
      have : 192 * C0 * ε ≤ 1 / 2 := by linarith
      nlinarith [E.weightedNorm_nonneg]
    intro a ha
    have h1 := E.exp_mul_norm_le_weightedNorm ha
    rw [hE0] at h1
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (norm_nonneg _))
  -- Remaining axes `D1S ![0, b, 0] 1 = 0` and `D2S ![0, b, 0] 1 = 0`
  have hD1_ax1 : ∀ b ∈ stripHalf, D1S ![0, b, 0] 1 = 0 := by
    intro b hb
    have hsh1 : (fun k => (![0, b, 0] : Fin 3 → ℂ) k + (τ1 k : ℂ)) =
        (![(2 * Real.pi : ℂ), b, -(2 * Real.pi)] : Fin 3 → ℂ) := by
      ext k; fin_cases k <;> simp [τ1]
    have hC1 := hsym.2.2.2 _ (mem_stripD3 two_pi_mem_stripHalf hb neg_two_pi_mem_stripHalf) 1
    have hC2 := hsym.2.2.2 _ (mem_stripD3 zero_mem_stripHalf hb zero_mem_stripHalf) 1
    have hv1 : (fun k => (![(2 * Real.pi : ℂ), b, -(2 * Real.pi)] : Fin 3 → ℂ) (permC3_3.symm k)) =
        ![b, -(2 * Real.pi), 2 * Real.pi] := by ext k; fin_cases k <;> rfl
    have hv2 : (fun k => (![0, b, 0] : Fin 3 → ℂ) (permC3_3.symm k)) = ![b, 0, 0] := by ext k; fin_cases k <;> rfl
    rw [hv1, show permC3_3 1 = 0 from rfl] at hC1
    rw [hv2, show permC3_3 1 = 0 from rfl] at hC2
    simp only [D1S, hsh1, hU1_1 b hb, sub_zero]
    dsimp only [S] at hC1 hC2 ⊢
    rw [← hC1, ← hC2, ← hE_eq b hb]
    exact hE_zero b hb
  have hD2_ax1 : ∀ b ∈ stripHalf, D2S ![0, b, 0] 1 = 0 := by
    intro b hb
    have hsh1 : (fun k => (![0, 0, b] : Fin 3 → ℂ) k + (τ1 k : ℂ)) =
        (![(2 * Real.pi : ℂ), 0, b - 2 * Real.pi] : Fin 3 → ℂ) := by
      ext k; fin_cases k <;> simp [τ1, sub_eq_add_neg]
    have hsh2 : (fun k => (![0, b, 0] : Fin 3 → ℂ) k + (τ2 k : ℂ)) =
        (![(2 * Real.pi : ℂ), b - 2 * Real.pi, 0] : Fin 3 → ℂ) := by
      ext k; fin_cases k <;> simp [τ2, sub_eq_add_neg]
    have hSy1 := hsym.2.2.1 _ (mem_stripD3 two_pi_mem_stripHalf zero_mem_stripHalf (sub_two_pi_mem_stripHalf hb)) 2
    have hSy2 := hsym.2.2.1 _ (mem_stripD3 zero_mem_stripHalf zero_mem_stripHalf hb) 2
    have hv1 : (fun k => (![(2 * Real.pi : ℂ), 0, b - 2 * Real.pi] : Fin 3 → ℂ) (permSy3.symm k)) =
        (![(2 * Real.pi : ℂ), b - 2 * Real.pi, 0] : Fin 3 → ℂ) := by ext k; fin_cases k <;> rfl
    have hv2 : (fun k => (![0, 0, b] : Fin 3 → ℂ) (permSy3.symm k)) = ![0, b, 0] := by ext k; fin_cases k <;> rfl
    rw [hv1, show permSy3 2 = 1 from rfl] at hSy1
    rw [hv2, show permSy3 2 = 1 from rfl] at hSy2
    have hd1 := hD1_ax2 b hb
    rw [negNegHInfty_apply δ hb, hδ_zero (-b) (neg_mem_stripHalf hb), neg_zero] at hd1
    simp only [D1S, hsh1, hU1_2 b hb] at hd1
    simp only [D2S, hsh2, hU2_1 b hb]
    dsimp only [S] at hSy1 hSy2 hd1 ⊢
    rw [hSy1, hSy2]; exact hd1
  have hD1_zero : ∀ ζ ∈ stripD 3, D1S ζ = 0 :=
    lift3Of_uniq B hM g hgM hε0 hεM h33 hD1_sol (isTSSolution_zero sys) (fun m z hz => by
      fin_cases m <;> dsimp
      · have hv : (Pi.single 0 z : Fin 3 → ℂ) = ![z, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax0 z hz, hδ_zero z hz]
      · have hv : (Pi.single 1 z : Fin 3 → ℂ) = ![0, z, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax1 z hz]
      · have hv : (Pi.single 2 z : Fin 3 → ℂ) = ![0, 0, z] := by ext k; fin_cases k <;> simp
        rw [hv, hD1_ax2 z hz, negNegHInfty_apply δ hz, hδ_zero (-z) (neg_mem_stripHalf hz), neg_zero])
  have hD2_zero : ∀ ζ ∈ stripD 3, D2S ζ = 0 :=
    lift3Of_uniq B hM g hgM hε0 hεM h33 hD2_sol (isTSSolution_zero sys) (fun m z hz => by
      fin_cases m <;> dsimp
      · have hv : (Pi.single 0 z : Fin 3 → ℂ) = ![z, 0, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD2_ax0 z hz]
      · have hv : (Pi.single 1 z : Fin 3 → ℂ) = ![0, z, 0] := by ext k; fin_cases k <;> simp
        rw [hv, hD2_ax1 z hz]
      · have hv : (Pi.single 2 z : Fin 3 → ℂ) = ![0, 0, z] := by ext k; fin_cases k <;> simp
        rw [hv, hD2_ax2 z hz, hE_zero z hz])
  dsimp only
  intro ξ hξ i
  have h1 := congrFun (hD1_zero ξ hξ) i
  have h2 := congrFun (hD2_zero ξ hξ) i
  have hv1 : (fun k => ξ k + (τ1 k : ℂ)) = ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - 2 * Real.pi] := by
    ext k; fin_cases k <;> simp [τ1, sub_eq_add_neg]
  have hv2 : (fun k => ξ k + (τ2 k : ℂ)) = ![ξ 0 + 2 * Real.pi, ξ 1 - 2 * Real.pi, ξ 2] := by
    ext k; fin_cases k <;> simp [τ2, sub_eq_add_neg]
  simp only [D1S, hv1, Pi.zero_apply] at h1
  simp only [D2S, hv2, Pi.zero_apply] at h2
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

private lemma complex_trig_lip_stripOne {w₁ w₂ : ℂ} (hw₁ : |w₁.im| ≤ 1) (hw₂ : |w₂.im| ≤ 1) :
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
    intro w hw
    have hw' : |w.im| ≤ 1 := hw
    rw [Complex.sin]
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
    intro w hw
    have hw' : |w.im| ≤ 1 := hw
    rw [Complex.cos]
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
    rw [heq]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos 1).le (fun v => ?_)
    have hfd : fderiv ℂ Complex.cos w v = -Complex.sin w * v := by
      have := (Complex.hasDerivAt_cos w).hasFDerivAt.fderiv
      rw [this]; simp [mul_comm]
    change ‖fderiv ℂ Complex.cos w v‖ ≤ _
    rw [hfd, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hsin_bd w hw) (norm_nonneg v)
  · refine hconv.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (Complex.differentiableAt_sin).restrictScalars ℝ)
      (fun w hw => ?_) hw₂ hw₁
    have heq : fderiv ℝ Complex.sin w = (fderiv ℂ Complex.sin w).restrictScalars ℝ :=
      (Complex.differentiableAt_sin.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [heq]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos 1).le (fun v => ?_)
    have hfd : fderiv ℂ Complex.sin w v = Complex.cos w * v := by
      have := (Complex.hasDerivAt_sin w).hasFDerivAt.fderiv
      rw [this]; simp [mul_comm]
    change ‖fderiv ℂ Complex.sin w v‖ ≤ _
    rw [hfd, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcos_bd w hw) (norm_nonneg v)

private lemma n3_lipschitz_props (B : Psi3BaseData) {M : ℝ} (hM : 0 < M) :
    let C0 : ℝ := C0OfN3 B M
    let ε0 : ℝ := min (B.δ1 / M) (1 / (4608 * C0))
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ∀ (g₁ g₂ : AdmissibleProfile) (hg₁ : ∀ z ∈ stripOne, ‖g₁ z‖ ≤ M)
        (hg₂ : ∀ z ∈ stripOne, ‖g₂ z‖ ≤ M) (Δg : ℝ),
        0 ≤ Δg → (∀ z ∈ stripOne, ‖g₁ z - g₂ z‖ ≤ Δg) →
        ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0)
          (hεM : ε * M ≤ B.δ1) (h33 : 33 * C0 * ε ≤ 1 / 2)
          (φ1 φ2 : HInftyAlpha),
          L3Of B hM g₁ hg₁ hε.1.le hεM h33 φ1 = φ1 →
          L3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 = φ2 →
          weightedDiffNorm φ2 phi0HInfty ≤ 4608 * C0 * ε * phi0HInfty.weightedNorm →
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
            ‖(mkSys3 B hM.le g₁ hg₁ hε.1.le hεM).Γcoef i j ξ -
             (mkSys3 B hM.le g₂ hg₂ hε.1.le hεM).Γcoef i j ξ‖ ≤ K_lip * ε * Δg ∧
            ‖(mkSys3 B hM.le g₁ hg₁ hε.1.le hεM).cCoef i j ξ -
             (mkSys3 B hM.le g₂ hg₂ hε.1.le hεM).cCoef i j ξ‖ ≤ K_lip * ε * Δg) ∧
          weightedDiffNorm φ1 φ2 ≤ K_lip * ε * Δg := by
  intro C0 ε0
  have hC0_pos : 0 < C0 := C0OfN3_pos B hM.le
  have hε0_pos : 0 < ε0 := lt_min (div_pos B.hδ1_pos hM) (by positivity)
  have h4608 : 4608 * C0 * ε0 ≤ 1 := by
    have hle : ε0 ≤ 1 / (4608 * C0) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4608 * C0)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let K_c : ℝ := 2 * Real.exp 1 * B.Kφ
  let K_Γ : ℝ := 2 * (4 * B.Mφ_der + 4 * M * B.Kφ_der * ε0) + 16 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0
  let M_phi_bd : ℝ := 2 * phi0HInfty.weightedNorm
  let M_S2 : ℝ := 8 * M_phi_bd
  let K_G : ℝ := 2 * (2 * (2 * (2 * Real.pi + 1 / 2) + 11) * (3 * K_Γ + C0 * ε0 * K_c) * M_S2)
  let K_φ : ℝ := 24 * K_G
  let K_lip : ℝ := max (max K_Γ K_c) K_φ
  have hKc_nn : 0 ≤ K_c := by have := B.hKφ_nonneg; positivity
  have hKΓ_nn : 0 ≤ K_Γ := by
    have := B.hMφ_der_nonneg; have := B.hKφ_der_nonneg; have := B.hKφ_nonneg; positivity
  have hKG_nn : 0 ≤ K_G := by have := phi0HInfty.weightedNorm_nonneg; positivity
  have hKφ_nn : 0 ≤ K_φ := by positivity
  refine ⟨K_lip, le_trans hKφ_nn (le_max_right _ _), ?_⟩
  intro g₁ g₂ hg₁ hg₂ Δg hΔg hdiff ε hε hεM h33 φ1 φ2 hfix1 hfix2 hdist2
  let sys₁ := mkSys3 B hM.le g₁ hg₁ hε.1.le hεM
  let sys₂ := mkSys3 B hM.le g₂ hg₂ hε.1.le hεM
  have hEv₁ : ∀ ξ ∈ stripD 3, eval3 g₁ ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval3_mem_closed B g₁ hg₁ hε.1.le hεM hξ
  have hEv₂ : ∀ ξ ∈ stripD 3, eval3 g₂ ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval3_mem_closed B g₂ hg₂ hε.1.le hεM hξ
  have hEv_diff : ∀ ξ ∈ stripD 3, ‖eval3 g₁ ε ξ - eval3 g₂ ε ξ‖ ≤ ε * Δg := by
    intro ξ hξ
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.1.le hΔg)]
    intro j
    have hj1 : ξ j ∈ stripOne := lt_trans (hξ j) (by norm_num)
    have heq : (eval3 g₁ ε ξ - eval3 g₂ ε ξ) j = (ε : ℂ) * (g₁ (ξ j) - g₂ (ξ j)) := by simp [eval3]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
    exact mul_le_mul_of_nonneg_left (hdiff _ hj1) hε.1.le
  have hder_diff := holo_stripOne_diff_scaled_deriv_bound g₁.holo g₂.holo hΔg hdiff
    (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hsc₂ := admissible_scaled_bounds g₂ hM.le hg₂ (s := 1) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hΔ_coeffs : ∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
      ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_Γ * ε * Δg ∧
      ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_c * ε * Δg := by
    intro i j hij ξ hξ
    have hφ_im : ∀ g' (hg' : ∀ z ∈ stripOne, ‖g' z‖ ≤ M) (m : Fin 3),
        |(B.φNF m (eval3 g' ε ξ)).im| ≤ 1 / 2 := by
      intro g' hg' m
      have hcl := B.φ_close m (eval3 g' ε ξ) (eval3_mem_closed B g' hg' hε.1.le hεM hξ)
      have h1 : |(B.φNF m (eval3 g' ε ξ)).im| = |(B.φNF m (eval3 g' ε ξ) - (phi0Base3 m : ℂ)).im| := by simp
      rw [h1]
      linarith [Complex.abs_im_le_norm (B.φNF m (eval3 g' ε ξ) - (phi0Base3 m : ℂ)), Real.pi_lt_four]
    have hw₁ : |(B.φNF j (eval3 g₁ ε ξ) - B.φNF i (eval3 g₁ ε ξ)).im| ≤ 1 := by
      rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith [hφ_im g₁ hg₁ j, hφ_im g₁ hg₁ i])
    have hw₂ : |(B.φNF j (eval3 g₂ ε ξ) - B.φNF i (eval3 g₂ ε ξ)).im| ≤ 1 := by
      rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith [hφ_im g₂ hg₂ j, hφ_im g₂ hg₂ i])
    have hφ_diff : ∀ m, ‖B.φNF m (eval3 g₁ ε ξ) - B.φNF m (eval3 g₂ ε ξ)‖ ≤ B.Kφ * (ε * Δg) := fun m =>
      (B.φ_lip m _ (hEv₁ ξ hξ) _ (hEv₂ ξ hξ)).trans
        (mul_le_mul_of_nonneg_left (hEv_diff ξ hξ) B.hKφ_nonneg)
    have harg_diff : ‖(B.φNF j (eval3 g₁ ε ξ) - B.φNF i (eval3 g₁ ε ξ)) -
        (B.φNF j (eval3 g₂ ε ξ) - B.φNF i (eval3 g₂ ε ξ))‖ ≤ 2 * B.Kφ * (ε * Δg) := by
      rw [show (B.φNF j (eval3 g₁ ε ξ) - B.φNF i (eval3 g₁ ε ξ)) -
          (B.φNF j (eval3 g₂ ε ξ) - B.φNF i (eval3 g₂ ε ξ)) =
          (B.φNF j (eval3 g₁ ε ξ) - B.φNF j (eval3 g₂ ε ξ)) -
          (B.φNF i (eval3 g₁ ε ξ) - B.φNF i (eval3 g₂ ε ξ)) by ring]
      exact (norm_sub_le _ _).trans (by linarith [hφ_diff j, hφ_diff i])
    have htl := complex_trig_lip_stripOne hw₁ hw₂
    have hc_bound : ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_c * ε * Δg := by
      change ‖Complex.cos (B.φNF j (eval3 g₁ ε ξ) - B.φNF i (eval3 g₁ ε ξ)) -
        Complex.cos (B.φNF j (eval3 g₂ ε ξ) - B.φNF i (eval3 g₂ ε ξ))‖ ≤ _
      calc _ ≤ Real.exp 1 * (2 * B.Kφ * (ε * Δg)) :=
            htl.1.trans (mul_le_mul_of_nonneg_left harg_diff (Real.exp_pos 1).le)
        _ = K_c * ε * Δg := by simp only [K_c]; ring
    have hsin_bound : ‖Complex.sin (B.φNF j (eval3 g₁ ε ξ) - B.φNF i (eval3 g₁ ε ξ)) -
        Complex.sin (B.φNF j (eval3 g₂ ε ξ) - B.φNF i (eval3 g₂ ε ξ))‖ ≤
        (2 * Real.exp 1 * B.Kφ) * (ε * Δg) := by
      calc _ ≤ Real.exp 1 * (2 * B.Kφ * (ε * Δg)) :=
            htl.2.trans (mul_le_mul_of_nonneg_left harg_diff (Real.exp_pos 1).le)
        _ = (2 * Real.exp 1 * B.Kφ) * (ε * Δg) := by ring
    have hfd1 := fderiv_comp_eval3 (B.φ_holo i) g₁ ε hξ (closedComplexPolydisk_subset_open B.hδ1_lt (hEv₁ ξ hξ)) j
    have hfd2 := fderiv_comp_eval3 (B.φ_holo i) g₂ ε hξ (closedComplexPolydisk_subset_open B.hδ1_lt (hEv₂ ξ hξ)) j
    let N1 := fderiv ℂ (fun η => B.φNF i (eval3 g₁ ε η)) ξ (Pi.single j 1)
    let N2 := fderiv ℂ (fun η => B.φNF i (eval3 g₂ ε η)) ξ (Pi.single j 1)
    let D1 := Complex.sin (B.φNF j (eval3 g₁ ε ξ) - B.φNF i (eval3 g₁ ε ξ))
    let D2 := Complex.sin (B.φNF j (eval3 g₂ ε ξ) - B.φNF i (eval3 g₂ ε ξ))
    have hd_g : ‖deriv g₁ (ξ j) - deriv g₂ (ξ j)‖ ≤ 4 * Δg := by
      have h := hder_diff.2 (ξ j) (hξ j)
      simp only [Complex.ofReal_one, one_mul] at h; linarith
    have hd_g2 : ‖deriv g₂ (ξ j)‖ ≤ 4 * M := by
      have h := hsc₂.2.2.2 (ξ j) (hξ j)
      simp only [Complex.ofReal_one, one_mul] at h; linarith
    have hN1_sub_N2 : ‖N1 - N2‖ ≤ (4 * B.Mφ_der + 4 * M * B.Kφ_der * ε0) * (ε * Δg) := by
      have hsplit : N1 - N2 =
          fderiv ℂ (B.φNF i) (eval3 g₁ ε ξ) (Pi.single j 1) * ((ε : ℂ) * (deriv g₁ (ξ j) - deriv g₂ (ξ j))) +
          (fderiv ℂ (B.φNF i) (eval3 g₁ ε ξ) (Pi.single j 1) -
            fderiv ℂ (B.φNF i) (eval3 g₂ ε ξ) (Pi.single j 1)) * ((ε : ℂ) * deriv g₂ (ξ j)) := by
        simp only [N1, N2, hfd1, hfd2]; ring
      rw [hsplit]
      have hM1 := B.hMφ_der_nonneg
      have hK1 := B.hKφ_der_nonneg
      have hεnn : 0 ≤ ε := hε.1.le
      have h1 : ‖fderiv ℂ (B.φNF i) (eval3 g₁ ε ξ) (Pi.single j 1) *
          ((ε : ℂ) * (deriv g₁ (ξ j) - deriv g₂ (ξ j)))‖ ≤ 4 * B.Mφ_der * (ε * Δg) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have hbd := B.φ_der_bound i j (eval3 g₁ ε ξ) (hEv₁ ξ hξ)
        calc _ ≤ B.Mφ_der * (ε * (4 * Δg)) := by gcongr
          _ = 4 * B.Mφ_der * (ε * Δg) := by ring
      have h2 : ‖(fderiv ℂ (B.φNF i) (eval3 g₁ ε ξ) (Pi.single j 1) -
          fderiv ℂ (B.φNF i) (eval3 g₂ ε ξ) (Pi.single j 1)) * ((ε : ℂ) * deriv g₂ (ξ j))‖ ≤
          4 * M * B.Kφ_der * ε0 * (ε * Δg) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
        have hdl := (B.φ_der_lip i j _ (hEv₁ ξ hξ) _ (hEv₂ ξ hξ)).trans
          (mul_le_mul_of_nonneg_left (hEv_diff ξ hξ) hK1)
        calc _ ≤ (B.Kφ_der * (ε * Δg)) * (ε * (4 * M)) := by gcongr
          _ = 4 * M * B.Kφ_der * ε * (ε * Δg) := by ring
          _ ≤ 4 * M * B.Kφ_der * ε0 * (ε * Δg) := by
              have : 0 ≤ 4 * M * B.Kφ_der * (ε * Δg) := by positivity
              nlinarith only [hε.2, this]
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    have hN2_bd : ‖N2‖ ≤ 4 * M * B.Mφ_der * ε := by
      have hεnn : 0 ≤ ε := hε.1.le
      rw [show N2 = fderiv ℂ (B.φNF i) (eval3 g₂ ε ξ) (Pi.single j 1) * ((ε : ℂ) * deriv g₂ (ξ j)) from hfd2,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hεnn]
      have hbd := B.φ_der_bound i j (eval3 g₂ ε ξ) (hEv₂ ξ hξ)
      have hM1 := B.hMφ_der_nonneg
      calc _ ≤ B.Mφ_der * (ε * (4 * M)) := by gcongr
        _ = 4 * M * B.Mφ_der * ε := by ring
    have hD1_lo : (1 / 2 : ℝ) ≤ ‖D1‖ := B.sin_lower i j hij (eval3 g₁ ε ξ) (hEv₁ ξ hξ)
    have hD2_lo : (1 / 2 : ℝ) ≤ ‖D2‖ := B.sin_lower i j hij (eval3 g₂ ε ξ) (hEv₂ ξ hξ)
    have hD1_ne : D1 ≠ 0 := fun h => by rw [h, norm_zero] at hD1_lo; linarith
    have hD2_ne : D2 ≠ 0 := fun h => by rw [h, norm_zero] at hD2_lo; linarith
    have hΓ_bound : ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_Γ * ε * Δg := by
      change ‖N1 / D1 - N2 / D2‖ ≤ _
      have hdiv : N1 / D1 - N2 / D2 = (N1 - N2) / D1 - N2 * (D1 - D2) / (D1 * D2) := by
        field_simp [hD1_ne, hD2_ne]; ring
      rw [hdiv]
      have hM1 := B.hMφ_der_nonneg
      have hK1 := B.hKφ_der_nonneg
      have hKφn := B.hKφ_nonneg
      have hεnn : 0 ≤ ε := hε.1.le
      have ht1 : ‖(N1 - N2) / D1‖ ≤ 2 * (4 * B.Mφ_der + 4 * M * B.Kφ_der * ε0) * (ε * Δg) := by
        rw [norm_div]
        calc ‖N1 - N2‖ / ‖D1‖ ≤ ((4 * B.Mφ_der + 4 * M * B.Kφ_der * ε0) * (ε * Δg)) / (1 / 2 : ℝ) := by gcongr
          _ = 2 * (4 * B.Mφ_der + 4 * M * B.Kφ_der * ε0) * (ε * Δg) := by ring
      have ht2 : ‖N2 * (D1 - D2) / (D1 * D2)‖ ≤
          16 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0 * (ε * Δg) := by
        rw [norm_div, norm_mul, norm_mul]
        have hden : (1 / 4 : ℝ) ≤ ‖D1‖ * ‖D2‖ := by nlinarith only [hD1_lo, hD2_lo]
        calc ‖N2‖ * ‖D1 - D2‖ / (‖D1‖ * ‖D2‖)
            ≤ (4 * M * B.Mφ_der * ε * ((2 * Real.exp 1 * B.Kφ) * (ε * Δg))) / (1 / 4 : ℝ) := by gcongr
          _ = 16 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε * (ε * Δg) := by ring
          _ ≤ 16 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0 * (ε * Δg) := by
              have : 0 ≤ 16 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * (ε * Δg) := by positivity
              nlinarith only [hε.2, this]
      calc ‖(N1 - N2) / D1 - N2 * (D1 - D2) / (D1 * D2)‖
          ≤ ‖(N1 - N2) / D1‖ + ‖N2 * (D1 - D2) / (D1 * D2)‖ := norm_sub_le _ _
        _ ≤ 2 * (4 * B.Mφ_der + 4 * M * B.Kφ_der * ε0) * (ε * Δg) +
            16 * M * B.Mφ_der * (2 * Real.exp 1 * B.Kφ) * ε0 * (ε * Δg) := add_le_add ht1 ht2
        _ = K_Γ * ε * Δg := by simp only [K_Γ]; ring
    exact ⟨hΓ_bound, hc_bound⟩
  -- Perturbation bound on `lift3Of φ2` and fixed-point stability `‖φ1 - φ2‖ ≤ K_φ ε Δg`
  have hφ2_bd : φ2.weightedNorm ≤ M_phi_bd := by
    have htri : φ2.weightedNorm ≤ weightedDiffNorm φ2 phi0HInfty + phi0HInfty.weightedNorm := by
      apply HInftyAlpha.weightedNorm_le φ2; intro z hz
      have h1 := exp_mul_norm_sub_le_weightedDiffNorm φ2 phi0HInfty hz
      have h2 := phi0HInfty.exp_mul_norm_le_weightedNorm hz
      have ht : ‖φ2 z‖ ≤ ‖φ2 z - phi0HInfty z‖ + ‖phi0HInfty z‖ := by
        simpa using norm_add_le (φ2 z - phi0HInfty z) (phi0HInfty z)
      have hm := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-alphaWeight * |z.re|)).le
      linarith only [h1, h2, hm]
    have h4608' : 4608 * C0 * ε ≤ 1 := by nlinarith only [hε.2, h4608, hC0_pos]
    have hmul : 4608 * C0 * ε * phi0HInfty.weightedNorm ≤ phi0HInfty.weightedNorm := by
      nlinarith only [h4608', phi0HInfty.weightedNorm_nonneg]
    simp only [M_phi_bd]; linarith only [htri, hdist2, hmul]
  have hs1_φ2 := lift3Of_spec B hM g₁ hg₁ hε.1.le hεM h33 φ2
  have hs2_φ2 := lift3Of_spec B hM g₂ hg₂ hε.1.le hεM h33 φ2
  have hS2_bd : ∀ ξ ∈ slabD 3 0 (2 * Real.pi), ∀ m : Fin 3,
      Real.exp (-alphaWeight * |(ξ 0).re|) * ‖lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ξ m‖ ≤ M_S2 := by
    intro ξ hξ m
    have h := hs2_φ2.2.2 0 ξ hξ m
    have hA3 : (2 : ℝ) ^ 2 * Real.exp (alphaWeight * (2 * Real.pi)) ≤ 8 := by linarith only [exp_alpha_two_pi_le_two]
    exact h.trans (mul_le_mul hA3 hφ2_bd φ2.weightedNorm_nonneg (by norm_num))
  have hsmall_pert : 3 * C0 * ε * (((3 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11) ≤ 1 / 2 := by
    have h1 : 4608 * C0 * ε ≤ 1 := by nlinarith only [hε.2, h4608, hC0_pos]
    have hprod : 0 ≤ C0 * ε := mul_nonneg hC0_pos.le hε.1.le
    have h2 : ((3 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11 ≤ 28 := by linarith only [two_pi_le_eight]
    nlinarith only [h1, hprod, h2]
  have hεnn0 : 0 ≤ ε := hε.1.le
  have hpert := ts_solution_perturbation_bound (d := 3) (by omega)
    hC0_pos.le hεnn0 h2pi_pos.le
    (by positivity : 0 ≤ K_Γ * ε * Δg) (by positivity : 0 ≤ K_c * ε * Δg)
    (by have := phi0HInfty.weightedNorm_nonneg; positivity : 0 ≤ M_S2)
    hs1_φ2.1 hs2_φ2.1
    (fun m z hz => by rw [hs1_φ2.2.1 m z hz, hs2_φ2.2.1 m z hz])
    0 ⟨_, hs1_φ2.2.2 0⟩ hS2_bd
    (fun i j hij ξ hξ => (hΔ_coeffs i j hij ξ hξ).1)
    (fun i j hij ξ hξ => (hΔ_coeffs i j hij ξ hξ).2)
    (by simpa using hsmall_pert)
  have hG_diff : weightedDiffNorm (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2)
      (G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2) ≤ K_G * ε * Δg := by
    apply weightedDiffNorm_le; intro a ha
    rw [(G3Of_spec B hM g₁ hg₁ hε.1.le hεM h33 φ2).1 a ha,
      (G3Of_spec B hM g₂ hg₂ hε.1.le hεM h33 φ2).1 a ha]
    have hax_eq : lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, 0] 0 =
        lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, 0] 0 := by
      have hv : (![a + 2 * Real.pi, 0, 0] : Fin 3 → ℂ) = Pi.single 0 (a + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp
      rw [hv, hs1_φ2.2.1 0 _ (add_two_pi_mem_stripHalf ha), hs2_φ2.2.1 0 _ (add_two_pi_mem_stripHalf ha)]
    rw [show (lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
          lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, 0] 0) -
        (lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
          lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, 0] 0) =
        lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
          lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 by rw [hax_eq]; ring]
    have hslab : (![a + 2 * Real.pi, 0, -(2 * Real.pi)] : Fin 3 → ℂ) ∈ slabD 3 0 (2 * Real.pi) := by
      refine ⟨mem_stripD3 (add_two_pi_mem_stripHalf ha) zero_mem_stripHalf neg_two_pi_mem_stripHalf, fun i hi => ?_⟩
      fin_cases i <;> dsimp
      · exact absurd rfl hi
      · simp [Real.pi_pos.le]
      · simp [abs_of_pos Real.pi_pos]
    have hp := hpert _ hslab 0
    simp only [Matrix.cons_val_zero] at hp
    have hshift_exp : Real.exp (-alphaWeight * |a.re|) ≤
        2 * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) := by
      have htri : |(a + 2 * Real.pi).re| ≤ |a.re| + 2 * Real.pi := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simpa [abs_of_pos Real.pi_pos] using abs_add_le a.re (2 * Real.pi)
      have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
      have h1 : -alphaWeight * |a.re| ≤ alphaWeight * (2 * Real.pi) + (-alphaWeight * |(a + 2 * Real.pi).re|) := by
        nlinarith only [hα, htri]
      calc Real.exp (-alphaWeight * |a.re|)
          ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |(a + 2 * Real.pi).re|)) := Real.exp_le_exp.mpr h1
        _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) := by gcongr; exact exp_alpha_two_pi_le_two
    have hεnn : 0 ≤ ε := hε.1.le
    have hstep : 3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg) ≤ (3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg) := by
      have hnn : 0 ≤ C0 * K_c * (ε * Δg) := by positivity
      nlinarith only [hε.2, hnn]
    have hMnn : 0 ≤ M_S2 := by have := phi0HInfty.weightedNorm_nonneg; positivity
    have hcoef_nn : 0 ≤ 2 * (2 * (2 * Real.pi + 1 / 2) + 11) := by positivity
    calc Real.exp (-alphaWeight * |a.re|) *
            ‖lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
             lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0‖
        ≤ 2 * (Real.exp (-alphaWeight * |(a + 2 * Real.pi).re|) *
            ‖lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
             lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0‖) := by
          have hmul := mul_le_mul_of_nonneg_right hshift_exp
            (norm_nonneg (lift3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 -
              lift3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0))
          linarith only [hmul]
      _ ≤ 2 * (2 * (((3 : ℝ) - 1) * (2 * Real.pi + 1 / 2) + 11) *
            (3 * (K_Γ * ε * Δg) + C0 * ε * (K_c * ε * Δg)) * M_S2) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2 * (2 * (2 * (2 * Real.pi + 1 / 2) + 11) * ((3 * K_Γ + C0 * ε0 * K_c) * (ε * Δg)) * M_S2) := by
          have h3 : ((3 : ℝ) - 1) = 2 := by norm_num
          rw [h3]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hcoef_nn) hMnn) (by norm_num)
      _ = K_G * ε * Δg := by simp only [K_G]; ring
  have hL_diff_φ2 : weightedDiffNorm (L3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2)
      (L3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2) ≤ 12 * K_G * ε * Δg := by
    let ΔGsym : HInftyAlpha := subHInfty (G3symOf B hM g₁ hg₁ hε.1.le hεM h33 φ2)
      (G3symOf B hM g₂ hg₂ hε.1.le hεM h33 φ2)
    have hΔGsym_bd : ΔGsym.weightedNorm ≤ (3 / 2 : ℝ) * (K_G * ε * Δg) := by
      apply HInftyAlpha.weightedNorm_le ΔGsym; intro z hz
      rw [subHInfty_apply _ _ hz, (G3symOf_spec B hM g₁ hg₁ hε.1.le hεM h33 φ2).1 z hz,
        (G3symOf_spec B hM g₂ hg₂ hε.1.le hεM h33 φ2).1 z hz]
      have hz2 := sub_two_pi_mem_stripHalf (neg_mem_stripHalf hz)
      have h1 := (exp_mul_norm_sub_le_weightedDiffNorm (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2)
        (G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2) hz).trans hG_diff
      have h2 := (exp_mul_norm_sub_le_weightedDiffNorm (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2)
        (G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2) hz2).trans hG_diff
      have hshift_exp : Real.exp (-alphaWeight * |z.re|) ≤
          2 * Real.exp (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|) := by
        have htri : |(-z - (2 * Real.pi : ℂ)).re| ≤ |z.re| + 2 * Real.pi := by
          simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]
          simpa [sub_eq_add_neg, abs_neg, abs_of_pos Real.pi_pos] using abs_add_le (-z.re) (-(2 * Real.pi))
        have hα : (0 : ℝ) < alphaWeight := by unfold alphaWeight; norm_num
        have h1' : -alphaWeight * |z.re| ≤ alphaWeight * (2 * Real.pi) +
            (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|) := by nlinarith only [hα, htri]
        calc Real.exp (-alphaWeight * |z.re|)
            ≤ Real.exp (alphaWeight * (2 * Real.pi) + (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|)) := Real.exp_le_exp.mpr h1'
          _ = Real.exp (alphaWeight * (2 * Real.pi)) * Real.exp (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|) := by gcongr; exact exp_alpha_two_pi_le_two
      rw [show (1 / 2 : ℂ) * (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 z + G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi)) -
          (1 / 2 : ℂ) * (G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 z + G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi)) =
          (1 / 2 : ℂ) * ((G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 z - G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 z) +
            (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi) - G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi))) by ring,
        norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hexp : 0 ≤ Real.exp (-alphaWeight * |z.re|) := (Real.exp_pos _).le
      have ht := norm_add_le
        (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 z - G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 z)
        (G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi) - G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi))
      have h2' : Real.exp (-alphaWeight * |z.re|) *
          ‖G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi) - G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi)‖ ≤
          2 * (K_G * ε * Δg) := by
        calc _ ≤ (2 * Real.exp (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|)) * _ :=
              mul_le_mul_of_nonneg_right hshift_exp (norm_nonneg _)
          _ = 2 * (Real.exp (-alphaWeight * |(-z - (2 * Real.pi : ℂ)).re|) *
                ‖G3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi) -
                 G3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2 (-z - 2 * Real.pi)‖) := by ring
          _ ≤ 2 * (K_G * ε * Δg) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hm := mul_le_mul_of_nonneg_left ht hexp
      linarith only [h1, h2', hm]
    apply weightedDiffNorm_le; intro z hz
    simp only [L3Of, subHInfty_apply _ _ hz, diffInverseOddHInfty, mkHInftyAlpha_apply hz]
    have heq_sub := diffInverseOddOp_sub_eq hT_two_pi
      (G3symOf B hM g₁ hg₁ hε.1.le hεM h33 φ2) (G3symOf B hM g₂ hg₂ hε.1.le hεM h33 φ2) ΔGsym
      (fun w hw => subHInfty_apply _ _ hw) hz
    have hsub_eq : (phi0HInfty z - diffInverseOddOp (2 * Real.pi) (G3symOf B hM g₁ hg₁ hε.1.le hεM h33 φ2) z) -
        (phi0HInfty z - diffInverseOddOp (2 * Real.pi) (G3symOf B hM g₂ hg₂ hε.1.le hεM h33 φ2) z) =
        -(diffInverseOddHInfty (2 * Real.pi) h2pi_pos ΔGsym z) := by
      simp only [diffInverseOddHInfty, mkHInftyAlpha_apply hz]; rw [heq_sub]; ring
    rw [hsub_eq, norm_neg]
    have h1 := (diffInverseOddHInfty (2 * Real.pi) h2pi_pos ΔGsym).exp_mul_norm_le_weightedNorm hz
    have h2 := diffInverseOddHInfty_weightedNorm_le h2pi_pos ΔGsym
    calc Real.exp (-alphaWeight * |z.re|) * ‖diffInverseOddHInfty (2 * Real.pi) h2pi_pos ΔGsym z‖
        ≤ diffInverseConst (2 * Real.pi) * ΔGsym.weightedNorm := h1.trans h2
      _ ≤ 8 * ((3 / 2 : ℝ) * (K_G * ε * Δg)) := mul_le_mul diffInverseConst_le_8 hΔGsym_bd ΔGsym.weightedNorm_nonneg (by norm_num)
      _ = 12 * K_G * ε * Δg := by ring
  have h4608_ε : 4608 * C0 * ε ≤ 1 := by nlinarith only [hε.2, h4608, hC0_pos]
  have hL1_lip := (L3Of_props B hM g₁ hg₁ hε.1.le hεM h4608_ε).2.1 φ1 φ2
  have hφ_stab : weightedDiffNorm φ1 φ2 ≤ K_φ * ε * Δg := by
    have htri := weightedDiffNorm_triangle (L3Of B hM g₁ hg₁ hε.1.le hεM h33 φ1)
      (L3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2) (L3Of B hM g₂ hg₂ hε.1.le hεM h33 φ2)
    rw [hfix1, hfix2] at htri
    have hhalf : weightedDiffNorm (L3Of B hM g₁ hg₁ hε.1.le hεM h33 φ1)
        (L3Of B hM g₁ hg₁ hε.1.le hεM h33 φ2) ≤ (1 / 2 : ℝ) * weightedDiffNorm φ1 φ2 :=
      hL1_lip.trans (mul_le_mul_of_nonneg_right (by linarith only [h4608_ε]) (weightedDiffNorm_nonneg φ1 φ2))
    rw [hfix1] at hhalf
    rw [hfix2] at hL_diff_φ2
    simp only [K_φ]
    rw [show 24 * K_G * ε * Δg = 2 * (12 * K_G * ε * Δg) by ring]
    linarith only [htri, hhalf, hL_diff_φ2]
  have hεΔ : 0 ≤ ε * Δg := mul_nonneg hε.1.le hΔg
  refine ⟨fun i j hij ξ hξ => ⟨?_, ?_⟩, ?_⟩
  · exact (hΔ_coeffs i j hij ξ hξ).1.trans (by
      have hle : K_Γ ≤ K_lip := (le_max_left _ _).trans (le_max_left _ _)
      nlinarith only [hle, hεΔ])
  · exact (hΔ_coeffs i j hij ξ hξ).2.trans (by
      have hle : K_c ≤ K_lip := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith only [hle, hεΔ])
  · exact hφ_stab.trans (by
      have hle : K_φ ≤ K_lip := le_max_right _ _
      nlinarith only [hle, hεΔ])

/-- Uniform cubic (`n = 3`) quasiperiodicity, contraction, `D_6` symmetries, and
Lipschitz stability in `g` across any bounded family `‖g‖_{stripOne} ≤ M`. -/
theorem quasiperiodicity_n3_uniform (B : Psi3BaseData) (M : ℝ) (hM : 0 < M) :
    let C0 : ℝ := C0OfN3 B M
    let ε0 : ℝ := min (B.δ1 / M) (1 / (4608 * C0))
    0 < ε0 ∧ 0 < C0 ∧ 4608 * C0 * ε0 ≤ 1 ∧
    ∃ (K_lip : ℝ) (_ : 0 ≤ K_lip),
      ∃ (Lof : (g : AdmissibleProfile) → (∀ z ∈ stripOne, ‖g z‖ ≤ M) →
            (ε : ℝ) → ε ∈ Set.Ioc 0 ε0 → HInftyAlpha → HInftyAlpha)
        (φstarOf : (g : AdmissibleProfile) → (∀ z ∈ stripOne, ‖g z‖ ≤ M) →
            (ε : ℝ) → ε ∈ Set.Ioc 0 ε0 → HInftyAlpha)
        (Sof : (g : AdmissibleProfile) → (∀ z ∈ stripOne, ‖g z‖ ≤ M) →
            (ε : ℝ) → ε ∈ Set.Ioc 0 ε0 → (Fin 3 → ℂ) → (Fin 3 → ℂ)),
        (∀ (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M)
            (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0),
          let hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
          let sys := mkSys3 B hM.le g hgM hε.1.le hεM
          let L := Lof g hgM ε hε
          let φstar := φstarOf g hgM ε hε
          let S := Sof g hgM ε hε
          let φang : Fin 3 → (Fin 3 → ℂ) → ℂ := fun i ξ => B.φNF i (eval3 g ε ξ)
          (∀ φ : HInftyAlpha, IsOddOnStrip φ → IsOddOnStrip (L φ)) ∧
          (∀ φ₁ φ₂ : HInftyAlpha, IsOddOnStrip φ₁ → IsOddOnStrip φ₂ →
            weightedDiffNorm (L φ₁) (L φ₂) ≤ (1 / 2 : ℝ) * weightedDiffNorm φ₁ φ₂) ∧
          IsOddOnStrip φstar ∧ L φstar = φstar ∧
          (∀ ψ : HInftyAlpha, IsOddOnStrip ψ → L ψ = ψ → ψ = φstar) ∧
          weightedDiffNorm φstar phi0HInfty ≤ 4608 * C0 * ε * phi0HInfty.weightedNorm ∧
          IsTSSolution sys S ∧
          (∀ m : Fin 3, ∀ z ∈ stripHalf, S (Pi.single m z) m = φstar z) ∧
          (∀ ξ ∈ stripD 3, ∀ i : Fin 3,
            let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ)
            let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)
            S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - 2 * Real.pi] i - S ξ i = U1 ∧
            S ![ξ 0 + 2 * Real.pi, ξ 1 - 2 * Real.pi, ξ 2] i - S ξ i = U2) ∧
          (∀ ξ ∈ stripD 3, ∀ i : Fin 3,
            starRingEnd ℂ (S (fun k => starRingEnd ℂ (ξ k)) i) = S ξ i ∧
            S (fun k => -ξ k) i = -S ξ i ∧
            S (fun k => ξ (permSy3.symm k)) (permSy3 i) = S ξ i ∧
            S (fun k => ξ (permC3_3.symm k)) (permC3_3 i) = S ξ i)) ∧
        (∀ (g₁ g₂ : AdmissibleProfile) (hg₁ : ∀ z ∈ stripOne, ‖g₁ z‖ ≤ M)
            (hg₂ : ∀ z ∈ stripOne, ‖g₂ z‖ ≤ M) (Δg : ℝ),
            0 ≤ Δg → (∀ z ∈ stripOne, ‖g₁ z - g₂ z‖ ≤ Δg) →
            ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0),
              let hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
              let sys₁ := mkSys3 B hM.le g₁ hg₁ hε.1.le hεM
              let sys₂ := mkSys3 B hM.le g₂ hg₂ hε.1.le hεM
              (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
                ‖sys₁.Γcoef i j ξ - sys₂.Γcoef i j ξ‖ ≤ K_lip * ε * Δg ∧
                ‖sys₁.cCoef i j ξ - sys₂.cCoef i j ξ‖ ≤ K_lip * ε * Δg) ∧
              weightedDiffNorm (φstarOf g₁ hg₁ ε hε) (φstarOf g₂ hg₂ ε hε) ≤ K_lip * ε * Δg) := by
  intro C0 ε0
  have hC0_pos : 0 < C0 := C0OfN3_pos B hM.le
  have hε0_pos : 0 < ε0 := lt_min (div_pos B.hδ1_pos hM) (by positivity)
  have h4608 : 4608 * C0 * ε0 ≤ 1 := by
    have hle : ε0 ≤ 1 / (4608 * C0) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4608 * C0)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have hεM_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε0 → ε * M ≤ B.δ1 := fun {ε} hε =>
    (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h4608_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε0 → 4608 * C0 * ε ≤ 1 := fun {ε} hε => by
    nlinarith [hε.2, h4608, hC0_pos]
  have h33_of : ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε0 → 33 * C0 * ε ≤ 1 / 2 := fun {ε} hε => by
    have := h4608_of hε; linarith [mul_nonneg hC0_pos.le hε.1.le]
  obtain ⟨K_lip, hKlip_nn, hKlip⟩ := n3_lipschitz_props B hM
  let Lof (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    L3Of B hM g hgM hε.1.le (hεM_of hε) (h33_of hε)
  let φstarOf (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    Classical.choose (L3Of_props B hM g hgM hε.1.le (hεM_of hε) (h4608_of hε)).2.2
  let Sof (g : AdmissibleProfile) (hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M) (ε : ℝ) (hε : ε ∈ Set.Ioc 0 ε0) :=
    lift3Of B hM g hgM hε.1.le (hεM_of hε) (h33_of hε) (φstarOf g hgM ε hε)
  refine ⟨hε0_pos, hC0_pos, h4608, K_lip, hKlip_nn, Lof, φstarOf, Sof, ?_, ?_⟩
  · intro g hgM ε hε
    have hLp := L3Of_props B hM g hgM hε.1.le (hεM_of hε) (h4608_of hε)
    have hfp := Classical.choose_spec hLp.2.2
    have hs := lift3Of_spec B hM g hgM hε.1.le (hεM_of hε) (h33_of hε) (φstarOf g hgM ε hε)
    have hsym := lift3Of_symmetries B hM g hgM hε.1.le (hεM_of hε) (h33_of hε) (φstarOf g hgM ε hε)
    have hqp := n3_prop42_qp B hM g hgM hε.1.le (hεM_of hε) (h4608_of hε)
      (φstarOf g hgM ε hε) hfp.1 (h33_of hε) hfp.2.1
    refine ⟨hLp.1, fun φ₁ φ₂ _ _ => (hLp.2.1 φ₁ φ₂).trans
        (mul_le_mul_of_nonneg_right (by linarith [h4608_of hε]) (weightedDiffNorm_nonneg φ₁ φ₂)),
      hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2, hs.1, hs.2.1, hqp,
      fun ξ hξ i => ⟨hsym.1 ξ hξ i, hsym.2.1 hfp.1 ξ hξ i, hsym.2.2.1 ξ hξ i, hsym.2.2.2 ξ hξ i⟩⟩
  · intro g₁ g₂ hg₁ hg₂ Δg hΔg hdiff ε hε
    have hfp1 := Classical.choose_spec (L3Of_props B hM g₁ hg₁ hε.1.le (hεM_of hε) (h4608_of hε)).2.2
    have hfp2 := Classical.choose_spec (L3Of_props B hM g₂ hg₂ hε.1.le (hεM_of hε) (h4608_of hε)).2.2
    exact hKlip g₁ g₂ hg₁ hg₂ Δg hΔg hdiff ε hε (hεM_of hε) (h33_of hε)
      (φstarOf g₁ hg₁ ε hε) (φstarOf g₂ hg₂ ε hε) hfp1.2.1 hfp2.2.1 hfp2.2.2.2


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

/-! ### 6. Frozen Paper Theorem `sec4_2_contraction_and_prop_4_2_quasiperiodicity_n3_proved` -/

/-- Section 4.2 & Proposition 4.2 (cubic `n = 3` contraction and global `Γ_hex`-quasiperiodicity). -/
theorem sec4_2_contraction_and_prop_4_2_quasiperiodicity_n3_proved
    (g : AdmissibleProfile) :
    ∃ (ε0 C0 : ℝ) (_ : 0 < ε0) (_ : 0 < C0) (_ : 4608 * C0 * ε0 ≤ 1),
      ∀ ε ∈ Set.Ioc 0 ε0,
        ∃ (sys : CompatibleTS 3 C0 ε) (L : HInftyAlpha → HInftyAlpha) (φstar : HInftyAlpha)
          (S : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (uInv vInv ΛInv : (Fin 3 → ℂ) → ℂ)
          (φang : Fin 3 → (Fin 3 → ℂ) → ℂ),
          let φ0base : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
          DifferentiableOn ℂ uInv (stripD 3) ∧
          DifferentiableOn ℂ vInv (stripD 3) ∧
          DifferentiableOn ℂ ΛInv (stripD 3) ∧
          (∀ i, DifferentiableOn ℂ (φang i) (stripD 3)) ∧
          (∀ i, ∀ ξ ∈ stripD 3, ‖φang i ξ - (φ0base i : ℂ)‖ < Real.pi / 12) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3, Complex.sin (φang j ξ - φang i ξ) ≠ 0) ∧
          (∀ ξ ∈ stripD 3, ∀ i : Fin 3,
            let θi := if i = 0 then φang 0 ξ + (Real.pi / 2 : ℝ) else φang i ξ - (Real.pi / 2 : ℝ)
            deriv (g3Profile (uInv ξ) (vInv ξ)) θi = 0) ∧
          (∀ ξ : Fin 3 → ℝ,
            let ξc : Fin 3 → ℂ := fun j => (ξ j : ℂ)
            (ΛInv ξc).im = 0 ∧ 1 / 2 < (ΛInv ξc).re ∧
            ((ΛInv ξc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv ξc) (vInv ξc) (φang 0 ξc + (Real.pi / 2 : ℝ))).re =
              1 + ε * (g (ξ 0)).re ∧
            -((ΛInv ξc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv ξc) (vInv ξc) (φang 1 ξc - (Real.pi / 2 : ℝ))).re =
              1 + ε * (g (ξ 1)).re ∧
            -((ΛInv ξc).re) ^ (3 / 2 : ℝ) * (g3Profile (uInv ξc) (vInv ξc) (φang 2 ξc - (Real.pi / 2 : ℝ))).re =
              1 + ε * (g (ξ 2)).re) ∧
          (∀ i j, i ≠ j → ∀ ξ ∈ stripD 3,
            sys.Γcoef i j ξ = fderiv ℂ (φang i) ξ (Pi.single j 1) / Complex.sin (φang j ξ - φang i ξ) ∧
            sys.cCoef i j ξ = Complex.cos (φang j ξ - φang i ξ)) ∧
          (∀ φ : HInftyAlpha, IsOddOnStrip φ → IsOddOnStrip (L φ)) ∧
          (∀ φ₁ φ₂ : HInftyAlpha, IsOddOnStrip φ₁ → IsOddOnStrip φ₂ →
            weightedDiffNorm (L φ₁) (L φ₂) ≤ (1 / 2 : ℝ) * weightedDiffNorm φ₁ φ₂) ∧
          (∀ φ : HInftyAlpha, IsOddOnStrip φ →
            ∃ Sφ : (Fin 3 → ℂ) → (Fin 3 → ℂ),
              IsTSSolution sys Sφ ∧
              (∀ m : Fin 3, ∀ z ∈ stripHalf, Sφ (Pi.single m z) m = φ z) ∧
              (∀ z ∈ stripHalf,
                let G3 (a : ℂ) := Sφ ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - Sφ ![a + 2 * Real.pi, 0, 0] 0
                (L φ) (z + 2 * Real.pi) - (L φ) z =
                  (2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (G3 z + G3 (-z - 2 * Real.pi)))) ∧
          IsOddOnStrip φstar ∧ L φstar = φstar ∧
          (∀ ψ : HInftyAlpha, IsOddOnStrip ψ → L ψ = ψ → ψ = φstar) ∧
          (∃ φ0 : HInftyAlpha, (∀ z ∈ stripHalf, φ0 z = z) ∧
            weightedDiffNorm φstar φ0 ≤ 4608 * C0 * ε * φ0.weightedNorm) ∧
          IsTSSolution sys S ∧
          (∀ m : Fin 3, ∀ z ∈ stripHalf, S (Pi.single m z) m = φstar z) ∧
          (∀ ξ ∈ stripD 3, ∀ i : Fin 3,
            let U1 := (GammaHex.e1.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e1.im : ℂ) * Complex.sin (φang i ξ)
            let U2 := (GammaHex.e2.re : ℂ) * Complex.cos (φang i ξ) +
                      (GammaHex.e2.im : ℂ) * Complex.sin (φang i ξ)
            S ![ξ 0 + 2 * Real.pi, ξ 1, ξ 2 - 2 * Real.pi] i - S ξ i = U1 ∧
            S ![ξ 0 + 2 * Real.pi, ξ 1 - 2 * Real.pi, ξ 2] i - S ξ i = U2) := by
  obtain ⟨B⟩ := exists_psi3BaseData
  obtain ⟨M0, hM0⟩ := g.bounded
  let M : ℝ := max M0 1
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hgM : ∀ z ∈ stripOne, ‖g z‖ ≤ M := fun z hz => (hM0 z hz).trans (le_max_left _ _)
  obtain ⟨hε0, hC0, h4608, _, _, _, _, _, _, _⟩ := quasiperiodicity_n3_uniform B M hM
  refine ⟨min (B.δ1 / M) (1 / (4608 * C0OfN3 B M)), C0OfN3 B M, hε0, hC0, h4608, fun ε hε => ?_⟩
  have hεM : ε * M ≤ B.δ1 := (le_div_iff₀ hM).mp (hε.2.trans (min_le_left _ _))
  have h4608ε : 4608 * C0OfN3 B M * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (4608 * C0OfN3 B M) := hε.2.trans (min_le_right _ _)
    have hden : 0 < 4608 * C0OfN3 B M := by positivity
    have := (le_div_iff₀ hden).mp h1
    linarith
  have h33 : 33 * C0OfN3 B M * ε ≤ 1 / 2 := by
    have : 0 ≤ C0OfN3 B M * ε := mul_nonneg hC0.le hε.1.le
    linarith
  have hEv_maps : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ closedComplexPolydisk (fun _ => 1) B.δ1 :=
    fun ξ hξ => eval3_mem_closed B g hgM hε.1.le hεM hξ
  have hEv_open : ∀ ξ ∈ stripD 3, eval3 g ε ξ ∈ complexPolydisk (fun _ => 1) B.δ0 :=
    fun ξ hξ => closedComplexPolydisk_subset_open B.hδ1_lt (hEv_maps ξ hξ)
  have hLp := L3Of_props B hM g hgM hε.1.le hεM h4608ε
  obtain ⟨φstar, hfp_odd, hfp_fix, hfp_uniq, hfp_est⟩ := hLp.2.2
  have hs := lift3Of_spec B hM g hgM hε.1.le hεM h33 φstar
  have hqp := n3_prop42_qp B hM g hgM hε.1.le hεM h4608ε φstar hfp_odd h33 hfp_fix
  have hL_pin : ∀ φ : HInftyAlpha, IsOddOnStrip φ →
      ∃ Sφ : (Fin 3 → ℂ) → (Fin 3 → ℂ),
        IsTSSolution (mkSys3 B hM.le g hgM hε.1.le hεM) Sφ ∧
        (∀ m : Fin 3, ∀ z ∈ stripHalf, Sφ (Pi.single m z) m = φ z) ∧
        (∀ z ∈ stripHalf,
          let G3 (a : ℂ) := Sφ ![a + 2 * Real.pi, 0, -(2 * Real.pi)] 0 - Sφ ![a + 2 * Real.pi, 0, 0] 0
          (L3Of B hM g hgM hε.1.le hεM h33 φ) (z + 2 * Real.pi) - (L3Of B hM g hgM hε.1.le hεM h33 φ) z =
            (2 * Real.pi : ℂ) - (1 / 2 : ℂ) * (G3 z + G3 (-z - 2 * Real.pi))) := by
    intro φ _
    have hls := lift3Of_spec B hM g hgM hε.1.le hεM h33 φ
    have hG := G3Of_spec B hM g hgM hε.1.le hεM h33 φ
    have hGs := G3symOf_spec B hM g hgM hε.1.le hεM h33 φ
    refine ⟨lift3Of B hM g hgM hε.1.le hεM h33 φ, hls.1, hls.2.1, fun z hz => ?_⟩
    have hmzT : -z - 2 * Real.pi ∈ stripHalf := by simpa [stripHalf, abs_neg] using hz
    have hdiff := subPhi0_diffInverseOddHInfty_diff_pin (T := 2 * Real.pi) (by positivity)
      (G3symOf B hM g hgM hε.1.le hεM h33 φ)
      (fun w hw => by simpa [Complex.ofReal_mul] using hGs.2.1 w hw) hz
    rw [hGs.1 z hz, hG.1 z hz, hG.1 (-z - 2 * Real.pi) hmzT] at hdiff
    simpa [L3Of, Complex.ofReal_mul] using hdiff
  refine ⟨mkSys3 B hM.le g hgM hε.1.le hεM, L3Of B hM g hgM hε.1.le hεM h33, φstar,
    lift3Of B hM g hgM hε.1.le hεM h33 φstar,
    fun ξ => B.uNF (eval3 g ε ξ), fun ξ => B.vNF (eval3 g ε ξ), fun ξ => B.ΛNF (eval3 g ε ξ),
    fun i ξ => B.φNF i (eval3 g ε ξ),
    B.u_holo.comp (eval3_diff_on g ε) hEv_open,
    B.v_holo.comp (eval3_diff_on g ε) hEv_open,
    B.Λ_holo.comp (eval3_diff_on g ε) hEv_open,
    fun i => (B.φ_holo i).comp (eval3_diff_on g ε) hEv_open,
    fun i ξ hξ => B.φ_close i (eval3 g ε ξ) (hEv_maps ξ hξ),
    fun i j hij ξ hξ hz => by
      have hlo := B.sin_lower i j hij (eval3 g ε ξ) (hEv_maps ξ hξ)
      rw [hz, norm_zero] at hlo; linarith,
    ?_, ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    hLp.1, fun φ₁ φ₂ _ _ => (hLp.2.1 φ₁ φ₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (weightedDiffNorm_nonneg φ₁ φ₂)),
    hL_pin,
    hfp_odd, hfp_fix, hfp_uniq,
    ⟨phi0HInfty, fun z hz => mkHInftyAlpha_apply hz, hfp_est⟩,
    hs.1, hs.2.1, hqp⟩
  · intro ξ hξ i
    have h2cl : eval3 g ε ξ ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξ hξ j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ (eval3 g ε ξ) h2cl
    have hθ : (if i = 0 then B.φNF 0 (eval3 g ε ξ) + (Real.pi / 2 : ℝ)
        else B.φNF i (eval3 g ε ξ) - (Real.pi / 2 : ℝ)) = B.θNF i (eval3 g ε ξ) := by
      fin_cases i <;> dsimp
      · simp [hφeq.1]
      · simp [hφeq.2.1]
      · simp [hφeq.2.2]
    dsimp only; rw [hθ]
    exact B.crit (eval3 g ε ξ) h2cl i
  · intro ξ
    dsimp only
    let ξc : Fin 3 → ℂ := fun j => (ξ j : ℂ)
    have hξc_strip : ξc ∈ stripD 3 := fun j => by show |((ξ j : ℂ)).im| < 1 / 2; simp
    let R : Fin 3 → ℝ := fun j => 1 + ε * (g (ξ j)).re
    have hRc_eq : eval3 g ε ξc = fun j => (R j : ℂ) := by
      ext j
      have hgx : g (ξ j : ℂ) = ((g (ξ j : ℂ)).re : ℂ) :=
        Complex.ext (by simp) (by simp [g.real_on_real (ξ j)])
      dsimp only [eval3, ξc, R]
      rw [hgx]; push_cast; rfl
    have hR_bd : ∀ j, |R j - 1| ≤ 2 * B.δ1 := by
      intro j
      have h := hEv_maps ξc hξc_strip j
      rw [hRc_eq] at h
      have h1 : |R j - 1| ≤ B.δ1 := by
        show |R j - 1| ≤ B.δ1
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]; exact h
      linarith [B.hδ1_pos]
    have hre := B.real_eqs R hR_bd
    have h2cl : eval3 g ε ξc ∈ closedComplexPolydisk (fun _ => 1) (2 * B.δ1) :=
      fun j => (hEv_maps ξc hξc_strip j).trans (by linarith [B.hδ1_pos])
    have hφeq := B.φ_eq_θ (eval3 g ε ξc) h2cl
    have hθ0 : B.φNF 0 (eval3 g ε ξc) + (Real.pi / 2 : ℝ) = B.θNF 0 (eval3 g ε ξc) := by rw [hφeq.1]; ring
    have hθ1 : B.φNF 1 (eval3 g ε ξc) - (Real.pi / 2 : ℝ) = B.θNF 1 (eval3 g ε ξc) := by rw [hφeq.2.1]; ring
    have hθ2 : B.φNF 2 (eval3 g ε ξc) - (Real.pi / 2 : ℝ) = B.θNF 2 (eval3 g ε ξc) := by rw [hφeq.2.2]; ring
    rw [hθ0, hθ1, hθ2, hRc_eq]
    exact ⟨hre.2.2.1, hre.2.2.2.1, hre.2.2.2.2.2.1, hre.2.2.2.2.2.2.1, hre.2.2.2.2.2.2.2⟩

end BKFTorus.Proofs
