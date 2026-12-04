module

/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Proofs.LatticeAndCurvature
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace BKFTorus.Proofs
open scoped ContDiff Topology
noncomputable section

/-- Continuous simple roots of a jointly continuously differentiable equation form a C¹ branch. -/
private theorem contDiff_root (f : ℂ × ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (θ : ℂ → ℝ) (hc : Continuous θ)
    (hzero : ∀ z, f (z, θ z) = 0)
    (hsimple : ∀ z, deriv (fun t => f (z,t)) (θ z) ≠ 0) : ContDiff ℝ 1 θ := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p := (z, θ z)
  have hfd : ContDiffAt ℝ 1 f p := hf.contDiffAt
  have hv := (hfd.differentiableAt (by norm_num)).hasFDerivAt.comp (θ z)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (θ z))
  have hv' : DifferentiableAt ℝ (fun t => f (z,t)) (θ z) := hv.differentiableAt
  have hInv : (fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℂ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hsimple z)), ?_⟩
    exact (hv'.hasDerivAt.hasFDerivAt_equiv (hsimple z)).unique hv
  have hIFT := hfd.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv
  have hgraph : ContinuousAt (fun w => (w, θ w)) z := continuousAt_id.prodMk hc.continuousAt
  have heq : θ =ᶠ[𝓝 z] hfd.implicitFunction one_ne_zero hInv := by
    filter_upwards [hgraph.tendsto.eventually hIFT] with w hw
    exact (hw.mp (by dsimp [p]; rw [hzero,hzero])).symm
  exact (hfd.contDiffAt_implicitFunction one_ne_zero hInv).congr_of_eventuallyEq heq

private def angularTerm (d j : ℕ) (t : ℝ) : ℝ :=
  Real.cos t ^ j * Real.sin t ^ (d - j)

private theorem smoothAngular (d j : ℕ) : ContDiff ℝ ∞ (angularTerm d j) := by
  unfold angularTerm
  fun_prop

private theorem angular_regular {d : ℕ} (c : Fin (d+1) → ℂ → ℝ)
    (hc : ∀ j, ContDiff ℝ 1 (c j)) :
    ContDiff ℝ 1 (fun p : ℂ × ℝ => ∑ j, c j p.1 * angularTerm d j p.2) ∧
    ContDiff ℝ 1 (fun p : ℂ × ℝ => deriv (fun t => ∑ j, c j p.1 * angularTerm d j t) p.2) := by
  have dsum (z : ℂ) (t : ℝ) :
      deriv (fun a => ∑ j, c j z * angularTerm d j a) t =
        ∑ j, c j z * deriv (angularTerm d j) t := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro j _
    exact ((smoothAngular d j).differentiable (by norm_num) t).hasDerivAt.const_mul _
  constructor
  · exact ContDiff.sum fun j _ =>
      ((hc j).comp contDiff_fst).mul (((smoothAngular d j).of_le (by simp)).comp contDiff_snd)
  · simp_rw [dsum]
    apply ContDiff.sum
    intro j _
    have h2 : ContDiff ℝ (1+1) (angularTerm d j) := (smoothAngular d j).of_le (by simp)
    exact ((hc j).comp contDiff_fst).mul (h2.deriv'.comp contDiff_snd)


private theorem riemannGn_forms (n : ℕ) (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (z : ℂ) (t : ℝ) :
    riemannGn n a b z t = (∑ j, a j * angularTerm n j t) +
      ∑ j, b j z * angularTerm (n-2) j t := by
  simp only [riemannGn, evalHomogMom, angularTerm, mul_assoc]

private theorem riemannGn_regular (n : ℕ) (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (hb : ∀ j, ContDiff ℝ 1 (b j)) :
    ContDiff ℝ 1 (fun p : ℂ × ℝ => riemannGn n a b p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℂ × ℝ => deriv (riemannGn n a b p.1) p.2) := by
  let G (d : ℕ) (c : Fin (d+1) → ℂ → ℝ) (z : ℂ) (t : ℝ) :=
    ∑ j, c j z * angularTerm d j t
  let a' := fun j (_ : ℂ) => a j
  have ha := angular_regular a' (fun _ => contDiff_const)
  have hB := angular_regular b hb
  have dg (d : ℕ) (c : Fin (d+1) → ℂ → ℝ) (z : ℂ) : Differentiable ℝ (G d c z) := by
    unfold G
    exact Differentiable.fun_sum fun j _ => ((smoothAngular d j).differentiable (by norm_num)).const_mul _
  have he (z : ℂ) : riemannGn n a b z = fun t => G n a' z t + G (n-2) b z t :=
    funext (riemannGn_forms n a b z)
  constructor
  · simpa only [riemannGn_forms] using ha.1.add hB.1
  · have hd (q : ℂ × ℝ) : deriv (riemannGn n a b q.1) q.2 =
          deriv (G n a' q.1) q.2 + deriv (G (n-2) b q.1) q.2 := by
        rw [he, deriv_fun_add (dg _ _ _ _) (dg _ _ _ _)]
    simp_rw [hd]
    exact ha.2.add hB.2

private theorem branch_regular (n : ℕ) (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ : ContDiff ℝ 1 Λ) (hp : ∀ z, 0 < Λ z) (hper : IsLatticePeriodic Γ Λ)
    (a : Fin (n+1) → ℝ) (b : Fin (n-2+1) → ℂ → ℝ)
    (hb : ∀ j, ContDiff ℝ 1 (b j)) (hbp : ∀ j, IsLatticePeriodic Γ (b j))
    (θ : ℂ → ℝ) (hc : Continuous θ)
    (htp : ∀ z (m k : ℤ), ∃ l : ℤ,
      θ (z + (m:ℝ) • Γ.e1 + (k:ℝ) • Γ.e2) = θ z + 2*Real.pi*(l:ℝ))
    (ht : ∀ z, deriv (riemannGn n a b z) (θ z) = 0)
    (hnd : ∀ z, deriv (deriv (riemannGn n a b z)) (θ z) ≠ 0) :
    ContDiff ℝ 1 θ ∧ ContDiff ℝ 1 (fun z => (Λ z)^((n:ℝ)/2)*riemannGn n a b z (θ z)) ∧
    IsLatticePeriodic Γ (fun z => (Λ z)^((n:ℝ)/2)*riemannGn n a b z (θ z)) := by
  have hr := riemannGn_regular n a b hb
  have hθ := contDiff_root _ hr.2 θ hc ht hnd
  refine ⟨hθ, ?_, ?_⟩
  · apply ContDiff.mul _ (hr.1.comp (contDiff_id.prodMk hθ))
    exact hΛ.rpow_const_of_ne (fun z => (hp z).ne')
  · intro z m k
    obtain ⟨l,hl⟩ := htp z m k
    simp only [hper z m k, hl, riemannGn_forms, angularTerm, hbp _ z m k,
      show 2*Real.pi*(l:ℝ) = (l:ℝ)*(2*Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]



private def unitDir (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

private theorem normSq_dir (t : ℝ) : (unitDir t).re ^ 2 + (unitDir t).im ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq t

private theorem dir_deriv (t : ℝ) : HasDerivAt unitDir (Complex.I * unitDir t) t := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  convert! hc.add (hs.mul_const Complex.I) using 1
  · funext x
    apply Complex.ext <;> simp [unitDir, Function.comp_def, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · apply Complex.ext <;> simp [unitDir, Complex.sin_ofReal_re, Complex.cos_ofReal_re]

private theorem eval_scale (d : ℕ) (b : Fin (d+1) → ℂ → ℝ) (z p : ℂ) (s : ℝ) :
    evalHomogMom d b (z,s • p) = s^d * evalHomogMom d b (z,p) := by
  unfold evalHomogMom
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_pow]
  have hd : s^d = s^(j:ℕ)*s^(d-j) := by rw [← pow_add]; congr 1; omega
  rw [hd]
  ring

private theorem riemann_scale {n : ℕ} (hn : 2 ≤ n) (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (z p : ℂ) (s : ℝ) :
    riemannFn n a b (z,s • p) = s^n * riemannFn n a b (z,p) := by
  simp only [riemannFn, eval_scale]
  simp
  have e : s^n = s^2*s^(n-2) := by rw [← pow_add]; congr 1; omega
  rw [e]; ring

private theorem riemann_unit {n : ℕ} (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (z : ℂ) (t : ℝ) :
    riemannFn n a b (z, unitDir t) = riemannGn n a b z t := by
  simp [riemannFn, riemannGn, unitDir, Real.cos_sq_add_sin_sq]

private theorem radius_power {n : ℕ} {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)^n = x^((n:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le]
  congr 1
  ring

private theorem regular_Fn (n : ℕ) (a : Fin (n+1) → ℝ) (b : Fin (n-2+1) → ℂ → ℝ)
    (hb : ∀ j, ContDiff ℝ 1 (b j)) : ContDiff ℝ 1 (riemannFn n a b) := by
  unfold riemannFn evalHomogMom
  change ContDiff ℝ 1 (fun q : ℂ × ℂ => (∑ j : Fin (n+1), a j * Complex.reCLM q.2 ^ (j:ℕ) * Complex.imCLM q.2 ^ (n-j)) + (Complex.reCLM q.2 ^ 2 + Complex.imCLM q.2 ^ 2) * ∑ j : Fin (n-2+1), b j q.1 * Complex.reCLM q.2 ^ (j:ℕ) * Complex.imCLM q.2 ^ (n-2-j))
  fun_prop (disch := assumption)



/-- Real-coordinate form of the complex Poisson identity. -/
theorem scaled_poisson (Λ : ℂ → ℝ) (F : ℂ × ℂ → ℝ) (z p : ℂ)
    (hL : ContDiff ℝ 1 Λ) (hz : Λ z ≠ 0) (hF : ContDiff ℝ 1 F) :
    (Λ z)^2 * PoissonBracket (Hamiltonian Λ) F (z,p) =
      Λ z * (p.re * fderiv ℝ F (z,p) (1,0) + p.im * fderiv ℝ F (z,p) (Complex.I,0)) +
        (p.re^2 + p.im^2)/2 * (partialX Λ z * fderiv ℝ F (z,p) (0,1) +
          partialY Λ z * fderiv ℝ F (z,p) (0,Complex.I)) := by
  have castD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : V → ℝ) (x v : V)
      (hg : ContDiff ℝ 1 g) :
      fderiv ℝ (fun w => (g w : ℂ)) x v = (fderiv ℝ g x v : ℂ) :=
    congrArg (fun D : V →L[ℝ] ℂ => D v) (Complex.ofRealCLM.hasFDerivAt.comp x
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h := congrArg Complex.re (eq_PB_complex_poisson_bracket_proved Λ F z p hL hz hF)
  unfold wirtingerZ2 wirtingerZBar2 wirtingerZBar wirtingerZ wirtingerP wirtingerPBar
    partialX partialY at h
  simp only [castD _ _ _ hF, castD _ _ _ hL, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im] at h
  unfold partialX partialY
  linarith only [h]

private theorem decompose_CLM (D : ℂ × ℂ →L[ℝ] ℝ) (u v : ℂ) :
    D (u,v) = u.re * D (1,0) + u.im * D (Complex.I,0) +
      (v.re * D (0,1) + v.im * D (0,Complex.I)) := by
  have e : (u,v) = (u.re • (1,0) + u.im • (Complex.I,0)) +
      (v.re • (0,1) + v.im • (0,Complex.I)) := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  rfl

private theorem decompose_space (D : ℂ →L[ℝ] ℝ) (u : ℂ) :
    D u = u.re * D 1 + u.im * D Complex.I := by
  conv_lhs => rw [show u = u.re • (1:ℂ) + u.im • Complex.I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]
  rfl


private theorem bracket_branch {n : ℕ} (hn : 2 ≤ n) (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (hb : ∀ j, ContDiff ℝ 1 (b j))
    (Λ : ℂ → ℝ) (hΛ : ContDiff ℝ 1 Λ) (hΛpos : ∀ z, 0 < Λ z)
    (θ : ℂ → ℝ) (hθ : ContDiff ℝ 1 θ) (hcrit : ∀ z, deriv (riemannGn n a b z) (θ z) = 0)
    (z : ℂ) :
    let r := fun w => (Λ w)^((n:ℝ)/2) * riemannGn n a b w (θ w)
    let p := Real.sqrt (Λ z) • unitDir (θ z)
    (Λ z)^2 * PoissonBracket (Hamiltonian Λ) (riemannFn n a b) (z,p) =
      Λ z * Real.sqrt (Λ z) * (Real.cos (θ z) * partialX r z + Real.sin (θ z) * partialY r z) := by
  let F := riemannFn n a b
  let r := fun w => (Λ w)^((n:ℝ)/2) * riemannGn n a b w (θ w)
  let c := Real.cos (θ z)
  let s := Real.sin (θ z)
  let v := unitDir (θ z)
  let rad := Real.sqrt (Λ z)
  let p := rad • v
  let D := fderiv ℝ F (z,p)
  have hrad : 0 < rad := Real.sqrt_pos.mpr (hΛpos z)
  have hsq : rad ^ 2 = Λ z := Real.sq_sqrt (hΛpos z).le
  have hcs : c^2 + s^2 = 1 := Real.cos_sq_add_sin_sq _
  have hF : ContDiff ℝ 1 F := regular_Fn _ _ _ hb
  have hDz : HasFDerivAt F D (z,p) := (hF.differentiable (by norm_num) _).hasFDerivAt
  have hunit (w : ℂ) (t : ℝ) : F (w, Real.sqrt (Λ w) • unitDir t) =
      (Λ w)^((n:ℝ)/2) * riemannGn n a b w t := by
    dsimp only [F]
    rw [riemann_scale hn, riemann_unit, radius_power (hΛpos w)]
  have htu := (dir_deriv (θ z)).const_smul rad
  have htp : HasDerivAt (fun t => (z,rad • unitDir t)) (0, rad • (Complex.I*v)) (θ z) :=
    (hasDerivAt_const (θ z) z).prodMk htu
  have htan : D (0, rad • (Complex.I * v)) = 0 := by
    have he := (hDz.comp_hasDerivAt_of_eq (θ z) htp rfl).deriv.symm
    have hre (t : ℝ) : (F ∘ (fun t => (z,rad • unitDir t))) t =
        (Λ z)^((n:ℝ)/2) * riemannGn n a b z t := hunit z t
    rw [he, funext hre, deriv_const_mul_field, hcrit, mul_zero]
  let X := D (1,0)
  let Y := D (Complex.I,0)
  let U := D (0,1)
  let V := D (0,Complex.I)
  have ht : -s * U + c * V = 0 := by
    rw [decompose_CLM] at htan
    simp [Complex.mul_re,Complex.mul_im] at htan
    apply mul_left_cancel₀ hrad.ne'
    dsimp [v, unitDir] at htan
    dsimp [s,c,U,V]
    linarith only [htan]
  let L := fderiv ℝ Λ z
  let T := fderiv ℝ θ z
  have hroot := (Real.hasDerivAt_sqrt (hΛpos z).ne').comp_hasFDerivAt z
    (hΛ.differentiable (by norm_num) z).hasFDerivAt
  have hu := (dir_deriv (θ z)).hasFDerivAt.comp z (hθ.differentiable (by norm_num) z).hasFDerivAt
  have hmoment := hroot.smul hu
  have hgraph := (hasFDerivAt_id z).prodMk hmoment
  have hdr : fderiv ℝ r z v =
      D (v, (L v / (2*rad)) • v + (rad * T v) • (Complex.I * v)) := by
    have he := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) (hDz.comp z hgraph).fderiv
    have hre : F ∘ (fun w => (w,Real.sqrt (Λ w) • unitDir (θ w))) = r := funext (fun w => hunit w _)
    change fderiv ℝ (F ∘ (fun w => (w,Real.sqrt (Λ w) • unitDir (θ w)))) z v = _ at he
    rw [hre] at he
    rw [he]
    apply congrArg D
    apply Prod.ext
    · rfl
    · change rad • (T v • (Complex.I * v)) + ((1/(2*rad)) * L v) • v = _
      rw [smul_smul, add_comm]
      congr 2
      ring
  have radialU : (c*U + s*V)*c = U := by linear_combination U*hcs + s*ht
  have radialV : (c*U + s*V)*s = V := by linear_combination V*hcs - c*ht
  change (Λ z)^2 * PoissonBracket (Hamiltonian Λ) F (z,p) =
    Λ z * rad * (c * partialX r z + s * partialY r z)
  rw [scaled_poisson Λ F z p hΛ (hΛpos z).ne' hF]
  change _ = Λ z * rad * (v.re * fderiv ℝ r z 1 + v.im * fderiv ℝ r z Complex.I)
  rw [← decompose_space, hdr, decompose_CLM D v ((L v/(2*rad)) • v + (rad*T v) • (Complex.I*v))]
  have hlv := decompose_space L v
  change L v = c*L 1 + s*L Complex.I at hlv
  have pr : p.re = rad*c := by simp [p,v,c,unitDir]
  have pi' : p.im = rad*s := by simp [p,v,s,unitDir]
  have dr (a b : ℝ) : (a • v + b • (Complex.I*v)).re = a*c-b*s := by simp [v,c,s,unitDir]; ring
  have di (a b : ℝ) : (a • v + b • (Complex.I*v)).im = a*s+b*c := by simp [v,c,s,unitDir]
  rw [pr,pi',dr,di,hlv]
  change Λ z * (rad*c*X + rad*s*Y) + ((rad*c)^2+(rad*s)^2)/2 * (L 1 * U + L Complex.I * V) = _
  change _ = Λ z * rad * (c*X+s*Y+
    ((((c*L 1+s*L Complex.I)/(2*rad))*c-(rad*T v)*s)*U+
     (((c*L 1+s*L Complex.I)/(2*rad))*s+(rad*T v)*c)*V))
  have hnorm : (rad*c)^2+(rad*s)^2 = Λ z := by rw [mul_pow,mul_pow,←mul_add,hcs,mul_one,hsq]
  rw [hnorm]
  field_simp [hrad.ne']
  linear_combination -(Λ z)*(L 1*radialU + L Complex.I*radialV) -
    2 * (Λ z) * rad^2 * T v * ht


private def slicePoint (a t : ℝ) : ℂ := ⟨1-a*t,t⟩

/-- Sampling a homogeneous binary form on distinct projective directions. The affine
slice is chosen transverse to every test ray and to the point under evaluation. -/
private theorem projective_sampling {n d : ℕ} (hd : d < n) (θ : Fin n → ℝ)
    (hθ : ∀ i j, i ≠ j → Real.sin (θ j - θ i) ≠ 0) (P : ℂ → ℝ)
    (hom : ∀ r : ℝ, ∀ p : ℂ, P (r • p) = r^d * P p)
    (slice : ∀ a : ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, q.eval t = P (slicePoint a t))
    (h0 : P 0 = 0) (hz : ∀ i, P (unitDir (θ i)) = 0) : ∀ p, P p = 0 := by
  classical
  intro p
  by_cases hp : p = 0
  · simpa [hp] using h0
  let u := fun i => unitDir (θ i)
  let bad := insert (-p.re/p.im) (Finset.univ.image fun i => -(u i).re/(u i).im)
  obtain ⟨a,ha⟩ := bad.exists_notMem
  have good (w : ℂ) (hw : w ≠ 0) (hn : a ≠ -w.re/w.im) : w.re+a*w.im ≠ 0 := by
    intro he
    by_cases hi : w.im = 0
    · apply hw
      apply Complex.ext <;> simp_all
    · exact hn ((eq_div_iff hi).mpr (by linarith))
  let l := fun w : ℂ => w.re+a*w.im
  have lp : l p ≠ 0 := good p hp (fun eq => ha (by simp [bad,eq]))
  have lu (i) : l (u i) ≠ 0 := by
    apply good
    · intro hh
      have hcs := normSq_dir (θ i)
      change (u i).re^2+(u i).im^2=1 at hcs
      simp [hh] at hcs
    · intro hbad
      apply ha
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hbad.symm⟩
  let t := fun w : ℂ => w.im / l w
  have normalize (w) (h : l w ≠ 0) : l w • slicePoint a (t w) = w := by
    apply Complex.ext <;> simp [slicePoint, t] <;> field_simp [h]
    dsimp [l]
    ring
  obtain ⟨q,hdeg,hq⟩ := slice a
  have hinj : Function.Injective (fun i => t (u i)) := by
    intro i j eq
    by_contra hij
    apply hθ i j hij
    have h := (div_eq_div_iff (lu i) (lu j)).mp eq
    dsimp [l,u,unitDir] at h
    rw [Real.sin_sub]
    linarith
  have hroots (i : Fin n) : q.eval (t (u i)) = 0 := by
    have he := hom (l (u i)) (slicePoint a (t (u i)))
    rw [normalize _ (lu i), hz] at he
    rw [hq]
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (lu i))
  have he := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj hroots
    (by simpa using lt_of_le_of_lt hdeg hd)
  rw [← normalize p lp, hom, ← hq, he, Polynomial.eval_zero, mul_zero]



private structure BinaryGrade (d : ℕ) (f : ℂ → ℝ) : Prop where
  scale : ∀ r p, f (r • p) = r^d * f p
  slice : ∀ a : ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, q.eval t = f (slicePoint a t)

private theorem grade_zero (d : ℕ) : BinaryGrade d (fun _ => 0) := by
  exact ⟨by simp, fun _ => ⟨0, by simp, by simp⟩⟩

private theorem grade_const (c : ℝ) : BinaryGrade 0 (fun _ => c) := by
  exact ⟨by simp, fun _ => ⟨Polynomial.C c, by simp, by simp⟩⟩

private theorem grade_re : BinaryGrade 1 Complex.re := by
  refine ⟨by simp, fun a => ⟨1 - Polynomial.C a * Polynomial.X, ?_, ?_⟩⟩
  · compute_degree
  · simp [slicePoint]

private theorem grade_im : BinaryGrade 1 Complex.im :=
  ⟨by simp, fun _ => ⟨Polynomial.X, by simp, by simp [slicePoint]⟩⟩

private theorem BinaryGrade.plus {d : ℕ} {f g : ℂ → ℝ}
    (hf : BinaryGrade d f) (hg : BinaryGrade d g) : BinaryGrade d (fun p => f p + g p) := by
  refine ⟨fun r p => by simp only [hf.scale,hg.scale,mul_add], fun a => ?_⟩
  obtain ⟨q,hq,eq⟩ := hf.slice a
  obtain ⟨s,hs,es⟩ := hg.slice a
  exact ⟨q+s, by simpa using Polynomial.natDegree_add_le_of_le hq hs, by simp [eq,es]⟩

private theorem BinaryGrade.times {d e : ℕ} {f g : ℂ → ℝ}
    (hf : BinaryGrade d f) (hg : BinaryGrade e g) : BinaryGrade (d+e) (fun p => f p * g p) := by
  refine ⟨fun r p => by rw [hf.scale,hg.scale,pow_add]; ring, fun a => ?_⟩
  obtain ⟨q,hq,eq⟩ := hf.slice a
  obtain ⟨s,hs,es⟩ := hg.slice a
  exact ⟨q*s, Polynomial.natDegree_mul_le_of_le hq hs, by simp [eq,es]⟩

private theorem BinaryGrade.sum {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → ℂ → ℝ}
    (h : ∀ j ∈ s, BinaryGrade d (f j)) : BinaryGrade d (fun p => ∑ j ∈ s, f j p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using grade_zero d
  | insert a s ha ih =>
    simpa [Finset.sum_insert, ha] using (h a (by simp)).plus
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem grade_monom (j k : ℕ) :
    BinaryGrade (j+k) (fun p : ℂ => p.re^j * p.im^k) := by
  refine ⟨fun r p => by simp [mul_pow,pow_add]; ring, fun a => ?_⟩
  obtain ⟨q,hq,eq⟩ := grade_re.slice a
  obtain ⟨s,hs,es⟩ := grade_im.slice a
  refine ⟨q^j * s^k, Polynomial.natDegree_mul_le_of_le ?_ ?_, by simp [eq,es]⟩
  · simpa using Polynomial.natDegree_pow_le_of_le j hq
  · simpa using Polynomial.natDegree_pow_le_of_le k hs

private theorem BinaryGrade.cmul {d : ℕ} {f : ℂ → ℝ} (hf : BinaryGrade d f) (c : ℝ) :
    BinaryGrade d (fun p => c * f p) := by simpa using (grade_const c).times hf

private theorem grade_linear (L : ℂ →L[ℝ] ℝ) : BinaryGrade 1 L := by
  have h := (grade_re.cmul (L 1)).plus (grade_im.cmul (L Complex.I))
  convert h using 1
  funext p
  rw [decompose_space]
  ring

private def monom (j k : ℕ) (p : ℂ) := p.re^j * p.im^k

private theorem monom_partial (j k : ℕ) (v : ℂ) :
    BinaryGrade (j+k-1) (fun p => fderiv ℝ (monom j k) p v) := by
  have heq (p : ℂ) : fderiv ℝ (monom j k) p v =
      (j * v.re) * monom (j-1) k p + (k * v.im) * monom j (k-1) p := by
    have h := ((Complex.reCLM.hasFDerivAt (x := p)).pow j).mul
      ((Complex.imCLM.hasFDerivAt (x := p)).pow k)
    erw [h.fderiv]
    simp [monom, smul_eq_mul]
    ring
  simp_rw [heq]
  apply BinaryGrade.plus
  · cases j with
    | zero => simpa using grade_zero (0+k-1)
    | succ j =>
      convert (grade_monom j k).cmul ((j+1 : ℕ) * v.re) using 1 <;> simp [monom]
  · cases k with
    | zero => simpa using grade_zero (j+0-1)
    | succ k => simpa [monom] using (grade_monom j k).cmul ((k+1 : ℕ)*v.im)


private def monomials (d : ℕ) (c : Fin (d+1) → ℝ) (p : ℂ) :=
  ∑ j, c j * monom j (d-j) p

private theorem diff_monom (j k : ℕ) : Differentiable ℝ (monom j k) :=
  (Complex.reCLM.differentiable.pow _).mul (Complex.imCLM.differentiable.pow _)

private def HasGradedDerivative (d : ℕ) (f : ℂ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ v : ℂ, BinaryGrade (d-1) (fun p => fderiv ℝ f p v)

private theorem HasGradedDerivative.term (j k : ℕ) : HasGradedDerivative (j+k) (monom j k) :=
  ⟨diff_monom j k, monom_partial j k⟩

private theorem HasGradedDerivative.plus {d : ℕ} {f g : ℂ → ℝ}
    (hf : HasGradedDerivative d f) (hg : HasGradedDerivative d g) :
    HasGradedDerivative d (fun p => f p + g p) := by
  refine ⟨hf.1.fun_add hg.1, fun v => ?_⟩
  convert (hf.2 v).plus (hg.2 v) using 1
  funext p
  rw [fderiv_fun_add (hf.1 p) (hg.1 p)]
  rfl

private theorem HasGradedDerivative.sum {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → ℂ → ℝ}
    (hf : ∀ j ∈ s, HasGradedDerivative d (f j)) :
    HasGradedDerivative d (fun p => ∑ j ∈ s, f j p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [HasGradedDerivative] using grade_zero (d-1)
  | insert a s ha ih =>
    simpa [Finset.sum_insert,ha] using (hf a (by simp)).plus
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem HasGradedDerivative.cmul {d : ℕ} {f : ℂ → ℝ}
    (hf : HasGradedDerivative d f) (c : ℝ) :
    HasGradedDerivative d (fun p => c * f p) := by
  refine ⟨hf.1.const_mul _, fun v => ?_⟩
  convert (hf.2 v).cmul c using 1
  funext p
  exact congrArg (fun D : ℂ →L[ℝ] ℝ => D v) (((hf.1 p).hasFDerivAt.const_mul c).fderiv)

private theorem Fn_momentum {n : ℕ} (hn : 2 ≤ n) (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (z : ℂ) :
    HasGradedDerivative n (fun p => riemannFn n a b (z,p)) := by
  have h1 (j : Fin (n+1)) : HasGradedDerivative n (monom j (n-j)) := by
    convert HasGradedDerivative.term j (n-j) using 1; omega
  have h2 (j : Fin (n-2+1)) : HasGradedDerivative n
      (fun p => monom (j+2) (n-2-j) p + monom j (n-2-j+2) p) := by
    apply HasGradedDerivative.plus
    · convert HasGradedDerivative.term (j+2) (n-2-j) using 1; omega
    · convert HasGradedDerivative.term j (n-2-j+2) using 1; omega
  have h := (HasGradedDerivative.sum Finset.univ (fun j _ => (h1 j).cmul (a j))).plus
    (HasGradedDerivative.sum Finset.univ (fun j _ => (h2 j).cmul (b j z)))
  convert h using 1
  funext p
  unfold riemannFn evalHomogMom monom
  rw [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> simp [pow_add] <;> ring

private def spatialVariation {d : ℕ} (b : Fin (d+1) → ℂ → ℝ) (z p : ℂ) : ℝ :=
  ∑ j, fderiv ℝ (b j) z p * monom j (d-j) p

private theorem spatial_grade {d : ℕ} (b : Fin (d+1) → ℂ → ℝ) (z : ℂ) :
    BinaryGrade (d+1) (spatialVariation b z) := by
  unfold spatialVariation
  apply BinaryGrade.sum
  intro j _
  change BinaryGrade (d+1) (fun p => fderiv ℝ (b j) z p * (p.re^((j:ℕ)) * p.im^(d-j)))
  convert (grade_linear (fderiv ℝ (b j) z)).times (grade_monom j (d-j)) using 1; omega

private theorem spatial_deriv {n : ℕ} (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (hb : ∀ j, ContDiff ℝ 1 (b j)) (z p : ℂ) :
    fderiv ℝ (fun w => riemannFn n a b (w,p)) z p =
      (p.re^2+p.im^2) * spatialVariation b z p := by
  have he : (fun w => riemannFn n a b (w,p)) =
      (fun w => monomials n a p + (p.re^2+p.im^2) *
        ∑ j, b j w * monom j (n-2-j) p) := by
    funext w
    simp [riemannFn, evalHomogMom, monomials, monom, mul_assoc]
  rw [he]
  have d (j : Fin (n-2+1)) := ((hb j).differentiable (by norm_num) z).hasFDerivAt.mul_const
    (monom j (n-2-j) p)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => d j)
  have h := (hs.const_mul (p.re^2+p.im^2)).const_add (monomials n a p)
  erw [h.fderiv]
  simp [spatialVariation, smul_eq_mul, mul_comm]


private theorem bracket_form {n : ℕ} (hn : 2 ≤ n) (a : Fin (n+1) → ℝ)
    (b : Fin (n-2+1) → ℂ → ℝ) (hb : ∀ j, ContDiff ℝ 1 (b j))
    (Λ : ℂ → ℝ) (hΛ : ContDiff ℝ 1 Λ) (z : ℂ) (hz : Λ z ≠ 0) :
    ∃ P : ℂ → ℝ, BinaryGrade (n-1) P ∧ ∀ p : ℂ,
      (Λ z)^2 * PoissonBracket (Hamiltonian Λ) (riemannFn n a b) (z,p) =
        (p.re^2+p.im^2) * P p := by
  let F := riemannFn n a b
  let grad : ℂ := ⟨partialX Λ z,partialY Λ z⟩
  let Q := spatialVariation b z
  let M := fun p => fderiv ℝ (fun w => F (z,w)) p grad
  have hgQ : BinaryGrade (n-1) Q := by
    have hh := spatial_grade b z
    convert hh using 1; omega
  have hgM : BinaryGrade (n-1) M := (Fn_momentum hn a b z).2 grad
  refine ⟨fun p => Λ z * Q p + (1/2)*M p, (hgQ.cmul _).plus (hgM.cmul _), fun p => ?_⟩
  have hF := regular_Fn n a b hb
  let D := fderiv ℝ F (z,p)
  have df : HasFDerivAt F D (z,p) := (hF.differentiable (by norm_num) _).hasFDerivAt
  have dx : D (p,0) = (p.re^2+p.im^2)*Q p := by
    calc
      _ = fderiv ℝ (fun w => F (w,p)) z p := congrArg (fun A : ℂ →L[ℝ] ℝ => A p)
        (df.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z p)).fderiv.symm
      _ = _ := spatial_deriv a b hb z p
  have dp : D (0,grad) = M p := congrArg (fun A : ℂ →L[ℝ] ℝ => A grad)
    (df.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) z p)).fderiv.symm
  rw [decompose_CLM D p 0] at dx
  rw [decompose_CLM D 0 grad] at dp
  simp only [Complex.zero_re, Complex.zero_im, zero_mul, add_zero, zero_add] at dx dp
  rw [scaled_poisson Λ F z p hΛ hz hF]
  change Λ z*(p.re*D (1,0)+p.im*D (Complex.I,0))+
    (p.re^2+p.im^2)/2*(grad.re*D (0,1)+grad.im*D (0,Complex.I)) = _
  rw [dx,dp]
  ring

theorem lemma_2_1_riemann_invariant_equiv_proved
    {n : ℕ} (hn : 2 ≤ n) (Γ : Lattice2D)
    (Λ : ℂ → ℝ) (hΛ_c1 : ContDiff ℝ 1 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (c0 : Fin (n + 1) → ℝ)
    (Q : Fin (n - 2 + 1) → ℂ → ℝ) (hQ_c1 : ∀ j, ContDiff ℝ 1 (Q j)) (hQ_per : ∀ j, IsLatticePeriodic Γ (Q j))
    (θ : Fin n → ℂ → ℝ)
    (hθ_cont : ∀ i, Continuous (θ i))
    (hθ_per : ∀ i z (m k : ℤ), ∃ l : ℤ,
      θ i (z + (m : ℝ) • Γ.e1 + (k : ℝ) • Γ.e2) = θ i z + 2 * Real.pi * (l : ℝ))
    (hθ_crit : ∀ i z, deriv (riemannGn n c0 Q z) (θ i z) = 0)
    (hθ_nondeg : ∀ i z, deriv (deriv (riemannGn n c0 Q z)) (θ i z) ≠ 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ z, Real.sin (θ j z - θ i z) ≠ 0) :
    let r : Fin n → ℂ → ℝ := fun i z => (Λ z) ^ ((n : ℝ) / 2) * riemannGn n c0 Q z (θ i z)
    (∀ i, ContDiff ℝ 1 (θ i)) ∧
    (∀ i, ContDiff ℝ 1 (r i) ∧ IsLatticePeriodic Γ (r i)) ∧
    (∀ z : ℂ,
      (∀ p : ℂ, PoissonBracket (Hamiltonian Λ) (riemannFn n c0 Q) (z, p) = 0) ↔
      (∀ i : Fin n, Real.cos (θ i z) * partialX (r i) z + Real.sin (θ i z) * partialY (r i) z = 0)) := by
  let r := fun i z => (Λ z)^((n:ℝ)/2)*riemannGn n c0 Q z (θ i z)
  have hregular (i) := branch_regular n Γ Λ hΛ_c1 hΛ_pos hΛ_per c0 Q hQ_c1 hQ_per
    (θ i) (hθ_cont i) (hθ_per i) (hθ_crit i) (hθ_nondeg i)
  refine ⟨fun i => (hregular i).1, fun i => (hregular i).2, fun z => ?_⟩
  let rad := Real.sqrt (Λ z)
  have hrad : 0 < rad := Real.sqrt_pos.mpr (hΛ_pos z)
  have hbranch (i) := bracket_branch hn c0 Q hQ_c1 Λ hΛ_c1 hΛ_pos (θ i)
    (hregular i).1 (hθ_crit i) z
  constructor
  · intro h i
    have he := hbranch i
    dsimp only at he
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (hΛ_pos z).ne' hrad.ne')
  · intro h
    obtain ⟨P,hP,he⟩ := bracket_form hn c0 Q hQ_c1 Λ hΛ_c1 z (hΛ_pos z).ne'
    have htest (i : Fin n) : P (unitDir (θ i z)) = 0 := by
      have ht := hbranch i
      dsimp only at ht
      rw [h i, mul_zero, he] at ht
      have hnorm : (rad • unitDir (θ i z)).re^2 + (rad • unitDir (θ i z)).im^2 = rad^2 := by
        simp [unitDir, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
      change ((rad • unitDir (θ i z)).re^2 + (rad • unitDir (θ i z)).im^2) * P _ = 0 at ht
      rw [hnorm,hP.scale] at ht
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hrad.ne'))).resolve_left
        (pow_ne_zero _ hrad.ne')
    have hzero : P 0 = 0 := by
      simpa [zero_pow (by omega : n-1 ≠ 0)] using hP.scale 0 0
    have hz := projective_sampling (by omega : n-1 < n) (fun i => θ i z)
      (fun i j hij => hθ_dist i j hij z) P hP.scale hP.slice hzero htest
    intro p
    have ht := he p
    rw [hz, mul_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (hΛ_pos z).ne')

end
end BKFTorus.Proofs
