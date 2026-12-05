module

/-
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Defs.Basic
import all BKFTorus.Proofs.RiemannInvariant
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Compatibility of the critical-angle equations

We first obtain smoothness of coordinate derivatives on a complex polydisk from Cauchy's
integral formula. On the real cube, write the scaled angular polynomial as a top harmonic
and a homogeneous lower part. Its variation in a critical-value coordinate satisfies a
first-order angular identity by interpolation on the critical rays. Two angular derivatives
then express the normal-angle coefficient as a difference of logarithmic derivatives of
the top amplitude and the angular Hessian. This closedness extends to the complex polydisk.

For the cotangent speeds, differentiating the speed equations yields the Tsarev identities.
For the support functions the sine and cosine of the normal angle provide two solutions,
whose determinant is nonzero. Coordinatewise unfoldings preserve closedness even where
an unfolding derivative vanishes.
-/

@[expose] public section
namespace BKFTorus.Proofs
open scoped Topology ContDiff
open Set Filter
noncomputable section

private def includeReal {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i:ℂ)

private theorem polydisk_ball {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    complexPolydisk x r = Metric.ball (includeReal x) r := by
  ext z
  rw [Metric.mem_ball,dist_pi_lt_iff hr]
  simp only [complexPolydisk,Set.mem_ofPred_eq,dist_eq_norm,includeReal]

/-- A holomorphic identity in a complex polydisk is determined by its real cube. -/
private theorem polydisk_identity {n : ℕ} (x : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {f g : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (complexPolydisk x δ))
    (hg : DifferentiableOn ℂ g (complexPolydisk x δ))
    (hfg : ∀ z ∈ realPolydisk x δ, f (includeReal z) = g (includeReal z)) :
    EqOn f g (complexPolydisk x δ) := by
  intro z hz
  let u := fun i => (z i).re
  let v := fun i => (z i).im
  let γ := fun t : ℂ => includeReal u + t • includeReal v
  let U := γ ⁻¹' complexPolydisk x δ
  have hγ : Differentiable ℂ γ := differentiable_const _ |>.add (differentiable_id.smul_const _)
  have Uopen : IsOpen U := by
    change IsOpen (γ ⁻¹' complexPolydisk x δ)
    rw [polydisk_ball _ hδ]
    exact Metric.isOpen_ball.preimage hγ.continuous
  have Uconv : Convex ℝ U := by
    intro t ht w hw a b ha hb hab
    have he : γ (a • t+b • w) = a • γ t + b • γ w := by
      funext i; dsimp [γ,includeReal]
      have hc := congrArg Complex.ofReal hab
      push_cast at hc
      change (u i:ℂ) + (((a:ℂ)*t+(b:ℂ)*w)*(v i:ℂ)) = (a:ℂ)*((u i:ℂ)+t*(v i:ℂ))+(b:ℂ)*((u i:ℂ)+w*(v i:ℂ))
      linear_combination -(u i:ℂ)*hc
    change γ _ ∈ complexPolydisk x δ
    rw [he,polydisk_ball _ hδ]
    rw [mem_preimage,polydisk_ball _ hδ] at ht hw
    exact convex_ball _ _ ht hw ha hb hab
  have realmem (t : ℝ) (ht : (t:ℂ) ∈ U) : u+t • v ∈ realPolydisk x δ := by
    intro i
    specialize ht i
    simpa [γ,includeReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] using ht
  have h0 : (0:ℂ) ∈ U := by
    intro i
    have hr := (Complex.abs_re_le_norm (z i - (x i:ℂ))).trans_lt (hz i)
    simpa [γ,includeReal,u,Complex.sub_re,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_sub] using hr
  have hI : γ Complex.I = z := by
    funext i; apply Complex.ext <;> simp [γ,includeReal,u,v]
  have hi : Complex.I ∈ U := by change γ Complex.I ∈ complexPolydisk x δ; rwa [hI]
  have pr : MapsTo γ U (complexPolydisk x δ) := fun _ h => h
  have F := ((hf.comp hγ.differentiableOn pr).analyticOnNhd Uopen)
  have G := ((hg.comp hγ.differentiableOn pr).analyticOnNhd Uopen)
  have e : ∀ᶠ t : ℝ in 𝓝 0, (f ∘ γ) (t:ℂ) = (g ∘ γ) (t:ℂ) := by
    have hpre := (Uopen.preimage Complex.continuous_ofReal).mem_nhds (by simpa using h0 : (0:ℝ) ∈ Complex.ofReal ⁻¹' U)
    filter_upwards [hpre] with t ht
    have hγt : γ t = includeReal (u + t • v) := by funext i; simp [γ,includeReal]
    simpa [Function.comp_def,hγt] using hfg _ (realmem t ht)
  have hpun : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Complex.ofReal
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht using (by simpa using ht)
  have he := F.eqOn_of_preconnected_of_frequently_eq G Uconv.isPreconnected h0
    (hpun.frequently ((e.filter_mono nhdsWithin_le_nhds).frequently))
  simpa only [Function.comp_apply,hI] using he hi

private def partialC {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  fderiv ℂ f z (Pi.single j 1)

private def cauchyWeight (r : ℝ) (t : ℝ) : ℂ :=
  deriv (circleMap 0 r) t * ((circleMap 0 r t)^2)⁻¹

private theorem weight_continuous {r : ℝ} (hr : 0<r) : Continuous (cauchyWeight r) := by
  unfold cauchyWeight
  simp only [deriv_circleMap]
  apply Continuous.mul (by fun_prop)
  exact ((continuous_circleMap _ _).pow 2).inv₀ (fun t => pow_ne_zero _ (circleMap_ne_center hr.ne'))

private theorem room_for_circle {n : ℕ} {z y : Fin n → ℂ} {r : ℝ} (hr : 0<r)
    (hy : y ∈ Metric.ball z r) (j : Fin n) {s : ℂ} (hs : ‖s‖ ≤ r) :
    y + s • Pi.single j (1:ℂ) ∈ Metric.ball z (3*r) := by
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [show y+s • Pi.single j (1:ℂ)-z=(y-z)+s • Pi.single j (1:ℂ) by abel]
  have h := norm_add_le (y-z) (s • Pi.single j (1:ℂ))
  have hh : ‖(Pi.single j (1:ℂ) : Fin n → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
    intro k; by_cases e : k = j
    · subst k; simp
    · simp [Pi.single_eq_of_ne e])
  have hb := mul_le_mul hs hh (norm_nonneg _) hr.le
  rw [norm_smul] at h
  linarith

private theorem partial_cauchy {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) (ho : IsOpen U) {z : Fin n → ℂ} {r : ℝ}
    (hr : 0<r) (sub : Metric.ball z (3*r) ⊆ U) (j : Fin n) {y} (hy : y ∈ Metric.ball z r) :
    partialC f j y = (2*Real.pi*Complex.I)⁻¹ *
      ∫ t in (0:ℝ)..(2*Real.pi), cauchyWeight r t * f (y+circleMap 0 r t • Pi.single j (1:ℂ)) := by
  let γ := fun s : ℂ => y+s • Pi.single j (1:ℂ)
  let W := γ ⁻¹' U
  have w (s : ℂ) (hs : s ∈ Metric.closedBall 0 r) : γ s ∈ U :=
    sub (room_for_circle hr hy j (by simpa [Metric.mem_closedBall,dist_zero_right] using hs))
  have hγ : HasDerivAt γ (Pi.single j 1) 0 := by
    simpa [γ] using ((hasDerivAt_id (0:ℂ)).smul_const (Pi.single j (1:ℂ))).const_add y
  have cg : Differentiable ℂ γ := differentiable_const _ |>.add (differentiable_id.smul_const _)
  have wo : IsOpen W := ho.preimage cg.continuous
  have d := Complex.cderiv_eq_deriv wo (hf.comp cg.differentiableOn (fun _ hx => hx)) hr w
  have dy := (hf.differentiableAt (ho.mem_nhds (w 0 (Metric.mem_closedBall_self hr.le)))).hasFDerivAt.comp_hasDerivAt 0 hγ
  have eq : deriv (f ∘ γ) 0 = partialC f j y := by simpa [partialC,γ] using dy.deriv
  rw [← eq, ← d]
  simp only [Complex.cderiv, circleIntegral, sub_zero,smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp [cauchyWeight,γ,mul_assoc]

private theorem continuous_partialC {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) (ho : IsOpen U) (j : Fin n) : ContinuousOn (partialC f j) U := by
  intro z hz
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let r := s/3
  have hr : 0<r := div_pos hs (by norm_num)
  have sub : Metric.ball z (3*r) ⊆ U := by rwa [show 3*r=s by dsimp [r]; ring]
  let V := Metric.ball z r
  let g := fun y : V => fun t : ℝ => cauchyWeight r t * f (y.val+circleMap 0 r t • Pi.single j (1:ℂ))
  have hcont : Continuous g.uncurry := by
    apply Continuous.mul ((weight_continuous hr).comp continuous_snd)
    apply hf.continuousOn.comp_continuous
    · fun_prop
    · intro ⟨y,t⟩
      exact sub (room_for_circle hr y.property j (by simp [norm_circleMap_zero,abs_of_pos hr]))
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume) hcont 0 (2*Real.pi)
  have H : Continuous (fun y : V => partialC f j y.val) := by
    have e (y:V) := partial_cauchy hf ho hr sub j y.property
    exact (continuous_const.mul hI).congr (fun y => (e y).symm)
  exact ((continuousOn_iff_continuous_domRestrict.mpr H).continuousAt (Metric.ball_mem_nhds z hr)).continuousWithinAt

private theorem sum_fderiv_coords {n : ℕ} {f : (Fin n → ℂ) → ℂ} (z : Fin n → ℂ) : fderiv ℂ f z =
    ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).smulRight (partialC f i z) := by
  ext v
  rw [sum_apply]
  change fderiv ℂ f z v = ∑ i, v i • fderiv ℂ f z (Pi.single i 1)
  simp_rw [← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

private theorem continuous_fderiv_of_holo {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) (ho : IsOpen U) : ContinuousOn (fderiv ℂ f) U := by
  have eq := sum_fderiv_coords (f := f)
  apply ContinuousOn.congr _ (fun z _ => eq z)
  apply continuousOn_finsetSum
  intro i _
  have h := continuous_partialC hf ho i
  exact (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) ℂ (ContinuousLinearMap.proj i)).continuous.comp_continuousOn h

/-- Cauchy's derivative formula depends holomorphically on the center in a finite-dimensional
polydisk. After continuity of the first derivative, differentiation under the circle integral is
justified by a uniform bound on a compact neighborhood. -/
private theorem holo_partialC {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) (ho : IsOpen U) (j : Fin n) : DifferentiableOn ℂ (partialC f j) U := by
  intro z hz
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let r := s/5
  have hr : 0<r := div_pos hs (by norm_num)
  have hball : Metric.ball z (3*r) ⊆ U := (Metric.ball_subset_ball (by dsimp [r]; linarith)).trans sub
  have hK : Metric.closedBall z (3*r) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans sub
  let V := Metric.ball z r
  let T := fun (y : Fin n → ℂ) (t : ℝ) => y + circleMap 0 r t • Pi.single j (1:ℂ)
  let F := fun y t => cauchyWeight r t * f (T y t)
  let D := fun y t => cauchyWeight r t • fderiv ℂ f (T y t)
  have inn {y} (hy : y ∈ V) (t : ℝ) : T y t ∈ Metric.ball z (3*r) :=
    room_for_circle hr hy j (by simp [norm_circleMap_zero,abs_of_pos hr])
  have ct (y) : Continuous (T y) := by dsimp [T]; fun_prop
  have cF {y} (hy : y ∈ V) : Continuous (F y) := (weight_continuous hr).mul
    (hf.continuousOn.comp_continuous (ct y) (fun t => hball (inn hy t)))
  have cz : z ∈ V := Metric.mem_ball_self hr
  have hc := continuous_fderiv_of_holo hf ho
  have cD {y} (hy : y ∈ V) : Continuous (D y) := (weight_continuous hr).smul
    (hc.comp_continuous (ct y) (fun t => hball (inn hy t)))
  obtain ⟨M,hM⟩ := (isCompact_closedBall z (3*r)).exists_bound_of_continuousOn (hc.mono hK)
  let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc 0 (2*Real.pi))
  have boundInt : MeasureTheory.Integrable (fun t => ‖cauchyWeight r t‖*max M 0) μ :=
    ((weight_continuous hr).norm.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have derivInt : HasFDerivAt (fun y => ∫ t, F y t ∂μ) (∫ t, D z t ∂μ) z := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := V) (bound := fun t => ‖cauchyWeight r t‖*max M 0)
      (Metric.ball_mem_nhds z hr)
    · filter_upwards [Metric.ball_mem_nhds z hr] with y hy using (cF hy).aestronglyMeasurable
    · exact (cF cz).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (cD cz).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t y hy => by
        change ‖cauchyWeight r t • fderiv ℂ f (T y t)‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((hM _ (Metric.ball_subset_closedBall (inn hy t))).trans (le_max_left _ _)) (norm_nonneg _)
    · exact boundInt
    · exact Filter.Eventually.of_forall fun t y hy => by
        exact (((hf.differentiableAt (ho.mem_nhds (hball (inn hy t)))).hasFDerivAt.comp y
          ((hasFDerivAt_id y).add_const _)).const_mul _).congr_fderiv (by ext; simp [D,T])
  have eq : partialC f j =ᶠ[𝓝 z] fun y => (2*Real.pi*Complex.I)⁻¹ * ∫ t, F y t ∂μ := by
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    simpa only [μ,F,T,intervalIntegral.integral_of_le Real.two_pi_pos.le] using partial_cauchy hf ho hr hball j hy
  exact (derivInt.differentiableAt.const_mul _).congr_of_eventuallyEq eq |>.differentiableWithinAt

private theorem smooth_of_holo {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing f with
  | zero => simpa using hf.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hf, by simp, ?_⟩
    apply ContDiffOn.congr _ (fun z _ => sum_fderiv_coords (f := f) z)
    apply ContDiffOn.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) ℂ (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn
      (ih (holo_partialC hf ho i))

section Jet
variable (K : Type*) [RCLike K] {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]

private def jet (v : E) (f : E → F) (x : E) : F := fderiv K f x v

variable {K} {U : Set E} {x : E} {v w : E} {f g : E → F}

private theorem jet_congr (e : f =ᶠ[𝓝 x] g) : jet K v f x = jet K v g x :=
  congrArg (fun d : E →L[K] F => d v) (e.fderiv_eq (𝕜 := K))

private theorem jet_smooth (ho : IsOpen U) (hf : ContDiffOn K ∞ f U) (v : E) :
    ContDiffOn K ∞ (jet K v f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private theorem jet_comm (hf : ContDiffAt K ∞ f x) (v w : E) :
    jet K w (jet K v f) x = jet K v (jet K w f) x := by
  have d := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e (a b : E) : jet K a (jet K b f) x = fderiv K (fderiv K f) x a b := by
    unfold jet
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [e,e]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private theorem jet_add (v : E) (hf : DifferentiableAt K f x) (hg : DifferentiableAt K g x) :
    jet K v (fun y => f y + g y) x = jet K v f x + jet K v g x := by
  simp [jet,fderiv_fun_add hf hg]

private theorem jet_sub (v : E) (hf : DifferentiableAt K f x) (hg : DifferentiableAt K g x) :
    jet K v (fun y => f y - g y) x = jet K v f x - jet K v g x := by
  simp [jet,fderiv_fun_sub hf hg]

private theorem jet_mul {f g : E → K} (v : E) (hf : DifferentiableAt K f x) (hg : DifferentiableAt K g x) :
    jet K v (fun y => f y * g y) x = jet K v f x * g x + f x * jet K v g x := by
  rw [jet,fderiv_fun_mul hf hg]
  simp [jet,mul_comm,add_comm]

private theorem jet_div {f g : E → K} (v : E) (hf : DifferentiableAt K f x) (hg : DifferentiableAt K g x)
    (hn : g x ≠ 0) : jet K v (fun y => f y / g y) x = (jet K v f x * g x - f x * jet K v g x) / (g x)^2 := by
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x hg.hasFDerivAt
  simp only [div_eq_mul_inv]
  have di : DifferentiableAt K (fun y => (g y)⁻¹) x := hi.differentiableAt
  rw [jet_mul _ hf di]
  change _ + f x * (fderiv K ((fun z : K => z⁻¹) ∘ g) x v) = _
  rw [hi.fderiv]
  simp [jet]
  field_simp
  ring

private theorem jet_const_mul {f : E → K} (v : E) (a : K) (hf : DifferentiableAt K f x) :
    jet K v (fun y => a*f y) x = a * jet K v f x := by
  rw [jet_mul _ (differentiableAt_const _) hf]
  simp [jet]

private theorem closed_log_jet {f : E → K} (ho : IsOpen U) (hf : ContDiffOn K ∞ f U)
    (hx : x ∈ U) (h0 : f x ≠ 0) (v w : E) :
    jet K w (fun y => jet K v f y / f y) x = jet K v (fun y => jet K w f y / f y) x := by
  have d {g : E → K} (h : ContDiffOn K ∞ g U) := (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  rw [jet_div _ (d (jet_smooth ho hf _)) (d hf) h0, jet_div _ (d (jet_smooth ho hf _)) (d hf) h0,
    jet_comm (hf.contDiffAt (ho.mem_nhds hx)) v w]
  ring

end Jet

/-- Angular restrictions of real homogeneous binary forms. -/
private def AngularGrade (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℂ → ℝ, BinaryGrade d P ∧ ∀ t, P (unitDir t) = f t

private theorem AngularGrade.add {d f g} (hf : AngularGrade d f) (hg : AngularGrade d g) :
    AngularGrade d (fun t => f t+g t) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨_,hP.plus hQ,fun t => by simp [eP,eQ]⟩

private theorem AngularGrade.mul {d e f g} (hf : AngularGrade d f) (hg : AngularGrade e g) :
    AngularGrade (d+e) (fun t => f t*g t) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨_,hP.times hQ,fun t => by simp [eP,eQ]⟩

private theorem AngularGrade.smul {d f} (hf : AngularGrade d f) (a : ℝ) :
    AngularGrade d (fun t => a*f t) := by
  obtain ⟨P,hP,eP⟩ := hf
  exact ⟨_,hP.cmul a,fun t => by simp [eP]⟩

private theorem angularZero (d) : AngularGrade d (fun _ => 0) := ⟨_,grade_zero d,fun _ => rfl⟩
private theorem angularConst (a : ℝ) : AngularGrade 0 (fun _ => a) := ⟨_,grade_const a,fun _ => rfl⟩
private theorem angularCos : AngularGrade 1 Real.cos := ⟨_,grade_re,fun _ => rfl⟩
private theorem angularSin : AngularGrade 1 Real.sin := ⟨_,grade_im,fun _ => rfl⟩

private theorem AngularGrade.sum {ι : Type*} [Fintype ι] {d} {f : ι → ℝ → ℝ}
    (h : ∀ j, AngularGrade d (f j)) : AngularGrade d (fun t => ∑ j, f j t) := by
  classical
  choose P hP he using h
  exact ⟨_,BinaryGrade.sum Finset.univ (fun j _ => hP j),fun t => by simp [he]⟩

private theorem AngularGrade.lift {d f} (hf : AngularGrade d f) : AngularGrade (d+2) f := by
  obtain ⟨P,hP,eP⟩ := hf
  have g := (grade_re.times grade_re).plus (grade_im.times grade_im)
  refine ⟨_,hP.times g,fun t => ?_⟩
  simp only [eP]
  change f t * (Real.cos t * Real.cos t + Real.sin t * Real.sin t) = f t
  rw [←sq,←sq,Real.cos_sq_add_sin_sq,mul_one]

private theorem angularSampling {d n : ℕ} (hd : d < n) (hd0 : 0 < d) {f : ℝ → ℝ}
    (hf : AngularGrade d f) (θ : Fin n → ℝ) (hθ : ∀ i j, i ≠ j → Real.sin (θ j-θ i) ≠ 0)
    (h0 : ∀ i, f (θ i)=0) : ∀ t, f t=0 := by
  obtain ⟨P,hP,eP⟩ := hf
  have e := projective_sampling hd θ hθ P hP.scale hP.slice
    (by simpa [zero_pow (Nat.ne_of_gt hd0)] using hP.scale 0 0)
    (fun i => (eP _).trans (h0 i))
  exact fun t => (eP t).symm.trans (e _)

private def harmonic (d : ℕ) (c : ℂ) (t : ℝ) := (c * (unitDir t)^d).re

private theorem harmonic_grade (d : ℕ) (c : ℂ) : AngularGrade d (harmonic d c) := by
  induction d generalizing c with
  | zero =>
    have e : harmonic 0 c = fun _ => c.re := by funext t; simp [harmonic]
    rw [e]; exact angularConst c.re
  | succ d ih =>
    have h := ((ih c).mul angularCos).add ((ih (Complex.I*c)).mul angularSin)
    convert h using 1
    funext t
    simp [harmonic,pow_succ,Complex.mul_re,Complex.mul_im,unitDir]
    ring

private theorem harmonic_deriv (d : ℕ) (c : ℂ) (t : ℝ) :
    HasDerivAt (harmonic d c) (d*harmonic d (Complex.I*c) t) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (((dir_deriv t).pow d).const_mul c)
  change HasDerivAt (fun y => (c*unitDir y^d).re) _ t
  convert h using 1
  · rfl
  · change (d:ℝ)*((Complex.I*c)*unitDir t^d).re = (c*((d:ℂ)*unitDir t^(d-1)*(Complex.I*unitDir t))).re
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.add_one_sub_one,pow_succ,Complex.mul_re,Complex.mul_im,Nat.cast_succ,
        Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,
        Complex.I_re,Complex.I_im]
      ring

private theorem harmonic_smooth (d : ℕ) (c : ℂ) : ContDiff ℝ ∞ (harmonic d c) := by
  have u : ContDiff ℝ ∞ unitDir := by
    change ContDiff ℝ ∞ (fun t => Complex.equivRealProdCLM.symm (Real.cos t,Real.sin t))
    exact Complex.equivRealProdCLM.symm.contDiff.comp (Real.contDiff_cos.prodMk Real.contDiff_sin)
  exact Complex.reCLM.contDiff.comp (contDiff_const.mul (u.pow d))

private theorem sin_shift_grade (a : ℝ) : AngularGrade 1 (fun t => Real.sin (t-a)) := by
  convert (angularSin.smul (Real.cos a)).add (angularCos.smul (-Real.sin a)) using 1
  funext t; rw [Real.sin_sub]; ring

private theorem cos_shift_grade (a : ℝ) : AngularGrade 1 (fun t => Real.cos (t-a)) := by
  simpa only [Real.cos_sub,mul_comm] using
    (angularCos.smul (Real.cos a)).add (angularSin.smul (Real.sin a))

private theorem harmonic_top_cancel (d : ℕ) (c : ℂ) (a t : ℝ) :
    Real.sin (t-a)*harmonic (d+1) c t + Real.cos (t-a)*harmonic (d+1) (Complex.I*c) t =
    harmonic d (Complex.I*c*unitDir a) t := by
  have h : ((Real.sin (t-a):ℝ):ℂ) * unitDir t + (Real.cos (t-a):ℂ) * (Complex.I * unitDir t) =
      Complex.I * unitDir a := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,unitDir,Real.sin_sub,Real.cos_sub] <;>
      nlinarith only [Real.sin_sq_add_cos_sq t |> congrArg (fun x => x*Real.sin a),
        Real.sin_sq_add_cos_sq t |> congrArg (fun x => x*Real.cos a)]
  have he := congrArg Complex.re (congrArg (fun z => c*unitDir t^d*z) h)
  simp only [mul_add,Complex.add_re] at he
  unfold harmonic
  rw [pow_succ]
  convert he using 1 <;> simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

private structure LowShape (d : ℕ) (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  form : AngularGrade d b
  prime : AngularGrade d (deriv b)

private theorem LowShape.mul {d e f g} (hf : LowShape d f) (hg : LowShape e g) :
    LowShape (d+e) (fun t => f t*g t) := by
  refine ⟨hf.smooth.mul hg.smooth,hf.form.mul hg.form,?_⟩
  have he : deriv (fun t => f t*g t) = fun t => deriv f t*g t + f t*deriv g t := by
    funext t
    exact ((hf.smooth.differentiable (by simp) t).hasDerivAt.mul
      (hg.smooth.differentiable (by simp) t).hasDerivAt).deriv
  rw [he]
  exact (hf.prime.mul hg.form).add (hf.form.mul hg.prime)

private theorem LowShape.pow {f} (hf : LowShape 1 f) (m : ℕ) :
    LowShape m (fun t => f t ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    refine ⟨contDiff_const,angularConst 1,?_⟩
    simpa using angularZero 0
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private theorem lowMonomial (j k : ℕ) :
    LowShape (j+k) (fun t => Real.cos t^j * Real.sin t^k) := by
  have c : LowShape 1 Real.cos := ⟨Real.contDiff_cos,angularCos, by
    rw [show deriv Real.cos = fun t => -Real.sin t by funext t; exact (Real.hasDerivAt_cos t).deriv]
    simpa only [neg_one_mul] using angularSin.smul (-1)⟩
  have s : LowShape 1 Real.sin := ⟨Real.contDiff_sin,angularSin,by simpa only [Real.deriv_sin] using angularCos⟩
  exact (c.pow j).mul (s.pow k)

private theorem LowShape.lift {d f} (hf : LowShape d f) : LowShape (d+2) f :=
  ⟨hf.smooth,hf.form.lift,hf.prime.lift⟩

private theorem lowHarmonic (d : ℕ) (c : ℂ) : LowShape d (harmonic d c) := by
  refine ⟨harmonic_smooth _ _,harmonic_grade _ _,?_⟩
  have e := funext fun t => (harmonic_deriv d c t).deriv
  rw [e]
  exact (harmonic_grade _ _).smul _

section AngularFamily
variable {ι : Type*} [Fintype ι]

private def waves (m : ℕ) (b : ι → ℝ → ℝ) (a : ι → ℝ) (t : ℝ) :=
  ∑ l, a l * iteratedDeriv m (b l) t

private theorem wave_term_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m b) := by
  induction m with
  | zero => simpa using hb
  | succ m ih => rw [iteratedDeriv_succ]; exact ContDiff.deriv' (by simpa using ih)

private theorem wave_term_deriv {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (m : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv m b) (iteratedDeriv (m+1) b t) t := by
  rw [iteratedDeriv_succ]
  exact ((wave_term_smooth hb m).differentiable (by simp) t).hasDerivAt

private theorem waves_deriv {b : ι → ℝ → ℝ} (hb : ∀ l, ContDiff ℝ ∞ (b l)) (m : ℕ)
    (a : ι → ℝ) (t : ℝ) : HasDerivAt (waves m b a) (waves (m+1) b a t) t := by
  exact HasDerivAt.fun_sum (fun l _ => (wave_term_deriv (hb l) m t).const_mul (a l))

private theorem waves_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {a : ι → E → ℝ} (ha : ∀ l, ContDiffOn ℝ ∞ (a l) U) {b : ι → ℝ → ℝ}
    (hb : ∀ l, ContDiff ℝ ∞ (b l)) {θ : E → ℝ} (hθ : ContDiffOn ℝ ∞ θ U) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun x => waves m b (fun l => a l x) (θ x)) U :=
  ContDiffOn.sum (fun l _ => (ha l).mul ((wave_term_smooth (hb l) m).comp_contDiffOn hθ))

private theorem waves_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a : ι → E → ℝ} (ha : ∀ l, DifferentiableAt ℝ (a l) x) {b : ι → ℝ → ℝ}
    (hb : ∀ l, ContDiff ℝ ∞ (b l)) {θ : E → ℝ} (hθ : DifferentiableAt ℝ θ x) (m : ℕ) (v : E) :
    jet ℝ v (fun y => waves m b (fun l => a l y) (θ y)) x =
    waves m b (fun l => jet ℝ v (a l) x) (θ x) +
      waves (m+1) b (fun l => a l x) (θ x) * jet ℝ v θ x := by
  have d (l : ι) := (wave_term_deriv (hb l) m (θ x)).comp_hasFDerivAt x hθ.hasFDerivAt
  unfold waves jet
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun l y => a l y * iteratedDeriv m (b l) (θ y)) (fun l _ => (ha l).mul (d l).differentiableAt),sum_apply,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have h := (ha l).hasFDerivAt.mul (d l)
  erw [h.fderiv]
  simp [mul_comm,add_comm]
  ring

/-- The signed critical values make the variation vanish on the other critical rays.
The residual is a homogeneous form of degree at most n-1, since its leading harmonic cancels. -/
private theorem angular_variation {n : ℕ} (hn : 3 ≤ n) {c : ℂ} {b : Option ι → ℝ → ℝ}
    (bt : b none = harmonic n c) (bl : ∀ l, LowShape (n-2) (b (some l)))
    (a q : Option ι → ℝ) (α : ℝ) (htop : q none = α * n * a none)
    (θ : Fin n → ℝ) (j : Fin n)
    (hd : ∀ i k, i ≠ k → Real.sin (θ k-θ i) ≠ 0)
    (hc : ∀ i, waves 1 b a (θ i) = 0) (hr : ∀ i, i ≠ j → waves 0 b q (θ i) = 0) :
    ∀ t, Real.sin (t-θ j) * waves 0 b q t + α * Real.cos (t-θ j) * waves 1 b a t = 0 := by
  let T := fun t => Real.sin (t-θ j) * waves 0 b q t + α * Real.cos (t-θ j) * waves 1 b a t
  have gd : AngularGrade (n-1) T := by
    have et : ∀ t, Real.sin (t-θ j) * harmonic n c t +
        Real.cos (t-θ j) * harmonic n (Complex.I*c) t = harmonic (n-1) (Complex.I*c*unitDir (θ j)) t := by
      intro t
      convert harmonic_top_cancel (n-1) c (θ j) t using 1; rw [show n-1+1=n by omega]
    have htopG := (harmonic_grade (n-1) (Complex.I*c*unitDir (θ j))).smul (α * n * a none)
    have h1 := ((sin_shift_grade (θ j)).mul (AngularGrade.sum (fun l => (bl l).form.smul (q (some l)))))
    have h2 := (((cos_shift_grade (θ j)).mul (AngularGrade.sum (fun l => (bl l).prime.smul (a (some l))))).smul α)
    rw [show 1+(n-2)=n-1 by omega] at h1 h2
    convert htopG.add (h1.add h2) using 1
    funext t
    dsimp [T,waves]
    rw [Fintype.sum_option,Fintype.sum_option,bt,htop]
    simp only [iteratedDeriv_zero,iteratedDeriv_one,(harmonic_deriv n c t).deriv]
    linear_combination (α * n * a none) * et t
  apply angularSampling (by omega : n-1<n) (by omega) gd θ hd
  intro i
  by_cases e : i=j
  · subst i; simp [T,hc]
  · simp [T,hc,hr i e]

/-- First and second angular derivatives of the interpolated variation at a different
critical direction. The root is simple, so its angular Hessian is nonzero. -/
private theorem curvature_variation {b : ι → ℝ → ℝ} (hb : ∀ l, ContDiff ℝ ∞ (b l))
    (a q : ι → ℝ) (α u t w : ℝ)
    (h : ∀ y, Real.sin (y-u)*waves 0 b q y + α*Real.cos (y-u)*waves 1 b a y = 0)
    (hJ : waves 0 b q t = 0) (hH : waves 1 b a t = 0)
    (hcrit : waves 1 b q t + waves 2 b a t*w = 0)
    (h2 : waves 2 b a t ≠ 0) (hs : Real.sin (t-u) ≠ 0) :
    Real.cos (u-t) / Real.sin (u-t)*w =
      α - (waves 2 b q t + waves 3 b a t*w)/(2*waves 2 b a t) := by
  let sn := fun y => Real.sin (y-u)
  let cs := fun y => Real.cos (y-u)
  have ds (y) : HasDerivAt sn (cs y) y := by
    simpa [sn,cs,Function.comp_def] using (Real.hasDerivAt_sin (y-u)).comp y ((hasDerivAt_id y).sub_const u)
  have dc (y) : HasDerivAt cs (-sn y) y := by
    simpa [sn,cs,Function.comp_def] using (Real.hasDerivAt_cos (y-u)).comp y ((hasDerivAt_id y).sub_const u)
  let S0 := fun y => sn y * waves 0 b q y + α*(cs y * waves 1 b a y)
  let S1 := fun y => cs y*waves 0 b q y + sn y*waves 1 b q y +
    α*((-sn y)*waves 1 b a y + cs y*waves 2 b a y)
  have e0 : S0 = fun _ => 0 := funext fun y => by simpa [S0,sn,cs,mul_assoc] using h y
  have d0 (y) : HasDerivAt S0 (S1 y) y :=
    ((ds y).mul (waves_deriv hb 0 q y)).add (((dc y).mul (waves_deriv hb 1 a y)).const_mul α)
  have e1 : S1 = fun _ => 0 := funext fun y => by simpa [e0] using (d0 y).deriv.symm
  have one := congrFun e1 t
  change cs t*waves 0 b q t + sn t*waves 1 b q t + α*((-sn t)*waves 1 b a t + cs t*waves 2 b a t)=0 at one
  have d1 := (((dc t).mul (waves_deriv hb 0 q t)).add ((ds t).mul (waves_deriv hb 1 q t))).add
    ((((ds t).neg.mul (waves_deriv hb 1 a t)).add ((dc t).mul (waves_deriv hb 2 a t))).const_mul α)
  have de : deriv S1 t = 0 := by simp [e1]
  rw [show deriv S1 t = _ from d1.deriv] at de
  have hw : sn t*w = α*cs t := by
    apply mul_right_cancel₀ h2
    linear_combination -one + sn t*hcrit + cs t*hJ - α*sn t*hH
  rw [show u-t=-(t-u) by ring,Real.cos_neg,Real.sin_neg]
  change cs t / (-sn t) * w = _
  have hs' : sn t ≠ 0 := hs
  field_simp [hs',h2]
  simp only [Pi.neg_apply] at de
  linear_combination (norm := ring_nf)
    de - 2*cs t*hcrit + sn t*hJ + α*cs t*hH + waves 3 b a t*hw

/-- For a signed critical-value family with top amplitude `L = a none`, put
`Hᵢ = ∂²_t h(x,θᵢ(x))`. At distinct directions the cotangent coefficient is
`(∂ⱼL)/(n L) - (∂ⱼHᵢ)/(2 Hᵢ)`. Both denominators are nonzero on the real cube,
and mixed derivatives of each logarithmic derivative commute. -/
private theorem real_angle_closed {n : ℕ} (hn : 3 ≤ n) {U : Set (Fin n → ℝ)} (ho : IsOpen U)
    {c : ℂ} {b : Option ι → ℝ → ℝ} (bt : b none = harmonic n c)
    (bl : ∀ l, LowShape (n-2) (b (some l)))
    {a : Option ι → (Fin n → ℝ) → ℝ} (ha : ∀ l, ContDiffOn ℝ ∞ (a l) U)
    (hL : ∀ x ∈ U, a none x ≠ 0) {θ : Fin n → (Fin n → ℝ) → ℝ}
    (hθ : ∀ i, ContDiffOn ℝ ∞ (θ i) U)
    (hd : ∀ x ∈ U, ∀ i k, i ≠ k → Real.sin (θ k x-θ i x) ≠ 0)
    (hc : ∀ i x, x ∈ U → waves 1 b (fun l => a l x) (θ i x) = 0)
    (h2 : ∀ i x, x ∈ U → waves 2 b (fun l => a l x) (θ i x) ≠ 0)
    (s : Fin n → ℝ) (hr : ∀ i x, x ∈ U → waves 0 b (fun l => a l x) (θ i x) = s i*x i)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (x : Fin n → ℝ) (hx : x ∈ U) :
    let A := fun i j y => Real.cos (θ j y-θ i y) / Real.sin (θ j y-θ i y) *
      jet ℝ (Pi.single j 1) (θ i) y
    jet ℝ (Pi.single k 1) (A i j) x = jet ℝ (Pi.single j 1) (A i k) x := by
  let v := fun j : Fin n => (Pi.single j (1:ℝ) : Fin n → ℝ)
  let W := fun m i y => waves m b (fun l => a l y) (θ i y)
  let H := W 2 i
  let A := fun j y => Real.cos (θ j y-θ i y) / Real.sin (θ j y-θ i y) * jet ℝ (v j) (θ i) y
  change jet ℝ (v k) (A j) x = jet ℝ (v j) (A k) x
  have hb (l) : ContDiff ℝ ∞ (b l) := by
    cases l with
    | none => rw [bt]; exact harmonic_smooth _ _
    | some l => exact (bl l).smooth
  have reg (m l) : ContDiffOn ℝ ∞ (W m l) U := waves_smooth ha hb (hθ l) m
  have nz : (n:ℝ) ≠ 0 := by positivity
  let D := fun (f : (Fin n → ℝ) → ℝ) j y => jet ℝ (v j) f y / f y
  have form (j) (hij : i ≠ j) {y} (hy : y ∈ U) :
      A j y = (n:ℝ)⁻¹ * D (a none) j y - (2:ℝ)⁻¹ * D H j y := by
    let q := fun l => jet ℝ (v j) (a l) y
    let α := q none / ((n:ℝ)*a none y)
    have dw (m l) : jet ℝ (v j) (W m l) y =
        waves m b q (θ l y) + waves (m+1) b (fun l => a l y) (θ l y) * jet ℝ (v j) (θ l) y :=
      waves_jet (fun l => ((ha l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) hb
        (((hθ l).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)) _ _
    have z0 (l) (hl : l ≠ j) : waves 0 b q (θ l y)=0 := by
      have e : W 0 l =ᶠ[𝓝 y] fun z => s l*z l := by
        filter_upwards [ho.mem_nhds hy] with z hz using hr l z hz
      have h := jet_congr (K := ℝ) (v := v j) e
      rw [dw, hc l y hy,zero_mul,add_zero] at h
      rw [h,jet_const_mul _ _ (differentiableAt_apply l y)]
      change s l * (fderiv ℝ (fun z : Fin n → ℝ => z l) y (v j)) = 0
      erw [(ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ).fderiv]
      simp [v,Pi.single_eq_of_ne hl]
    have e1 : W 1 i =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hy] with z hz using hc i z hz
    have d1 := jet_congr (K := ℝ) (v := v j) e1
    rw [dw] at d1
    have e := angular_variation hn bt bl (fun l => a l y) q α
      (by dsimp [α]; field_simp [hL y hy,nz]) (fun l => θ l y) j (hd y hy) (fun l => hc l y hy) z0
    have cv := curvature_variation hb (fun l => a l y) q α (θ j y) (θ i y) (jet ℝ (v j) (θ i) y)
      e (z0 i hij) (hc i y hy) (by simpa [jet] using d1) (h2 i y hy) (hd y hy j i hij.symm)
    rw [show D H j y = jet ℝ (v j) (W 2 i) y / H y by rfl,dw]
    dsimp only [A]
    rw [cv]
    dsimp [D,H,W,α,q]
    ring
  have J (j) (hij : i ≠ j) (k) :
      jet ℝ (v k) (A j) x =
      (n:ℝ)⁻¹ * jet ℝ (v k) (D (a none) j) x - (2:ℝ)⁻¹ * jet ℝ (v k) (D H j) x := by
    have der {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (fnz : f x ≠ 0) :
        DifferentiableAt ℝ (D f j) x :=
      (((jet_smooth ho hf _).contDiffAt (ho.mem_nhds hx)).div
        (hf.contDiffAt (ho.mem_nhds hx)) fnz).differentiableAt (by simp)
    have dL := der (ha none) (hL x hx)
    have dH := der (reg 2 i) (h2 i x hx)
    have e : A j =ᶠ[𝓝 x] fun y => (n:ℝ)⁻¹ * D (a none) j y - (2:ℝ)⁻¹ * D H j y := by
      filter_upwards [ho.mem_nhds hx] with y hy using form j hij hy
    rw [jet_congr e,jet_sub _ (dL.const_mul _) (dH.const_mul _),jet_const_mul _ _ dL,jet_const_mul _ _ dH]
  rw [J j hij k,J k hik j]
  congr 2
  · exact closed_log_jet ho (ha none) hx (hL x hx) _ _
  · exact closed_log_jet ho (reg 2 i) hx (h2 i x hx) _ _

end AngularFamily

private abbrev LowIndex (n : ℕ) := Bool ⊕ Fin (n-4+1)

private def normalBasis (n : ℕ) (c : ℂ) : Option (LowIndex n) → ℝ → ℝ
  | none => harmonic n c
  | some (.inl false) => harmonic (n-2) 1
  | some (.inl true) => harmonic (n-2) Complex.I
  | some (.inr j) => if 4 ≤ n then fun t => Real.cos t^(j:ℕ) * Real.sin t^(n-4-(j:ℕ)) else fun _ => 0

private theorem normal_low (n : ℕ) (c : ℂ) (j : LowIndex n) : LowShape (n-2) (normalBasis n c (some j)) := by
  cases j with
  | inl e => cases e <;> apply lowHarmonic
  | inr j =>
    by_cases h : 4 ≤ n
    · have hd : (j:ℕ)+(n-4-(j:ℕ))+2 = n-2 := by have := j.isLt; omega
      simpa only [normalBasis,ite_eq_left h,hd] using (lowMonomial (j:ℕ) (n-4-(j:ℕ))).lift
    · simp only [normalBasis,ite_eq_right h]
      refine ⟨contDiff_const,angularZero _,?_⟩
      simpa using angularZero (n-2)

private def normalCoeff {E : Type*} (n : ℕ) (L : E → ℝ) (A : E → ℂ)
    (Q : E → Fin (n-4+1) → ℝ) : Option (LowIndex n) → E → ℝ
  | none => L
  | some (.inl false) => fun x => L x * (A x).re
  | some (.inl true) => fun x => L x * (A x).im
  | some (.inr j) => fun x => L x * Q x j

private theorem normal_coeff_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {U : Set E} {L : E → ℝ} {A : E → ℂ} {Q : E → Fin (n-4+1) → ℝ}
    (hL : ContDiffOn ℝ ∞ L U) (hA : ContDiffOn ℝ ∞ A U) (hQ : ∀ j, ContDiffOn ℝ ∞ (fun x => Q x j) U)
    (l : Option (LowIndex n)) : ContDiffOn ℝ ∞ (normalCoeff n L A Q l) U := by
  cases l with
  | none => exact hL
  | some l =>
    cases l with
    | inl l => cases l
               · exact hL.mul (Complex.reCLM.contDiff.comp_contDiffOn hA)
               · exact hL.mul (Complex.imCLM.contDiff.comp_contDiffOn hA)
    | inr j => exact hL.mul (hQ j)

private theorem normal_wave {E : Type*} (n : ℕ) (c : ℂ) (L : E → ℝ) (A : E → ℂ)
    (Q : E → Fin (n-4+1) → ℝ) (x : E) (t : ℝ) :
    waves 0 (normalBasis n c) (fun l => normalCoeff n L A Q l x) t =
      L x * tsarevNormalG n c (A x) (Q x) t := by
  let u := unitDir t
  have e : (A x).re * (1*u^(n-2)).re + (A x).im * (Complex.I*u^(n-2)).re = (A x*u^(n-2)).re := by
    simp [Complex.mul_re]
    ring
  change (A x).re * (1*unitDir t^(n-2)).re + (A x).im * (Complex.I*unitDir t^(n-2)).re =
    (A x*unitDir t^(n-2)).re at e
  unfold waves tsarevNormalG tsarevNormalF
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_bool]
  change _ = L x * ((c*unitDir t^n).re + ((unitDir t).re^2+(unitDir t).im^2)*(A x*unitDir t^(n-2)).re + _)
  rw [normSq_dir,one_mul,←e]
  by_cases h : 4 ≤ n
  · simp only [normalBasis,normalCoeff,iteratedDeriv_zero,ite_eq_left h,evalHomogMom,unitDir,Real.cos_sq_add_sin_sq,
      one_pow,one_mul,harmonic]
    simp only [mul_add,Finset.mul_sum,mul_assoc]
    ring
  · simp only [normalBasis,normalCoeff,iteratedDeriv_zero,ite_eq_right h,mul_zero,Finset.sum_const_zero,add_zero,harmonic]
    ring

private theorem normal_derivatives {E : Type*} (n : ℕ) (c : ℂ) (L : E → ℝ) (A : E → ℂ)
    (Q : E → Fin (n-4+1) → ℝ) (x : E) (hL : L x ≠ 0) (t : ℝ) :
    let W := fun m => waves m (normalBasis n c) (fun l => normalCoeff n L A Q l x)
    let g := tsarevNormalG n c (A x) (Q x)
    W 1 t = L x * deriv g t ∧ W 2 t = L x * deriv (deriv g) t := by
  let W := fun m => waves m (normalBasis n c) (fun l => normalCoeff n L A Q l x)
  let g := tsarevNormalG n c (A x) (Q x)
  have hb (l) : ContDiff ℝ ∞ (normalBasis n c l) := by
    cases l with
    | none => exact harmonic_smooth _ _
    | some l => exact (normal_low n c l).smooth
  have d (m y) : HasDerivAt (W m) (W (m+1) y) y := waves_deriv hb _ _ _
  have eg : g = fun y => (L x)⁻¹* W 0 y := by
    funext y
    dsimp only [W,g]
    rw [normal_wave,inv_mul_cancel_left₀ hL]
  have e1 : deriv g = fun y => (L x)⁻¹ * W 1 y := by
    funext y
    rw [eg]; exact ((d 0 y).const_mul _).deriv
  change W 1 t = L x * deriv g t ∧ W 2 t = L x * deriv (deriv g) t
  rw [e1,((d 1 t).const_mul (L x)⁻¹).deriv]
  simp [hL]

private def sliceCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

private theorem realJet {n : ℕ} {f : (Fin n → ℂ) → ℂ} {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℂ f (includeReal x)) (hg : DifferentiableAt ℝ g x)
    (h : (fun y => f (includeReal y)) =ᶠ[𝓝 x] fun y => (g y:ℂ)) (j : Fin n) :
    jet ℂ (Pi.single j 1) f (includeReal x) = ((jet ℝ (Pi.single j 1) g x : ℝ) : ℂ) := by
  have a := (hf.hasFDerivAt.restrictScalars ℝ).comp x (sliceCLM n).hasFDerivAt
  have b := Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
  have eq := (a.congr_of_eventuallyEq h.symm).unique b
  have he := congrArg (fun D : (Fin n → ℝ) →L[ℝ] ℂ => D (Pi.single j 1)) eq
  have ev : sliceCLM n (Pi.single j 1)=Pi.single j 1 := by
    funext l
    by_cases e : l=j
    · subst l; simp [sliceCLM]
    · simp [sliceCLM,Pi.single_eq_of_ne e]
  change (fderiv ℂ f (includeReal x)) (sliceCLM n (Pi.single j 1)) = (jet ℝ (Pi.single j 1) g x : ℝ) at he
  rw [ev] at he
  exact he

private def normalAngleA {n : ℕ} (θ : Fin n → (Fin n → ℂ) → ℂ) (i j : Fin n) (y : Fin n → ℂ) :=
  Complex.cos (θ j y-θ i y)/Complex.sin (θ j y-θ i y)*jet ℂ (Pi.single j 1) (θ i) y

private theorem normalAngleA_reg {n : ℕ} {θ : Fin n → (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (ho : IsOpen U) (hθ : ∀ i, ContDiffOn ℂ ∞ (θ i) U) (i j : Fin n)
    (hs : ∀ y ∈ U, Complex.sin (θ j y-θ i y) ≠ 0) : ContDiffOn ℂ ∞ (normalAngleA θ i j) U := by
  have d := (hθ j).sub (hθ i)
  exact (((Complex.contDiff_cos.comp_contDiffOn d).div (Complex.contDiff_sin.comp_contDiffOn d) hs).mul
    (jet_smooth ho (hθ i) _))

/-- The real angular Hessian gives a closed logarithmic derivative. Its complexified
identity only involves the angles and thus extends to the whole prescribed polydisk. -/
private theorem normalAngle_closed
    {n : ℕ} (hn : 3 ≤ n) (c : ℂ)
    (R0 : Fin n → ℝ) (δ0 : ℝ) (hδ0 : 0 < δ0)
    (Λp : (Fin n → ℝ) → ℝ) (Ap : (Fin n → ℝ) → ℂ)
    (Q4p : (Fin n → ℝ) → Fin (n - 4 + 1) → ℝ)
    (hΛp_an : AnalyticOnNhd ℝ Λp (realPolydisk R0 δ0))
    (hΛp_pos : ∀ R ∈ realPolydisk R0 δ0, 0 < Λp R)
    (hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ0))
    (hQ4p_an : ∀ j, AnalyticOnNhd ℝ (fun R => Q4p R j) (realPolydisk R0 δ0))
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (θ : Fin n → (Fin n → ℂ) → ℂ)
    (hθ_holo : ∀ i, DifferentiableOn ℂ (θ i) (complexPolydisk R0 δ0))
    (hθ_real : ∀ i, ∀ R ∈ realPolydisk R0 δ0, (θ i (fun j => (R j : ℂ))).im = 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ j R - θ i R) ≠ 0)
    (h_normal : ∀ R ∈ realPolydisk R0 δ0, ∀ i : Fin n,
      let g_R : ℝ → ℝ := tsarevNormalG n c (Ap R) (Q4p R)
      let θi : ℝ := (θ i (fun j => (R j : ℂ))).re
      deriv g_R θi = 0 ∧ deriv (deriv g_R) θi ≠ 0 ∧
      s i * (Λp R) ^ ((n : ℝ) / 2) * g_R θi = R i)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) :
    EqOn (jet ℂ (Pi.single k 1) (normalAngleA θ i j))
      (jet ℂ (Pi.single j 1) (normalAngleA θ i k)) (complexPolydisk R0 δ0) := by
  let U := realPolydisk R0 δ0
  let V := complexPolydisk R0 δ0
  let θr := fun l y => (θ l (includeReal y)).re
  let L := fun y => Λp y ^ ((n:ℝ)/2)
  have ou : IsOpen U := by
    have eq : U = Metric.ball R0 δ0 := by
      ext y; rw [Metric.mem_ball,dist_pi_lt_iff hδ0]; rfl
    rw [eq]; exact Metric.isOpen_ball
  have ov : IsOpen V := by rw [show V=Metric.ball _ δ0 from polydisk_ball _ hδ0]; exact Metric.isOpen_ball
  have inside : MapsTo includeReal U V := by
    intro y hy l
    simpa only [includeReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hy l
  have hsc (l) : ContDiffOn ℂ ∞ (θ l) V := smooth_of_holo ov (hθ_holo l)
  have hsr (l) : ContDiffOn ℝ ∞ (θr l) U :=
    Complex.reCLM.contDiff.comp_contDiffOn (((hsc l).restrict_scalars ℝ).comp (sliceCLM n).contDiff.contDiffOn inside)
  have traceθ (l) (y) (hy : y ∈ U) : θ l (includeReal y) = (θr l y:ℂ) := by
    apply Complex.ext
    · rfl
    · change (θ l (fun j => (y j:ℂ))).im = 0
      exact hθ_real l y hy
  have trJet (l m) (y) (hy : y ∈ U) :
      jet ℂ (Pi.single m 1) (θ l) (includeReal y) = ((jet ℝ (Pi.single m 1) (θr l) y:ℝ):ℂ) := by
    apply realJet ((hθ_holo l).differentiableAt (ov.mem_nhds (inside hy)))
      (((hsr l).contDiffAt (ou.mem_nhds hy)).differentiableAt (by simp))
    filter_upwards [ou.mem_nhds hy] with z hz using traceθ l z hz
  have rr (y) (hy : y ∈ U) (l m : Fin n) (hlm : l ≠ m) : Real.sin (θr m y-θr l y) ≠ 0 := by
    have h := hθ_dist l m hlm _ (inside hy)
    rw [traceθ m y hy,traceθ l y hy,←Complex.ofReal_sub,←Complex.ofReal_sin] at h
    exact fun e => h (by rw [e,Complex.ofReal_zero])
  let Ar := fun l m y => Real.cos (θr m y-θr l y)/Real.sin (θr m y-θr l y)*jet ℝ (Pi.single m 1) (θr l) y
  have trA (l m) (y) (hy : y ∈ U) : normalAngleA θ l m (includeReal y) = (Ar l m y:ℂ) := by
    simp only [normalAngleA,Ar,traceθ _ y hy,trJet _ _ y hy,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_cos,Complex.ofReal_sin,Complex.ofReal_sub]
  have Lnz (y) (hy : y ∈ U) : L y ≠ 0 := (Real.rpow_pos_of_pos (hΛp_pos y hy) _).ne'
  have Ls : ContDiffOn ℝ ∞ L U := hΛp_an.contDiffOn_of_completeSpace.rpow_const_of_ne (fun y hy => (hΛp_pos y hy).ne')
  let a := normalCoeff n L Ap Q4p
  let b := normalBasis n c
  have der (l) {y} (hy : y ∈ U) := normal_derivatives n c L Ap Q4p y (Lnz y hy) (θr l y)
  have closed (y) (hy : y ∈ U) : jet ℝ (Pi.single k 1) (Ar i j) y = jet ℝ (Pi.single j 1) (Ar i k) y := by
    apply real_angle_closed hn ou (a := a) (b := b) (c := c) rfl (normal_low n c)
      (normal_coeff_smooth n Ls hAp_an.contDiffOn_of_completeSpace (fun l => (hQ4p_an l).contDiffOn_of_completeSpace))
      Lnz hsr rr _ _ s _ i j k hij hik y hy
    · intro l z hz
      exact (der l hz).1.trans (by rw [show deriv (tsarevNormalG n c (Ap z) (Q4p z)) (θr l z) = 0 from (h_normal z hz l).1,mul_zero])
    · intro l z hz
      apply (der l hz).2.trans_ne
      exact mul_ne_zero (Lnz z hz) (h_normal z hz l).2.1
    · intro l z hz
      rw [normal_wave]
      have e := (h_normal z hz l).2.2
      change s l*L z * tsarevNormalG n c (Ap z) (Q4p z) (θr l z) = z l at e
      rcases hs l with h | h <;> rw [h] at e ⊢ <;> linarith
  have regC (l m) (hlm : l ≠ m) := normalAngleA_reg ov hsc l m (hθ_dist l m hlm)
  have trD (l m p) (hlm : l ≠ m) (y) (hy : y ∈ U) :
      jet ℂ (Pi.single p 1) (normalAngleA θ l m) (includeReal y) = ((jet ℝ (Pi.single p 1) (Ar l m) y:ℝ):ℂ) := by
    have sr : ContDiffOn ℝ ∞ (Ar l m) U :=
      (((hsr m).sub (hsr l)).cos.div ((hsr m).sub (hsr l)).sin (fun z hz => rr z hz l m hlm)).mul
        (jet_smooth ou (hsr l) _)
    apply realJet (((regC l m hlm).contDiffAt (ov.mem_nhds (inside hy))).differentiableAt (by simp))
      ((sr.contDiffAt (ou.mem_nhds hy)).differentiableAt (by simp))
    filter_upwards [ou.mem_nhds hy] with z hz using trA l m z hz
  apply polydisk_identity R0 hδ0 ((jet_smooth ov (regC i j hij) _).differentiableOn (by simp))
    ((jet_smooth ov (regC i k hik) _).differentiableOn (by simp))
  intro y hy
  rw [trD i j k hij y hy,trD i k j hik y hy,closed y hy]

private abbrev cdir {n : ℕ} (j : Fin n) := jet ℂ (Pi.single j (1:ℂ) : Fin n → ℂ) (F := ℂ)

private theorem cdir_chain {n : ℕ} {f : (Fin n → ℂ) → ℂ} {g : ℂ → ℂ} {x} {b : ℂ}
    (j : Fin n) (hf : DifferentiableAt ℂ f x) (hg : HasDerivAt g b (f x)) :
    cdir j (fun y => g (f y)) x = b * cdir j f x := by
  have H := hg.comp_hasFDerivAt x hf.hasFDerivAt
  change (fderiv ℂ (g ∘ f) x) _ = _
  rw [H.fderiv]
  rfl

private def cotValue {n : ℕ} (θ : Fin n → (Fin n → ℂ) → ℂ) (a : ℂ) (i : Fin n) (x : Fin n → ℂ) :=
  Complex.cos (θ i x-a) / Complex.sin (θ i x-a)

private def richBeta {n : ℕ} (μ : Fin n → (Fin n → ℂ) → ℂ) (i j : Fin n) (x : Fin n → ℂ) :=
  cdir j (μ i) x / (μ j x-μ i x)

/-- The cotangent coordinate separates distinct projective directions. -/
private theorem cot_diff_ne {u v : ℂ} (hu : Complex.sin u ≠ 0) (hv : Complex.sin v ≠ 0)
    (hd : Complex.sin (v-u) ≠ 0) :
    Complex.cos v/Complex.sin v - Complex.cos u/Complex.sin u ≠ 0 := by
  intro e
  apply hd
  rw [Complex.sin_sub]
  have h := (div_eq_div_iff hv hu).mp (sub_eq_zero.mp e)
  linear_combination -h

private theorem cot_deriv {u : ℂ} (hs : Complex.sin u ≠ 0) :
    HasDerivAt (fun z => Complex.cos z/Complex.sin z) (-1/(Complex.sin u)^2) u := by
  convert (Complex.hasDerivAt_cos u).div (Complex.hasDerivAt_sin u) hs using 1
  field_simp
  linear_combination Complex.sin_sq_add_cos_sq u

private theorem rich_of_closed {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U)
    {μ : Fin n → (Fin n → ℂ) → ℂ} (hμ : ∀ l, ContDiffOn ℂ ∞ (μ l) U)
    (hd : ∀ i j, i ≠ j → ∀ x ∈ U, μ j x-μ i x ≠ 0) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin n → ℂ) (hx : x ∈ U)
    (hb : cdir k (richBeta μ i j) x = cdir j (richBeta μ i k) x) :
    cdir k (richBeta μ i j) x =
      richBeta μ i j x*richBeta μ j k x+richBeta μ i k x*richBeta μ k j x-richBeta μ i j x*richBeta μ i k x := by
  let B := richBeta μ
  have d {f : (Fin n → ℂ) → ℂ} (h : ContDiffOn ℂ ∞ f U) := (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have Breg (l m) (hlm : l ≠ m) : ContDiffOn ℂ ∞ (B l m) U :=
    (jet_smooth ho (hμ l) _).div ((hμ m).sub (hμ l)) (hd l m hlm)
  have eq (l m) (hlm : l ≠ m) {y} (hy : y ∈ U) :
      cdir m (μ l) y = B l m y*(μ m y-μ l y) := (div_mul_cancel₀ _ (hd l m hlm y hy)).symm
  have dd (l m p) (hlm : l ≠ m) :
      cdir p (cdir m (μ l)) x = cdir p (B l m) x*(μ m x-μ l x) +
      B l m x*(cdir p (μ m) x-cdir p (μ l) x) := by
    have ev : cdir m (μ l) =ᶠ[𝓝 x] fun y => B l m y*(μ m y-μ l y) := by
      filter_upwards [ho.mem_nhds hx] with y hy using eq _ _ hlm hy
    rw [cdir,jet_congr ev,jet_mul _ (d (Breg _ _ hlm)) (d ((hμ m).sub (hμ l))),
        jet_sub _ (d (hμ m)) (d (hμ l))]
  have symm : cdir k (cdir j (μ i)) x = cdir j (cdir k (μ i)) x :=
    jet_comm ((hμ i).contDiffAt (ho.mem_nhds hx)) _ _
  rw [dd i j k hij,dd i k j hik,eq j k hjk hx,eq i k hik hx,eq k j hjk.symm hx,eq i j hij hx] at symm
  change cdir k (B i j) x = cdir j (B i k) x at hb
  rw [←hb] at symm
  apply mul_right_cancel₀ (hd k j hjk.symm x hx)
  change cdir k (B i j) x*(μ j x-μ k x) = _
  linear_combination symm

private theorem beta_log_formula {n : ℕ} {θ : Fin n → (Fin n → ℂ) → ℂ} {a : ℂ} {x : Fin n → ℂ}
    (i j : Fin n) (hi : DifferentiableAt ℂ (θ i) x) (si : Complex.sin (θ i x-a) ≠ 0)
    (sj : Complex.sin (θ j x-a) ≠ 0) (sd : Complex.sin (θ j x-θ i x) ≠ 0) :
    richBeta (cotValue θ a) i j x = normalAngleA θ i j x +
      cdir j (fun y => Complex.sin (θ i y-a)) x / Complex.sin (θ i x-a) := by
  let u := θ i x-a
  let v := θ j x-a
  let f := fun y => θ i y-a
  have df : DifferentiableAt ℂ f x := hi.sub_const _
  have sh : cdir j f x = cdir j (θ i) x := by
    have h := (hi.hasFDerivAt.sub_const a).fderiv
    unfold cdir jet
    erw [h]
  have md := cdir_chain j df (cot_deriv si)
  have ds := cdir_chain j df (Complex.hasDerivAt_sin (f x))
  change cdir j (cotValue θ a i) x = _ at md
  change cdir j (fun y => Complex.sin (θ i y-a)) x = _ at ds
  rw [sh] at ds md
  unfold richBeta normalAngleA
  rw [md,ds]
  change (-1 / Complex.sin u ^ 2 * cdir j (θ i) x) /
    (Complex.cos v/Complex.sin v - Complex.cos u/Complex.sin u) =
    Complex.cos (θ j x-θ i x) / Complex.sin (θ j x-θ i x) * cdir j (θ i) x +
      Complex.cos u*cdir j (θ i) x/Complex.sin u
  have du : θ j x-θ i x=v-u := by dsimp [u,v]; ring
  rw [du] at sd ⊢
  have sub := Complex.sin_sub v u
  have sc : Complex.sin v = Complex.sin (v-u)*Complex.cos u + Complex.cos (v-u)*Complex.sin u := by
    rw [←Complex.sin_add,sub_add_cancel]
  change Complex.sin u ≠ 0 at si
  change Complex.sin v ≠ 0 at sj
  have e : Complex.cos v/Complex.sin v-Complex.cos u/Complex.sin u =
      -Complex.sin (v-u)/(Complex.sin u*Complex.sin v) := by
    rw [sub]; field_simp; ring
  rw [e]
  field_simp [si,sj,sd]
  linear_combination (norm := ring_nf) cdir j (θ i) x * sc

-- The frozen binders include nonvanishing of c and of every conformal-factor derivative.
-- The angular-Hessian argument proves the claim under the other stated hypotheses.
set_option linter.unusedVariables false in
/-- Cotangent speeds in signed critical-value coordinates satisfy both Tsarev identities. -/
theorem lemma_2_2_tsarev_compatibility_part1_proved
    {n : ℕ} (hn : 3 ≤ n) (c : ℂ) (hc : c ≠ 0)
    (R0 : Fin n → ℝ) (δ0 : ℝ) (hδ0 : 0 < δ0)
    (Λp : (Fin n → ℝ) → ℝ) (Ap : (Fin n → ℝ) → ℂ)
    (Q4p : (Fin n → ℝ) → Fin (n - 4 + 1) → ℝ)
    (hΛp_an : AnalyticOnNhd ℝ Λp (realPolydisk R0 δ0))
    (hΛp_pos : ∀ R ∈ realPolydisk R0 δ0, 0 < Λp R)
    (hΛp_der : ∀ i, ∀ R ∈ realPolydisk R0 δ0, fderiv ℝ Λp R (Pi.single i 1) ≠ 0)
    (hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ0))
    (hQ4p_an : ∀ j, AnalyticOnNhd ℝ (fun R => Q4p R j) (realPolydisk R0 δ0))
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (θ : Fin n → (Fin n → ℂ) → ℂ)
    (hθ_holo : ∀ i, DifferentiableOn ℂ (θ i) (complexPolydisk R0 δ0))
    (hθ_real : ∀ i, ∀ R ∈ realPolydisk R0 δ0, (θ i (fun j => (R j : ℂ))).im = 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ j R - θ i R) ≠ 0)
    (h_normal : ∀ R ∈ realPolydisk R0 δ0, ∀ i : Fin n,
      let g_R : ℝ → ℝ := tsarevNormalG n c (Ap R) (Q4p R)
      let θi : ℝ := (θ i (fun j => (R j : ℂ))).re
      deriv g_R θi = 0 ∧ deriv (deriv g_R) θi ≠ 0 ∧
      s i * (Λp R) ^ ((n : ℝ) / 2) * g_R θi = R i)
    (θ0 : ℝ) (hθ0 : ∀ i, ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ i R - (θ0 : ℂ)) ≠ 0) :
    let μ : Fin n → (Fin n → ℂ) → ℂ := fun i R =>
      Complex.cos (θ i R - (θ0 : ℂ)) / Complex.sin (θ i R - (θ0 : ℂ))
    let β : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j R =>
      fderiv ℂ (μ i) R (Pi.single j 1) / (μ j R - μ i R)
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ R ∈ complexPolydisk R0 δ0,
      fderiv ℂ (β i j) R (Pi.single k 1) = fderiv ℂ (β i k) R (Pi.single j 1) ∧
      fderiv ℂ (β i j) R (Pi.single k 1) =
        β i j R * β j k R + β i k R * β k j R - β i j R * β i k R := by
  let U := complexPolydisk R0 δ0
  have ho : IsOpen U := by rw [show U=Metric.ball _ δ0 from polydisk_ball _ hδ0]; exact Metric.isOpen_ball
  let μ := cotValue θ θ0
  have hθ (l) : ContDiffOn ℂ ∞ (θ l) U := smooth_of_holo ho (hθ_holo l)
  let S := fun l y => Complex.sin (θ l y-(θ0:ℂ))
  have sreg (l) : ContDiffOn ℂ ∞ (S l) U := Complex.contDiff_sin.comp_contDiffOn ((hθ l).sub contDiffOn_const)
  have mr (l) : ContDiffOn ℂ ∞ (μ l) U :=
    (Complex.contDiff_cos.comp_contDiffOn ((hθ l).sub contDiffOn_const)).div (sreg l) (hθ0 l)
  have hd (l m) (hlm : l ≠ m) (y) (hy : y ∈ U) : μ m y-μ l y ≠ 0 := by
    apply cot_diff_ne (hθ0 l y hy) (hθ0 m y hy)
    simpa only [sub_sub_sub_cancel_right] using hθ_dist l m hlm y hy
  intro _ _ i j k hij hik hjk x hx
  change cdir k (richBeta μ i j) x = cdir j (richBeta μ i k) x ∧ _
  have d {f : (Fin n → ℂ) → ℂ} (h : ContDiffOn ℂ ∞ f U) := (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have fD (l m) (hl : i ≠ l) :
      cdir m (richBeta μ i l) x = cdir m (normalAngleA θ i l) x +
      cdir m (fun y => cdir l (S i) y/S i y) x := by
    have e : richBeta μ i l =ᶠ[𝓝 x] fun y => normalAngleA θ i l y+cdir l (S i) y/S i y := by
      filter_upwards [ho.mem_nhds hx] with y hy using beta_log_formula i l
        ((hθ_holo i).differentiableAt (ho.mem_nhds hy)) (hθ0 i y hy) (hθ0 l y hy) (hθ_dist i l hl y hy)
    exact (jet_congr e).trans (jet_add _ (d (normalAngleA_reg ho hθ i l (hθ_dist i l hl)))
      (d ((jet_smooth ho (sreg i) _).div (sreg i) (hθ0 i))))
  have closed := normalAngle_closed hn c R0 δ0 hδ0 Λp Ap Q4p hΛp_an hΛp_pos hAp_an hQ4p_an s hs θ
    hθ_holo hθ_real hθ_dist h_normal i j k hij hik hx
  have hcB : cdir k (richBeta μ i j) x = cdir j (richBeta μ i k) x := by
    rw [fD j k hij,fD k j hik]
    exact congrArg₂ (·+·) closed (closed_log_jet ho (sreg i) hx (hθ0 i x hx) _ _)
  exact ⟨hcB,rich_of_closed ho mr hd i j k hij hik hjk x hx hcB⟩

private def supportG {n : ℕ} (φ : Fin n → (Fin n → ℂ) → ℂ) (i j : Fin n) (y : Fin n → ℂ) :=
  cdir j (φ i) y/Complex.sin (φ j y-φ i y)

private theorem support_compat {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U)
    {φ : Fin n → (Fin n → ℂ) → ℂ} (hφ : ∀ l, ContDiffOn ℂ ∞ (φ l) U)
    (hd : ∀ i j, i ≠ j → ∀ x ∈ U, Complex.sin (φ j x-φ i x) ≠ 0)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin n → ℂ) (hx : x ∈ U)
    (closed : cdir k (normalAngleA φ i j) x = cdir j (normalAngleA φ i k) x) :
    let G := supportG φ
    let C := fun l m y => Complex.cos (φ m y-φ l y)
    cdir k (G i j) x = G i k x*G k j x + G i j x*G j k x*C j k x-G i j x*G i k x*C i k x ∧
    cdir k (fun y => G i j y*C i j y) x = cdir j (fun y => G i k y*C i k y) x := by
  let G := supportG φ
  let A := normalAngleA φ
  let C := fun l m y => Complex.cos (φ m y-φ l y)
  let S := fun l y => Complex.sin (φ l y)
  let T := fun l y => Complex.cos (φ l y)
  have gA (l m) : (fun y => G l m y * C l m y) = A l m := by
    funext y; dsimp [G,A,C,supportG,normalAngleA,cdir]; ring
  change cdir k (G i j) x = _ ∧ cdir k (fun y => G i j y*C i j y) x = cdir j (fun y => G i k y*C i k y) x
  rw [gA,gA]
  refine ⟨?_,closed⟩
  have d {f : (Fin n → ℂ) → ℂ} (h : ContDiffOn ℂ ∞ f U) := (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have gr (l m) (hlm : l ≠ m) : ContDiffOn ℂ ∞ (G l m) U :=
    (jet_smooth ho (hφ l) _).div (Complex.contDiff_sin.comp_contDiffOn ((hφ m).sub (hφ l))) (hd l m hlm)
  have ar (l m) (hlm : l ≠ m) : ContDiffOn ℂ ∞ (A l m) U := normalAngleA_reg ho hφ l m (hd l m hlm)
  let X := cdir k (G i j) x - G i j x*A j k x - G i k x*G k j x + A i k x*G i j x
  let Y := cdir j (G i k) x - G i k x*A k j x - G i j x*G j k x + A i j x*G i k x
  have rel (W : Fin n → (Fin n → ℂ) → ℂ) (reg : ∀ l, ContDiffOn ℂ ∞ (W l) U)
      (h : ∀ l m, l ≠ m → ∀ y ∈ U, cdir m (W l) y = G l m y*W m y - A l m y*W l y) :
      X*W j x = Y*W k x := by
    have dd (m p) (hm : i ≠ m) :
        cdir p (cdir m (W i)) x = (cdir p (G i m) x*W m x+G i m x*cdir p (W m) x) -
          (cdir p (A i m) x*W i x+A i m x*cdir p (W i) x) := by
      have ev : cdir m (W i) =ᶠ[𝓝 x] fun y => G i m y*W m y-A i m y*W i y := by
        filter_upwards [ho.mem_nhds hx] with y hy using h i m hm y hy
      rw [cdir,jet_congr ev,jet_sub _ (d ((gr _ _ hm).mul (reg m))) (d ((ar _ _ hm).mul (reg i))),
        jet_mul _ (d (gr _ _ hm)) (d (reg m)),jet_mul _ (d (ar _ _ hm)) (d (reg i))]
    have H : cdir k (cdir j (W i)) x = cdir j (cdir k (W i)) x :=
      jet_comm ((reg i).contDiffAt (ho.mem_nhds hx)) _ _
    rw [dd j k hij,dd k j hik,h j k hjk x hx,h i k hik x hx,h k j hjk.symm x hx,h i j hij x hx] at H
    change cdir k (A i j) x = cdir j (A i k) x at closed
    dsimp only [X,Y]
    linear_combination H + W i x*closed
  have sx := rel S (fun l => Complex.contDiff_sin.comp_contDiffOn (hφ l)) (by
    intro l m hlm y hy
    have dm := (hφ l).contDiffAt (ho.mem_nhds hy) |>.differentiableAt (by simp)
    have e := cdir_chain m dm (Complex.hasDerivAt_sin (φ l y))
    change cdir m (S l) y = _ at e
    rw [e]
    dsimp [G,A,S,supportG,normalAngleA]
    field_simp [hd l m hlm y hy]
    have h : Complex.sin (φ m y-φ l y)*Complex.cos (φ l y)+Complex.cos (φ m y-φ l y)*Complex.sin (φ l y) = Complex.sin (φ m y) := by
      rw [←Complex.sin_add,sub_add_cancel]
    linear_combination cdir m (φ l) y * h)
  have tx := rel T (fun l => Complex.contDiff_cos.comp_contDiffOn (hφ l)) (by
    intro l m hlm y hy
    have dm := (hφ l).contDiffAt (ho.mem_nhds hy) |>.differentiableAt (by simp)
    have e := cdir_chain m dm (Complex.hasDerivAt_cos (φ l y))
    change cdir m (T l) y = _ at e
    rw [e]
    dsimp [G,A,T,supportG,normalAngleA]
    field_simp [hd l m hlm y hy]
    have h : Complex.cos (φ m y-φ l y)*Complex.cos (φ l y)-Complex.sin (φ m y-φ l y)*Complex.sin (φ l y) = Complex.cos (φ m y) := by
      rw [←Complex.cos_add,sub_add_cancel]
    linear_combination cdir m (φ l) y * h)
  have det : S j x*T k x-T j x*S k x ≠ 0 := by
    simpa only [S,T,←Complex.sin_sub] using hd k j hjk.symm x hx
  have z : X*(S j x*T k x-T j x*S k x)=0 := by linear_combination T k x*sx-S k x*tx
  have zero := (mul_eq_zero.mp z).resolve_right det
  dsimp only [X] at zero
  rw [←congrFun (gA j k) x,←congrFun (gA i k) x] at zero
  change cdir k (G i j) x = G i k x*G k j x+G i j x*G j k x*C j k x-G i j x*G i k x*C i k x
  linear_combination zero

private theorem signed_normal_trig (u v : ℂ) (s t : ℝ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    let u' := u+(s:ℂ)*((Real.pi/2:ℝ):ℂ)
    let v' := v+(t:ℂ)*((Real.pi/2:ℝ):ℂ)
    Complex.sin (v'-u') = (s:ℂ)*(t:ℂ)*Complex.sin (v-u) ∧
      Complex.cos (v'-u') = (s:ℂ)*(t:ℂ)*Complex.cos (v-u) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp [Complex.sin_sub,Complex.cos_sub,Complex.sin_add,Complex.cos_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two]

private theorem unfolding_jet {n : ℕ} {R : Fin n → ℂ → ℂ} {ξ : Fin n → ℂ}
    (hr : ∀ l, DifferentiableAt ℂ (R l) (ξ l)) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableAt ℂ f (fun l => R l (ξ l))) (j : Fin n) :
    cdir j (fun y => f (fun l => R l (y l))) ξ =
      deriv (R j) (ξ j)*cdir j f (fun l => R l (ξ l)) := by
  let Z := fun y : Fin n → ℂ => fun l => R l (y l)
  let D : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi
    (fun l => deriv (R l) (ξ l) • (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ))
  have dz : HasFDerivAt Z D ξ := hasFDerivAt_pi.mpr (fun l =>
    (hr l).hasDerivAt.comp_hasFDerivAt ξ (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt)
  have ev : D (Pi.single j 1) = deriv (R j) (ξ j) • Pi.single j (1:ℂ) := by
    funext l
    by_cases e : l=j
    · subst l; simp [D]
    · simp [D,Pi.single_eq_of_ne e]
  have h := hf.hasFDerivAt.comp ξ dz
  change fderiv ℂ (f ∘ Z) ξ (Pi.single j 1) = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ev,map_smul]
  rfl

-- Keep the same named hypotheses as the frozen support-function statement.
set_option linter.unusedVariables false in
/-- Compatibility of the support-function system persists under arbitrary independent
holomorphic unfoldings, including at their critical points. -/
theorem lemma_2_2_tsarev_compatibility_part2_proved
    {n : ℕ} (hn : 3 ≤ n) (c : ℂ) (hc : c ≠ 0)
    (R0 : Fin n → ℝ) (δ0 : ℝ) (hδ0 : 0 < δ0)
    (Λp : (Fin n → ℝ) → ℝ) (Ap : (Fin n → ℝ) → ℂ)
    (Q4p : (Fin n → ℝ) → Fin (n - 4 + 1) → ℝ)
    (hΛp_an : AnalyticOnNhd ℝ Λp (realPolydisk R0 δ0))
    (hΛp_pos : ∀ R ∈ realPolydisk R0 δ0, 0 < Λp R)
    (hΛp_der : ∀ i, ∀ R ∈ realPolydisk R0 δ0, fderiv ℝ Λp R (Pi.single i 1) ≠ 0)
    (hAp_an : AnalyticOnNhd ℝ Ap (realPolydisk R0 δ0))
    (hQ4p_an : ∀ j, AnalyticOnNhd ℝ (fun R => Q4p R j) (realPolydisk R0 δ0))
    (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (θ : Fin n → (Fin n → ℂ) → ℂ)
    (hθ_holo : ∀ i, DifferentiableOn ℂ (θ i) (complexPolydisk R0 δ0))
    (hθ_real : ∀ i, ∀ R ∈ realPolydisk R0 δ0, (θ i (fun j => (R j : ℂ))).im = 0)
    (hθ_dist : ∀ i j, i ≠ j → ∀ R ∈ complexPolydisk R0 δ0, Complex.sin (θ j R - θ i R) ≠ 0)
    (h_normal : ∀ R ∈ realPolydisk R0 δ0, ∀ i : Fin n,
      let g_R : ℝ → ℝ := tsarevNormalG n c (Ap R) (Q4p R)
      let θi : ℝ := (θ i (fun j => (R j : ℂ))).re
      deriv g_R θi = 0 ∧ deriv (deriv g_R) θi ≠ 0 ∧
      s i * (Λp R) ^ ((n : ℝ) / 2) * g_R θi = R i)
    (snorm : Fin n → ℝ) (hsnorm : ∀ i, snorm i = 1 ∨ snorm i = -1)
    (Runf : Fin n → ℂ → ℂ)
    (hRunf_holo : ∀ j, DifferentiableOn ℂ (Runf j) stripHalf)
    (hRunf_maps : ∀ ξ ∈ stripD n, (fun j => Runf j (ξ j)) ∈ complexPolydisk R0 δ0) :
    let φ : Fin n → (Fin n → ℂ) → ℂ := fun i ξ =>
      θ i (fun j => Runf j (ξ j)) + (snorm i : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)
    let Γcoef : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j ξ =>
      fderiv ℂ (φ i) ξ (Pi.single j 1) / Complex.sin (φ j ξ - φ i ξ)
    let cCoef : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j ξ =>
      Complex.cos (φ j ξ - φ i ξ)
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ∀ ξ ∈ stripD n,
      (fderiv ℂ (Γcoef i j) ξ (Pi.single k 1) =
        Γcoef i k ξ * Γcoef k j ξ +
        Γcoef i j ξ * Γcoef j k ξ * cCoef j k ξ -
        Γcoef i j ξ * Γcoef i k ξ * cCoef i k ξ) ∧
      (fderiv ℂ (fun η => Γcoef i j η * cCoef i j η) ξ (Pi.single k 1) =
        fderiv ℂ (fun η => Γcoef i k η * cCoef i k η) ξ (Pi.single j 1)) := by
  let V := complexPolydisk R0 δ0
  let U := stripD n
  let Z := fun ξ : Fin n → ℂ => fun l => Runf l (ξ l)
  let φ := fun l (y : Fin n → ℂ) => θ l (Z y) + (snorm l:ℂ)*((Real.pi/2:ℝ):ℂ)
  let B := fun l (y : Fin n → ℂ) => deriv (Runf l) (y l)
  have ov : IsOpen V := by rw [show V=Metric.ball _ δ0 from polydisk_ball _ hδ0]; exact Metric.isOpen_ball
  have os : IsOpen stripHalf := isOpen_lt Complex.continuous_im.abs continuous_const
  have ou : IsOpen U := by
    change IsOpen {x : Fin n → ℂ | ∀ l, x l ∈ stripHalf}
    rw [show {x : Fin n → ℂ | ∀ l, x l ∈ stripHalf} = ⋂ l, (fun x : Fin n → ℂ => x l) ⁻¹' stripHalf by ext; simp]
    exact isOpen_iInter_of_finite (fun l => os.preimage (continuous_apply l))
  have rr (l) : ContDiffOn ℂ ∞ (Runf l) stripHalf :=
    ((hRunf_holo l).analyticOnNhd os).contDiffOn_of_completeSpace
  have dr (l) : ContDiffOn ℂ ∞ (deriv (Runf l)) stripHalf := (rr l).deriv_of_isOpen os (by simp)
  have zb : ContDiffOn ℂ ∞ Z U := contDiffOn_pi.mpr (fun l =>
    (rr l).comp (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ).contDiff.contDiffOn (fun y hy => hy l))
  have θs (l) : ContDiffOn ℂ ∞ (θ l) V := smooth_of_holo ov (hθ_holo l)
  have φs (l) : ContDiffOn ℂ ∞ (φ l) U := ((θs l).comp zb hRunf_maps).add contDiffOn_const
  have br (l) : ContDiffOn ℂ ∞ (B l) U := (dr l).comp (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ).contDiff.contDiffOn (fun y hy => hy l)
  have snz (l) : (snorm l:ℂ) ≠ 0 := by rcases hsnorm l with h | h <;> simp [h]
  have trig (i j y) := signed_normal_trig (θ i (Z y)) (θ j (Z y)) _ _ (hsnorm i) (hsnorm j)
  have sep (i j) (hij : i ≠ j) (y) (hy : y ∈ U) : Complex.sin (φ j y-φ i y) ≠ 0 := by
    rw [(trig i j y).1]
    exact mul_ne_zero (mul_ne_zero (snz i) (snz j)) (hθ_dist i j hij (Z y) (hRunf_maps y hy))
  have diagonal (l j) {y} (hy : y ∈ U) : cdir j (φ l) y = B j y*cdir j (θ l) (Z y) := by
    have df := (θs l).comp zb hRunf_maps |>.contDiffAt (ou.mem_nhds hy) |>.differentiableAt (by simp)
    have shift := (df.hasFDerivAt.add_const ((snorm l:ℂ)*((Real.pi/2:ℝ):ℂ))).fderiv
    change fderiv ℂ (φ l) y (Pi.single j 1) = _
    erw [shift]
    exact unfolding_jet (fun l => (hRunf_holo l).differentiableAt (os.mem_nhds (hy l)))
      ((hθ_holo l).differentiableAt (ov.mem_nhds (hRunf_maps y hy))) j
  have pull (l m) {y} (hy : y ∈ U) :
      normalAngleA φ l m y = B m y*normalAngleA θ l m (Z y) := by
    unfold normalAngleA
    change Complex.cos (φ m y-φ l y)/Complex.sin (φ m y-φ l y)*cdir m (φ l) y = _
    rw [(trig l m y).1,(trig l m y).2,diagonal l m hy,mul_div_mul_left _ _ (mul_ne_zero (snz l) (snz m))]
    ring
  intro _ _ _ i j k hij hik hjk x hx
  apply support_compat ou φs sep i j k hij hik hjk x hx
  have dB (l m) (hlm : l ≠ m) : cdir m (B l) x = 0 := by
    have d := ((dr l).contDiffAt (os.mem_nhds (hx l))).differentiableAt (by simp)
    have e := d.hasDerivAt.comp_hasFDerivAt x (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt
    unfold cdir jet
    erw [e.fderiv]
    simp [Pi.single_eq_of_ne hlm]
  have DD (m p) (him : i ≠ m) (hmp : m ≠ p) :
      cdir p (normalAngleA φ i m) x = B m x * (B p x*cdir p (normalAngleA θ i m) (Z x)) := by
    have e : normalAngleA φ i m =ᶠ[𝓝 x] fun y => B m y*normalAngleA θ i m (Z y) := by
      filter_upwards [ou.mem_nhds hx] with y hy using pull i m hy
    have a := normalAngleA_reg ov θs i m (hθ_dist i m him)
    have ca : DifferentiableAt ℂ (fun y => normalAngleA θ i m (Z y)) x := (a.comp zb hRunf_maps).contDiffAt (ou.mem_nhds hx) |>.differentiableAt (by simp)
    have cb := (br m).contDiffAt (ou.mem_nhds hx) |>.differentiableAt (by simp)
    rw [cdir,jet_congr e,jet_mul _ cb ca]
    change cdir p (B m) x * _ + B m x*cdir p (fun y => normalAngleA θ i m (Z y)) x = _
    rw [dB m p hmp,zero_mul,zero_add]
    exact congrArg (B m x * ·) (unfolding_jet (fun l => (hRunf_holo l).differentiableAt (os.mem_nhds (hx l)))
      ((a.contDiffAt (ov.mem_nhds (hRunf_maps x hx))).differentiableAt (by simp)) p)
  have closed := normalAngle_closed hn c R0 δ0 hδ0 Λp Ap Q4p hΛp_an hΛp_pos hAp_an hQ4p_an s hs θ
    hθ_holo hθ_real hθ_dist h_normal i j k hij hik (hRunf_maps x hx)
  rw [DD j k hij hjk,DD k j hik hjk.symm]
  change cdir k (normalAngleA θ i j) (Z x) = cdir j (normalAngleA θ i k) (Z x) at closed
  rw [closed]; ring

end
end BKFTorus.Proofs
