module

/-
RegistrySolution.lean — Palomar Registry solution bridge importing verified `BKFTorus.Paper.Statements`
"The Bolsinov--Kozlov--Fomenko (1995) conjecture on the 2-torus is false" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import BKFTorus.Paper.Statements

set_option backward.proofsInPublic true
@[expose] public section

namespace BKFTorusRegistry

open Set MeasureTheory
open scoped ContDiff ComplexConjugate

instance (priority := high) instAtLeastTwo2 : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
instance (priority := high) instAtLeastTwo3 : Nat.AtLeastTwo 3 := ⟨Nat.le.step (Nat.le_refl 2)⟩
instance (priority := high) instAtLeastTwo4 : Nat.AtLeastTwo 4 := ⟨Nat.le.step (Nat.le.step (Nat.le_refl 2))⟩
instance (priority := high) instAtLeastTwo5 : Nat.AtLeastTwo 5 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2)))⟩
instance (priority := high) instAtLeastTwo6 : Nat.AtLeastTwo 6 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))))⟩
instance (priority := high) instAtLeastTwo7 : Nat.AtLeastTwo 7 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2)))))⟩
instance (priority := high) instAtLeastTwo8 : Nat.AtLeastTwo 8 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))))))⟩
instance (priority := high) instAtLeastTwo12 : Nat.AtLeastTwo 12 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))))))))))⟩
instance (priority := high) instAtLeastTwo16 : Nat.AtLeastTwo 16 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))))))))))))))⟩
instance (priority := high) instAtLeastTwo24 : Nat.AtLeastTwo 24 := ⟨Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))))))))))))))))))))))⟩

/-! ### 1. Full-rank lattices in `ℝ² ≅ ℂ`, dual lattices, and crystallographic symmetries -/

structure Lattice2D where
  e1 : ℂ
  e2 : ℂ
  det_ne_zero : e1.re * e2.im - e1.im * e2.re ≠ 0

namespace Lattice2D

def det (Γ : Lattice2D) : ℝ := Γ.e1.re * Γ.e2.im - Γ.e1.im * Γ.e2.re

noncomputable def coordMap (Γ : Lattice2D) (t : Fin 2 → ℝ) : ℂ :=
  t 0 • Γ.e1 + t 1 • Γ.e2

def mem (Γ : Lattice2D) (z : ℂ) : Prop :=
  ∃ m n : ℤ, z = (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2

def addSubgroup (Γ : Lattice2D) : AddSubgroup ℂ where
  carrier := {z | Γ.mem z}
  zero_mem' :=
    ⟨0, 0, Eq.symm (Eq.trans
      (congrArg₂ HAdd.hAdd
        (Eq.trans (congrArg (· • Γ.e1) Int.cast_zero) (zero_smul ℝ Γ.e1))
        (Eq.trans (congrArg (· • Γ.e2) Int.cast_zero) (zero_smul ℝ Γ.e2)))
      (add_zero (0 : ℂ)))⟩
  add_mem' := fun ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ =>
    ⟨m₁ + m₂, n₁ + n₂, Eq.trans
      (congrArg₂ HAdd.hAdd h₁ h₂)
      (Eq.trans (add_add_add_comm _ _ _ _)
        (congrArg₂ HAdd.hAdd
          (Eq.trans (add_smul (m₁ : ℝ) (m₂ : ℝ) Γ.e1).symm
            (congrArg (· • Γ.e1) (Int.cast_add m₁ m₂).symm))
          (Eq.trans (add_smul (n₁ : ℝ) (n₂ : ℝ) Γ.e2).symm
            (congrArg (· • Γ.e2) (Int.cast_add n₁ n₂).symm))))⟩
  neg_mem' := fun ⟨m, n, h⟩ =>
    ⟨-m, -n, Eq.trans
      (congrArg Neg.neg h)
      (Eq.trans (neg_add _ _)
        (congrArg₂ HAdd.hAdd
          (Eq.trans (neg_smul (m : ℝ) Γ.e1).symm
            (congrArg (· • Γ.e1) (Int.cast_neg m).symm))
          (Eq.trans (neg_smul (n : ℝ) Γ.e2).symm
            (congrArg (· • Γ.e2) (Int.cast_neg n).symm))))⟩

def rInner (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

def dualMem (Γ : Lattice2D) (k : ℂ) : Prop :=
  ∀ γ, Γ.mem γ → ∃ m : ℤ, rInner k γ = (2 * Real.pi) * (m : ℝ)

abbrev Torus (Γ : Lattice2D) : Type := ℂ ⧸ Γ.addSubgroup

end Lattice2D

abbrev rInner (z w : ℂ) : ℝ := Lattice2D.rInner z w

def IsLatticePeriodic (Γ : Lattice2D) {α : Type*} (f : ℂ → α) : Prop :=
  ∀ z : ℂ, ∀ m n : ℤ, f (z + (m : ℝ) • Γ.e1 + (n : ℝ) • Γ.e2) = f z

def IsAutGamma (Γ : Lattice2D) (A : ℂ ≃ₗᵢ[ℝ] ℂ) : Prop :=
  ∀ γ : ℂ, Γ.mem γ ↔ Γ.mem (A γ)

noncomputable def omegaHex : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

noncomputable def GammaHex : Lattice2D where
  e1 := ⟨2 * Real.pi, 2 * Real.pi / Real.sqrt 3⟩
  e2 := ⟨2 * Real.pi, -(2 * Real.pi / Real.sqrt 3)⟩
  det_ne_zero :=
    let ha : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    let hb : 0 < 2 * Real.pi / Real.sqrt 3 := div_pos ha (Real.sqrt_pos.mpr three_pos)
    ne_of_lt (sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg ha (neg_lt_zero.mpr hb)) (mul_pos hb ha)))

noncomputable def GammaSq : Lattice2D where
  e1 := ⟨2 * Real.pi, 0⟩
  e2 := ⟨0, 2 * Real.pi⟩
  det_ne_zero :=
    let ha : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have h0 : (2 * Real.pi) * (2 * Real.pi) - (0 : ℝ) * 0 = (2 * Real.pi) * (2 * Real.pi) :=
      Eq.trans (congrArg ((2 * Real.pi) * (2 * Real.pi) - ·) (mul_zero (0 : ℝ)))
        (sub_zero ((2 * Real.pi) * (2 * Real.pi)))
    ne_of_gt (h0.symm ▸ mul_pos ha ha)

noncomputable def rot120 (z : ℂ) : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ * z
def reflY (z : ℂ) : ℂ := starRingEnd ℂ z
def reflX (z : ℂ) : ℂ := -(starRingEnd ℂ z)
def reflXY (z : ℂ) : ℂ := Complex.I * starRingEnd ℂ z

def IsD6Invariant {α : Type*} (f : ℂ → α) : Prop :=
  (∀ z, f (rot120 z) = f z) ∧ (∀ z, f (reflY z) = f z) ∧ (∀ z, f (reflX z) = f z)

def IsD4Invariant {α : Type*} (f : ℂ → α) : Prop :=
  (∀ z, f (reflY z) = f z) ∧ (∀ z, f (reflXY z) = f z)

/-! ### 2. Derivatives, curvature, Hamiltonian, polynomial integrals, Fourier, and Morse--Bott -/

noncomputable def partialX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z 1

noncomputable def partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z Complex.I

noncomputable def laplacian (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  partialX (partialX f) z + partialY (partialY f) z

noncomputable def christoffel (Λ : ℂ → ℝ) (k i j : Fin 2) (z : ℂ) : ℝ :=
  let d : Fin 2 → ℝ := fun a => if a = 0 then partialX Λ z else partialY Λ z
  let δ : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 1 else 0
  (δ k i * d j + δ k j * d i - δ i j * d k) / (2 * Λ z)

noncomputable def gaussianCurvature (Λ : ℂ → ℝ) (z : ℂ) : ℝ :=
  let R1212 : ℝ :=
    partialX (christoffel Λ 0 1 1) z - partialY (christoffel Λ 0 0 1) z +
    ∑ m : Fin 2, (christoffel Λ 0 0 m z * christoffel Λ m 1 1 z -
                  christoffel Λ 0 1 m z * christoffel Λ m 0 1 z)
  R1212 / Λ z

noncomputable def Hamiltonian (Λ : ℂ → ℝ) (q : ℂ × ℂ) : ℝ :=
  (q.2.re ^ 2 + q.2.im ^ 2) / (2 * Λ q.1)

noncomputable def PoissonBracket (H G : ℂ × ℂ → ℝ) (q : ℂ × ℂ) : ℝ :=
  fderiv ℝ H q (0, 1) * fderiv ℝ G q (1, 0) +
  fderiv ℝ H q (0, Complex.I) * fderiv ℝ G q (Complex.I, 0) -
  fderiv ℝ H q (1, 0) * fderiv ℝ G q (0, 1) -
  fderiv ℝ H q (Complex.I, 0) * fderiv ℝ G q (0, Complex.I)

def evalHomogMom (n : ℕ) (c : Fin (n + 1) → ℂ → ℝ) (q : ℂ × ℂ) : ℝ :=
  ∑ j : Fin (n + 1), c j q.1 * q.2.re ^ (j : ℕ) * q.2.im ^ (n - (j : ℕ))

structure C1MomPoly (d : ℕ) (Γ : Lattice2D) where
  coeff : (k : Fin (d + 1)) → Fin ((k : ℕ) + 1) → ℂ → ℝ
  c1 : ∀ k j, ContDiff ℝ 1 (coeff k j)
  periodic : ∀ k j, IsLatticePeriodic Γ (coeff k j)

def C1MomPoly.eval {d : ℕ} {Γ : Lattice2D} (F : C1MomPoly d Γ) (q : ℂ × ℂ) : ℝ :=
  ∑ k : Fin (d + 1), evalHomogMom (k : ℕ) (F.coeff k) q

def IsFirstIntegral (Λ : ℂ → ℝ) (F : ℂ × ℂ → ℝ) : Prop :=
  ∀ z p : ℂ, PoissonBracket (Hamiltonian Λ) F (z, p) = 0

def FunctionallyIndependentOnEnergy (Λ : ℂ → ℝ) (F : ℂ × ℂ → ℝ) (E : ℝ) : Prop :=
  let energySurf := {q : ℂ × ℂ // Hamiltonian Λ q = E}
  let S : Set energySurf := {q | LinearIndependent ℝ ![fderiv ℝ (Hamiltonian Λ) q.1, fderiv ℝ F q.1]}
  IsOpen S ∧ Dense S

noncomputable def torusFourierCoeff (Γ : Lattice2D) (f : ℂ → ℂ) (k : ℂ) : ℂ :=
  ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
    Complex.exp (-Complex.I * (rInner k (Γ.coordMap x) : ℂ)) * f (Γ.coordMap x)

noncomputable def torusFourierCoeffR (Γ : Lattice2D) (f : ℂ → ℝ) (k : ℂ) : ℂ :=
  torusFourierCoeff Γ (fun z => (f z : ℂ)) k

def OnThreeDistinctLines (k₁ k₂ k₃ : ℂ) : Prop :=
  k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₃ ≠ 0 ∧
  (∀ t : ℝ, k₁ ≠ (t : ℂ) * k₂) ∧ (∀ t : ℝ, k₁ ≠ (t : ℂ) * k₃) ∧ (∀ t : ℝ, k₂ ≠ (t : ℂ) * k₃)

structure C1RiemannianIsometry (Γ : Lattice2D) (Λ₁ Λ₂ : ℂ → ℝ) where
  toFun : ℂ → ℂ
  invFun : ℂ → ℂ
  c1_to : ContDiff ℝ 1 toFun
  c1_inv : ContDiff ℝ 1 invFun
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  equivar_to : ∀ z γ, Γ.mem γ → Γ.mem (toFun (z + γ) - toFun z)
  equivar_inv : ∀ z γ, Γ.mem γ → Γ.mem (invFun (z + γ) - invFun z)
  preserves_metric : ∀ z v w : ℂ,
    Λ₂ (toFun z) * rInner (fderiv ℝ toFun z v) (fderiv ℝ toFun z w) = Λ₁ z * rInner v w

structure ConformalFactor (Γ : Lattice2D) where
  toFun : ℂ → ℝ
  continuous : Continuous toFun
  periodic : IsLatticePeriodic Γ toFun
  pos : ∀ z, 0 < toFun z

instance {Γ : Lattice2D} : CoeFun (ConformalFactor Γ) (fun _ => ℂ → ℝ) := ⟨ConformalFactor.toFun⟩

noncomputable def conformalPathLength (Λ : ℂ → ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (Λ (γ t)) * ‖deriv γ t‖

noncomputable def riemannianDist (Γ : Lattice2D) (Λ : ℂ → ℝ) (x y : Γ.Torus) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧
    (γ 0 : Γ.Torus) = x ∧ (γ 1 : Γ.Torus) = y ∧ L = conformalPathLength Λ γ}

structure TorusMetricSpace (Γ : Lattice2D) (Λ : ConformalFactor Γ) where
  val : Γ.Torus

def IsConformalTorusMetric (Γ : Lattice2D) (Λ : ConformalFactor Γ)
    (M : MetricSpace (TorusMetricSpace Γ Λ)) : Prop :=
  ∀ x y : TorusMetricSpace Γ Λ, @dist _ M.toDist x y = riemannianDist Γ Λ x.val y.val

def MyersSteenrodTorus (Γ : Lattice2D) : Prop :=
  ∀ (Λ₁ Λ₂ : ConformalFactor Γ)
    (M₁ : MetricSpace (TorusMetricSpace Γ Λ₁)) (M₂ : MetricSpace (TorusMetricSpace Γ Λ₂)),
    IsConformalTorusMetric Γ Λ₁ M₁ → IsConformalTorusMetric Γ Λ₂ M₂ →
    ContDiff ℝ 2 Λ₁.toFun → ContDiff ℝ 2 Λ₂.toFun →
    Nonempty (@IsometryEquiv (TorusMetricSpace Γ Λ₁) (TorusMetricSpace Γ Λ₂)
      M₁.toEMetricSpace.toPseudoEMetricSpace M₂.toEMetricSpace.toPseudoEMetricSpace) →
    Nonempty (C1RiemannianIsometry Γ Λ₁.toFun Λ₂.toFun)

noncomputable def energyPullback (Λ : ℂ → ℝ) (F : ℂ × ℂ → ℝ) (E : ℝ) (u : ℂ × ℝ) : ℝ :=
  F (u.1, (Real.sqrt (2 * E * Λ u.1) : ℂ) * Complex.exp ((u.2 : ℂ) * Complex.I))

noncomputable abbrev IsoEnergyQuot (Γ : Lattice2D) : Type :=
  Γ.Torus × AddCircle (2 * Real.pi)

noncomputable def toIsoEnergyQuot (Γ : Lattice2D) (u : ℂ × ℝ) : IsoEnergyQuot Γ :=
  ((u.1 : Γ.Torus), (u.2 : AddCircle (2 * Real.pi)))

def IsMorseBottCriticalCircles (Γ : Lattice2D) (Λ : ℂ → ℝ) (F : ℂ × ℂ → ℝ)
    (E : ℝ) (M : ℕ) : Prop :=
  ∃ C : Fin M → Set (IsoEnergyQuot Γ),
    (Pairwise fun a b => Disjoint (C a) (C b)) ∧
    (⋃ k, C k) = {q : IsoEnergyQuot Γ | ∃ u : ℂ × ℝ,
      toIsoEnergyQuot Γ u = q ∧ fderiv ℝ (energyPullback Λ F E) u = 0} ∧
    (∀ k : Fin M, ∃ (L : ℝ) (_ : 0 < L) (γ : ℝ → ℂ × ℝ),
      AnalyticOnNhd ℝ γ Set.univ ∧
      (∀ t : ℝ, toIsoEnergyQuot Γ (γ (t + L)) = toIsoEnergyQuot Γ (γ t)) ∧
      (∀ t : ℝ, deriv γ t ≠ 0) ∧
      (∃ qγ : AddCircle L → IsoEnergyQuot Γ,
        (∀ t : ℝ, qγ (t : AddCircle L) = toIsoEnergyQuot Γ (γ t)) ∧
        Topology.IsEmbedding qγ ∧ Set.range qγ = C k) ∧
      (∀ t : ℝ, ∃ v₁ v₂ : ℂ × ℝ,
        LinearIndependent ℝ ![deriv γ t, v₁, v₂] ∧
        let H11 := fderiv ℝ (fun u => fderiv ℝ (energyPullback Λ F E) u v₁) (γ t) v₁
        let H12 := fderiv ℝ (fun u => fderiv ℝ (energyPullback Λ F E) u v₁) (γ t) v₂
        let H21 := fderiv ℝ (fun u => fderiv ℝ (energyPullback Λ F E) u v₂) (γ t) v₁
        let H22 := fderiv ℝ (fun u => fderiv ℝ (energyPullback Λ F E) u v₂) (γ t) v₂
        H11 * H22 - H12 * H21 ≠ 0))

def stripOne : Set ℂ := {z : ℂ | |z.im| < 1}

structure AdmissibleProfile where
  toFun : ℂ → ℂ
  holo : DifferentiableOn ℂ toFun stripOne
  bounded : ∃ M : ℝ, ∀ z ∈ stripOne, ‖toFun z‖ ≤ M
  real_on_real : ∀ x : ℝ, (toFun x).im = 0
  even : ∀ z ∈ stripOne, toFun (-z) = toFun z
  periodic : ∀ z ∈ stripOne, toFun (z + 2 * Real.pi) = toFun z
  first_fourier_ne_zero :
    (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (toFun x).re * Real.cos x ≠ 0

instance : CoeFun AdmissibleProfile (fun _ => ℂ → ℂ) := ⟨AdmissibleProfile.toFun⟩

def BMB (N : ℕ) : Set (Fin N → ℝ) :=
  {c | (∀ h : 0 < N, c ⟨0, h⟩ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∧
       (∀ m : Fin N, 1 ≤ (m : ℕ) →
         c m ∈ Set.Icc (1 / (16 * (N : ℝ) ^ 3)) (1 / (8 * (N : ℝ) ^ 3)))}

noncomputable def profileGc (N : ℕ) (c : Fin N → ℝ) (z : ℂ) : ℂ :=
  ∑ m : Fin N, (c m : ℂ) * Complex.cos ((((m : ℕ) + 1 : ℕ) : ℂ) * z)

def IsCubicCounterexampleFor (g : ℂ → ℂ) (ε : ℝ)
    (Λ : ConformalFactor GammaHex) (cF : Fin 4 → ℂ → ℝ) : Prop :=
  AnalyticOnNhd ℝ Λ Set.univ ∧ IsD6Invariant Λ.toFun ∧
  (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
  let F : ℂ × ℂ → ℝ := evalHomogMom 3 cF
  (∃ (ξ : ℂ → Fin 3 → ℝ) (θ : Fin 3 → ℂ → ℝ),
    (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) ∧
    (∀ z, ξ (z + GammaHex.e1) = ![ξ z 0 + 2 * Real.pi, ξ z 1, ξ z 2 - 2 * Real.pi]) ∧
    (∀ z, ξ (z + GammaHex.e2) = ![ξ z 0 + 2 * Real.pi, ξ z 1 - 2 * Real.pi, ξ z 2]) ∧
    (∀ z, |ξ z 0 - z.re| < Real.pi / 2 ∧
          |ξ z 1 - (-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
          |ξ z 2 - (-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2) ∧
    (∀ z, ∀ i : Fin 3,
      let g3z : ℝ → ℝ := fun t => F (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if i = 0 then 1 else -1
      deriv g3z (θ i z) = 0 ∧ sgn * g3z (θ i z) = 1 + ε * (g (ξ z i)).re)) ∧
  IsFirstIntegral Λ F ∧ (∀ E > 0, FunctionallyIndependentOnEnergy Λ F E) ∧
  (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧ (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
  (∀ a b : ℂ → ℝ, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
    IsLatticePeriodic GammaHex a → IsLatticePeriodic GammaHex b →
    IsFirstIntegral Λ (fun q => a q.1 * q.2.re + b q.1 * q.2.im) →
    (∀ z, a z = 0) ∧ (∀ z, b z = 0)) ∧
  (∀ P : C1MomPoly 2 GammaHex, IsFirstIntegral Λ P.eval →
    ∃ c2 c0 : ℝ, ∀ z p, P.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0)

def IsQuarticCounterexampleFor (gA gB : ℂ → ℂ) (ε : ℝ)
    (Λ : ConformalFactor GammaSq) (cF : Fin 5 → ℂ → ℝ) : Prop :=
  AnalyticOnNhd ℝ Λ Set.univ ∧ IsD4Invariant Λ.toFun ∧
  (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaSq (cF j)) ∧
  let F : ℂ × ℂ → ℝ := evalHomogMom 4 cF
  (∃ (ξ : ℂ → Fin 4 → ℝ) (θ : Fin 4 → ℂ → ℝ),
    (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) ∧
    (∀ z, ξ (z + GammaSq.e1) =
      ![ξ z 0, ξ z 1 + 2 * Real.pi, ξ z 2 + Real.sqrt 2 * Real.pi, ξ z 3 + Real.sqrt 2 * Real.pi]) ∧
    (∀ z, ξ (z + GammaSq.e2) =
      ![ξ z 0 + 2 * Real.pi, ξ z 1, ξ z 2 - Real.sqrt 2 * Real.pi, ξ z 3 + Real.sqrt 2 * Real.pi]) ∧
    (∀ z, |ξ z 0 - z.im| < Real.pi / 2 ∧ |ξ z 1 - z.re| < Real.pi / 2 ∧
          |ξ z 2 - ((z.re - z.im) / Real.sqrt 2)| < Real.pi / 2 ∧
          |ξ z 3 - ((z.re + z.im) / Real.sqrt 2)| < Real.pi / 2) ∧
    (∀ z, ∀ i : Fin 4,
      let g4z : ℝ → ℝ := fun t => F (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if (i = 0 ∨ i = 1) then 1 else -1
      let target : ℝ :=
        if (i = 0 ∨ i = 1) then 1 + ε * (gA (ξ z i)).re
        else 1 + ε * (gB (Real.sqrt 2 * ξ z i)).re
      deriv g4z (θ i z) = 0 ∧ sgn * g4z (θ i z) = target)) ∧
  IsFirstIntegral Λ F ∧ (∀ E > 0, FunctionallyIndependentOnEnergy Λ F E) ∧
  (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧ (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
  (∀ P : C1MomPoly 3 GammaSq, IsFirstIntegral Λ P.eval →
    ∃ c2 c0 : ℝ, ∀ z p, P.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0)

def IsSexticCounterexampleFor (gA gB : ℂ → ℂ) (ε : ℝ)
    (Λ : ConformalFactor GammaHex) (cF : Fin 7 → ℂ → ℝ) : Prop :=
  AnalyticOnNhd ℝ Λ Set.univ ∧ IsD6Invariant Λ.toFun ∧
  (∀ j, AnalyticOnNhd ℝ (cF j) Set.univ ∧ IsLatticePeriodic GammaHex (cF j)) ∧
  let F : ℂ × ℂ → ℝ := evalHomogMom 6 cF
  (∃ (ξ : ℂ → Fin 6 → ℝ) (θ : Fin 6 → ℂ → ℝ),
    let TA : ℝ := 2 * Real.pi
    let TB : ℝ := 2 * Real.pi / Real.sqrt 3
    (∀ i, AnalyticOnNhd ℝ (fun z => ξ z i) Set.univ) ∧
    (∀ z, ξ (z + GammaHex.e1) =
      ![ξ z 0 + TA, ξ z 1, ξ z 2 - TA, ξ z 3 + TB, ξ z 4 - 2 * TB, ξ z 5 + TB]) ∧
    (∀ z, ξ (z + GammaHex.e2) =
      ![ξ z 0 + TA, ξ z 1 - TA, ξ z 2, ξ z 3 - TB, ξ z 4 - TB, ξ z 5 + 2 * TB]) ∧
    (∀ z, |ξ z 0 - z.re| < Real.pi / 2 ∧
          |ξ z 1 - (-(1 / 2 : ℝ) * z.re + (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
          |ξ z 2 - (-(1 / 2 : ℝ) * z.re - (Real.sqrt 3 / 2) * z.im)| < Real.pi / 2 ∧
          |ξ z 3 - z.im| < Real.pi / 2 ∧
          |ξ z 4 - (-(Real.sqrt 3 / 2) * z.re - (1 / 2 : ℝ) * z.im)| < Real.pi / 2 ∧
          |ξ z 5 - ((Real.sqrt 3 / 2) * z.re - (1 / 2 : ℝ) * z.im)| < Real.pi / 2) ∧
    (∀ z, ∀ i : Fin 6,
      let g6z : ℝ → ℝ := fun t => F (z, (Real.sqrt (Λ z) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      let sgn : ℝ := if (i : ℕ) < 3 then -1 else 1
      let target : ℝ :=
        if (i : ℕ) < 3 then 1 + ε * (gA (ξ z i)).re
        else 1 + ε * (gB (Real.sqrt 3 * ξ z i)).re
      deriv g6z (θ i z) = 0 ∧ sgn * g6z (θ i z) = target)) ∧
  IsFirstIntegral Λ F ∧ (∀ E > 0, FunctionallyIndependentOnEnergy Λ F E) ∧
  (∃ zpos, 0 < gaussianCurvature Λ zpos) ∧ (∃ zneg, gaussianCurvature Λ zneg < 0) ∧
  (∀ P : C1MomPoly 5 GammaHex, IsFirstIntegral Λ P.eval →
    ∃ c4 c2 c0 : ℝ, ∀ z p,
      P.eval (z, p) = c4 * (Hamiltonian Λ (z, p)) ^ 2 + c2 * Hamiltonian Λ (z, p) + c0)

/-! ### 3. Zero-overhead bridge from verified `BKFTorus.Paper.Statements` -/

private def Lattice2D.toBKF (Γ : Lattice2D) : BKFTorus.Lattice2D :=
  ⟨Γ.e1, Γ.e2, Γ.det_ne_zero⟩

private def ConformalFactor.toBKF {Γ : Lattice2D} (Λ : ConformalFactor Γ) :
    BKFTorus.ConformalFactor Γ.toBKF :=
  ⟨Λ.toFun, Λ.continuous, Λ.periodic, Λ.pos⟩

private def ConformalFactor.ofBKF {Γ : Lattice2D} (Λ : BKFTorus.ConformalFactor Γ.toBKF) :
    ConformalFactor Γ :=
  ⟨Λ.toFun, Λ.continuous, Λ.periodic, Λ.pos⟩

private def AdmissibleProfile.toBKF (g : AdmissibleProfile) : BKFTorus.AdmissibleProfile :=
  ⟨g.toFun, g.holo, g.bounded, g.real_on_real, g.even, g.periodic, g.first_fourier_ne_zero⟩

private def AdmissibleProfile.ofBKF (g : BKFTorus.AdmissibleProfile) : AdmissibleProfile :=
  ⟨g.toFun, g.holo, g.bounded, g.real_on_real, g.even, g.periodic, g.first_fourier_ne_zero⟩

private def C1MomPoly.toBKF {d : ℕ} {Γ : Lattice2D} (F : C1MomPoly d Γ) :
    BKFTorus.C1MomPoly d Γ.toBKF :=
  ⟨F.coeff, F.c1, F.periodic⟩

private def C1MomPoly.ofBKF {d : ℕ} {Γ : Lattice2D} (F : BKFTorus.C1MomPoly d Γ.toBKF) :
    C1MomPoly d Γ :=
  ⟨F.coeff, F.c1, F.periodic⟩

private def C1RiemannianIsometry.toBKF {Γ : Lattice2D} {Λ₁ Λ₂ : ℂ → ℝ}
    (φ : C1RiemannianIsometry Γ Λ₁ Λ₂) : BKFTorus.C1RiemannianIsometry Γ.toBKF Λ₁ Λ₂ :=
  ⟨φ.toFun, φ.invFun, φ.c1_to, φ.c1_inv, φ.left_inv, φ.right_inv,
   φ.equivar_to, φ.equivar_inv, φ.preserves_metric⟩

private def C1RiemannianIsometry.ofBKF {Γ : Lattice2D} {Λ₁ Λ₂ : ℂ → ℝ}
    (φ : BKFTorus.C1RiemannianIsometry Γ.toBKF Λ₁ Λ₂) : C1RiemannianIsometry Γ Λ₁ Λ₂ :=
  ⟨φ.toFun, φ.invFun, φ.c1_to, φ.c1_inv, φ.left_inv, φ.right_inv,
   φ.equivar_to, φ.equivar_inv, φ.preserves_metric⟩

private lemma gammaHex_toBKF : GammaHex.toBKF = BKFTorus.GammaHex := rfl
private lemma gammaSq_toBKF : GammaSq.toBKF = BKFTorus.GammaSq := rfl

private lemma addSubgroup_eq (Γ : Lattice2D) : Γ.addSubgroup = Γ.toBKF.addSubgroup := rfl

private noncomputable def torusMetricEquiv {Γ : Lattice2D} (Λ : BKFTorus.ConformalFactor Γ.toBKF) :
    TorusMetricSpace Γ (ConformalFactor.ofBKF Λ) ≃ BKFTorus.TorusMetricSpace Γ.toBKF Λ where
  toFun x := ⟨x.val⟩
  invFun x := ⟨x.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] private noncomputable def transportedMetricSpace {Γ : Lattice2D}
    (Λ : BKFTorus.ConformalFactor Γ.toBKF) :
    MetricSpace (TorusMetricSpace Γ (ConformalFactor.ofBKF Λ)) :=
  MetricSpace.induced (torusMetricEquiv Λ) (torusMetricEquiv Λ).injective
    (BKFTorus.instMetricSpaceTorusMetricSpace Γ.toBKF Λ)

private lemma transportedMetricSpace_isConformal {Γ : Lattice2D}
    (Λ : BKFTorus.ConformalFactor Γ.toBKF) :
    IsConformalTorusMetric Γ (ConformalFactor.ofBKF Λ) (transportedMetricSpace Λ) :=
  fun _ _ => rfl

private lemma transportedCompactSpace {Γ : Lattice2D}
    (Λ : BKFTorus.ConformalFactor Γ.toBKF) :
    @CompactSpace _ (transportedMetricSpace Λ).toUniformSpace.toTopologicalSpace := by
  let _ := transportedMetricSpace Λ
  let e : TorusMetricSpace Γ (ConformalFactor.ofBKF Λ) ≃ᵢ BKFTorus.TorusMetricSpace Γ.toBKF Λ :=
    { toEquiv := torusMetricEquiv Λ, isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  exact ⟨by rw [← e.symm.surjective.range_eq]; exact isCompact_range e.symm.continuous⟩

private lemma transported_toGHSpace {Γ : Lattice2D}
    (Λ : BKFTorus.ConformalFactor Γ.toBKF) :
    @GromovHausdorff.toGHSpace _ (transportedMetricSpace Λ) (transportedCompactSpace Λ) ⟨⟨0⟩⟩ =
      BKFTorus.toGHSpaceConformal Γ.toBKF Λ := by
  let _ := transportedMetricSpace Λ
  have _ := transportedCompactSpace Λ
  have _ : Nonempty (TorusMetricSpace Γ (ConformalFactor.ofBKF Λ)) := ⟨⟨0⟩⟩
  let e : TorusMetricSpace Γ (ConformalFactor.ofBKF Λ) ≃ᵢ BKFTorus.TorusMetricSpace Γ.toBKF Λ :=
    { toEquiv := torusMetricEquiv Λ, isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩

private lemma isCubic_ofBKF {g : ℂ → ℂ} {ε : ℝ} {Λ : BKFTorus.ConformalFactor BKFTorus.GammaHex}
    {cF : Fin 4 → ℂ → ℝ}
    (h : BKFTorus.IsCubicCounterexampleFor g ε Λ cF) :
    IsCubicCounterexampleFor g ε (ConformalFactor.ofBKF (Γ := GammaHex) Λ) cF := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun P hP => h10 P.toBKF hP⟩

private lemma isQuartic_ofBKF {gA gB : ℂ → ℂ} {ε : ℝ} {Λ : BKFTorus.ConformalFactor BKFTorus.GammaSq}
    {cF : Fin 5 → ℂ → ℝ}
    (h : BKFTorus.IsQuarticCounterexampleFor gA gB ε Λ cF) :
    IsQuarticCounterexampleFor gA gB ε (ConformalFactor.ofBKF (Γ := GammaSq) Λ) cF := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun P hP => h9 P.toBKF hP⟩

private lemma isSextic_ofBKF {gA gB : ℂ → ℂ} {ε : ℝ} {Λ : BKFTorus.ConformalFactor BKFTorus.GammaHex}
    {cF : Fin 7 → ℂ → ℝ}
    (h : BKFTorus.IsSexticCounterexampleFor gA gB ε Λ cF) :
    IsSexticCounterexampleFor gA gB ε (ConformalFactor.ofBKF (Γ := GammaHex) Λ) cF := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun P hP => h9 P.toBKF hP⟩

namespace Paper

theorem nonvacuity_admissible_cos :
    ∃ g : AdmissibleProfile, ∀ z ∈ stripOne, g z = Complex.cos z :=
  let ⟨g, hg⟩ := BKFTorus.Paper.nonvacuity_admissible_cos
  ⟨AdmissibleProfile.ofBKF g, hg⟩

theorem nonvacuity_BMB (N : ℕ) (hN : 1 ≤ N) : (BMB N).Nonempty ∧ IsCompact (BMB N) :=
  BKFTorus.Paper.nonvacuity_BMB N hN

theorem theorem_2_3_part1_curvature_signs
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0) :
    (∀ z, gaussianCurvature Λ z = -laplacian (fun w => Real.log (Λ w)) z / (2 * Λ z)) ∧
    (∃ zpos : ℂ, 0 < gaussianCurvature Λ zpos) ∧
    (∃ zneg : ℂ, gaussianCurvature Λ zneg < 0) :=
  BKFTorus.Paper.theorem_2_3_part1_curvature_signs Γ.toBKF Λ hΛ_c2 hΛ_per hΛ_pos k₁ k₂ k₃ hk_dual hk_lines hk_nz

theorem theorem_2_3_part2_no_linear_integral
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0)
    (a b : ℂ → ℝ) (ha_c1 : ContDiff ℝ 1 a) (hb_c1 : ContDiff ℝ 1 b)
    (ha_per : IsLatticePeriodic Γ a) (hb_per : IsLatticePeriodic Γ b)
    (hInt : IsFirstIntegral Λ (fun q => a q.1 * q.2.re + b q.1 * q.2.im)) :
    (∀ z, a z = 0) ∧ (∀ z, b z = 0) :=
  BKFTorus.Paper.theorem_2_3_part2_no_linear_integral Γ.toBKF Λ hΛ_c2 hΛ_per hΛ_pos k₁ k₂ k₃ hk_dual hk_lines hk_nz a b ha_c1 hb_c1 ha_per hb_per hInt

theorem theorem_2_3_part3_deg_le_2_reduction
    (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c2 : ContDiff ℝ 2 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (k₁ k₂ k₃ : ℂ) (hk_dual : Γ.dualMem k₁ ∧ Γ.dualMem k₂ ∧ Γ.dualMem k₃)
    (hk_lines : OnThreeDistinctLines k₁ k₂ k₃)
    (hk_nz : torusFourierCoeffR Γ Λ k₁ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₂ ≠ 0 ∧ torusFourierCoeffR Γ Λ k₃ ≠ 0)
    (F : C1MomPoly 2 Γ) (hInt : IsFirstIntegral Λ F.eval) :
    ∃ c2 c0 : ℝ, ∀ z p : ℂ, F.eval (z, p) = c2 * Hamiltonian Λ (z, p) + c0 :=
  BKFTorus.Paper.theorem_2_3_part3_deg_le_2_reduction Γ.toBKF Λ hΛ_c2 hΛ_per hΛ_pos k₁ k₂ k₃ hk_dual hk_lines hk_nz F.toBKF hInt

theorem theorem_2_3_part4_functional_independence
    {n : ℕ} (hn : 3 ≤ n) (Γ : Lattice2D) (Λ : ℂ → ℝ)
    (hΛ_c1 : ContDiff ℝ 1 Λ) (hΛ_per : IsLatticePeriodic Γ Λ) (hΛ_pos : ∀ z, 0 < Λ z)
    (c : ℂ) (hc : c ≠ 0)
    (Q : Fin (n - 2 + 1) → ℂ → ℝ) (hQ_c1 : ∀ j, ContDiff ℝ 1 (Q j)) (hQ_per : ∀ j, IsLatticePeriodic Γ (Q j))
    (E : ℝ) (hE : 0 < E) :
    let Fn : ℂ × ℂ → ℝ := fun q =>
      (c * q.2 ^ n).re + (q.2.re ^ 2 + q.2.im ^ 2) * evalHomogMom (n - 2) Q q
    FunctionallyIndependentOnEnergy Λ Fn E :=
  BKFTorus.Paper.theorem_2_3_part4_functional_independence hn Γ.toBKF Λ hΛ_c1 hΛ_per hΛ_pos c hc Q hQ_c1 hQ_per E hE

theorem theorem_2_3_part5_isometry_fourier_invariant
    (Γ : Lattice2D) (hΓ : Γ = GammaHex ∨ Γ = GammaSq)
    (Λ₁ Λ₂ : ℂ → ℝ)
    (hΛ₁_c2 : ContDiff ℝ 2 Λ₁) (hΛ₁_per : IsLatticePeriodic Γ Λ₁) (hΛ₁_pos : ∀ z, 0 < Λ₁ z)
    (hΛ₂_c2 : ContDiff ℝ 2 Λ₂) (hΛ₂_per : IsLatticePeriodic Γ Λ₂) (hΛ₂_pos : ∀ z, 0 < Λ₂ z)
    (hΛ₁_aut : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, Λ₁ (A z) = Λ₁ z)
    (hΛ₂_aut : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, IsAutGamma Γ A → ∀ z, Λ₂ (A z) = Λ₂ z)
    (φ : C1RiemannianIsometry Γ Λ₁ Λ₂) :
    ∀ k : ℂ, Γ.dualMem k → ‖torusFourierCoeffR Γ Λ₁ k‖ = ‖torusFourierCoeffR Γ Λ₂ k‖ :=
  BKFTorus.Paper.theorem_2_3_part5_isometry_fourier_invariant Γ.toBKF
    (hΓ.elim (fun h => Or.inl (by subst h; rfl)) (fun h => Or.inr (by subst h; rfl)))
    Λ₁ Λ₂ hΛ₁_c2 hΛ₁_per hΛ₁_pos hΛ₂_c2 hΛ₂_per hΛ₂_pos hΛ₁_aut hΛ₂_aut φ.toBKF

theorem theorem_1_1_cubic_disproof :
    (∀ g : AdmissibleProfile,
      ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
        ∃ (Λ : ConformalFactor GammaHex) (cF : Fin 4 → ℂ → ℝ),
          IsCubicCounterexampleFor g ε Λ cF) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
        ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 4 → ℂ → ℝ)
          (M : ∀ c : BMB N, MetricSpace (TorusMetricSpace GammaHex (Λfam c)))
          (hC : ∀ c : BMB N, @CompactSpace _ (M c).toUniformSpace.toTopologicalSpace),
          (∀ c : BMB N,
            IsConformalTorusMetric GammaHex (Λfam c) (M c) ∧
            IsCubicCounterexampleFor (profileGc N c.1) ε (Λfam c) (Ffam c) ∧
            (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 3 (Ffam c)) E 12)) ∧
          Continuous (fun c : BMB N => @GromovHausdorff.toGHSpace _ (M c) (hC c) ⟨⟨0⟩⟩) ∧
          (∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry GammaHex (Λfam c₁) (Λfam c₂)) → c₁ = c₂)) := by
  refine ⟨fun g => ?_, fun N hN => ?_⟩
  · obtain ⟨εstar, hε, hbody⟩ := BKFTorus.Paper.theorem_1_1_cubic_disproof.1 g.toBKF
    exact ⟨εstar, hε, fun ε hε' =>
      let ⟨Λ, cF, h⟩ := hbody ε hε'
      ⟨ConformalFactor.ofBKF (Γ := GammaHex) Λ, cF, isCubic_ofBKF h⟩⟩
  · obtain ⟨εN, hε, hbody⟩ := BKFTorus.Paper.theorem_1_1_cubic_disproof.2 N hN
    refine ⟨εN, hε, fun ε hε' => ?_⟩
    obtain ⟨Λfam, Ffam, hprop, hcont, hnoniso⟩ := hbody ε hε'
    refine ⟨fun c => ConformalFactor.ofBKF (Γ := GammaHex) (Λfam c), Ffam,
      fun c => transportedMetricSpace (Γ := GammaHex) (Λfam c),
      fun c => transportedCompactSpace (Γ := GammaHex) (Λfam c),
      fun c => ⟨transportedMetricSpace_isConformal (Γ := GammaHex) (Λfam c),
        isCubic_ofBKF (hprop c).1, (hprop c).2⟩, ?_, ?_⟩
    · have hfun : (fun c : BMB N => @GromovHausdorff.toGHSpace _ (transportedMetricSpace (Γ := GammaHex) (Λfam c)) (transportedCompactSpace (Γ := GammaHex) (Λfam c)) ⟨⟨0⟩⟩) =
          (fun c : BMB N => BKFTorus.toGHSpaceConformal BKFTorus.GammaHex (Λfam c)) :=
        funext fun c => transported_toGHSpace (Γ := GammaHex) (Λfam c)
      rw [hfun]; exact hcont
    · exact fun c₁ c₂ ⟨φ⟩ => hnoniso c₁ c₂ ⟨φ.toBKF⟩

theorem theorem_1_1_cubic_gh_embedding
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 4 → ℂ → ℝ)
        (M : ∀ c : BMB N, MetricSpace (TorusMetricSpace GammaHex (Λfam c)))
        (hC : ∀ c : BMB N, @CompactSpace _ (M c).toUniformSpace.toTopologicalSpace),
        (∀ c : BMB N,
          IsConformalTorusMetric GammaHex (Λfam c) (M c) ∧
          IsCubicCounterexampleFor (profileGc N c.1) ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 3 (Ffam c)) E 12)) ∧
        Topology.IsEmbedding (fun c : BMB N => @GromovHausdorff.toGHSpace _ (M c) (hC c) ⟨⟨0⟩⟩) := by
  obtain ⟨εN, hε, hbody⟩ := BKFTorus.Paper.theorem_1_1_cubic_gh_embedding N hN
  refine ⟨εN, hε, fun ε hε' => ?_⟩
  obtain ⟨Λfam, Ffam, hprop, hemb⟩ := hbody ε hε'
  refine ⟨fun c => ConformalFactor.ofBKF (Γ := GammaHex) (Λfam c), Ffam,
    fun c => transportedMetricSpace (Γ := GammaHex) (Λfam c),
    fun c => transportedCompactSpace (Γ := GammaHex) (Λfam c),
    fun c => ⟨transportedMetricSpace_isConformal (Γ := GammaHex) (Λfam c),
      isCubic_ofBKF (hprop c).1, (hprop c).2⟩, ?_⟩
  have hfun : (fun c : BMB N => @GromovHausdorff.toGHSpace _ (transportedMetricSpace (Γ := GammaHex) (Λfam c)) (transportedCompactSpace (Γ := GammaHex) (Λfam c)) ⟨⟨0⟩⟩) =
      (fun c : BMB N => BKFTorus.toGHSpaceConformal BKFTorus.GammaHex (Λfam c)) :=
    funext fun c => transported_toGHSpace (Γ := GammaHex) (Λfam c)
  rw [hfun]; exact hemb

theorem theorem_5_1_minimal_deg4_exclusion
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
  obtain ⟨εstar, hε, hbody⟩ := BKFTorus.Paper.theorem_5_1_minimal_deg4_exclusion Cstar cstar hC hc
  refine ⟨εstar, hε, fun ε hε' Λ h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  obtain ⟨hpos, hneg, hred⟩ := hbody ε hε' Λ h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨hpos, hneg, fun P hP => hred P.toBKF hP⟩

theorem theorem_1_2_quartic_disproof :
    (∀ gA gB : AdmissibleProfile,
      ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
        ∃ (Λ : ConformalFactor GammaSq) (cF : Fin 5 → ℂ → ℝ),
          IsQuarticCounterexampleFor gA gB ε Λ cF) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
        ∃ (Λfam : BMB N → ConformalFactor GammaSq) (Ffam : BMB N → Fin 5 → ℂ → ℝ)
          (M : ∀ c : BMB N, MetricSpace (TorusMetricSpace GammaSq (Λfam c)))
          (hC : ∀ c : BMB N, @CompactSpace _ (M c).toUniformSpace.toTopologicalSpace),
          (∀ c : BMB N,
            IsConformalTorusMetric GammaSq (Λfam c) (M c) ∧
            IsQuarticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
            (∀ E > 0, IsMorseBottCriticalCircles GammaSq (Λfam c) (evalHomogMom 4 (Ffam c)) E 16)) ∧
          Continuous (fun c : BMB N => @GromovHausdorff.toGHSpace _ (M c) (hC c) ⟨⟨0⟩⟩) ∧
          (∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry GammaSq (Λfam c₁) (Λfam c₂)) → c₁ = c₂)) := by
  refine ⟨fun gA gB => ?_, fun N hN => ?_⟩
  · obtain ⟨εstar, hε, hbody⟩ := BKFTorus.Paper.theorem_1_2_quartic_disproof.1 gA.toBKF gB.toBKF
    exact ⟨εstar, hε, fun ε hε' =>
      let ⟨Λ, cF, h⟩ := hbody ε hε'
      ⟨ConformalFactor.ofBKF (Γ := GammaSq) Λ, cF, isQuartic_ofBKF h⟩⟩
  · obtain ⟨εN, hε, hbody⟩ := BKFTorus.Paper.theorem_1_2_quartic_disproof.2 N hN
    refine ⟨εN, hε, fun ε hε' => ?_⟩
    obtain ⟨Λfam, Ffam, hprop, hcont, hnoniso⟩ := hbody ε hε'
    refine ⟨fun c => ConformalFactor.ofBKF (Γ := GammaSq) (Λfam c), Ffam,
      fun c => transportedMetricSpace (Γ := GammaSq) (Λfam c),
      fun c => transportedCompactSpace (Γ := GammaSq) (Λfam c),
      fun c => ⟨transportedMetricSpace_isConformal (Γ := GammaSq) (Λfam c),
        isQuartic_ofBKF (hprop c).1, (hprop c).2⟩, ?_, ?_⟩
    · have hfun : (fun c : BMB N => @GromovHausdorff.toGHSpace _ (transportedMetricSpace (Γ := GammaSq) (Λfam c)) (transportedCompactSpace (Γ := GammaSq) (Λfam c)) ⟨⟨0⟩⟩) =
          (fun c : BMB N => BKFTorus.toGHSpaceConformal BKFTorus.GammaSq (Λfam c)) :=
        funext fun c => transported_toGHSpace (Γ := GammaSq) (Λfam c)
      rw [hfun]; exact hcont
    · exact fun c₁ c₂ ⟨φ⟩ => hnoniso c₁ c₂ ⟨φ.toBKF⟩

theorem theorem_1_2_quartic_gh_embedding
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaSq) (Ffam : BMB N → Fin 5 → ℂ → ℝ)
        (M : ∀ c : BMB N, MetricSpace (TorusMetricSpace GammaSq (Λfam c)))
        (hC : ∀ c : BMB N, @CompactSpace _ (M c).toUniformSpace.toTopologicalSpace),
        (∀ c : BMB N,
          IsConformalTorusMetric GammaSq (Λfam c) (M c) ∧
          IsQuarticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaSq (Λfam c) (evalHomogMom 4 (Ffam c)) E 16)) ∧
        Topology.IsEmbedding (fun c : BMB N => @GromovHausdorff.toGHSpace _ (M c) (hC c) ⟨⟨0⟩⟩) := by
  obtain ⟨εN, hε, hbody⟩ := BKFTorus.Paper.theorem_1_2_quartic_gh_embedding N hN
  refine ⟨εN, hε, fun ε hε' => ?_⟩
  obtain ⟨Λfam, Ffam, hprop, hemb⟩ := hbody ε hε'
  refine ⟨fun c => ConformalFactor.ofBKF (Γ := GammaSq) (Λfam c), Ffam,
    fun c => transportedMetricSpace (Γ := GammaSq) (Λfam c),
    fun c => transportedCompactSpace (Γ := GammaSq) (Λfam c),
    fun c => ⟨transportedMetricSpace_isConformal (Γ := GammaSq) (Λfam c),
      isQuartic_ofBKF (hprop c).1, (hprop c).2⟩, ?_⟩
  have hfun : (fun c : BMB N => @GromovHausdorff.toGHSpace _ (transportedMetricSpace (Γ := GammaSq) (Λfam c)) (transportedCompactSpace (Γ := GammaSq) (Λfam c)) ⟨⟨0⟩⟩) =
      (fun c : BMB N => BKFTorus.toGHSpaceConformal BKFTorus.GammaSq (Λfam c)) :=
    funext fun c => transported_toGHSpace (Γ := GammaSq) (Λfam c)
  rw [hfun]; exact hemb

theorem theorem_6_1_minimal_deg6_exclusion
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
  obtain ⟨εstar, hε, hbody⟩ := BKFTorus.Paper.theorem_6_1_minimal_deg6_exclusion Cstar cstar hC hc
  refine ⟨εstar, hε, fun ε hε' Λ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => ?_⟩
  obtain ⟨hpos, hneg, hred⟩ := hbody ε hε' Λ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨hpos, hneg, fun P hP => hred P.toBKF hP⟩

theorem theorem_1_3_sextic_disproof :
    (∀ gA gB : AdmissibleProfile,
      ∃ εstar > 0, ∀ ε ∈ Set.Ioc 0 εstar,
        ∃ (Λ : ConformalFactor GammaHex) (cF : Fin 7 → ℂ → ℝ),
          IsSexticCounterexampleFor gA gB ε Λ cF) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
        ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 7 → ℂ → ℝ)
          (M : ∀ c : BMB N, MetricSpace (TorusMetricSpace GammaHex (Λfam c)))
          (hC : ∀ c : BMB N, @CompactSpace _ (M c).toUniformSpace.toTopologicalSpace),
          (∀ c : BMB N,
            IsConformalTorusMetric GammaHex (Λfam c) (M c) ∧
            IsSexticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
            (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 6 (Ffam c)) E 24)) ∧
          Continuous (fun c : BMB N => @GromovHausdorff.toGHSpace _ (M c) (hC c) ⟨⟨0⟩⟩) ∧
          (∀ c₁ c₂ : BMB N, Nonempty (C1RiemannianIsometry GammaHex (Λfam c₁) (Λfam c₂)) → c₁ = c₂)) := by
  refine ⟨fun gA gB => ?_, fun N hN => ?_⟩
  · obtain ⟨εstar, hε, hbody⟩ := BKFTorus.Paper.theorem_1_3_sextic_disproof.1 gA.toBKF gB.toBKF
    exact ⟨εstar, hε, fun ε hε' =>
      let ⟨Λ, cF, h⟩ := hbody ε hε'
      ⟨ConformalFactor.ofBKF (Γ := GammaHex) Λ, cF, isSextic_ofBKF h⟩⟩
  · obtain ⟨εN, hε, hbody⟩ := BKFTorus.Paper.theorem_1_3_sextic_disproof.2 N hN
    refine ⟨εN, hε, fun ε hε' => ?_⟩
    obtain ⟨Λfam, Ffam, hprop, hcont, hnoniso⟩ := hbody ε hε'
    refine ⟨fun c => ConformalFactor.ofBKF (Γ := GammaHex) (Λfam c), Ffam,
      fun c => transportedMetricSpace (Γ := GammaHex) (Λfam c),
      fun c => transportedCompactSpace (Γ := GammaHex) (Λfam c),
      fun c => ⟨transportedMetricSpace_isConformal (Γ := GammaHex) (Λfam c),
        isSextic_ofBKF (hprop c).1, (hprop c).2⟩, ?_, ?_⟩
    · have hfun : (fun c : BMB N => @GromovHausdorff.toGHSpace _ (transportedMetricSpace (Γ := GammaHex) (Λfam c)) (transportedCompactSpace (Γ := GammaHex) (Λfam c)) ⟨⟨0⟩⟩) =
          (fun c : BMB N => BKFTorus.toGHSpaceConformal BKFTorus.GammaHex (Λfam c)) :=
        funext fun c => transported_toGHSpace (Γ := GammaHex) (Λfam c)
      rw [hfun]; exact hcont
    · exact fun c₁ c₂ ⟨φ⟩ => hnoniso c₁ c₂ ⟨φ.toBKF⟩

theorem theorem_1_3_sextic_gh_embedding
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ εN > 0, ∀ ε ∈ Set.Ioc 0 εN,
      ∃ (Λfam : BMB N → ConformalFactor GammaHex) (Ffam : BMB N → Fin 7 → ℂ → ℝ)
        (M : ∀ c : BMB N, MetricSpace (TorusMetricSpace GammaHex (Λfam c)))
        (hC : ∀ c : BMB N, @CompactSpace _ (M c).toUniformSpace.toTopologicalSpace),
        (∀ c : BMB N,
          IsConformalTorusMetric GammaHex (Λfam c) (M c) ∧
          IsSexticCounterexampleFor (profileGc N c.1) Complex.cos ε (Λfam c) (Ffam c) ∧
          (∀ E > 0, IsMorseBottCriticalCircles GammaHex (Λfam c) (evalHomogMom 6 (Ffam c)) E 24)) ∧
        Topology.IsEmbedding (fun c : BMB N => @GromovHausdorff.toGHSpace _ (M c) (hC c) ⟨⟨0⟩⟩) := by
  obtain ⟨εN, hε, hbody⟩ := BKFTorus.Paper.theorem_1_3_sextic_gh_embedding N hN
  refine ⟨εN, hε, fun ε hε' => ?_⟩
  obtain ⟨Λfam, Ffam, hprop, hemb⟩ := hbody ε hε'
  refine ⟨fun c => ConformalFactor.ofBKF (Γ := GammaHex) (Λfam c), Ffam,
    fun c => transportedMetricSpace (Γ := GammaHex) (Λfam c),
    fun c => transportedCompactSpace (Γ := GammaHex) (Λfam c),
    fun c => ⟨transportedMetricSpace_isConformal (Γ := GammaHex) (Λfam c),
      isSextic_ofBKF (hprop c).1, (hprop c).2⟩, ?_⟩
  have hfun : (fun c : BMB N => @GromovHausdorff.toGHSpace _ (transportedMetricSpace (Γ := GammaHex) (Λfam c)) (transportedCompactSpace (Γ := GammaHex) (Λfam c)) ⟨⟨0⟩⟩) =
      (fun c : BMB N => BKFTorus.toGHSpaceConformal BKFTorus.GammaHex (Λfam c)) :=
    funext fun c => transported_toGHSpace (Γ := GammaHex) (Λfam c)
  rw [hfun]; exact hemb

theorem sec1_1_smooth_category_refutation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (hf : AnalyticOnNhd ℝ f Set.univ) :
    ContDiff ℝ ∞ f :=
  BKFTorus.Paper.sec1_1_smooth_category_refutation f hf

theorem myers_steenrod_torus (Γ : Lattice2D) : MyersSteenrodTorus Γ := by
  intro Λ₁ Λ₂ M₁ M₂ hM₁ hM₂ hc1 hc2 ⟨e⟩
  let _ := M₁
  let _ := M₂
  let e1 : BKFTorus.TorusMetricSpace Γ.toBKF Λ₁.toBKF ≃ᵢ TorusMetricSpace Γ Λ₁ :=
    { toFun := fun x => ⟨x.val⟩
      invFun := fun x => ⟨x.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => hM₁ ⟨x.val⟩ ⟨y.val⟩ }
  let e2 : TorusMetricSpace Γ Λ₂ ≃ᵢ BKFTorus.TorusMetricSpace Γ.toBKF Λ₂.toBKF :=
    { toFun := fun x => ⟨x.val⟩
      invFun := fun x => ⟨x.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => (hM₂ x y).symm }
  let ⟨φ⟩ := BKFTorus.Paper.myers_steenrod_torus Γ.toBKF Λ₁.toBKF Λ₂.toBKF hc1 hc2 ⟨(e1.trans e).trans e2⟩
  exact ⟨C1RiemannianIsometry.ofBKF φ⟩

end Paper

end BKFTorusRegistry
