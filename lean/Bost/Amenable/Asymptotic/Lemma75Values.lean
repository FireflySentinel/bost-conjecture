module

public import Bost.Amenable.Asymptotic.Lemma75Entry
public import Bost.Amenable.Asymptotic.CircleRotation
public import Bost.Amenable.Asymptotic.BottEnds

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance valueStage1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance valueStage2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance valueStage3 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance valueStage4 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance valueStage5 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance valueStage6 : ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable)
    IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance valueStage7 : ContinuousFunctionalCalculus ℝ (Calkin E) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

theorem cfc_weightDiagonal {A : Type*} [CStarAlgebra A] {r : A} (hr : IsSelfAdjoint r) :
    cfc (fun t : ℝ => t * (1 - t)) r = r * (1 - r) := by
  have h1 : cfc (fun t : ℝ => 1 - t) r = 1 - r := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) r, cfc_const_one ℝ r hr,
      cfc_id' ℝ r hr]
  rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => 1 - t) r, cfc_id' ℝ r hr, h1]

theorem cfc_weightLeft {A : Type*} [CStarAlgebra A] {r : A} (hr : IsSelfAdjoint r) :
    cfc (fun t : ℝ => Real.sqrt (t * (1 - t)) * t) r = circleRoot r * r := by
  rw [cfc_mul (fun t : ℝ => Real.sqrt (t * (1 - t))) (fun t : ℝ => t) r
    continuous_circleProfileRoot.continuousOn, cfc_id' ℝ r hr]
  rfl

theorem cfc_weightRight {A : Type*} [CStarAlgebra A] {r : A} (hr : IsSelfAdjoint r) :
    cfc (fun t : ℝ => Real.sqrt (t * (1 - t)) * (1 - t)) r = circleRoot r * (1 - r) := by
  have h1 : cfc (fun t : ℝ => 1 - t) r = 1 - r := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) r, cfc_const_one ℝ r hr,
      cfc_id' ℝ r hr]
  rw [cfc_mul (fun t : ℝ => Real.sqrt (t * (1 - t))) (fun t : ℝ => 1 - t) r
    continuous_circleProfileRoot.continuousOn, h1]
  rfl

theorem extendZero_bottWeightDiagonal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    extendZero cubeCoordinate bottWeightDiagonal t = ((t * (1 - t) : ℝ) : ℂ) :=
  extendZero_cubeElem _ _ _ (fun t => t * (1 - t)) (fun _ => rfl) t ht

theorem extendZero_bottWeightLeft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    extendZero cubeCoordinate bottWeightLeft t = ((Real.sqrt (t * (1 - t)) * t : ℝ) : ℂ) :=
  extendZero_cubeElem _ _ _ (fun t => Real.sqrt (t * (1 - t)) * t) (fun _ => rfl) t ht

theorem extendZero_bottWeightRight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    extendZero cubeCoordinate bottWeightRight t =
      ((Real.sqrt (t * (1 - t)) * (1 - t) : ℝ) : ℂ) :=
  extendZero_cubeElem _ _ _ (fun t => Real.sqrt (t * (1 - t)) * (1 - t)) (fun _ => rfl) t ht

variable {S : Set E.module.hilbert.adjointable}
  (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)
  (φ : AsymptoticMorphism
    (suspensionAction (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
    E.compacts.alg.action)
  (s : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)
  (hlim : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
    Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
      cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s x) atTop (𝓝 0))
  (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F)
  (hr : Radius F (etaRadius w 0))

include hr hF

theorem weight_mul_compact (k : E.module.hilbert.adjointable)
    (hk : k.val ∈ E.module.hilbert.compactOperators) :
    calkinMap E (etaRadius w 0) * (1 - calkinMap E (etaRadius w 0)) * calkinConstant E k = 0 ∧
      calkinMap E (circleRoot (etaRadius w 0)) * calkinConstant E k = 0 := by
  have hd := hr.circleData hF
  have hm : etaRadius w 0 * (1 - etaRadius w 0) * constantHom E k ∈
      (negligibleClosedIdeal E).ideal := (mem_negligibleIdeal E _).mpr (hr.absorb k hk)
  have h : calkinMap E (etaRadius w 0 * (1 - etaRadius w 0) * constantHom E k) = 0 :=
    ((negligibleClosedIdeal E).quotientStarHom_eq_zero).mpr hm
  rw [map_mul, map_mul, map_sub, map_one] at h
  exact ⟨h, hd.root_mul_eq_zero hm⟩

theorem calkin_values (k : E.module.hilbert.adjointable)
    (hk : k.val ∈ E.module.hilbert.compactOperators) :
    calkinMap E (etaRadius w 0 * (1 - etaRadius w 0)) * calkinConstant E k = 0 ∧
      calkinMap E (circleRoot (etaRadius w 0) * etaRadius w 0) * calkinConstant E k = 0 ∧
      calkinMap E (circleRoot (etaRadius w 0) * (1 - etaRadius w 0)) * calkinConstant E k =
        0 := by
  have hd := hr.circleData hF
  obtain ⟨h1, h2⟩ := weight_mul_compact E w F hF hr k hk
  have hcomm : Commute (calkinMap E (circleRoot (etaRadius w 0))) (calkinMap E (etaRadius w 0)) :=
    hd.root_commute_radius
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul, map_sub, map_one]
    exact h1
  · rw [map_mul, hcomm.eq, mul_assoc, h2, mul_zero]
  · have hc : Commute (calkinMap E (circleRoot (etaRadius w 0)))
        (1 - calkinMap E (etaRadius w 0)) := (Commute.one_right _).sub_right hcomm
    rw [map_mul, map_sub, map_one, hc.eq, mul_assoc, h2, mul_zero]

omit hF in
theorem calkin_cfc_values :
    cfc (fun t : ℝ => t * (1 - t)) (calkinMap E (etaRadius w 0)) =
        calkinMap E (etaRadius w 0 * (1 - etaRadius w 0)) ∧
      cfc (fun t : ℝ => Real.sqrt (t * (1 - t)) * t) (calkinMap E (etaRadius w 0)) =
        calkinMap E (circleRoot (etaRadius w 0) * etaRadius w 0) ∧
      cfc (fun t : ℝ => Real.sqrt (t * (1 - t)) * (1 - t)) (calkinMap E (etaRadius w 0)) =
        calkinMap E (circleRoot (etaRadius w 0) * (1 - etaRadius w 0)) := by
  have hb := hr.toRadiusBounds
  refine ⟨?_, ?_, ?_⟩
  · refine (calkinMap_radiusCalculus hb (by fun_prop)).symm.trans ?_
    exact congrArg (calkinMap E) (cfc_weightDiagonal hb.selfAdjoint)
  · refine (calkinMap_radiusCalculus hb (by fun_prop)).symm.trans ?_
    exact congrArg (calkinMap E) (cfc_weightLeft hb.selfAdjoint)
  · refine (calkinMap_radiusCalculus hb (by fun_prop)).symm.trans ?_
    exact congrArg (calkinMap E) (cfc_weightRight hb.selfAdjoint)

include hlim

omit hF hr in
theorem rhoCalkin_weight (f g : C₀(openCube 1, ℂ)) (h : ℝ → ℝ) (hh : Continuous h) (h0 : h 0 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, extendZero cubeCoordinate f t = h t)
    (T : E.module.hilbert.adjointable)
    (hT : (s (unitSectionHom g) - T).val ∈ E.module.hilbert.compactOperators)
    (hz : ∀ k : E.module.hilbert.adjointable, k.val ∈ E.module.hilbert.compactOperators →
      cfc h (calkinMap E (etaRadius w 0)) * calkinConstant E k = 0) :
    rhoCalkin (B := B) ⟨E, φ⟩ (scalarCoefficientSection f g) =
      cfc h (calkinMap E (etaRadius w 0)) * calkinConstant E T := by
  have e := rhoCalkin_section E w φ s hlim f g h hh h0 hf
  have e1 : calkinConstant E (s (unitSectionHom g)) =
      calkinConstant E T + calkinConstant E (s (unitSectionHom g) - T) := by
    rw [← map_add, add_sub_cancel]
  rw [e, e1, mul_add, hz _ hT, add_zero]

theorem rhoCalkin_diagonal (g : C₀(openCube 1, ℂ)) (T : E.module.hilbert.adjointable)
    (hT : (s (unitSectionHom g) - T).val ∈ E.module.hilbert.compactOperators) :
    rhoCalkin (B := B) ⟨E, φ⟩ (scalarCoefficientSection bottWeightDiagonal g) =
      calkinMap E (etaRadius w 0 * (1 - etaRadius w 0)) * calkinConstant E T := by
  have hv := (calkin_cfc_values E w F hr).1
  rw [rhoCalkin_weight E w φ s hlim bottWeightDiagonal g (fun t => t * (1 - t))
    (by fun_prop) (by simp) extendZero_bottWeightDiagonal T hT (fun k hk =>
      (congrArg (· * calkinConstant E k) hv).trans (calkin_values E w F hF hr k hk).1)]
  exact congrArg (· * calkinConstant E T) hv

theorem rhoCalkin_left (g : C₀(openCube 1, ℂ)) (T : E.module.hilbert.adjointable)
    (hT : (s (unitSectionHom g) - T).val ∈ E.module.hilbert.compactOperators) :
    rhoCalkin (B := B) ⟨E, φ⟩ (scalarCoefficientSection bottWeightLeft g) =
      calkinMap E (circleRoot (etaRadius w 0) * etaRadius w 0) * calkinConstant E T := by
  have hv := (calkin_cfc_values E w F hr).2.1
  rw [rhoCalkin_weight E w φ s hlim bottWeightLeft g (fun t => Real.sqrt (t * (1 - t)) * t)
    (by fun_prop) (by simp) extendZero_bottWeightLeft T hT (fun k hk =>
      (congrArg (· * calkinConstant E k) hv).trans (calkin_values E w F hF hr k hk).2.1)]
  exact congrArg (· * calkinConstant E T) hv

theorem rhoCalkin_right (g : C₀(openCube 1, ℂ)) (T : E.module.hilbert.adjointable)
    (hT : (s (unitSectionHom g) - T).val ∈ E.module.hilbert.compactOperators) :
    rhoCalkin (B := B) ⟨E, φ⟩ (scalarCoefficientSection bottWeightRight g) =
      calkinMap E (circleRoot (etaRadius w 0) * (1 - etaRadius w 0)) * calkinConstant E T := by
  have hv := (calkin_cfc_values E w F hr).2.2
  rw [rhoCalkin_weight E w φ s hlim bottWeightRight g
    (fun t => Real.sqrt (t * (1 - t)) * (1 - t)) (by fun_prop) (by simp)
    extendZero_bottWeightRight T hT (fun k hk =>
      (congrArg (· * calkinConstant E k) hv).trans (calkin_values E w F hF hr k hk).2.2)]
  exact congrArg (· * calkinConstant E T) hv

end Bost.Asymptotic
