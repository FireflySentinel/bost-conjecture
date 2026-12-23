module

public import Bost.Amenable.Asymptotic.Lemma75Chain

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance chainOff1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance chainOff2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance chainOff3 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance chainOff4 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance chainOff5 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance chainOff6 :
    ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance chainOff7 : CStarAlgebra (Calkin E) :=
  OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (negligibleClosedIdeal E)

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
  (h1 : (s (unitSectionHom circleGenerator) - (F - 1)).val ∈ E.module.hilbert.compactOperators)
  (h2 : (s (unitSectionHom (star circleGenerator)) - star (F - 1)).val ∈
    E.module.hilbert.compactOperators)
  (h3 : (s (unitSectionHom (star circleGenerator * circleGenerator)) -
    star (F - 1) * (F - 1)).val ∈ E.module.hilbert.compactOperators)

omit hlim hF hr h1 h2 in
theorem chain_calkin_neg_add (a b : openCube 1 →ᵇ E.module.hilbert.adjointable) :
    -calkinMap E a + calkinMap E b = calkinMap E (-a + b) := by
  rw [map_add, map_neg]

include hlim hF hr h1 h2

theorem negligible_entry_upper :
    Negligible E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 0 1) -
      ((rotationCos 1 (etaRadius w 0) * etaRadius w 0 - rotationSin 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * constantHom E F)) *
          rotationSin 1 (etaRadius w 0) +
        (rotationCos 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * star (constantHom E F)) -
          rotationSin 1 (etaRadius w 0) * (1 - etaRadius w 0)) *
          rotationCos 1 (etaRadius w 0))) := by
  have hd := hr.circleData hF
  refine (calkinMap_eq_iff E _ _).mp ?_
  have e0 : bottHomotopy 1 0 1 = -scalarCoefficientSection bottWeightLeft circleGenerator +
      scalarCoefficientSection bottWeightRight (star circleGenerator) := by
    rw [bottHomotopy_one]
    rfl
  have ex : constantHom E (F - 1) = constantHom E F - 1 := by rw [map_sub, map_one]
  have ey : constantHom E (star (F - 1)) = star (constantHom E F - 1) := by
    rw [map_star, map_sub, map_one]
  have e1 : calkinMap E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 0 1)) =
      calkinMap E (circleRoot (etaRadius w 0) *
        ((1 - etaRadius w 0) * star (constantHom E F - 1) -
          etaRadius w 0 * (constantHom E F - 1))) := by
    have hl := rhoCalkin_left E w φ s hlim F hF hr _ _ h1
    have hrt := rhoCalkin_right E w φ s hlim F hF hr _ _ h2
    change _ = calkinMap E _ * calkinMap E (constantHom E _) at hl hrt
    rw [← map_mul, ex] at hl
    rw [← map_mul, ey] at hrt
    rw [e0]
    refine (calkin_rhoEntry_neg_add (B := B) ⟨E, φ⟩ _ _).trans ?_
    refine (congr (congrArg (fun a b => -a + b) hl) hrt).trans ?_
    refine (chain_calkin_neg_add E _ _).trans ?_
    exact congrArg (calkinMap E)
      (chain_entry_upper (A := openCube 1 →ᵇ E.module.hilbert.adjointable) _ _ _ _)
  have e3 := (calkinMap_eq_iff E _ _).mpr (negligible_of_mem (E := E) hd.rotated_upper)
  exact e1.trans e3.symm

theorem negligible_entry_lower :
    Negligible E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 1 0) -
      ((rotationSin 1 (etaRadius w 0) * etaRadius w 0 + rotationCos 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * constantHom E F)) *
          rotationCos 1 (etaRadius w 0) -
        (rotationSin 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * star (constantHom E F)) +
          rotationCos 1 (etaRadius w 0) * (1 - etaRadius w 0)) *
          rotationSin 1 (etaRadius w 0))) := by
  have hd := hr.circleData hF
  refine (calkinMap_eq_iff E _ _).mp ?_
  have e0 : bottHomotopy 1 1 0 =
      -scalarCoefficientSection bottWeightLeft (star circleGenerator) +
        scalarCoefficientSection bottWeightRight circleGenerator := by
    rw [bottHomotopy_one]
    rfl
  have ex : constantHom E (F - 1) = constantHom E F - 1 := by rw [map_sub, map_one]
  have ey : constantHom E (star (F - 1)) = star (constantHom E F - 1) := by
    rw [map_star, map_sub, map_one]
  have e1 : calkinMap E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 1 0)) =
      calkinMap E (circleRoot (etaRadius w 0) *
        ((1 - etaRadius w 0) * (constantHom E F - 1) -
          etaRadius w 0 * star (constantHom E F - 1))) := by
    have hl := rhoCalkin_left E w φ s hlim F hF hr _ _ h2
    have hrt := rhoCalkin_right E w φ s hlim F hF hr _ _ h1
    change _ = calkinMap E _ * calkinMap E (constantHom E _) at hl hrt
    rw [← map_mul, ey] at hl
    rw [← map_mul, ex] at hrt
    rw [e0]
    refine (calkin_rhoEntry_neg_add (B := B) ⟨E, φ⟩ _ _).trans ?_
    refine (congr (congrArg (fun a b => -a + b) hl) hrt).trans ?_
    refine (chain_calkin_neg_add E _ _).trans ?_
    exact congrArg (calkinMap E)
      (chain_entry_upper (A := openCube 1 →ᵇ E.module.hilbert.adjointable) _ _ _ _)
  have e3 := (calkinMap_eq_iff E _ _).mpr (negligible_of_mem (E := E) hd.rotated_lower)
  exact e1.trans e3.symm

end Bost.Asymptotic
