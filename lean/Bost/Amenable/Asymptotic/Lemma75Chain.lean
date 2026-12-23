module

public import Bost.Amenable.Asymptotic.Lemma75
public import Bost.Amenable.Asymptotic.RhoCalkinAdd

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

section Ring

variable {A : Type*} [Ring A]

theorem chain_entry_upper (b r x y : A) :
    -(b * r * x) + b * (1 - r) * y = b * ((1 - r) * y - r * x) := by
  noncomm_ring

theorem chain_hom_one_add {X Y F : Type*} [NonAssocRing X] [NonAssocRing Y]
    [FunLike F X Y] [RingHomClass F X Y] (f : F) (e x y : X) (h1 : f e = -f x)
    (h2 : f x = f (-y)) : f (1 + e) = f (1 + y) := by
  rw [map_add, map_add, h1, h2, map_neg, neg_neg]

end Ring

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance chainTail1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance chainTail2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance chainTail3 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance chainTail4 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance chainTail5 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance chainTail6 :
    ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance chainTail7 : CStarAlgebra (Calkin E) :=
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

include hlim hF hr h3

theorem negligible_entry_first :
    Negligible E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 0 0) -
      ((rotationCos 1 (etaRadius w 0) * etaRadius w 0 - rotationSin 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * constantHom E F)) *
          rotationCos 1 (etaRadius w 0) -
        (rotationCos 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * star (constantHom E F)) -
          rotationSin 1 (etaRadius w 0) * (1 - etaRadius w 0)) *
          rotationSin 1 (etaRadius w 0))) := by
  have hd := hr.circleData hF
  refine (calkinMap_eq_iff E _ _).mp ?_
  have e0 : bottHomotopy 1 0 0 = scalarCoefficientSection bottWeightDiagonal
      (star circleGenerator * circleGenerator) := by
    rw [bottHomotopy_one]
    rfl
  have ec : constantHom E (star (F - 1) * (F - 1)) =
      star (constantHom E F - 1) * (constantHom E F - 1) := by
    rw [map_mul, map_star, map_sub, map_one]
  have e1 : calkinMap E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 0 0)) =
      calkinMap E (etaRadius w 0 * (1 - etaRadius w 0) *
        (star (constantHom E F - 1) * (constantHom E F - 1))) := by
    rw [e0, map_mul, ← ec]
    exact rhoCalkin_diagonal E w φ s hlim F hF hr _ _ h3
  have e2 := (calkinMap_eq_iff E _ _).mpr (negligible_of_mem (E := E) hd.isometry_reduce)
  have e3 := (calkinMap_eq_iff E _ _).mpr (negligible_of_mem (E := E) hd.rotated_first)
  exact e1.trans (e2.trans e3.symm)

theorem negligible_entry_last :
    Negligible E (1 + rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 1 1) -
      ((rotationSin 1 (etaRadius w 0) * etaRadius w 0 + rotationCos 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * constantHom E F)) *
          rotationSin 1 (etaRadius w 0) +
        (rotationSin 1 (etaRadius w 0) *
            (circleRoot (etaRadius w 0) * star (constantHom E F)) +
          rotationCos 1 (etaRadius w 0) * (1 - etaRadius w 0)) *
          rotationCos 1 (etaRadius w 0))) := by
  have hd := hr.circleData hF
  refine (calkinMap_eq_iff E _ _).mp ?_
  have e0 : bottHomotopy 1 1 1 = -scalarCoefficientSection bottWeightDiagonal
      (star circleGenerator * circleGenerator) := by
    rw [bottHomotopy_one]
    rfl
  have ec : constantHom E (star (F - 1) * (F - 1)) =
      star (constantHom E F - 1) * (constantHom E F - 1) := by
    rw [map_mul, map_star, map_sub, map_one]
  have e1 : calkinMap E (rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy 1 1 1)) =
      -calkinMap E (etaRadius w 0 * (1 - etaRadius w 0) *
        (star (constantHom E F - 1) * (constantHom E F - 1))) := by
    rw [e0]
    refine (calkin_rhoEntry_neg (B := B) ⟨E, φ⟩ _).trans (congrArg Neg.neg ?_)
    rw [map_mul, ← ec]
    exact rhoCalkin_diagonal E w φ s hlim F hF hr _ _ h3
  have e2 := (calkinMap_eq_iff E _ _).mpr (negligible_of_mem (E := E) hd.isometry_reduce)
  have e3 := (calkinMap_eq_iff E _ _).mpr (negligible_of_mem (E := E) hd.rotated_second)
  exact (chain_hom_one_add (calkinMap E) _ _ _ e1 e2).trans e3.symm

end Bost.Asymptotic
