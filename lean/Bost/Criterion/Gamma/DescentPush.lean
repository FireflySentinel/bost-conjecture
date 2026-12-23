module

public import Bost.Criterion.Gamma.DescentCycle

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {D D' : Obj.{max u v} ℂ G} (f : EquivHom D D')
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

local instance descentPushSourceCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local instance descentPushTargetCStar : NonUnitalCStarAlgebra (reducedCarrier μ D') :=
  universalReducedHaarCStarAlgebra D'.alg.action μ

local instance descentPushOrder (E : Obj.{max u v} ℂ G) : PartialOrder E.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance descentPushStarOrder (E : Obj.{max u v} ℂ G) : StarOrderedRing E.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def reducedPush : EquivHom (reducedTrivialObj μ G D) (reducedTrivialObj μ G D') where
  toHom := universalReducedHaarMap μ f.toHom f.equivariant
  equivariant _ _ := rfl

theorem toTrivial_surjective : Function.Surjective (toTrivial μ D) := fun b => ⟨b, rfl⟩

theorem reducedPush_toTrivial (z : reducedCarrier μ D) :
    (reducedPush μ f).toHom (toTrivial μ D z) =
      toTrivial μ D' (universalReducedHaarMap μ f.toHom f.equivariant z) := rfl

end Bost.Criterion.Gamma.Regular
