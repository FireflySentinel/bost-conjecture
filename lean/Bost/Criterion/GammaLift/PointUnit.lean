module

public import Bost.Criterion.GammaLift.PointProjection
public import Bost.Criterion.GammaLift.UnitSection
public import Bost.Criterion.Gamma.DescentData

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Haar TopSide Criterion.Haar Criterion.Gamma

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

local notation "D" => spaceObj (G := G) ℂ L

def pointElement : (reducedTrivialObj μ G (spaceObj (G := G) ℂ L)).alg.carrier :=
  pointProjection μ c

theorem pointElement_mul : pointElement μ c * pointElement μ c = pointElement μ c :=
  pointProjection_idempotent μ c

theorem pointElement_star : star (pointElement μ c) = pointElement μ c :=
  pointProjection_selfAdjoint μ c

def pointUnit : EquivHom (Obj.unit : Obj.{max u v} ℂ G)
    (reducedTrivialObj μ G (spaceObj (G := G) ℂ L)) :=
  projectionUnit (reducedTrivialObj μ G (spaceObj (G := G) ℂ L)) (pointElement μ c)
    (pointElement_mul μ c) (pointElement_star μ c) (fun _ _ => rfl)

end Bost.Criterion.GammaLift
