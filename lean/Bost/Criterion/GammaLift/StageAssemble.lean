module

public import Bost.Criterion.GammaLift.PointReduced
public import Bost.Criterion.Gamma.Assembly

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Criterion.Haar.Top Criterion.Gamma

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S}

attribute [local instance] Top.group

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK
  Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem reducedFamily_point :
    (reducedFamily.{u,v} μ S).point L = pointK.{u,v} μ (L := L) := rfl

theorem assemble_stage_comp (D E : Obj.{max u v} ℂ G) (x : spaceObj.{max u v,v} ℂ L ⟶ E) (j : E ⟶ D)
    (z : Top.space S D) (h : z = Top.stage L D (x ≫ j)) :
    (reducedFamily.{u,v} μ S).assemble D z =
      (reducedLift.{max u v,v} μ 0).map j
        ((reducedLift.{max u v,v} μ 0).map x (pointK.{u,v} μ (L := L))) := by
  have h1 : (reducedFamily.{u,v} μ S).assemble D z =
      (reducedLift.{max u v,v} μ 0).map (x ≫ j) ((reducedFamily.{u,v} μ S).point L) :=
    (congrArg ((reducedFamily.{u,v} μ S).assemble D) h).trans ((reducedFamily.{u,v} μ S).assemble_stage _)
  rw [reducedFamily_point.{u,v}] at h1
  refine h1.trans ?_
  rw [Functor.map_comp]
  rfl

end Bost.Criterion.GammaLift
