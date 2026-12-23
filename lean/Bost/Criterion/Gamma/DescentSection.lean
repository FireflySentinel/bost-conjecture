module

public import Bost.Criterion.Gamma.Assembly
public import Bost.Criterion.Gamma.CornerLink
public import Bost.Criterion.Gamma.DescentSectionCorner
public import Bost.Criterion.Gamma.DescentSectionPoint
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit Haar Criterion.Haar TopSide
  Criterion.Universal

universe u v

set_option allowUnsafeReducibility true

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar
  reducedClass Regular.descentKKClass linkData linkPush pointK Bost.Analytic.NonUnitalK
  Bost.Analytic.nonUnitalKComparisonMap
  Bost.LocallyCompact.faithfulCoefficientHilbert Bost.LocallyCompact.faithfulCoefficientRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

theorem map_descentInverse_point (z : (reducedLift.{max u v,v} μ 0).obj D) :
    (reducedLift.{max u v,v} μ 0).map ((rightUnit (spaceObj ℂ Y)).inv ≫
        tensorMor (reducedClass.{u,v} μ D z) (spaceObj ℂ Y) ≫
          Regular.descentKKClass.{u,v} μ D Y θ)
      ((reducedComparisonNat.{max u v,v} μ 0).app (spaceObj ℂ Y) (point μ ℂ Y)) = z := by
  refine Nonempty.elim (Y.exists_cutoff μ) fun c => ?_
  have hp := map_reducedClass_point.{u,v} μ D Y c z
  have hx := map_linkPush_pointK.{u,v} μ D Y θ c z
  exact map_eq_of_corner (reducedLift.{max u v,v} μ 0)
    (m := ofHom (linkInclusion.{u,v} μ D Y θ))
    (r := cls (CornerData.moritaCycle (linkData.{u,v} μ D Y θ)))
    (q := ofHom (linkPush.{u,v} μ D Y θ))
    (Category.assoc _ _ _).symm (CornerData.morita_left_inverse (linkData.{u,v} μ D Y θ))
    (descentKKClass_linkInclusion.{u,v} μ D Y θ) hp hx

attribute [local irreducible] reducedLift

theorem assemble_stage_descentInverse (z : (reducedLift.{max u v,v} μ 0).obj D) :
    (reducedFamily.{u,v} μ S).assemble D (Top.stage Y D (descentInverse.{u,v} μ D Y θ z)) = z :=
  map_descentInverse_point.{u,v} μ D Y θ z

end Bost.Criterion.Gamma
