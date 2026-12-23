module

public import Bost.Criterion.GammaLift.StageLinear
public import Bost.Criterion.GammaLift.PointIdentity
public import Bost.Criterion.Gamma.Descent
public import Bost.Criterion.Gamma.DescentNatural
public import Bost.TopSide.Cocompact

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Haar TopSide Criterion.Haar
  Criterion.Haar.Top Criterion.Gamma Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {Z : CocompactSubspace G S} (P : ProperSupportedObject.{max u v,v} G)
  (c : (Obj.unit : Obj.{max u v} ℂ G).Cycle P.obj) (κ : Weight (Y := Z) μ) (hess : Essential c)
  (hsa : star c.operator = c.operator) (hn : ‖c.operator‖ ≤ 1)
  (W : CocompactSubspace G (Z × P.space))
  (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
    (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0)
  {L : CocompactSubspace G S} (f : StageMap W L)

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor
  Bost.Criterion.GammaLift.pointK Bost.Criterion.Gamma.descentInverse in
theorem descentInverse_stage :
    descentInverse.{u,v} μ (supportedObj P W) L (supportedCentral P W f)
        ((reducedLift.{max u v,v} μ 0).map
          (ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW)) (pointK.{u,v} μ (L := L))) =
      ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW) := by
  obtain ⟨c'⟩ := L.exists_cutoff μ
  let α (A : Obj.{max u v} ℂ G) (θ : CentralAction A L) :
      (reducedLift.{max u v,v} μ 0).obj A →+ (spaceObj ℂ L ⟶ A) :=
    AddMonoidHom.mk' (descentInverse.{u,v} μ A L θ) (descentAdditive.{u,v} μ A L θ)
  have h := natural_pull_idealCycle μ P c κ hess hsa hn W hW f (reducedLift.{max u v,v} μ 0) α
    (fun A B θ θ' e he z => descentNatural.{u,v} μ A B L θ θ' e he z) (pointK.{u,v} μ (L := L))
  refine h.trans ?_
  change descentInverse.{u,v} μ (spaceObj ℂ L) L (pointCentral.{u,v} (G := G)) (pointK.{u,v} μ (L := L)) ≫
    (ofHom f.pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW)) = _
  rw [descentInverse_point.{u,v} μ c', Category.id_comp]

end Bost.Criterion.GammaLift
