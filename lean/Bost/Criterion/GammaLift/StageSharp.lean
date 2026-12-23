module

public import Bost.Criterion.GammaLift.Tensor
public import Bost.Criterion.GammaLift.SectionInverse
public import Bost.Criterion.GammaLift.Path

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Criterion.Haar Criterion.Haar.Top
  Criterion.Gamma Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)

local notation "Dz" => spaceObj (G := G) ℂ Z

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

omit [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem product_sectionInverse :
    ofHom (productHom (Z := Z) P) ≫ ofHom (sectionInverse Z P.obj) =
      ofHom (tensorFlipHom P.obj (Dz)) := by
  rw [← ofHom_comp]
  refine congrArg ofHom (EquivHom.ext fun x => ?_)
  exact DFunLike.congr_fun (congrArg EquivHom.toHom (inverse_sectionHom Z P.obj))
    ((tensorFlipHom P.obj (Dz)).toHom x)

theorem flip_cls_liftClass (η : (Obj.unit : Obj.{u} ℂ G) ⟶ P.obj) (hc : cls c = η) :
    ofHom (Obj.unitTensorIn (Dz)) ≫ tensorClassMap (Dz) η ≫
      ofHom (tensorFlipHom P.obj (Dz)) =
      cls (liftClass μ c κ hess hsa) ≫ ofHom (sectionInverse Z P.obj) := by
  rw [cls_liftClass μ P c κ hess hsa, hc, Category.assoc, Category.assoc,
    product_sectionInverse P]

theorem cls_liftClass_factor (hn : ‖c.operator‖ ≤ 1) (W : CocompactSubspace G (Z × P.space))
    (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
      (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0) :
    cls (liftClass μ c κ hess hsa) =
      ofHom (firstProjection P W).pull ≫ cls (idealCycle μ P c κ hess hsa hn W hW) ≫
        ofHom (supportedInclusion P W) := by
  rw [cls_sharpClass μ c κ hess hsa hn, cls_sharp_factor μ P c κ hess hsa hn W hW,
    cls_coefficientCycle μ P c κ hess hsa hn W hW]

end Bost.Criterion.GammaLift
