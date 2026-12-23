module

public import Bost.Criterion.Gamma.CrossedTensor
public import Bost.Criterion.Gamma.PointClass
public import Bost.Criterion.Gamma.TensorMor
public import Bost.KK.Orbit.ProperSourceDirac
public import Bost.KK.ScalarIndex.Omega
public import Bost.KK.Pullback
public import Bost.LocallyCompact.HaarReducedFunctoriality

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex Haar Criterion.Haar
  TopSide

universe u v

attribute [local irreducible] HomotopyGroup.commGroup OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance cornerPointOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance cornerPointStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance cornerPointCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

def tensorLeftFunctor (C : Obj.{u} ℂ G) : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G where
  obj X := C.tensor X
  map d := tensorMor d C
  map_id X := by
    unfold tensorMor
    rw [(tensorRight C).map_id]
    erw [Category.id_comp]
    exact tensorFlip_flip C X
  map_comp d e := (tensorMor_comp d e C).symm

omit [MeasurableSpace G] [BorelSpace G] in
theorem tensorMor_ofHom_corner (C : Obj.{u} ℂ G) {X Y : Obj.{u} ℂ G} (g : EquivHom X Y) :
    tensorMor (ofHom g) C = ofHom (tensorLeftHom C g) := by
  unfold tensorMor
  rw [tensorRight_map_hom]
  erw [tensorFlipSquare C g, ← Category.assoc, tensorFlip_flip, Category.id_comp]

omit [MeasurableSpace G] [BorelSpace G] in
theorem rightUnit_inv_tensorMor (C : Obj.{u} ℂ G) {Q : Obj.{u} ℂ G} (w : EquivHom Obj.unit Q) :
    (rightUnit C).inv ≫ tensorMor (ofHom w) C =
      ofHom ((Obj.unitTensorIn C).comp ((Obj.tensorRightHom C w).comp (tensorFlipHom Q C))) := by
  have h : (rightUnit C).inv ≫ (tensorFlipIso C Obj.unit).hom = ofHom (Obj.unitTensorIn C) := by
    refine (Category.assoc (tensorRightUnitIso C).inv (tensorFlipIso C Obj.unit).inv
      (tensorFlipIso C Obj.unit).hom).trans ?_
    exact (congrArg ((tensorRightUnitIso C).inv ≫ ·) (tensorFlipIso C Obj.unit).inv_hom_id).trans
      (Category.comp_id _)
  unfold tensorMor
  rw [← Category.assoc, h, tensorRight_map_hom, ofHom_comp, ofHom_comp]
  rfl

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] in
theorem productElement_map (B : Obj.{u} ℂ G) {R R' : Obj.{u} ℂ G} (g : EquivHom R R')
    (p : HaarCrossedProduct B.alg.action μ) (r : R.alg.carrier) :
    productElement μ B R' p (g.toHom r) =
      HaarCrossedProduct.mapCoefficients (μ := μ) (α := (B.tensor R).alg.action)
        (β := (B.tensor R').alg.action) (tensorLeftHom B g).toHom.toNonUnitalAlgHom
        (continuous_nonUnitalCStarHom (tensorLeftHom B g).toHom) (tensorLeftHom B g).equivariant
        (productElement μ B R p r) := by
  refine HaarCrossedProduct.ext ?_
  filter_upwards [productElement_ae μ B R' p (g.toHom r), productElement_ae μ B R p r,
    HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := (B.tensor R).alg.action)
      (β := (B.tensor R').alg.action) (tensorLeftHom B g).toHom.toNonUnitalAlgHom
      (continuous_nonUnitalCStarHom (tensorLeftHom B g).toHom) (tensorLeftHom B g).equivariant
      (productElement μ B R p r)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  exact (tensorMap_elem (NonUnitalStarAlgHom.id ℂ _) g.toHom (p x) r).symm

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem pullbackOne_action (Z : Obj.{u} ℂ singletonGroup) (g : G)
    (r : (Z.pullback (1 : G →* singletonGroup) continuous_const).alg.carrier) :
    (Z.pullback (1 : G →* singletonGroup) continuous_const).alg.action g r = r :=
  Z.alg.action.one_apply r

variable (B : Obj.{u} ℂ G) (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
  (hps : star p = p)

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def pointHom (Z : Obj.{u} ℂ singletonGroup) : Z.alg.carrier →⋆ₙₐ[ℂ]
    reducedCarrier μ (B.tensor (Z.pullback (1 : G →* singletonGroup) continuous_const)) :=
  productHom μ B (Z.pullback (1 : G →* singletonGroup) continuous_const)
    (pullbackOne_action Z) p hp hps

def pointK (Z : Obj.{u} ℂ singletonGroup) : NonUnitalK ℂ (I := Z.alg.carrier) 0 →+
    NonUnitalK ℂ (I := reducedCarrier μ
      (B.tensor (Z.pullback (1 : G →* singletonGroup) continuous_const))) 0 :=
  nonUnitalKComparisonMap (pointHom.{u,v} μ B p hp hps Z).toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (pointHom.{u,v} μ B p hp hps Z)) 0

end Bost.Criterion.Gamma
