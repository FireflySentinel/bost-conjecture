module

public import Bost.Criterion.Haar.ReducedProduct
public import Bost.Criterion.Haar.Cylinder
public import Bost.LocallyCompact.HaarReducedPathEquiv

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Topology
open scoped unitInterval CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK KK.Factorization MeyerNest.KKCone MeyerNest.Loop Statement LocallyCompact

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {A B : Obj.{u} ℂ G} (f : EquivHom A B)

local instance reducedCylinderCoeffOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier := CStarAlgebra.spectralOrder _
local instance reducedCylinderCoeffStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier := CStarAlgebra.spectralOrderedRing _
local instance reducedCylinderCarrierCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

local notation "Cyl" => cylinderObj f
local notation "Amb" => prodObj B (prodObj B.path A)
local notation "W" => reducedCarrier μ Cyl
local notation "P" => reducedCarrier μ B
local notation "Q" => reducedCarrier μ B.path
local notation "U" => reducedCarrier μ A

def cylinderPath : EquivHom Cyl B.path := pathHom (along (EquivHom.id B) f) (along_continuous (EquivHom.id B) f)

def cylinderEmbedding : EquivHom Cyl Amb :=
  prodLift B (prodObj B.path A) (quotient f) (prodLift B.path A (cylinderPath f) (project f))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem cylinderEmbedding_injective : Function.Injective (cylinderEmbedding f).toHom := by
  intro a b h
  apply ext_pb (EquivHom.id B) f
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.2) h
  · intro t
    exact congrArg (fun x : (Amb).alg.carrier => x.2.1 t) h

def cylinderReducedCoordinate (x : W) : P × Q × U :=
  (reducedCrossed μ (quotient f) x,reducedCrossed μ (cylinderPath f) x,reducedCrossed μ (project f) x)

private theorem reducedCrossed_apply_comp {X Y Z : Obj.{u} ℂ G}
    (g : EquivHom X Y) (h : EquivHom Y Z) (x : reducedCarrier μ X) :
    reducedCrossed μ (g.comp h) x = reducedCrossed μ h (reducedCrossed μ g x) :=
  DFunLike.congr_fun (reducedCrossed_comp μ g h) x

theorem cylinderReducedCoordinate_as_composite (x : W) :
    cylinderReducedCoordinate μ f x =
      let p := reducedProductCoordinates μ B (prodObj B.path A) (reducedCrossed μ (cylinderEmbedding f) x)
      (p.1,reducedProductCoordinates μ B.path A p.2) := by
  let g := cylinderEmbedding f
  let a := prodFst B (prodObj B.path A)
  let b := prodSnd B (prodObj B.path A)
  let c := prodFst B.path A
  let d := prodSnd B.path A
  have h₁ := reducedCrossed_apply_comp μ g a x
  have h₂ := (reducedCrossed_apply_comp μ g (b.comp c) x).trans
    (reducedCrossed_apply_comp μ b c (reducedCrossed μ g x))
  have h₃ := (reducedCrossed_apply_comp μ g (b.comp d) x).trans
    (reducedCrossed_apply_comp μ b d (reducedCrossed μ g x))
  have h := congrArg₂ Prod.mk h₂ h₃
  have e := congrArg₂ Prod.mk h₁ h
  exact e

theorem cylinderReducedCoordinate_isClosedEmbedding : IsClosedEmbedding (cylinderReducedCoordinate μ f) := by
  let E := reducedProductCoordinates μ B (prodObj B.path A)
  let F := reducedProductCoordinates μ B.path A
  let i := reducedCrossed μ (cylinderEmbedding f)
  let : (Cyl).alg.action.StronglyContinuous := (Cyl).continuous
  let : (Amb).alg.action.StronglyContinuous := (Amb).continuous
  let : (Cyl).alg.action.PreservesStar := (Cyl).admissible.1
  let : (Amb).alg.action.PreservesStar := (Amb).admissible.1
  have hh := norm_universalReducedHaarMap_of_injective (α := (Cyl).alg.action) (β := (Amb).alg.action)
    μ (cylinderEmbedding f).toHom (cylinderEmbedding f).equivariant (cylinderEmbedding_injective f)
  have hhi := AddMonoidHomClass.isometry_of_norm
    (universalReducedHaarMap (α := (Cyl).alg.action) (β := (Amb).alg.action) μ
      (cylinderEmbedding f).toHom (cylinderEmbedding f).equivariant) hh
  have hi : Isometry i := by
    exact hhi
  let e : reducedCarrier μ Amb ≃ₜ P × reducedCarrier μ (prodObj B.path A) :=
    { toFun := E
      invFun := reducedProductInsert μ B (prodObj B.path A)
      left_inv := reducedProduct_leftInverse μ B (prodObj B.path A)
      right_inv := reducedProduct_rightInverse μ B (prodObj B.path A)
      continuous_toFun := continuous_reducedProductCoordinates μ B (prodObj B.path A)
      continuous_invFun := continuous_reducedProductInsert μ B (prodObj B.path A) }
  let r : reducedCarrier μ (prodObj B.path A) ≃ₜ Q × U :=
    { toFun := F
      invFun := reducedProductInsert μ B.path A
      left_inv := reducedProduct_leftInverse μ B.path A
      right_inv := reducedProduct_rightInverse μ B.path A
      continuous_toFun := continuous_reducedProductCoordinates μ B.path A
      continuous_invFun := continuous_reducedProductInsert μ B.path A }
  have he : cylinderReducedCoordinate μ f = ((Homeomorph.refl P).prodCongr r ∘ e) ∘ i :=
    funext (cylinderReducedCoordinate_as_composite μ f)
  rw [he]
  exact ((Homeomorph.refl P).prodCongr r).isClosedEmbedding.comp (e.isClosedEmbedding.comp hi.isClosedEmbedding)

end Bost.Criterion.Haar
