module

public import Bost.Criterion.Haar.RegularReducedProduct
public import Bost.Criterion.Haar.Cylinder
public import Bost.Criterion.Haar.RealReducedPath

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Topology
open scoped unitInterval CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK KK.Factorization MeyerNest.KKCone MeyerNest.Loop Statement LocallyCompact

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {A B : Obj.{u} ℝ G} (f : EquivHom A B)

local notation "Cyl" => cylinderObj f
local notation "Amb" => prodObj B (prodObj B.path A)
local notation "W" => Reduced μ (Obj.alg Cyl)
local notation "P" => Reduced μ (Obj.alg B)
local notation "Q" => Reduced μ B.path.alg
local notation "U" => Reduced μ (Obj.alg A)

def realCylinderPath : EquivHom Cyl B.path := pathHom (along (EquivHom.id B) f) (along_continuous (EquivHom.id B) f)

def realCylinderEmbedding : EquivHom Cyl Amb :=
  prodLift B (prodObj B.path A) (quotient f) (prodLift B.path A (realCylinderPath f) (project f))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem realCylinderEmbedding_injective : Function.Injective (realCylinderEmbedding f).toHom := by
  intro a b h
  apply ext_pb (EquivHom.id B) f
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.2) h
  · intro t
    exact congrArg (fun x : (Amb).alg.carrier => x.2.1 t) h

def realCylinderReducedCoordinate (x : W) : P × Q × U :=
  (regularReducedCrossed μ (quotient f) x,regularReducedCrossed μ (realCylinderPath f) x,regularReducedCrossed μ (project f) x)

theorem realCylinderReducedCoordinate_as_composite (x : W) :
    realCylinderReducedCoordinate μ f x =
      let p := regularReducedProductCoordinates μ B (prodObj B.path A) (regularReducedCrossed μ (realCylinderEmbedding f) x)
      (p.1,regularReducedProductCoordinates μ B.path A p.2) := by
  apply Prod.ext
  · exact DFunLike.congr_fun (regularReducedCrossed_comp μ (realCylinderEmbedding f) (prodFst B (prodObj B.path A))) x
  · apply Prod.ext
    · exact DFunLike.congr_fun ((regularReducedCrossed_comp μ (realCylinderEmbedding f)
        ((prodSnd B (prodObj B.path A)).comp (prodFst B.path A))).trans
        (congrArg (fun h => h.comp (regularReducedCrossed μ (realCylinderEmbedding f)))
          (regularReducedCrossed_comp μ (prodSnd B (prodObj B.path A)) (prodFst B.path A)))) x
    · exact DFunLike.congr_fun ((regularReducedCrossed_comp μ (realCylinderEmbedding f)
        ((prodSnd B (prodObj B.path A)).comp (prodSnd B.path A))).trans
        (congrArg (fun h => h.comp (regularReducedCrossed μ (realCylinderEmbedding f)))
          (regularReducedCrossed_comp μ (prodSnd B (prodObj B.path A)) (prodSnd B.path A)))) x

theorem realCylinderReducedCoordinate_isClosedEmbedding : IsClosedEmbedding (realCylinderReducedCoordinate μ f) := by
  let E := regularReducedProductCoordinates μ B (prodObj B.path A)
  let F := regularReducedProductCoordinates μ B.path A
  let i := regularReducedCrossed μ (realCylinderEmbedding f)
  have hi : Isometry i :=
    isometry_regularReducedCrossed μ (realCylinderEmbedding f) (realCylinderEmbedding_injective f)
  let : (Amb).alg.action.StronglyContinuous := (Amb).continuous
  let : (Amb).alg.action.PreservesStar := (Amb).admissible.1
  let : (prodObj B.path A).alg.action.StronglyContinuous := (prodObj B.path A).continuous
  let : (prodObj B.path A).alg.action.PreservesStar := (prodObj B.path A).admissible.1
  let e : Reduced μ (Amb).alg ≃ₜ P × Reduced μ (prodObj B.path A).alg :=
    { toFun := E
      invFun := regularReducedProductInsert μ B (prodObj B.path A)
      left_inv := regularReducedProduct_leftInverse μ B (prodObj B.path A)
      right_inv := regularReducedProduct_rightInverse μ B (prodObj B.path A)
      continuous_toFun := continuous_regularReducedProductCoordinates μ B (prodObj B.path A)
      continuous_invFun := continuous_regularReducedProductInsert μ B (prodObj B.path A) }
  let r : Reduced μ (prodObj B.path A).alg ≃ₜ Q × U :=
    { toFun := F
      invFun := regularReducedProductInsert μ B.path A
      left_inv := regularReducedProduct_leftInverse μ B.path A
      right_inv := regularReducedProduct_rightInverse μ B.path A
      continuous_toFun := continuous_regularReducedProductCoordinates μ B.path A
      continuous_invFun := continuous_regularReducedProductInsert μ B.path A }
  have he : realCylinderReducedCoordinate μ f = ((Homeomorph.refl P).prodCongr r ∘ e) ∘ i :=
    funext (realCylinderReducedCoordinate_as_composite μ f)
  rw [he]
  exact ((Homeomorph.refl P).prodCongr r).isClosedEmbedding.comp (e.isClosedEmbedding.comp hi.isClosedEmbedding)

end Bost.Criterion.Haar
