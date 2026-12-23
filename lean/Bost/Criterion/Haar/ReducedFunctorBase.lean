module

public import Bost.Criterion.Haar.Functor
public import Bost.KK.Induction
public import Bost.LocallyCompact.HaarReducedFunctorLaws

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic Statement LocallyCompact KK

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y Z : Obj.{u} ℂ G}

local instance reducedCoeffOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance reducedCoeffStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

abbrev reducedCarrier (X : Obj.{u} ℂ G) := ↥(UniversalReducedHaarCrossedProduct X.alg.action μ)

local instance reducedCarrierCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

local instance reducedCarrierRing (X : Obj.{u} ℂ G) : NonUnitalNormedRing (reducedCarrier μ X) :=
  (reducedCarrierCStar (μ := μ) (X := X)).toNonUnitalNormedRing

local instance reducedCarrierModule (X : Obj.{u} ℂ G) : NormedSpace ℂ (reducedCarrier μ X) :=
  (reducedCarrierCStar (μ := μ) (X := X)).toNormedSpace

local instance reducedCarrierAdd (X : Obj.{u} ℂ G) : AddCommMonoid (reducedCarrier μ X) :=
  (reducedCarrierRing (μ := μ) (X := X)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

def reducedCrossed (f : EquivHom X Y) : reducedCarrier μ X →ₙₐ[ℂ] reducedCarrier μ Y := by
  have h := (universalReducedHaarMap μ f.toHom f.equivariant).toNonUnitalAlgHom
  exact h

theorem continuous_reducedCrossed (f : EquivHom X Y) : Continuous (reducedCrossed μ f) :=
  continuous_universalReducedHaarMap μ f.toHom f.equivariant

theorem reducedCrossed_id (X : Obj.{u} ℂ G) : reducedCrossed μ (EquivHom.id X) = NonUnitalAlgHom.id ℂ _ :=
  congrArg NonUnitalStarAlgHom.toNonUnitalAlgHom (universalReducedHaarMap_id (α := X.alg.action) μ)

theorem reducedCrossed_comp (f : EquivHom X Y) (g : EquivHom Y Z) :
    reducedCrossed μ (f.comp g) = (reducedCrossed μ g).comp (reducedCrossed μ f) :=
  congrArg NonUnitalStarAlgHom.toNonUnitalAlgHom (universalReducedHaarMap_comp μ f.toHom g.toHom f.equivariant g.equivariant)

def reducedAlgebra (X : Obj.{u} ℂ G) : BanachAlgebraObject.{max u v} ℂ where
  A := reducedCarrier μ X

def reducedAlgebraMap (f : EquivHom X Y) : reducedAlgebra μ X ⟶ reducedAlgebra μ Y :=
  ⟨reducedCrossed μ f,continuous_reducedCrossed μ f⟩

def reducedCrossedFunctor : StarObj.{u} ℂ G ⥤ BanachAlgebraObject.{max u v} ℂ where
  obj X := reducedAlgebra μ X
  map f := reducedAlgebraMap μ f
  map_id X := BanachAlgebraObject.Hom.ext (reducedCrossed_id μ X)
  map_comp f g := BanachAlgebraObject.Hom.ext (reducedCrossed_comp μ f g)

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def reducedFunctor (j : ℤ) : StarObj.{u} ℂ G ⥤ AddCommGrpCat.{max u v} :=
  reducedCrossedFunctor μ ⋙ BanachAlgebraObject.kFunctor j

end Bost.Criterion.Haar
