module

public import Bost.MeyerNest.ClosedInductionFunctor
public import Bost.MeyerNest.ClosedInductionSum
public import Bost.KK.Coproduct.Universal
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public noncomputable section

open CategoryTheory Limits MeasureTheory MeasureTheory.Measure

namespace Bost.MeyerNest.ClosedInduction

open KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [hK : IsClosed (K : Set G)]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

theorem ind_preserves_coproduct {ι : Type} [Countable ι] (X : ι → Obj.{max u v} ℂ K) :
    PreservesColimit (Discrete.functor X) (indFunctor.{u,v} K μ) := by
  let F := indFunctor.{u,v} K μ
  let Y := fun i => (X i).ind K
  apply preservesColimit_of_preserves_colimit_cocone (Coproduct.isColimit X)
  apply (isColimitMapCoconeCofanMkEquiv F X (fun i => ofHom (Coproduct.ιHom X i))).symm.toFun
  let e := sumInducedIso K X
  have he (i : ι) : F.map (ofHom (Coproduct.ιHom X i)) ≫ e.hom =
      ofHom (Coproduct.ιHom Y i) := by
    rw [indFunctor_ofHom]
    change ofHom (indHom K (Coproduct.ιHom X i)) ≫ ofHom (sumInducedHom K X) = _
    rw [← ofHom_comp, sumInducedι]
  let W : Cofan Y := Cofan.mk ((Coproduct.obj X).ind K)
    (fun i => F.map (ofHom (Coproduct.ιHom X i)))
  have e' : W ≅ Coproduct.cofan Y := Cofan.ext e he
  exact IsColimit.ofIsoColimit (Coproduct.isColimit Y) e'.symm

theorem ind_preserves_coproducts (ι : Type) [Countable ι] :
    PreservesColimitsOfShape (Discrete ι) (indFunctor.{u,v} K μ) :=
  by
    have : ∀ X : ι → Obj.{max u v} ℂ K,
      PreservesColimit (Discrete.functor X) (indFunctor.{u,v} K μ) :=
      fun X => ind_preserves_coproduct K μ X
    exact preservesColimitsOfShape_of_discrete _

instance indFunctor_additive : (indFunctor.{u,v} K μ).Additive := by
  let : PreservesColimitsOfShape (Discrete WalkingPair) (indFunctor.{u,v} K μ) :=
    ind_preserves_coproducts K μ WalkingPair
  let : HasBinaryBiproducts (Obj.{max u v} ℂ K) := HasBinaryBiproducts.of_hasBinaryCoproducts
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (indFunctor.{u,v} K μ)
  exact Functor.additive_of_preservesBinaryBiproducts _

end Bost.MeyerNest.ClosedInduction
