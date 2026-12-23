module

public import Bost.Criterion.Haar.GreenModelHom
public import Bost.Criterion.Haar.ReducedFunctorBase

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.BanachAlgebraObject.kFunctor

open MeasureTheory MeasureTheory.Measure Set Function

namespace Bost.Criterion.Haar.Green

open LocallyCompact Lafforgue.Dirac Analytic KK Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]

variable {E : Type u} [NonUnitalCStarAlgebra E] (α : IsometricAction ℂ G E) [α.PreservesStar]
  [α.StronglyContinuous]

abbrev universalSubalgebra : NonUnitalStarSubalgebra ℂ
    (Lp (faithfulCoefficientHilbert E).Carrier 2 μ →L[ℂ]
      Lp (faithfulCoefficientHilbert E).Carrier 2 μ) :=
  UniversalReducedHaarCrossedProduct α μ

theorem isClosed_universalSubalgebra : IsClosed (universalSubalgebra μ α : Set
    (Lp (faithfulCoefficientHilbert E).Carrier 2 μ →L[ℂ]
      Lp (faithfulCoefficientHilbert E).Carrier 2 μ)) :=
  isClosed_closure

abbrev UniversalSub : Type (max u v) :=
  ClosedSub (universalSubalgebra μ α) (isClosed_universalSubalgebra μ α)

def universalComparisonSub : HaarCrossedProduct α μ →⋆ₙₐ[ℂ] UniversalSub μ α where
  toFun x := ClosedSub.mk (universalRegularHaarComparison α μ x).val
    (universalRegularHaarComparison α μ x).property
  map_smul' r x := ClosedSub.ext
    (congrArg Subtype.val (map_smul (universalRegularHaarComparison α μ) r x))
  map_zero' := ClosedSub.ext (congrArg Subtype.val (map_zero (universalRegularHaarComparison α μ)))
  map_add' x y := ClosedSub.ext
    (congrArg Subtype.val (map_add (universalRegularHaarComparison α μ) x y))
  map_mul' x y := ClosedSub.ext
    (congrArg Subtype.val (map_mul (universalRegularHaarComparison α μ) x y))
  map_star' x := ClosedSub.ext
    (congrArg Subtype.val (map_star (universalRegularHaarComparison α μ) x))

theorem denseRange_universalComparisonSub : DenseRange (universalComparisonSub μ α) := by
  intro x
  rw [ClosedSub.isInducing_val.closure_eq_preimage_closure_image]
  have h : ClosedSub.val '' range (universalComparisonSub μ α) =
      range ((haarRegularCovariant α μ (faithfulCoefficientRepresentation E).toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le (faithfulCoefficientRepresentation E))).integratedHaarAlgHom
          μ) := by
    rw [← range_comp]
    rfl
  change x.val ∈ closure (ClosedSub.val '' range (universalComparisonSub μ α))
  rw [h]
  exact x.mem

theorem universalComparisonSub_mem_closure (x : UniversalSub μ α) :
    x.val ∈ closure (range fun a => (universalComparisonSub μ α a).val) :=
  x.mem

def universalSubHom : UniversalReducedHaarCrossedProduct α μ →⋆ₙₐ[ℂ] UniversalSub μ α where
  toFun x := ClosedSub.mk x.val x.property
  map_smul' _ _ := ClosedSub.ext rfl
  map_zero' := ClosedSub.ext rfl
  map_add' _ _ := ClosedSub.ext rfl
  map_mul' _ _ := ClosedSub.ext rfl
  map_star' _ := ClosedSub.ext rfl

theorem universalSubHom_bijective : Bijective (universalSubHom μ α) :=
  ⟨fun _ _ h => Subtype.ext (congrArg ClosedSub.val h),
    fun y => ⟨⟨y.val, y.mem⟩, ClosedSub.ext rfl⟩⟩

theorem universalSubHom_comparison (f : HaarCrossedProduct α μ) :
    universalSubHom μ α (universalRegularHaarComparison α μ f) = universalComparisonSub μ α f :=
  ClosedSub.ext rfl

end Bost.Criterion.Haar.Green
