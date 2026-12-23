module

public import Bost.LocallyCompact.HaarKHomotopy
public import Bost.LocallyCompact.HaarReducedHomotopy
public import Bost.LocallyCompact.HaarReducedKComparison

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

open Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

omit [BottData ℂ] [NeZero (BottData.d ℂ)] in
theorem continuous_reducedHaarFamilyAtHom (F : Set.Icc (0 : ℝ) 1 → A →⋆ₙₐ[ℂ] B)
    (hCov : ∀ t g a, F t (α g a) = β g (F t a)) (t : Set.Icc (0 : ℝ) 1) :
    Continuous (reducedHaarFamilyAt μ F hCov t).toNonUnitalAlgHom :=
  AddMonoidHomClass.continuous_of_bound (reducedHaarFamilyAt μ F hCov t).toNonUnitalAlgHom 1
    fun x => (norm_reducedHaarFamilyAt_le μ F hCov t x).trans_eq (one_mul _).symm

def reducedHaarKFamilyAt
    (F : Set.Icc (0 : ℝ) 1 → A →⋆ₙₐ[ℂ] B)
    (_hF : Continuous fun p : Set.Icc (0 : ℝ) 1 × A => F p.1 p.2)
    (hCov : ∀ t g a, F t (α g a) = β g (F t a)) (t : Set.Icc (0 : ℝ) 1) (j : ℤ) :=
  nonUnitalKComparisonMap (𝕜 := ℂ) (E := ↥(Aᵣ)) (R := ↥(Bᵣ))
    (reducedHaarFamilyAt μ F hCov t).toNonUnitalAlgHom
    (continuous_reducedHaarFamilyAtHom μ F hCov t) j

theorem nonUnitalK_map_eq_of_reducedHaarHomotopy
    (F : Set.Icc (0 : ℝ) 1 → A →⋆ₙₐ[ℂ] B)
    (hF : Continuous fun p : Set.Icc (0 : ℝ) 1 × A => F p.1 p.2)
    (hCov : ∀ t g a, F t (α g a) = β g (F t a)) (j : ℤ) :
    reducedHaarKFamilyAt (α := α) (β := β) μ F hF hCov 0 j =
      reducedHaarKFamilyAt (α := α) (β := β) μ F hF hCov 1 j := by
  have hf : Continuous fun p : Set.Icc (0 : ℝ) 1 × ↥(Aᵣ) =>
      (reducedHaarFamilyAt μ F hCov p.1).toNonUnitalAlgHom p.2 :=
    continuous_reducedHaarFamilyAt μ F hCov hF
  exact nonUnitalK_map_eq_of_algHomotopy
    (fun t => (reducedHaarFamilyAt μ F hCov t).toNonUnitalAlgHom) hf j

end Bost.LocallyCompact
