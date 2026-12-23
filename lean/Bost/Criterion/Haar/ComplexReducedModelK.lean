module

public import Bost.Criterion.Haar.ComplexReducedModel
public import Bost.LocallyCompact.UniversalReducedComparisonIff

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic KK LocallyCompact Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

section CStar

variable {A : Type u} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A)
  [α.StronglyContinuous] [α.PreservesStar]

local notation "D" => GAlgebra.ofCStar A α
local notation "P" => toReduced μ D
local notation "Q" => universalRegularHaarComparison α μ
local notation "L" => HaarCrossedProduct α μ
local notation "U" => (UniversalReducedHaarCrossedProduct α μ)
local notation "R" => Reduced μ D

attribute [local instance] complexModelOrder complexModelStarOrder complexModelActionStrong
  complexModelActionStar complexModelUniversalCStar complexModelUniversalRing
  complexModelUniversalModule complexModelUniversalAdd

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

private theorem kComparison_codomain_bijective {X Y Z : Type*}
    [NonUnitalNormedRing X] [NormedSpace ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X]
    [NonUnitalNormedRing Y] [NormedSpace ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y]
    [NonUnitalNormedRing Z] [NormedSpace ℂ Z] [IsScalarTower ℂ Z Z] [SMulCommClass ℂ Z Z]
    (a : X →ₙₐ[ℂ] Y) (b : Y →ₙₐ[ℂ] Z) (c : X →ₙₐ[ℂ] Z)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (h : b.comp a = c)
    (j : ℤ) (hj : Function.Bijective (nonUnitalKComparisonMap b hb j)) :
    Function.Bijective (nonUnitalKComparisonMap a ha j) ↔
      Function.Bijective (nonUnitalKComparisonMap c hc j) := by
  have he := (nonUnitalKComparisonMap_comp j a b ha hb (hb.comp ha)).symm.trans
    (nonUnitalKComparisonMap_congr j h (hb.comp ha) hc)
  calc
    _ ↔ Function.Bijective ((nonUnitalKComparisonMap b hb j).comp (nonUnitalKComparisonMap a ha j)) :=
      (Function.Bijective.of_comp_iff' hj _).symm
    _ ↔ _ := by rw [he]

theorem cstarReducedModelK_bijective_iff (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK α μ j) ↔
      Function.Bijective (nonUnitalKComparisonMap (P).toNonUnitalAlgHom (continuous_toReduced μ D) j) := by
  let e := complexReducedModel μ α
  let f := isometricStarForward e
  have he : f.comp (Q).toNonUnitalAlgHom = (P).toNonUnitalAlgHom :=
    NonUnitalAlgHom.ext (complexReducedModel_apply μ α)
  have hb := isometricStarForward_K_bijective e j
  have h := kComparison_codomain_bijective (X := L) (Y := U) (Z := R) (Q).toNonUnitalAlgHom f
    (P).toNonUnitalAlgHom (continuous_universalRegularHaarComparison α μ)
    (continuous_isometricStarForward e) (continuous_toReduced μ D)
  exact (universalRegularHaarComparisonK_bijective_iff α μ j).trans (h he j hb)

end CStar

variable [BottData ℂ] [NeZero (BottData.d ℂ)]

def complexReducedComparisonK (X : Obj.{u} ℂ G) (j : ℤ) :=
  nonUnitalKComparisonMap (toReduced μ X.alg).toNonUnitalAlgHom (continuous_toReduced μ X.alg) j

end Bost.Criterion.Haar
