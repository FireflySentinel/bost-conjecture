module

public import Bost.LocallyCompact.HaarC0FiniteProduct
public import Bost.Analytic.NonUnitalKCoordinateSum

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open Set Filter MeasureTheory MeasureTheory.Measure Topology
open scoped Classical ENNReal DirectSum

namespace Bost.LocallyCompact


universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type v} {G : Type w} [Group G] {A : ι → Type u}
    [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)]
    [∀ i, CompleteSpace (A i)] (α : ∀ i, IsometricAction 𝕜 G (A i))
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [∀ i, (α i).StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "Coeffs" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

attribute [local instance] coefficientSumReal coefficientSumRealTower
  coefficientSumRealMulTower coefficientSumRealMulComm

local notation "Haar" => HaarCrossedProduct (c0CoefficientAction α) μ

open Bost.Analytic Bost.TopK

variable [∀ i, NormedSpace ℝ (A i)] [∀ i, IsScalarTower ℝ 𝕜 (A i)]
    [∀ i, IsScalarTower ℝ (A i) (A i)] [∀ i, SMulCommClass ℝ (A i) (A i)]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

local notation "KCoord" j:arg i:arg => NonUnitalK 𝕜 (I := HaarCrossedProduct (α i) μ) j
local notation "KHaar" j:arg => NonUnitalK 𝕜 (I := Haar) j

def haarC0KCoordinate (j : ℤ) (i : ι) : KHaar j →+ KCoord j i :=
  nonUnitalKComparisonMap (haarC0Eval α μ i) (continuous_haarC0Eval α μ i) j

def haarC0KInclude (j : ℤ) (i : ι) : KCoord j i →+ KHaar j :=
  nonUnitalKComparisonMap (haarC0Insert α μ i) (continuous_haarC0Insert α μ i) j

@[simp] theorem haarC0KCoordinate_include (j : ℤ) (i : ι) (x : KCoord j i) :
    haarC0KCoordinate α μ j i (haarC0KInclude α μ j i x) = x := by
  let f := haarC0Insert α μ i
  let g := haarC0Eval α μ i
  have hf := continuous_haarC0Insert α μ i
  have hg := continuous_haarC0Eval α μ i
  have h : g.comp f = NonUnitalAlgHom.id 𝕜 _ := NonUnitalAlgHom.ext (haarC0Eval_insert α μ i)
  have hh := DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_id).trans
      (nonUnitalKComparisonMap_id j continuous_id))) x
  exact hh

theorem haarC0KCoordinate_include_of_ne (j : ℤ) {i k : ι} (hki : k ≠ i) (x : KCoord j i) :
    haarC0KCoordinate α μ j k (haarC0KInclude α μ j i x) = 0 := by
  let f := haarC0Insert α μ i
  let g := haarC0Eval α μ k
  have hf := continuous_haarC0Insert α μ i
  have hg := continuous_haarC0Eval α μ k
  have h : g.comp f = 0 := NonUnitalAlgHom.ext (haarC0Eval_insert_of_ne α μ hki)
  have hh := DFunLike.congr_fun ((nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    ((nonUnitalKComparisonMap_congr j h (hg.comp hf) continuous_const).trans (nonUnitalKComparisonMap_zero j))) x
  exact hh

theorem exists_finite_haarC0KSupport (j : ℤ) (x : KHaar j) :
    ∃ s : Finset ι, ∀ i ∉ s, haarC0KCoordinate α μ j i x = 0 := by
  have hz (s : Finset ι) (i : ι) (hi : i ∉ s) (a : haarC0Stage α μ s) :=
    haarC0Eval_stage_eq_zero α μ hi a
  have hh := (haarC0KExhaustion α μ).coordinateSupport (haarC0Eval α μ) (continuous_haarC0Eval α μ)
  exact hh hz j x

def haarC0KCoordinates (j : ℤ) : KHaar j →+ ⨁ i, KCoord j i :=
  finitelySupportedCoordinates (haarC0KCoordinate α μ j) (exists_finite_haarC0KSupport α μ j)

@[simp] theorem haarC0KCoordinates_apply (j : ℤ) (x : KHaar j) (i : ι) :
    haarC0KCoordinates α μ j x i = haarC0KCoordinate α μ j i x := by
  have hh := finitelySupportedCoordinates_apply (haarC0KCoordinate α μ j) (exists_finite_haarC0KSupport α μ j) x i
  exact hh

def haarC0KSumInclusion (j : ℤ) : (⨁ i, KCoord j i) →+ KHaar j :=
  DirectSum.toAddMonoid (haarC0KInclude α μ j)

theorem haarC0KCoordinates_comp_sumInclusion (j : ℤ) :
    (haarC0KCoordinates α μ j).comp (haarC0KSumInclusion α μ j) = AddMonoidHom.id _ := by
  have hh := finitelySupportedCoordinates_comp_toAddMonoid (haarC0KCoordinate α μ j) (exists_finite_haarC0KSupport α μ j)
    (haarC0KInclude α μ j) (haarC0KCoordinate_include α μ j) (haarC0KCoordinate_include_of_ne α μ j)
  exact hh

variable [NeZero (BottData.c 𝕜)]

theorem haarC0KCoordinates_injective (j : ℤ) : Function.Injective (haarC0KCoordinates α μ j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : ∀ i, haarC0KCoordinate α μ j i x = 0 := fun i =>
    (haarC0KCoordinates_apply α μ j x i).symm.trans (congrArg (fun y : ⨁ i, KCoord j i => y i) hx)
  have he (s : Finset ι) (i : ↥s) (a : haarC0Stage α μ s) :
      haarC0StageToProduct α μ s a i = haarC0Eval α μ i.val ((haarC0KExhaustion α μ).embed s a) := rfl
  have hs (s : Finset ι) := (haarC0StageCoordinates_rightInverse α μ s).surjective
  have hh := (haarC0KExhaustion α μ).zeroOfCoordinates (haarC0Eval α μ) (continuous_haarC0Eval α μ)
    (haarC0StageToProduct α μ) (haarC0StageToProduct_isEmbedding α μ)
  have hc : NeZero (BottData.c 𝕜) := inferInstance
  have hComplete (i : ι) : CompleteSpace (HaarCrossedProduct (α i) μ) := inferInstance
  exact @hh hs he hc hComplete j x h

end Bost.LocallyCompact
