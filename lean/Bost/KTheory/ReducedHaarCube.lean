module

public import Bost.KTheory.OneCubeSections
public import Bost.KTheory.HaarCubeComparison
public import Bost.KK.SuspensionAlgebra
public import Bost.LocallyCompact.HaarReducedSuspension
public import Bost.LocallyCompact.HaarReducedIso

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped Classical unitInterval ZeroAtInfty Bost.LocallyCompact.HaarCrossedProduct

namespace Bost.KTheory

open Analytic LocallyCompact LocallyCompact.HaarCrossedProduct LocallyCompact.CellBoundary Statement

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

set_option Elab.async false

local notation "V" => suspensionSectionType (𝕜 := ℂ) (A := A)
local notation "SuspAct" => HaarCrossedProduct.suspensionAction α
local notation "τ" => Statement.suspensionAction α 1

def oneCubeStar : Susp 1 A →⋆ₙₐ[ℂ] V where
  toNonUnitalAlgHom := oneCubeSections
  map_star' a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change (oneCubeSections (star a)).val t = star ((oneCubeSections a).val t)
    rw [oneCubeSections_apply,oneCubeSections_apply]
    change extendZeroC0 (isOpen_openCube 1) (star a) (fun _ => t) =
      star (extendZeroC0 (isOpen_openCube 1) a (fun _ => t))
    by_cases ht : (fun _ : Fin 1 => t) ∈ openCube 1
    · rw [extendZeroC0_apply_of_mem _ _ _ ht,extendZeroC0_apply_of_mem _ _ _ ht]
      rfl
    · rw [extendZeroC0_apply_of_notMem _ _ _ ht,extendZeroC0_apply_of_notMem _ _ _ ht,star_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [α.PreservesStar] in
theorem oneCubeStar_equivariant (g : G) (a : Susp 1 A) :
    oneCubeStar ((τ) g a) = (SuspAct) g (oneCubeStar a) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change (oneCubeSections ((τ) g a)).val t = α g ((oneCubeSections a).val t)
  rw [oneCubeSections_apply,oneCubeSections_apply]
  change extendZeroC0 (isOpen_openCube 1) ((τ) g a) (fun _ => t) =
    α g (extendZeroC0 (isOpen_openCube 1) a (fun _ => t))
  by_cases ht : (fun _ : Fin 1 => t) ∈ openCube 1
  · rw [extendZeroC0_apply_of_mem _ _ _ ht,extendZeroC0_apply_of_mem _ _ _ ht]
    rfl
  · rw [extendZeroC0_apply_of_notMem _ _ _ ht,extendZeroC0_apply_of_notMem _ _ _ ht,map_zero]

local instance reducedCubeSourceOrder : PartialOrder (Susp 1 A) := CStarAlgebra.spectralOrder _
local instance reducedCubeSourceStarOrder : StarOrderedRing (Susp 1 A) := CStarAlgebra.spectralOrderedRing _

abbrev reducedCubeTarget := ↥(UniversalReducedHaarCrossedProduct α μ)
local notation "R" => reducedCubeTarget α μ
local instance reducedCubeTargetCStar : NonUnitalCStarAlgebra R := universalReducedHaarCStarAlgebra α μ
local notation "i" => oneCubeStar (A := A)
local notation "hi" => oneCubeStar_equivariant α
local notation "q" => universalRegularHaarComparison α μ
local notation "qS" => universalRegularHaarComparison (τ) μ
local notation "iᵣ" => universalReducedHaarMap μ (i) (hi)

def reducedHaarCubeComparison :
    ↥(UniversalReducedHaarCrossedProduct (τ) μ) →ₙₐ[ℂ] Susp 1 R :=
  oneCubeUncurrying.comp ((reducedHaarSuspension α μ).comp (iᵣ).toNonUnitalAlgHom)

theorem isometry_reducedHaarCubeComparison : Isometry (reducedHaarCubeComparison α μ) :=
  isometry_oneCubeUncurrying.comp ((isometry_reducedHaarSuspension α μ).comp
    (AddMonoidHomClass.isometry_of_norm (iᵣ)
      (norm_universalReducedHaarMap_of_injective μ (i) (hi) isometry_oneCubeSections.injective)))

theorem surjective_reducedHaarCubeComparison : Function.Surjective (reducedHaarCubeComparison α μ) := by
  have hS : Function.Surjective (iᵣ) :=
    surjective_universalReducedHaarMap_of_equiv μ (i) (hi)
      ⟨isometry_oneCubeSections.injective,surjective_oneCubeSections⟩
  have hU : Function.Surjective (oneCubeUncurrying (A := R)) :=
    fun z => ⟨oneCubeSections z,oneCubeUncurrying_sections z⟩
  exact hU.comp ((surjective_reducedHaarSuspension α μ).comp hS)

theorem reducedHaarCubeComparison_eval (x : HaarCrossedProduct (τ) μ) (t : I) :
    (oneCubeSections (reducedHaarCubeComparison α μ ((qS) x))).val t =
      (q) ((oneCubeSections (haarCubeComparison α μ 1 x)).val t) := by
  let y := mapCoefficients (α := τ) (β := SuspAct) (μ := μ) (i).toNonUnitalAlgHom
    isometry_oneCubeSections.continuous (hi) x
  have hj : (iᵣ) ((qS) x) = universalRegularHaarComparison (SuspAct) μ y :=
    universalReducedHaarMap_apply μ (i) (hi) x
  let c := reducedHaarSuspension α μ
  let w := suspensionSectionMap (𝕜 := ℂ) (D := HaarCrossedProduct α μ) (E := R) (q).toNonUnitalAlgHom (continuous_universalRegularHaarComparison α μ)
    (haarSuspensionComparison α μ y)
  have hC : oneCubeSections (reducedHaarCubeComparison α μ ((qS) x)) = w :=
    (oneCubeSections_uncurrying (c ((iᵣ) ((qS) x)))).trans
      ((congrArg c hj).trans (reducedHaarSuspension_apply α μ y))
  have hv := congrArg (fun z : ↥(suspensionSections (𝕜 := ℂ) (A := R)) => z.val t) hC
  have hW : w.val t = (q) ((haarSuspensionComparison α μ y).val t) := rfl
  have hR : (haarSuspensionComparison α μ y).val t = (oneCubeSections (haarCubeComparison α μ 1 x)).val t := by
    rw [oneCubeSections_apply]
    apply HaarCrossedProduct.ext
    have h₁ := evaluatePathAt_ae α μ (haarSuspensionInclusion α μ y) t
    have h₂ := haarSuspensionInclusion_ae α μ y
    have h₃ := coe_mapCoefficients (α := τ) (β := SuspAct) (μ := μ) (i).toNonUnitalAlgHom
      isometry_oneCubeSections.continuous (hi) x
    have h₄ := haarCubeComparison_eval α μ 1 (fun _ => t) x
    filter_upwards [h₁,h₂,h₃,h₄] with g h₁ h₂ h₃ h₄
    change evaluatePathAt α μ t (haarSuspensionInclusion α μ y) g =
      evaluateInterior (𝕜 := ℂ) (isOpen_openCube 1) (fun _ => t) (haarCubeComparison α μ 1 x) g
    rw [h₁,h₂,h₄]
    exact (congrArg (fun a : V => a.val t) h₃).trans (oneCubeSections_apply (x g) t)
  exact hv.trans (hW.trans (congrArg (q) hR))

abbrev reducedHaarCubeComparison_apply (x : HaarCrossedProduct (τ) μ) :=
  oneCubeSections_map_eq (A := HaarCrossedProduct α μ) (B := R)
    (q).toNonUnitalAlgHom (continuous_universalRegularHaarComparison α μ)
    (haarCubeComparison α μ 1 x) (reducedHaarCubeComparison α μ ((qS) x))
    (reducedHaarCubeComparison_eval α μ x)

end Bost.KTheory
