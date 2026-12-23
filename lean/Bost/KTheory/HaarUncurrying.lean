module

public import Bost.KTheory.Uncurrying
public import Bost.KTheory.HaarCubeSuspension

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open scoped Classical unitInterval ZeroAtInfty
open MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement
open Bost.LocallyCompact Bost.LocallyCompact.CellBoundary

namespace Bost.KTheory

section Generic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {X Y : Type*} [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X]
  [SMulCommClass 𝕜 X X] [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y]
  [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y]
  (j : ℤ) (f : X →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)),Y)) (hf : Continuous f)

theorem evaluationKMap_bijective
    (h : Function.Bijective (nonUnitalKComparisonMap f hf 0)) :
    Function.Bijective (evaluationKMap j f hf) :=
  (degreeSuspensionK (𝕜 := 𝕜) (A := Y) j).bijective.comp h

theorem evaluationKMap_bijective_of_equal
    (g : X →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)),Y)) (hg : Continuous g)
    (he : f = g) (h : Function.Bijective (nonUnitalKComparisonMap g hg 0)) :
    Function.Bijective (evaluationKMap j f hf) :=
  evaluationKMap_bijective j f hf ((nonUnitalKComparisonMap_congr 0 he hf hg).symm ▸ h)

end Generic

universe u v

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
  (j : ℤ) [(A.susp (degreeDim 𝕜 j)).action.StronglyContinuous]

local notation "dim" => degreeDim 𝕜 j
local notation "IdA" => NonUnitalStarAlgHom.id 𝕜 A.carrier
local notation "comparison" => crossedUncurrying μ (A := A) (C := A) IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j)

omit [NeZero (BottData.c 𝕜)] [NeZero (BottData.d 𝕜)] in
theorem crossedUncurrying_id_eq :
    comparison = haarCubeComparison A.action μ dim := by
  apply NonUnitalAlgHom.ext
  intro x
  apply cube_evaluate_injective (𝕜 := 𝕜) dim
  intro t
  change evaluateInterior (𝕜 := 𝕜) (isOpen_cubeInterior (Fin dim)) t (comparison x) =
    evaluateInterior (𝕜 := 𝕜) (isOpen_openCube dim) t (haarCubeComparison A.action μ dim x)
  have hv := crossedUncurrying_eval μ (A := A) (C := A) IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j) t x
  have he := haarCubeComparison_eval A.action μ dim t x
  have h₀ := HaarCrossedProduct.coe_mapCoefficients (α := (A.susp dim).action) (β := A.action) (μ := μ)
    (((IdA).comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom)
    (continuous_evalComp IdA (fun _ => le_rfl) t) (evalComp_equivariant IdA (fun _ _ => rfl) t) x
  have h := hv.trans (HaarCrossedProduct.ext (h₀.trans he.symm))
  exact h

theorem uncurryingKMap_bijective :
    Function.Bijective (uncurryingKMap μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j)) := by
  have h := evaluationKMap_bijective_of_equal j comparison
    (continuous_crossedUncurrying μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j))
    (haarCubeComparison A.action μ dim) (continuous_haarCubeComparison A.action μ dim)
    (crossedUncurrying_id_eq μ A j)
  have hb := haarCubeK_bijective A.action μ dim 0
  exact h hb

end Bost.KTheory
