module

public import Bost.KTheory.HaarCubeComparison
public import Bost.KTheory.SuspensionNaturality
public import Bost.LocallyCompact.HaarSuspensionK

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open scoped Classical unitInterval ZeroAtInfty Topology Bost.LocallyCompact.HaarCrossedProduct
open Set Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.LocallyCompact.CellBoundary

namespace Bost.KTheory
open HaarCrossedProduct (mapCoefficients coe_mapCoefficients continuous_mapCoefficients
  mapCoefficients_comp mapCoefficients_congr mapCoefficients_id suspensionSections
  haarSuspensionComparison continuous_haarSuspensionComparison haarSuspensionK_bijective)


theorem bijective_of_addMonoidHom_eq {X Y : Type*} [AddZeroClass X] [AddZeroClass Y]
    {f g : X →+ Y} (he : f = g) (h : Function.Bijective g) : Function.Bijective f :=
  he.symm ▸ h

section Cubic

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [StarRing A] [CStarRing A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)
  [IsMulLeftInvariant μ] [SFinite μ]

local notation "Fiber" => HaarCrossedProduct α μ
local notation "Act" n:arg => Statement.suspensionAction α n
local notation "Haar" n:arg => HaarCrossedProduct (Act n) μ
local notation "SAct" n:arg => HaarCrossedProduct.suspensionAction (Act n)
local notation "HaarS" n:arg => HaarCrossedProduct (SAct n) μ

attribute [local instance] cubeActionStrong fiberNormedSpaceReal fiberScalarTowerReal
  fiberRealTower fiberRealComm

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def HasCubeKBijective (n : ℕ) (j : ℤ) : Prop :=
  Function.Bijective (haarCubeKComparison α μ n j)

def HasCubeStepKBijective (n : ℕ) (j : ℤ)
    (d : Haar n →ₙₐ[𝕜] Susp n Fiber) (hd : Continuous d) : Prop :=
  Function.Bijective (haarCubeStepKComparison α μ n j d hd)

omit [StarRing A] [CStarRing A] in
theorem haarCubeComparisonStep_K_bijective (n : ℕ) (j : ℤ)
    (d : Haar n →ₙₐ[𝕜] Susp n Fiber) (hd : Continuous d)
    (ih : Function.Bijective (nonUnitalKComparisonMap (𝕜 := 𝕜) (E := Haar n) («R» := Susp n Fiber) d hd (j+1))) :
    HasCubeStepKBijective α μ n j d hd := by
  let f := haarCubeCurry α μ n
  let g := haarSuspensionComparison (Act n) μ
  let h := suspensionSectionMap d hd
  let k := cubeUncurryingHom α μ n
  have hf : IsEmbedding f := (haarCubeCurry_isometry α μ n).isEmbedding
  have hg := continuous_haarSuspensionComparison (Act n) μ
  have hh := continuous_suspensionSectionMap d hd
  have hk : IsEmbedding k := (cubeUncurryingHom_isometry α μ n).isEmbedding
  have hF := haarCubeCurry_K_bijective α μ n j
  have hG := haarSuspensionK_bijective (Act n) μ j
  have hH := suspensionSectionMap_K_bijective d hd j ih
  have hK := cubeUncurryingHom_K_bijective α μ n j
  let X := Haar (n+1)
  let Y := HaarS n
  let Z := ↥(suspensionSections (𝕜 := 𝕜) (A := Haar n))
  let T := ↥(suspensionSections (𝕜 := 𝕜) (A := Susp n Fiber))
  let W := Susp (n+1) Fiber
  have hf' := hf.continuous
  have hk' := hk.continuous
  have hfg := hg.comp hf'
  have hfgh := hh.comp hfg
  have compFG := nonUnitalKComparisonMap_comp_bijective (𝕜 := 𝕜) (X := X) (Y := Y) (Z := Z) f g
  have compFGH := nonUnitalKComparisonMap_comp_bijective (𝕜 := 𝕜) (X := X) (Y := Z) (Z := T) (g.comp f) h
  have compFGHK := nonUnitalKComparisonMap_comp_bijective (𝕜 := 𝕜) (X := X) (Y := T) (Z := W) (h.comp (g.comp f)) k
  exact compFGHK hfgh hk' j (compFGH hfg hh j (compFG hf' hg j hF hG) hH) hK

omit [StarRing A] [CStarRing A] in
theorem haarCubeK_bijective_succ (n : ℕ) (j : ℤ)
    (ih : HasCubeKBijective α μ n (j+1)) :
    HasCubeKBijective α μ (n+1) j := by
  have hI : Function.Bijective (nonUnitalKComparisonMap (haarCubeComparison α μ n)
      (continuous_haarCubeComparison α μ n) (j+1)) := by
    exact ih
  have h := haarCubeComparisonStep_K_bijective α μ n j (haarCubeComparison α μ n)
    (continuous_haarCubeComparison α μ n) hI
  have he := nonUnitalKComparisonMap_congr j (haarCubeComparison_succ α μ n)
    (continuous_haarCubeComparison α μ (n+1))
      (continuous_haarCubeComparisonStep α μ n (haarCubeComparison α μ n)
        (continuous_haarCubeComparison α μ n))
  have hTransport := bijective_of_addMonoidHom_eq he
  exact hTransport h

omit [StarRing A] [CStarRing A] in
theorem haarCubeK_bijective (n : ℕ) (j : ℤ) :
    HasCubeKBijective α μ n j := by
  induction n generalizing j with
  | zero =>
    have h := haarCubeK_bijective_zero α μ j
    exact h
  | succ n ih =>
    have h := haarCubeK_bijective_succ α μ n j (ih (j + 1))

    exact h

end Cubic

end Bost.KTheory
