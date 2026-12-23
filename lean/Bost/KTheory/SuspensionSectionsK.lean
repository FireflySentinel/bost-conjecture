module

public import Bost.KTheory.CubeCurrying
public import Bost.KTheory.SuspensionNaturality
public import Bost.LocallyCompact.HaarSuspensionK

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped Classical unitInterval ZeroAtInfty Topology Bost.LocallyCompact.HaarCrossedProduct
open Set Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.LocallyCompact.CellBoundary

namespace Bost.KTheory
open HaarCrossedProduct (mapCoefficients coe_mapCoefficients continuous_mapCoefficients
  mapCoefficients_comp mapCoefficients_congr mapCoefficients_id suspensionSectionType
  haarSuspensionComparison continuous_haarSuspensionComparison haarSuspensionK_bijective)


section SectionK

variable {𝕜 : Type} [RCLike 𝕜]
  {A D : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  (f : A →ₙₐ[𝕜] D) (hf : Continuous f)

local notation "EndSections" A => suspensionSectionType (𝕜 := 𝕜) (A := A)

def suspendOne : C₀(cubeInterior (Fin 1),A) →ₙₐ[𝕜] EndSections A :=
  (suspensionSectionMap cubeZeroEval cubeZeroEval_isometry.continuous).comp (cubeCurryingHom 0)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem suspendOne_evaluate (a : C₀(cubeInterior (Fin 1),A)) (t : I) :
    (suspendOne (𝕜 := 𝕜) a).val t =
      evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 1) (fun _ => t) a := by
  let a' : Susp 1 A := a
  let e := (cubeCurrying (𝕜 := 𝕜) 0 a').val t
  change cubeZeroEval (𝕜 := 𝕜) e = _
  have he : Fin.cons (α := fun _ => I) t zeroCubePoint.val = (fun _ => t) := by
    funext i
    exact Fin.cases rfl (fun z => Fin.elim0 z) i
  exact (cubeZeroEval_evaluate (𝕜 := 𝕜) e zeroCubePoint.val).symm.trans
    ((cubeCurrying_evaluate (𝕜 := 𝕜) 0 a' t zeroCubePoint.val).trans
      (congrArg (fun x => evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 1) x a') he))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem suspensionSectionMap_isometry (h : Isometry f) : Isometry (suspensionSectionMap f hf) := by
  have hn (a : A) : ‖f a‖ = ‖a‖ := by simpa only [dist_zero_right,map_zero] using h.dist_eq a 0
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  apply le_antisymm
  · simpa only [one_mul] using suspensionSectionMap_norm_le f hf 1 zero_le_one
      (fun a => by rw [one_mul,hn]) a
  · apply (ContinuousMap.norm_le _ (norm_nonneg (suspensionSectionMap f hf a))).mpr
    intro t
    have ht := (suspensionSectionMap f hf a).val.norm_coe_le_norm t
    change ‖f (a.val t)‖ ≤ _ at ht
    change ‖a.val t‖ ≤ ‖(suspensionSectionMap f hf a).val‖
    exact (hn (a.val t)).symm ▸ ht

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem suspensionSectionMap_surjective (h : Isometry f) (hs : Function.Surjective f) :
    Function.Surjective (suspensionSectionMap f hf) := by
  intro a
  let e := comparisonHomeomorph f h.isEmbedding hs
  let z : C(I,A) := ⟨fun t => e.symm (a.val t), e.symm.continuous.comp a.val.continuous⟩
  have hz : ∀ t, f (z t) = a.val t := fun t => e.apply_symm_apply (a.val t)
  refine ⟨⟨z,⟨h.injective ((hz 0).trans (a.property.1.trans (map_zero f).symm)),
    h.injective ((hz 1).trans (a.property.2.trans (map_zero f).symm))⟩⟩,?_⟩
  exact Subtype.ext (ContinuousMap.ext hz)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem suspendOne_isometry : Isometry (suspendOne (𝕜 := 𝕜) (A := A)) :=
  (suspensionSectionMap_isometry _ (cubeZeroEval_isometry (𝕜 := 𝕜) (A := A)).continuous
    (cubeZeroEval_isometry (𝕜 := 𝕜) (A := A))).comp
    (cubeCurryingHom_isometry 0)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem suspendOne_surjective : Function.Surjective (suspendOne (𝕜 := 𝕜) (A := A)) :=
  (suspensionSectionMap_surjective _ (cubeZeroEval_isometry (𝕜 := 𝕜) (A := A)).continuous
    (cubeZeroEval_isometry (𝕜 := 𝕜) (A := A))
    cubeZeroEval_surjective).comp (cubeCurryingHom_surjective 0)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower 𝕜 A A]
  [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem suspendOne_natural :
    (suspensionSectionMap f hf).comp (suspendOne (𝕜 := 𝕜) (A := A)) =
      (suspendOne (𝕜 := 𝕜) (A := D)).comp (suspensionMap f hf 1) := by
  apply NonUnitalAlgHom.ext
  intro a
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change f ((suspendOne a).val t) = (suspendOne (suspensionMap f hf 1 a)).val t
  exact (congrArg f (suspendOne_evaluate a t)).trans
    ((evaluateInterior_suspensionMap f hf 1 (fun _ => t) a).symm.trans
      (suspendOne_evaluate (suspensionMap f hf 1 a) t).symm)

private theorem bijective_of_square {X Y Z W : Type*} {a : X → Y} {b : Z → W}
    {s : X → Z} {g : Y → W} (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hs : Function.Bijective s) (he : ∀ x, g (a x) = b (s x)) : Function.Bijective g := by
  constructor
  · intro y y' h
    obtain ⟨x,rfl⟩ := ha.surjective y
    obtain ⟨x',rfl⟩ := ha.surjective y'
    exact congrArg a (hs.injective (hb.injective ((he x).symm.trans (h.trans (he x')))))
  · intro w
    obtain ⟨z,rfl⟩ := hb.surjective w
    obtain ⟨x,rfl⟩ := hs.surjective z
    exact ⟨a x,he x⟩

theorem suspensionSectionMap_K_bijective (j : ℤ)
    (h : Function.Bijective (nonUnitalKComparisonMap f hf (j + 1))) :
    Function.Bijective (nonUnitalKComparisonMap
      (suspensionSectionMap f hf) (continuous_suspensionSectionMap f hf) j) := by
  let a := suspendOne (𝕜 := 𝕜) (A := A)
  let b := suspendOne (𝕜 := 𝕜) (A := D)
  let ha := (suspendOne_isometry (𝕜 := 𝕜) (A := A)).isEmbedding
  let hb := (suspendOne_isometry (𝕜 := 𝕜) (A := D)).isEmbedding
  have hA := nonUnitalKComparisonMap_bijective a ha (suspendOne_surjective (𝕜 := 𝕜) (A := A)) ha.continuous j
  have hB := nonUnitalKComparisonMap_bijective b hb (suspendOne_surjective (𝕜 := 𝕜) (A := D)) hb.continuous j
  let g := suspensionSectionMap f hf
  let hg := continuous_suspensionSectionMap f hf
  let s := suspensionMap f hf 1
  let hs := continuous_suspensionMap f hf 1
  have he := nonUnitalKComparisonMap_natural j a b s g ha.continuous hb.continuous hs hg
    (suspendOne_natural f hf)
  have hS := suspensionMap_K_bijective f hf 1 j h
  exact bijective_of_square
    (a := nonUnitalKComparisonMap a ha.continuous j)
    (b := nonUnitalKComparisonMap b hb.continuous j)
    (s := nonUnitalKComparisonMap s hs j)
    (g := nonUnitalKComparisonMap g hg j)
    hA hB hS (fun x => DFunLike.congr_fun he x)

end SectionK


end Bost.KTheory
