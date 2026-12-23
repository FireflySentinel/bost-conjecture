module

public import Bost.LocallyCompact.HaarReducedSuspensionDensity
public import Bost.LocallyCompact.HaarReducedSuspensionTypes
public import Bost.LocallyCompact.HaarReducedPathEquiv
public import Bost.Criterion.Haar.ReducedExactCore
public import Bost.LocallyCompact.UniversalReducedComparisonK

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped unitInterval Bost.LocallyCompact.HaarCrossedProduct

namespace Bost.LocallyCompact

open Analytic HaarCrossedProduct KTheory

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

set_option Elab.async false

local instance reducedSuspensionPathOrder : PartialOrder C(I,A) := CStarAlgebra.spectralOrder _
local instance reducedSuspensionPathStarOrder : StarOrderedRing C(I,A) := CStarAlgebra.spectralOrderedRing _

local notation "V" => suspensionSectionType (𝕜 := ℂ) (A := A)
local notation "SuspAct" => suspensionAction α
local notation "τ" => sectionAction (J := I) α

local notation "R" => Subtype fun x => x ∈ UniversalReducedHaarCrossedProduct α μ
local notation "S" => Subtype fun x => x ∈ UniversalReducedHaarCrossedProduct (SuspAct) μ
local notation "T" => Subtype fun x => x ∈ UniversalReducedHaarCrossedProduct (τ) μ

attribute [local instance] evaluationPathCStar evaluationFiberCStar
  evaluationPathNormedRing evaluationFiberNormedRing evaluationPathNormedSpace evaluationFiberNormedSpace
  evaluationPathSemiring evaluationFiberSemiring evaluationPathAction evaluationFiberAction
  pathEquivPathNormedAddCommGroup pathEquivFiberNormedAddCommGroup pathEquivFiberContinuousStar

local instance reducedSuspensionSourceCStar : NonUnitalCStarAlgebra S :=
  universalReducedHaarCStarAlgebra (SuspAct) μ

local instance reducedSuspensionSourceNormedRing : NonUnitalNormedRing S :=
  (reducedSuspensionSourceCStar (α := α) (μ := μ)).toNonUnitalNormedRing

local instance reducedSuspensionSourceAddGroup : NormedAddCommGroup S :=
  (reducedSuspensionSourceNormedRing (α := α) (μ := μ)).toNormedAddCommGroup

local instance reducedSuspensionSourceSemiring : NonUnitalNonAssocSemiring S :=
  (reducedSuspensionSourceNormedRing (α := α) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance reducedSuspensionSourceSMul : DistribMulAction ℂ S :=
  (reducedSuspensionSourceCStar (α := α) (μ := μ)).toNormedSpace.toModule.toDistribMulAction

local instance reducedSuspensionFiberRealNormedSpace : NormedSpace ℝ R := NormedSpace.restrictScalars ℝ ℂ R
local notation "Z" => suspensionSectionType (𝕜 := ℂ) (A := R)

local instance reducedSuspensionTargetNormedRing : NonUnitalNormedRing Z :=
  NonUnitalSubalgebra.nonUnitalNormedRing (suspensionSections (𝕜 := ℂ) (A := R))

local instance reducedSuspensionTargetSemiring : NonUnitalNonAssocSemiring Z :=
  (reducedSuspensionTargetNormedRing (α := α) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance reducedSuspensionTargetSMul : DistribMulAction ℂ Z :=
  (Submodule.module (suspensionSections (𝕜 := ℂ) (A := R)).toSubmodule).toDistribMulAction

local notation "i" => suspensionStarInclusion (A := A)
local notation "hi" => suspensionStarInclusion_equivariant α
local notation "j" => universalReducedHaarMap μ (i) (hi)
local notation "Φ" => reducedHaarPathEvaluation α μ
local notation "q" => universalRegularHaarComparison α μ
local notation "qS" => universalRegularHaarComparison (SuspAct) μ
local notation "qT" => universalRegularHaarComparison (τ) μ

theorem reducedSuspension_path_dense_apply (a : HaarCrossedProduct (SuspAct) μ) (t : I) :
    (Φ) ((j) ((qS) a)) t = (q) ((haarSuspensionComparison α μ a).val t) := by
  have h₁ : (j) ((qS) a) = (qT) (haarSuspensionInclusion α μ a) :=
    universalReducedHaarMap_apply μ (i) (hi) a
  let b := haarSuspensionInclusion α μ a
  let e := sectionEvaluationStarHom (𝕜 := ℂ) (B := A) t
  have he := sectionEvaluationStarHom_equivariant α t
  calc
    _ = (Φ) ((qT) b) t := congrArg (fun z : T => (Φ) z t) h₁
    _ = universalReducedHaarMap μ e he ((qT) b) :=
      reducedHaarPathEvaluation_apply α μ t ((qT) b)
    _ = (q) (haarEvaluationAt α μ t b) := universalReducedHaarMap_apply μ e he b
    _ = _ := by
      apply congrArg (q)
      apply HaarCrossedProduct.ext
      have hE := coe_mapCoefficients (μ := μ) e.toNonUnitalAlgHom
        (ContinuousMap.evalCLM ℂ (M := A) t).continuous he b
      exact hE.trans (evaluatePathAt_ae α μ b t).symm

def reducedSuspensionPath : S →⋆ₙₐ[ℂ] C(I,R) :=
  NonUnitalStarAlgHom.comp (A := S) (B := T) (C := C(I,R)) (Φ) (j)

theorem continuous_reducedSuspensionPath : Continuous (reducedSuspensionPath α μ) :=
  (continuous_reducedHaarPathEvaluation α μ).comp (continuous_universalReducedHaarMap μ (i) (hi))

theorem reducedSuspension_endpoints (x : S) :
    reducedSuspensionPath α μ x 0 = 0 ∧ reducedSuspensionPath α μ x 1 = 0 := by
  apply endpoints_zero_of_dense (qS) (denseRange_universalRegularHaarComparison (SuspAct) μ)
    (reducedSuspensionPath α μ) (continuous_reducedSuspensionPath α μ) _ x
  intro a
  have h₀ := (reducedSuspension_path_dense_apply α μ a 0).trans
    ((congrArg (q) (haarSuspensionComparison α μ a).property.1).trans (map_zero (q)))
  have h₁ := (reducedSuspension_path_dense_apply α μ a 1).trans
    ((congrArg (q) (haarSuspensionComparison α μ a).property.2).trans (map_zero (q)))
  exact ⟨h₀,h₁⟩

def reducedHaarSuspension : S →ₙₐ[ℂ] Z where
  toFun x := ⟨reducedSuspensionPath α μ x,reducedSuspension_endpoints α μ x⟩
  map_zero' := Subtype.ext (map_zero (reducedSuspensionPath α μ))
  map_add' x y := Subtype.ext (map_add (reducedSuspensionPath α μ) x y)
  map_mul' x y := Subtype.ext (map_mul (reducedSuspensionPath α μ) x y)
  map_smul' r x := Subtype.ext (map_smul (reducedSuspensionPath α μ) r x)

theorem reducedHaarSuspension_apply (a : HaarCrossedProduct (SuspAct) μ) :
    reducedHaarSuspension α μ ((qS) a) =
      suspensionSectionMap (q).toNonUnitalAlgHom (continuous_universalRegularHaarComparison α μ)
        (haarSuspensionComparison α μ a) :=
  Subtype.ext (ContinuousMap.ext (reducedSuspension_path_dense_apply α μ a))

theorem isometry_reducedHaarSuspension : Isometry (reducedHaarSuspension α μ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  change ‖(Φ) ((j) x)‖ = ‖x‖
  rw [norm_reducedHaarPathEvaluation]
  exact norm_universalReducedHaarMap_of_injective μ (i) (hi) Subtype.coe_injective x

theorem surjective_reducedHaarSuspension : Function.Surjective (reducedHaarSuspension α μ) := by
  let : CompleteSpace S := (reducedSuspensionSourceCStar (α := α) (μ := μ)).toCompleteSpace
  let M := suspensionSectionMap (q).toNonUnitalAlgHom (continuous_universalRegularHaarComparison α μ)
  have hd₁ : DenseRange M := denseRange_suspensionSectionMap (q).toNonUnitalAlgHom
    (continuous_universalRegularHaarComparison α μ) (denseRange_universalRegularHaarComparison α μ)
  have hd₂ : DenseRange (M ∘ haarSuspensionComparison α μ) :=
    hd₁.comp (denseRange_haarSuspensionComparison α μ)
      (continuous_suspensionSectionMap (q).toNonUnitalAlgHom (continuous_universalRegularHaarComparison α μ))
  have hd : DenseRange (reducedHaarSuspension α μ) :=
    hd₂.mono (by rintro _ ⟨x,rfl⟩; exact ⟨(qS) x,reducedHaarSuspension_apply α μ x⟩)
  intro y
  change y ∈ Set.range (reducedHaarSuspension α μ)
  rw [← (isometry_reducedHaarSuspension α μ).isClosedEmbedding.isClosed_range.closure_eq]
  exact hd y

end Bost.LocallyCompact
