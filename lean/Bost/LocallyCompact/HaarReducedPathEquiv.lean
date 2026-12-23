module

public import Bost.Analytic.SectionDensity
public import Bost.LocallyCompact.HaarReducedPathIsometry

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology
open scoped unitInterval

open scoped Bost.LocallyCompact

namespace Bost.LocallyCompact

open Analytic

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B]
    (β : IsometricAction ℂ G B) [β.StronglyContinuous] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : PartialOrder C(I, B) := CStarAlgebra.spectralOrder C(I, B)
local instance : StarOrderedRing C(I, B) := CStarAlgebra.spectralOrderedRing C(I, B)

local notation "βI" => sectionAction (J := I) β
local notation "PathAlg" => UniversalReducedHaarCrossedProduct (βI) μ
local notation "FiberAlg" => UniversalReducedHaarCrossedProduct β μ
local notation "d" => reducedHaarPathEvaluation β μ


attribute [local instance] evaluationPathCStar evaluationFiberCStar
  evaluationPathNormedRing evaluationFiberNormedRing evaluationPathNormedSpace evaluationFiberNormedSpace
  evaluationPathSemiring evaluationFiberSemiring evaluationPathAction evaluationFiberAction

local instance pathEquivPathNormedAddCommGroup : NormedAddCommGroup ↥(PathAlg) :=
  (evaluationPathNormedRing (β := β) (μ := μ)).toNormedAddCommGroup
local instance pathEquivFiberNormedAddCommGroup : NormedAddCommGroup ↥(FiberAlg) :=
  (evaluationFiberNormedRing (β := β) (μ := μ)).toNormedAddCommGroup
local instance pathEquivPathAddCommMonoid : AddCommMonoid ↥(PathAlg) :=
  (pathEquivPathNormedAddCommGroup (β := β) (μ := μ)).toAddCommGroup.toAddCommMonoid
local instance pathEquivFiberAddMonoid : AddMonoid ↥(FiberAlg) :=
  (pathEquivFiberNormedAddCommGroup (β := β) (μ := μ)).toAddCommGroup.toAddCommMonoid.toAddMonoid
local instance pathEquivFiberRealNormedSpace : NormedSpace ℝ ↥(FiberAlg) := NormedSpace.restrictScalars ℝ ℂ ↥(FiberAlg)
local instance pathEquivFiberRealSMul : SMul ℝ ↥(FiberAlg) :=
  (pathEquivFiberRealNormedSpace (β := β) (μ := μ)).toModule.toDistribMulAction.toDistribSMul.toSMul
local instance pathEquivFiberContinuousStar : ContinuousStar ↥(FiberAlg) :=
  continuousStar_universalReducedHaarCrossedProduct β μ

def scalarCoefficientSection (h : C(I, ℝ)) : B →L[ℂ] C(I, B) :=
  ({ toFun b := ⟨fun t => h t • b, h.continuous.smul continuous_const⟩
     map_add' b c := ContinuousMap.ext fun t => smul_add (h t) b c
     map_smul' z b := ContinuousMap.ext fun t => smul_comm (h t) z b } : B →ₗ[ℂ] C(I, B)).mkContinuous
    ‖h‖ fun b => (ContinuousMap.norm_le ⟨fun t => h t • b, h.continuous.smul continuous_const⟩
      (mul_nonneg (norm_nonneg h) (norm_nonneg b))).mpr fun t => by
      change ‖h t • b‖ ≤ _
      exact (norm_smul (h t) b).trans_le
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg b))

def scalarHaarSection (h : C(I, ℝ)) (a : HaarCrossedProduct β μ) : HaarCrossedProduct (βI) μ :=
  (scalarCoefficientSection h).compLpL 1 μ (a : Lp B 1 μ)

omit [T2Space G] [LocallyCompactSpace G] [β.PreservesStar] [μ.InnerRegular] in
private theorem eval_scalarHaarSection (h : C(I, ℝ)) (a : HaarCrossedProduct β μ) (t : I) :
    (ContinuousMap.evalCLM ℂ t).compLpL 1 μ (scalarHaarSection β μ h a : Lp C(I, B) 1 μ) =
      h t • (a : Lp B 1 μ) := by
  apply Lp.ext
  have h₁ := (ContinuousMap.evalCLM ℂ t).coeFn_compLpL (scalarHaarSection β μ h a : Lp C(I, B) 1 μ)
  have h₂ := (scalarCoefficientSection h).coeFn_compLpL (a : Lp B 1 μ)
  have h₃ := Lp.coeFn_smul (h t) (a : Lp B 1 μ)
  filter_upwards [h₁,h₂,h₃] with g hg₁ hg₂ hg₃
  have hEval : (ContinuousMap.evalCLM ℂ t) (scalarHaarSection β μ h a g) =
      h t • (a : Lp B 1 μ) g := congrArg (ContinuousMap.evalCLM ℂ t) hg₂
  exact hg₁.trans (hEval.trans hg₃.symm)

theorem reducedHaarPathEvaluation_elementary (h : C(I, ℝ)) (a : HaarCrossedProduct β μ) (t : I) :
    (d) (universalRegularHaarComparison (βI) μ (scalarHaarSection β μ h a)) t =
      h t • universalRegularHaarComparison β μ a := by
  let b := scalarHaarSection β μ h a
  let q := sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t
  let hb := sectionEvaluationStarHom_equivariant β t
  let f₀ := haarEvaluationAt β μ t b
  have h₁ : f₀ = (h t) • a := (sectionEvaluation_compLpL β μ t b).symm.trans
    (eval_scalarHaarSection β μ h a t)
  calc
    _ = universalReducedHaarMap μ q hb (universalRegularHaarComparison (βI) μ b) :=
      reducedHaarPathEvaluation_apply β μ t _
    _ = universalRegularHaarComparison β μ f₀ := universalReducedHaarMap_apply μ q hb b
    _ = universalRegularHaarComparison β μ ((h t) • a) :=
      congrArg (universalRegularHaarComparison β μ) h₁
    _ = universalRegularHaarComparison β μ (((h t : ℝ) : ℂ) • a) := rfl
    _ = ((h t : ℝ) : ℂ) • universalRegularHaarComparison β μ a := map_smul _ _ _
    _ = _ := rfl

theorem denseRange_reducedHaarPathEvaluation : DenseRange (d) := by
  let p : ↥(PathAlg) →+ C(I, ↥(FiberAlg)) := (d).toNonUnitalAlgHom.toAddMonoidHom
  let u : HaarCrossedProduct β μ → ↥(FiberAlg) := universalRegularHaarComparison β μ
  change DenseRange p
  refine denseRange_of_elementarySections p u (denseRange_universalRegularHaarComparison β μ) ?_
  intro h a
  exact ⟨universalRegularHaarComparison (βI) μ (scalarHaarSection β μ h a),
    reducedHaarPathEvaluation_elementary β μ h a⟩

theorem surjective_reducedHaarPathEvaluation : Function.Surjective (d) := by
  let : CompleteSpace ↥PathAlg := (evaluationPathCStar (β := β) (μ := μ)).toCompleteSpace
  have h := (isometry_reducedHaarPathEvaluation β μ).isClosedEmbedding.isClosed_range
  intro a
  change a ∈ Set.range (d)
  rw [← h.closure_eq]
  exact denseRange_reducedHaarPathEvaluation β μ a

def equivOfSurjectiveNormPreserving {D E : Type*}
    [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D]
    [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E]
    (f : D →⋆ₙₐ[ℂ] E) (hnorm : ∀ x, ‖f x‖ = ‖x‖) (hsurj : Function.Surjective f) :
    IsometricStarAlgebraEquiv ℂ D E :=
  let l : D →ₗ[ℂ] E := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  { toLinearIsometryEquiv := LinearIsometryEquiv.ofSurjective ⟨l, hnorm⟩ hsurj
    map_mul := map_mul f
    map_star := map_star f }

def reducedHaarPathEquiv : IsometricStarAlgebraEquiv ℂ ↥PathAlg C(I, ↥FiberAlg) :=
  equivOfSurjectiveNormPreserving (d) (norm_reducedHaarPathEvaluation β μ)
    (surjective_reducedHaarPathEvaluation β μ)

theorem reducedHaarPathEquiv_apply (a : PathAlg) (t : I) :
    (reducedHaarPathEquiv β μ).toLinearIsometryEquiv a t =
      universalReducedHaarMap (α := βI) (β := β) μ (sectionEvaluationStarHom t)
        (sectionEvaluationStarHom_equivariant β t) a := by
  change (d) a t = _
  exact reducedHaarPathEvaluation_apply β μ t a

end Bost.LocallyCompact
