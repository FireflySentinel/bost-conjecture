module

public import Bost.LocallyCompact.HaarReducedHomotopy
public import Bost.LocallyCompact.HaarWeightedPath
public import Bost.LocallyCompact.HaarPathCoefficientEvaluation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology ContinuousLinearMap
open scoped unitInterval

open scoped Bost.LocallyCompact ComplexOrder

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

local instance evaluationPathCStar : NonUnitalCStarAlgebra ↥(PathAlg) :=
  universalReducedHaarCStarAlgebra (βI) μ

local instance evaluationPathNormedRing : NonUnitalNormedRing ↥(PathAlg) :=
  (evaluationPathCStar (β := β) (μ := μ)).toNonUnitalNormedRing

local instance evaluationPathNormedSpace : NormedSpace ℂ ↥(PathAlg) :=
  (evaluationPathCStar (β := β) (μ := μ)).toNormedSpace

local instance evaluationPathSemiring : NonUnitalNonAssocSemiring ↥(PathAlg) :=
  (evaluationPathNormedRing (β := β) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance evaluationPathAction : DistribMulAction ℂ ↥(PathAlg) :=
  (evaluationPathNormedSpace (β := β) (μ := μ)).toModule.toDistribMulAction

local instance evaluationFiberCStar : NonUnitalCStarAlgebra ↥(FiberAlg) :=
  universalReducedHaarCStarAlgebra β μ

local instance evaluationFiberNormedRing : NonUnitalNormedRing ↥(FiberAlg) :=
  (evaluationFiberCStar (β := β) (μ := μ)).toNonUnitalNormedRing

local instance evaluationFiberNormedSpace : NormedSpace ℂ ↥(FiberAlg) :=
  (evaluationFiberCStar (β := β) (μ := μ)).toNormedSpace

local instance evaluationFiberSemiring : NonUnitalNonAssocSemiring ↥(FiberAlg) :=
  (evaluationFiberNormedRing (β := β) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance evaluationFiberAction : DistribMulAction ℂ ↥(FiberAlg) :=
  (evaluationFiberNormedSpace (β := β) (μ := μ)).toModule.toDistribMulAction

local notation "H" => HaarL2 (H := faithfulCoefficientHilbert B) μ

theorem continuousStar_universalReducedHaarCrossedProduct : ContinuousStar ↥(FiberAlg) := by
  have h : Continuous fun f : H →L[ℂ] H => ContinuousLinearMap.adjoint f :=
    ContinuousLinearMap.adjoint.continuous
  exact ⟨(h.comp (continuous_subtype_val : Continuous fun a : ↥(FiberAlg) => a.val)).subtype_mk
    (fun a => (FiberAlg).star_mem' a.property)⟩

local instance : ContinuousStar ↥(FiberAlg) := continuousStar_universalReducedHaarCrossedProduct β μ


def evalAt (t : I) : ↥(PathAlg) →⋆ₙₐ[ℂ] ↥(FiberAlg) :=
  reducedHaarFamilyAt (α := βI) (β := β) μ sectionEvaluationStarHom (sectionEvaluationStarHom_equivariant β) t

theorem continuous_evalAt : Continuous fun p : I × ↥(PathAlg) => evalAt β μ p.1 p.2 :=
  continuous_reducedHaarFamilyAt (α := βI) (β := β) μ sectionEvaluationStarHom
    (sectionEvaluationStarHom_equivariant β) continuous_sectionEvaluationStarHom

def continuousFamilyHom {S T : Type*} [NonUnitalNormedRing S] [NonUnitalNormedRing T]
    [NormedSpace ℂ S] [NormedSpace ℂ T] [StarRing S] [StarRing T] [ContinuousStar T]
    (f : I → S →⋆ₙₐ[ℂ] T) (hf : Continuous fun p : I × S => f p.1 p.2) :
    S →⋆ₙₐ[ℂ] C(I, T) where
  toFun a := ⟨fun t => f t a, hf.comp (continuous_id.prodMk continuous_const)⟩
  map_zero' := ContinuousMap.ext fun t => map_zero (f t)
  map_add' a b := ContinuousMap.ext fun t => map_add (f t) a b
  map_mul' a b := ContinuousMap.ext fun t => map_mul (f t) a b
  map_smul' z a := ContinuousMap.ext fun t => map_smul (f t) z a
  map_star' a := ContinuousMap.ext fun t => map_star (f t) a

def reducedHaarPathEvaluation : ↥(PathAlg) →⋆ₙₐ[ℂ] C(I, ↥(FiberAlg)) :=
  continuousFamilyHom (S := ↥(PathAlg)) (T := ↥(FiberAlg)) (evalAt β μ) (continuous_evalAt β μ)

theorem reducedHaarPathEvaluation_apply (t : I) (a : PathAlg) :
    reducedHaarPathEvaluation β μ a t = universalReducedHaarMap (α := βI) (β := β) μ (sectionEvaluationStarHom t)
      (sectionEvaluationStarHom_equivariant β t) a := rfl

end Bost.LocallyCompact
