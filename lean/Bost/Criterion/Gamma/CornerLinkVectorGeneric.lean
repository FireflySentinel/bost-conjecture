module

public import Bost.Criterion.Gamma.CornerLinkDef
public import Bost.Criterion.Gamma.CornerOperators
public import Bost.Analytic.HilbertModuleApproximateUnit

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group KK.External Haar Criterion.Haar

universe u v

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

section Generic

variable {B : Type*} [NonUnitalCStarAlgebra B] [Fact (IsCStar ℂ B)] (M : HilbertModule ℂ B)

def vectorColumnCLM : M.V →L[ℂ] ((ModuleRep.total M).V →L[ℂ] (ModuleRep.total M).V) :=
  (ContinuousLinearMap.compL ℂ (ModuleRep.total M).V M.V (ModuleRep.total M).V
      ((sumCoordL M (selfHilbertModule (𝕜 := ℂ) (B := B))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℂ M.V B))).comp
    (((ContinuousLinearMap.compL ℂ (ModuleRep.total M).V B M.V).flip
      ((ContinuousLinearMap.snd ℂ M.V B).comp
        (sumCoordL M (selfHilbertModule (𝕜 := ℂ) (B := B))).toContinuousLinearMap)).comp
      M.right.flip)

def vectorColumnAdjoint (x : M.V) : (ModuleRep.total M).V →L[ℂ] (ModuleRep.total M).V :=
  ((sumCoordL M (selfHilbertModule (𝕜 := ℂ) (B := B))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ M.V B)).comp
    (((M.innerLinear x).mkContinuous ‖x‖ (fun y => M.inner_bound x y)).comp
      ((ContinuousLinearMap.fst ℂ M.V B).comp
        (sumCoordL M (selfHilbertModule (𝕜 := ℂ) (B := B))).toContinuousLinearMap))

theorem vectorColumn_isAdjoint (x : M.V) :
    (ModuleRep.total M).IsAdjoint (vectorColumnCLM M x) (vectorColumnAdjoint M x) := by
  intro y z
  change M.inner (M.right (show B from y.2) x) z.1 + star (0 : B) * (show B from z.2) =
    M.inner y.1 0 + star (show B from y.2) * M.inner x z.1
  rw [M.inner_right_left, star_zero, zero_mul, add_zero, M.inner_zero_right, zero_add]

def vectorColumnAdjointable (x : M.V) : (ModuleRep.total M).adjointable :=
  ⟨vectorColumnCLM M x, vectorColumnAdjoint M x, vectorColumn_isAdjoint M x⟩

theorem vectorColumn_right (d : B) (x : M.V) :
    vectorColumnCLM M (M.right d x) =
      (ModuleRep.total M).rankOne (ModuleRep.first M x) (ModuleRep.second M (star d)) := by
  refine ContinuousLinearMap.ext fun z => SumSpace.ext ?_ ?_
  · change M.right (show B from z.2) (M.right d x) =
      M.right (M.inner 0 z.1 + star (star d) * (show B from z.2)) x
    rw [M.inner_zero_left, zero_add, star_star, M.right_mul]
  · change (0 : B) = 0 * (M.inner 0 z.1 + star (star d) * (show B from z.2))
    rw [zero_mul]

theorem vectorColumn_compact [PartialOrder B] [StarOrderedRing B] (x : M.V) :
    vectorColumnCLM M x ∈ (ModuleRep.total M).compactOperators := by
  refine closure_minimal ?_
    ((ModuleRep.total M).isClosed_compactOperators.preimage (vectorColumnCLM M).continuous)
    (M.mem_closure_right_range x)
  rintro _ ⟨d, rfl⟩
  change vectorColumnCLM M (M.right d x) ∈ (ModuleRep.total M).compactOperators
  rw [vectorColumn_right]
  exact (ModuleRep.total M).rankOne_mem_compact _ _

end Generic

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

local instance linkVectorOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _

local instance linkVectorStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance linkVectorFact : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

def linkVector : Regular.Space μ D →L[ℂ] (linkObj.{u,v} μ D Y θ).alg.carrier :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨vectorColumnAdjointable (Regular.coeffModule μ D) x,
        vectorColumn_compact (Regular.coeffModule μ D) x⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext
        (map_add (vectorColumnCLM (Regular.coeffModule μ D)) x y))
      map_smul' := fun c x => Subtype.ext (Subtype.ext
        (map_smul (vectorColumnCLM (Regular.coeffModule μ D)) c x)) }
    ‖vectorColumnCLM (Regular.coeffModule μ D)‖
    (fun x => (vectorColumnCLM (Regular.coeffModule μ D)).le_opNorm x)

end Bost.Criterion.Gamma
