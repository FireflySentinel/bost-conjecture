module

public import Bost.KK.InductionTensorMap
public import Bost.Criterion.Haar.CompactInducedData
public import Bost.LocallyCompact.CompactInducedAveraging
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac Bost.Criterion.Haar
open OAI.WeakPureInfiniteness Set Filter Topology TopologicalSpace
open MeasureTheory
open scoped BoundedContinuousFunction

namespace Bost.KK.External

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [IsClosed (K : Set G)]
  {P Q : Type (max u v)} [NonUnitalCStarAlgebra P] [NonUnitalCStarAlgebra Q]
  (α : IsometricAction ℂ G P) (β : IsometricAction ℂ K Q)
  [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous]

local instance inducedCoefficientCStar {C : Type*} [NonUnitalCStarAlgebra C]
    (δ : IsometricAction ℂ K C) [δ.PreservesStar] : NonUnitalCStarAlgebra (Induced K δ) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (inducedSubalgebra K δ)

attribute [local instance] inducedTensorRestrictPreservesStar
attribute [local irreducible] spatialAmbientCStar

local notation "D" => Induced (C := Q) K β

local notation "S" => MinimalTensor P D
local notation "M" => MinimalTensor P Q

variable {R : Type w} [NonUnitalCStarAlgebra R] (j : MinimalTensor P Q →⋆ₙₐ[ℂ] R)
  (γ : IsometricAction ℂ K R) [γ.PreservesStar]
  (hj : ∀ k z, j (minimalAction (α.restrict K.subtype) β k z) = γ k (j z))

local notation "J" => Induced K γ
local notation "T" => inducedTensorRawHom K α β j γ hj

def sectionScale {C : Type*} [NonUnitalCStarAlgebra C]
    (δ : IsometricAction ℂ K C) [δ.PreservesStar]
    (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    Induced K δ →L[ℂ] Induced K δ :=
  ({ toFun := fun f => ⟨cutoffFun K δ φ hφ f,cutoffFun_mem K δ φ hφ f⟩
     map_add' := fun f h => Subtype.ext (BoundedContinuousFunction.ext fun g => smul_add (φ (g : G ⧸ K) : ℂ) _ _)
     map_smul' := fun r f => Subtype.ext (BoundedContinuousFunction.ext fun g => smul_comm (φ (g : G ⧸ K) : ℂ) r _) } :
      Induced K δ →ₗ[ℂ] Induced K δ).mkContinuous 1 fun f => by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro g
    change ‖((φ (g:G ⧸ K) : ℝ) : ℂ) • f.val g‖ ≤ ‖f‖
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (f.norm_apply_le g)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [IsClosed (K : Set G)] in
@[simp] theorem sectionScale_apply {C : Type*} [NonUnitalCStarAlgebra C]
    (δ : IsometricAction ℂ K C) [δ.PreservesStar]
    (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) (f : Induced K δ) (g : G) :
    (sectionScale K δ φ hφ f).val g = (φ (g:G ⧸ K):ℂ) • f.val g := rfl

omit [β.StronglyContinuous] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [IsClosed (K : Set G)] in
theorem scale_elementary (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1)
    (a : P) (f : D) :
    sectionScale K γ φ hφ (T (minimalElementary a f)) =
      T (minimalElementary a (sectionScale K β φ hφ f)) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  have h0 := inducedTensorEval_elementary K α β j g a f
  have h1 := inducedTensorEval_elementary K α β j g a (sectionScale K β φ hφ f)
  have h2 : (φ (g:G ⧸ K):ℂ) • minimalElementary (α g⁻¹ a) (f.val g) =
      minimalElementary (α g⁻¹ a) ((sectionScale K β φ hφ f).val g) :=
    Subtype.ext (spatialElementary_smul_right _ _ _).symm
  refine (sectionScale_apply K γ φ hφ _ g).trans ?_
  exact (congrArg ((φ (g:G ⧸ K):ℂ) • ·) h0).trans ((map_smul j _ _).symm.trans ((congrArg j h2).trans h1.symm))

end Bost.KK.External
