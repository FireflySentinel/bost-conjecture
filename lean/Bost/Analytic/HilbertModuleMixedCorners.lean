module

public import Bost.Analytic.HilbertModuleMixedCompact
public import Bost.Analytic.HilbertModuleDirectSum
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public section

noncomputable section
open Set ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M N : HilbertModule ℂ B)

local notation "D" => M.directSum N
local notation "C" => WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := M.V × N.V)

def sumFirstInclusion : M.V →L[ℂ] (D).V :=
  (C).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ M.V N.V)

def sumSecondInclusion : N.V →L[ℂ] (D).V :=
  (C).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ M.V N.V)

def sumFirstProjection : (D).V →L[ℂ] M.V :=
  (ContinuousLinearMap.fst ℂ M.V N.V).comp (C).toContinuousLinearMap

def sumSecondProjection : (D).V →L[ℂ] N.V :=
  (ContinuousLinearMap.snd ℂ M.V N.V).comp (C).toContinuousLinearMap

def offDiagonalEmbedding : (N.V →L[ℂ] M.V) →L[ℂ] ((D).V →L[ℂ] (D).V) :=
  ((ContinuousLinearMap.compL ℂ (D).V M.V (D).V) (M.sumFirstInclusion N)).comp
    ((ContinuousLinearMap.compL ℂ (D).V N.V M.V).flip (M.sumSecondProjection N))

def offDiagonalRestriction : ((D).V →L[ℂ] (D).V) →L[ℂ] (N.V →L[ℂ] M.V) :=
  ((ContinuousLinearMap.compL ℂ N.V (D).V M.V) (M.sumFirstProjection N)).comp
    ((ContinuousLinearMap.compL ℂ N.V (D).V (D).V).flip (M.sumSecondInclusion N))

theorem offDiagonalEmbedding_apply (T : N.V →L[ℂ] M.V) (z : (D).V) :
    (C) (M.offDiagonalEmbedding N T z)=(T ((C) z).2,0) := by
  change (C) ((C).symm (T ((C) z).2,0))=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem offDiagonalRestriction_apply (T : (D).V →L[ℂ] (D).V) (y : N.V) :
    M.offDiagonalRestriction N T y=((C) (T ((C).symm (0,y)))).1 := rfl

@[simp] theorem offDiagonalRestriction_embedding (T : N.V →L[ℂ] M.V) :
    M.offDiagonalRestriction N (M.offDiagonalEmbedding N T)=T := by
  apply ContinuousLinearMap.ext
  intro y
  rw [M.offDiagonalRestriction_apply N]
  refine (congrArg Prod.fst (M.offDiagonalEmbedding_apply N T _)).trans ?_
  change T ((C) ((C).symm (0,y))).2 = T y
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem offDiagonalEmbedding_mixedRankOne (x : M.V) (y : N.V) :
    M.offDiagonalEmbedding N (N.mixedRankOne M x y) =
      (D).rankOne ((C).symm (x,0)) ((C).symm (0,y)) := by
  apply ContinuousLinearMap.ext
  intro z
  apply (C).injective
  rw [M.offDiagonalEmbedding_apply N]
  change (M.right (N.inner y ((C) z).2) x,0)=
    (M.right (M.inner 0 ((C) z).1 + N.inner y ((C) z).2) x,
     N.right (M.inner 0 ((C) z).1 + N.inner y ((C) z).2) 0)
  rw [M.inner_zero_left,zero_add,map_zero]

theorem offDiagonalRestriction_rankOne (x y : (D).V) :
    M.offDiagonalRestriction N ((D).rankOne x y) = N.mixedRankOne M ((C) x).1 ((C) y).2 := by
  apply ContinuousLinearMap.ext
  intro z
  change M.right (M.inner ((C) y).1 0 + N.inner ((C) y).2 z) ((C) x).1 =
    M.right (N.inner ((C) y).2 z) ((C) x).1
  rw [M.inner_zero_right,zero_add]

theorem offDiagonalEmbedding_mem_compact {T : N.V →L[ℂ] M.V} (hT : T ∈ N.mixedCompactOperators M) :
    M.offDiagonalEmbedding N T ∈ (D).compactOperators := by
  let F := M.offDiagonalEmbedding N
  have h : Submodule.span ℂ (Set.range fun p : M.V × N.V => N.mixedRankOne M p.1 p.2) ≤
      (D).compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change M.offDiagonalEmbedding N (N.mixedRankOne M x y) ∈ (D).compactOperators
    rw [M.offDiagonalEmbedding_mixedRankOne N]
    exact (D).rankOne_mem_compact _ _
  exact closure_minimal h ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) hT

theorem offDiagonalRestriction_mem_mixedCompact {T : (D).V →L[ℂ] (D).V}
    (hT : T ∈ (D).compactOperators) : M.offDiagonalRestriction N T ∈ N.mixedCompactOperators M := by
  let F := M.offDiagonalRestriction N
  have h : Submodule.span ℂ (Set.range fun p : (D).V × (D).V => (D).rankOne p.1 p.2) ≤
      (N.mixedCompactOperators M).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change M.offDiagonalRestriction N ((D).rankOne x y) ∈ N.mixedCompactOperators M
    rw [M.offDiagonalRestriction_rankOne N]
    exact N.mixedRankOne_mem_compact M _ _
  exact closure_minimal h ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) hT

def lowerOffDiagonalRestriction : ((D).V →L[ℂ] (D).V) →L[ℂ] (M.V →L[ℂ] N.V) :=
  ((ContinuousLinearMap.compL ℂ M.V (D).V N.V) (M.sumSecondProjection N)).comp
    ((ContinuousLinearMap.compL ℂ M.V (D).V (D).V).flip (M.sumFirstInclusion N))

theorem lowerOffDiagonalRestriction_mem_mixedCompact {T : (D).V →L[ℂ] (D).V}
    (hT : T ∈ (D).compactOperators) : M.lowerOffDiagonalRestriction N T ∈ M.mixedCompactOperators N := by
  let L := M.lowerOffDiagonalRestriction N
  have h : Submodule.span ℂ (Set.range fun p : (D).V × (D).V => (D).rankOne p.1 p.2) ≤
      (M.mixedCompactOperators N).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have he : L ((D).rankOne x y)=M.mixedRankOne N ((C) x).2 ((C) y).1 := by
      apply ContinuousLinearMap.ext
      intro z
      change N.right (M.inner ((C) y).1 z + N.inner ((C) y).2 0) ((C) x).2 = _
      rw [N.inner_zero_right,add_zero]
      rfl
    change L ((D).rankOne x y) ∈ M.mixedCompactOperators N
    rw [he]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal h ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hT

theorem mixedCompact_adjoint_mem {T : N.V →L[ℂ] M.V} {S : M.V →L[ℂ] N.V}
    (hT : T ∈ N.mixedCompactOperators M) (hS : ∀ y x, M.inner (T y) x = N.inner y (S x)) :
    S ∈ M.mixedCompactOperators N := by
  have hK := M.offDiagonalEmbedding_mem_compact N hT
  let Z : (D).adjointable := ⟨M.offDiagonalEmbedding N T,(D).compactOperators_le_adjointable hK⟩
  have hstar : (star Z).val ∈ (D).compactOperators := (D).mem_compactIdeal _ |>.mp
    ((D).compactClosedStarIdeal.star_mem ((D).mem_compactIdeal Z |>.mpr hK))
  have he : M.lowerOffDiagonalRestriction N (star Z).val = S := by
    apply ContinuousLinearMap.ext
    intro x
    apply N.eq_of_inner_eq
    intro y
    let a := (C).symm (0,y)
    let b := (C).symm (x,0)
    have h := (D).isAdjoint_star Z a b
    have h' : M.inner (T y) x + N.inner 0 0 =
        M.inner 0 ((C) ((star Z).val b)).1 + N.inner y ((C) ((star Z).val b)).2 := h
    rw [N.inner_zero_left,M.inner_zero_left,add_zero,zero_add] at h'
    exact h'.symm.trans (hS y x)
  rw [← he]
  exact M.lowerOffDiagonalRestriction_mem_mixedCompact N hstar

end Bost.Analytic.HilbertModule
