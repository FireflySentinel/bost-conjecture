module

public import Bost.Analytic.HilbertModuleDirectSum
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

noncomputable section
open ContinuousLinearMap
open scoped CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M N : HilbertModule ℂ B)

local notation "W" => HilbertModule.V (M.directSum N)
local notation "F" => M.directSumCoordinates N
local notation "L" => (M.V →L[ℂ] M.V)
local notation "R" => (N.V →L[ℂ] N.V)

def coordinatesCLM : W →L[ℂ] M.V × N.V :=
  (F).toLinearMap.mkContinuous 1 fun x => by
    change max ‖(F x).1‖ ‖(F x).2‖ ≤ _
    rw [one_mul]
    exact max_le (M.norm_directSum_fst_le N x) (M.norm_directSum_snd_le N x)

def fromCoordinatesCLM : M.V × N.V →L[ℂ] W :=
  ⟨(F).symm.toLinearMap,M.continuous_directSumCoordinates_symm N⟩

def diagonalOperator (S : L) (T : R) : W →L[ℂ] W :=
  (M.fromCoordinatesCLM N).comp ((S.prodMap T).comp (M.coordinatesCLM N))

theorem diagonalOperator_apply (S : L) (T : R) (x : W) :
    M.diagonalOperator N S T x = (F).symm (S (F x).1,T (F x).2) := rfl

def diagonalOperatorCLM : L × R →L[ℂ] W →L[ℂ] W where
  toFun x := M.diagonalOperator N x.1 x.2
  map_add' x y := ContinuousLinearMap.ext fun _ => (F).injective
    (Prod.ext (add_apply x.1 y.1 _) (add_apply x.2 y.2 _))
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => (F).injective rfl
  cont := continuous_const.clm_comp
    ((ContinuousLinearMap.prodMapL ℂ M.V M.V N.V N.V).continuous.clm_comp continuous_const)

@[simp] theorem diagonalOperatorCLM_apply (S : L) (T : R) :
    M.diagonalOperatorCLM N (S,T) = M.diagonalOperator N S T := rfl

def diagonalOperatorAlgHom : L × R →ₐ[ℂ] (W →L[ℂ] W) where
  toFun x := M.diagonalOperator N x.1 x.2
  map_one' := ContinuousLinearMap.ext fun _ => (F).injective rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => (F).injective rfl
  map_zero' := ContinuousLinearMap.ext fun _ => (F).injective rfl
  map_add' x y := map_add (M.diagonalOperatorCLM N) x y
  commutes' _ := ContinuousLinearMap.ext fun _ => (F).injective rfl

@[simp] theorem diagonalOperatorAlgHom_apply (S : L) (T : R) :
    M.diagonalOperatorAlgHom N (S,T) = M.diagonalOperator N S T := rfl

theorem diagonalOperator_isAdjoint {S S' : L} {T T' : R} (hs : M.IsAdjoint S S') (ht : N.IsAdjoint T T') :
    (M.directSum N).IsAdjoint (M.diagonalOperator N S T) (M.diagonalOperator N S' T') := by
  intro x y
  change M.inner (S (F x).1) (F y).1 + N.inner (T (F x).2) (F y).2 =
    M.inner (F x).1 (S' (F y).1) + N.inner (F x).2 (T' (F y).2)
  rw [hs,ht]

def diagonalAdjointable : M.adjointable × N.adjointable →⋆ₐ[ℂ] (M.directSum N).adjointable where
  toFun x := ⟨M.diagonalOperator N x.1.val x.2.val,
    M.diagonalOperator N (star x.1).val (star x.2).val,
    M.diagonalOperator_isAdjoint N (M.isAdjoint_star x.1) (N.isAdjoint_star x.2)⟩
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ => (F).injective rfl)
  map_mul' x y := Subtype.ext (ContinuousLinearMap.ext fun _ => (F).injective rfl)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => (F).injective rfl)
  map_add' x y := Subtype.ext (map_add (M.diagonalOperatorCLM N)
    (x.1.val,x.2.val) (y.1.val,y.2.val))
  commutes' r := Subtype.ext (ContinuousLinearMap.ext fun _ => (F).injective rfl)
  map_star' x := by
    apply Subtype.ext
    symm
    let diag : (M.directSum N).adjointable := ⟨M.diagonalOperator N x.1.val x.2.val,
      M.diagonalOperator N (star x.1).val (star x.2).val,
      M.diagonalOperator_isAdjoint N (M.isAdjoint_star x.1) (N.isAdjoint_star x.2)⟩
    change (star diag).val = M.diagonalOperator N (star x.1).val (star x.2).val
    exact ((M.directSum N).isAdjoint_star diag).unique
      (M.diagonalOperator_isAdjoint N (M.isAdjoint_star x.1) (N.isAdjoint_star x.2))

@[simp] theorem diagonalAdjointable_val (S : M.adjointable) (T : N.adjointable) :
    (M.diagonalAdjointable N (S,T)).val = M.diagonalOperator N S.val T.val := rfl

private theorem diagonalOperator_rankOne_left (x y : M.V) :
    M.diagonalOperator N (M.rankOne x y) 0 = (M.directSum N).rankOne ((F).symm (x,0)) ((F).symm (y,0)) := by
  apply ContinuousLinearMap.ext
  intro z
  apply (F).injective
  change (M.right (M.inner y (F z).1) x,0) =
    (M.right (M.inner y (F z).1 + N.inner 0 (F z).2) x,
      N.right (M.inner y (F z).1 + N.inner 0 (F z).2) 0)
  rw [N.inner_zero_left,add_zero,map_zero]

private theorem diagonalOperator_rankOne_right (x y : N.V) :
    M.diagonalOperator N 0 (N.rankOne x y) = (M.directSum N).rankOne ((F).symm (0,x)) ((F).symm (0,y)) := by
  apply ContinuousLinearMap.ext
  intro z
  apply (F).injective
  change (0,N.right (N.inner y (F z).2) x) =
    (M.right (M.inner 0 (F z).1 + N.inner y (F z).2) 0,
      N.right (M.inner 0 (F z).1 + N.inner y (F z).2) x)
  rw [M.inner_zero_left,zero_add,map_zero]

theorem diagonalOperator_mem_compact {S : L} {T : R} (hS : S ∈ M.compactOperators) (hT : T ∈ N.compactOperators) :
    M.diagonalOperator N S T ∈ (M.directSum N).compactOperators := by
  let d₁ := (M.diagonalOperatorCLM N).comp (ContinuousLinearMap.inl ℂ L R)
  let d₂ := (M.diagonalOperatorCLM N).comp (ContinuousLinearMap.inr ℂ L R)
  have h₁ := M.mapsTo_compact (M.directSum N) d₁ (fun x y => by
    change M.diagonalOperator N (M.rankOne x y) 0 ∈ (M.directSum N).compactOperators
    rw [M.diagonalOperator_rankOne_left]
    exact (M.directSum N).rankOne_mem_compact _ _) hS
  have h₂ := N.mapsTo_compact (M.directSum N) d₂ (fun x y => by
    change M.diagonalOperator N 0 (N.rankOne x y) ∈ (M.directSum N).compactOperators
    rw [M.diagonalOperator_rankOne_right]
    exact (M.directSum N).rankOne_mem_compact _ _) hT
  have h : d₁ S+d₂ T = M.diagonalOperator N S T := by
    change M.diagonalOperatorCLM N (S,0) + M.diagonalOperatorCLM N (0,T) = M.diagonalOperatorCLM N (S,T)
    rw [← map_add]
    exact congrArg (M.diagonalOperatorCLM N) (Prod.ext (add_zero _) (zero_add _))
  exact h ▸ (M.directSum N).compactOperators.add_mem h₁ h₂

def swapAdjointable : (M.directSum M).adjointable := by
  let f := (M.fromCoordinatesCLM M).comp
    (((ContinuousLinearMap.snd ℂ M.V M.V).prod (ContinuousLinearMap.fst ℂ M.V M.V)).comp
      (M.coordinatesCLM M))
  refine ⟨f,f,fun x y => ?_⟩
  let coord := M.directSumCoordinates M
  change M.inner (coord x).2 (coord y).1 + M.inner (coord x).1 (coord y).2 =
    M.inner (coord x).1 (coord y).2 + M.inner (coord x).2 (coord y).1
  exact add_comm _ _

theorem swapAdjointable_apply (x : (M.directSum M).V) :
    M.swapAdjointable.val x = (M.directSumCoordinates M).symm
      ((M.directSumCoordinates M x).2,(M.directSumCoordinates M x).1) := rfl

theorem swapAdjointable_star : star M.swapAdjointable = M.swapAdjointable := by
  apply Subtype.ext
  exact ((M.directSum M).isAdjoint_star M.swapAdjointable).unique (by
    intro x y
    let coord := M.directSumCoordinates M
    change M.inner (coord x).2 (coord y).1 + M.inner (coord x).1 (coord y).2 =
      M.inner (coord x).1 (coord y).2 + M.inner (coord x).2 (coord y).1
    exact add_comm _ _)

theorem swapAdjointable_square : M.swapAdjointable*M.swapAdjointable = 1 := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext (fun x => (M.directSumCoordinates M).injective rfl)

end Bost.Analytic.HilbertModule
