module

public import Bost.KK.Group.DirectSum
public import Bost.KK.RealCStar.Adjointable
public import Mathlib.Data.Matrix.Basic

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped Matrix

namespace Bost.KK.Factorization.TripleModule

open Analytic Statement KK.Group

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (M : HilbertModule 𝕜 B)

local notation "S" => sumModule M M
local notation "W" => sumModule M (sumModule M M)
local notation "D" => M.adjointable

local instance tripleStarRing : StarRing (W).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (W)

local instance tripleStar : Star (W).adjointable :=
  (tripleStarRing M).toStarMul.toInvolutiveStar.toStar

local instance tripleStarAdd : StarAddMonoid (W).adjointable :=
  StarRing.toStarAddMonoid

set_option backward.isDefEq.respectTransparency false

def input (i : Fin 3) : M.V →L[𝕜] (W).V :=
  if i=0 then (prodToSum M (S)).comp (ContinuousLinearMap.inl 𝕜 M.V (S).V)
  else (prodToSum M (S)).comp ((ContinuousLinearMap.inr 𝕜 M.V (S).V).comp
    ((prodToSum M M).comp (if i=1 then ContinuousLinearMap.inl 𝕜 M.V M.V else ContinuousLinearMap.inr 𝕜 M.V M.V)))

def output (i : Fin 3) : (W).V →L[𝕜] M.V :=
  if i=0 then (ContinuousLinearMap.fst 𝕜 M.V (S).V).comp (sumToProd M (S))
  else ((if i=1 then ContinuousLinearMap.fst 𝕜 M.V M.V else ContinuousLinearMap.snd 𝕜 M.V M.V).comp
    (sumToProd M M)).comp ((ContinuousLinearMap.snd 𝕜 M.V (S).V).comp (sumToProd M (S)))

theorem output_input (i j : Fin 3) (x : M.V) : output M i (input M j x)=if i=j then x else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem input_output (x : (W).V) : ∑ i : Fin 3, input M i (output M i x)=x := by
  rw [Fin.sum_univ_three]
  apply SumSpace.ext
  · change x.1+0+0=x.1; simp
  · apply SumSpace.ext
    · change (0:M.V)+x.2.1+0=x.2.1; simp
    · change (0:M.V)+0+x.2.2=x.2.2; simp

theorem inner_input (i : Fin 3) (x : M.V) (y : (W).V) :
    (W).inner (input M i x) y = M.inner x (output M i y) := by
  fin_cases i
  · change M.inner x y.1+(M.inner 0 y.2.1+M.inner 0 y.2.2)=M.inner x y.1
    simp only [M.inner_zero_left,add_zero]
  · change M.inner 0 y.1+(M.inner x y.2.1+M.inner 0 y.2.2)=M.inner x y.2.1
    simp only [M.inner_zero_left,zero_add,add_zero]
  · change M.inner 0 y.1+(M.inner 0 y.2.1+M.inner x y.2.2)=M.inner x y.2.2
    simp only [M.inner_zero_left,zero_add]

theorem inner_output (i : Fin 3) (x : (W).V) (y : M.V) :
    M.inner (output M i x) y = (W).inner x (input M i y) := by
  rw [← (W).inner_star (input M i y) x,inner_input,M.inner_star]

def blockCLM (i j : Fin 3) :
    (M.V →L[𝕜] M.V) →L[𝕜] ((W).V →L[𝕜] (W).V) :=
  (ContinuousLinearMap.compL 𝕜 (W).V M.V (W).V (input M i)).comp
    ((ContinuousLinearMap.compL 𝕜 (W).V M.V M.V).flip (output M j))

theorem blockCLM_apply (i j : Fin 3) (T : M.V →L[𝕜] M.V) (x : (W).V) :
    blockCLM M i j T x = input M i (T (output M j x)) := rfl

def block (i j : Fin 3) (T : D) : (W).adjointable :=
  ⟨blockCLM M i j T.val,blockCLM M j i (star T).val,fun x y => by
    rw [blockCLM_apply,blockCLM_apply,inner_input,← inner_output,(M.isAdjoint_star T)]⟩

theorem block_mul (i j k l : Fin 3) (T U : D) :
    block M i j T*block M k l U=if j=k then block M i l (T*U) else 0 := by
  apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
  change input M i (T.val (output M j (input M k (U.val (output M l x)))))=_
  rw [output_input]
  by_cases h : j=k
  · simp only [ite_eq_left h]
    rfl
  · simp only [ite_eq_right h,map_zero]
    rfl

theorem block_star (i j : Fin 3) (T : D) : star (block M i j T)=block M j i (star T) := by
  apply Subtype.ext
  exact ((W).isAdjoint_star (block M i j T)).unique (fun x y => by
    change (W).inner (blockCLM M i j T.val x) y = (W).inner x (blockCLM M j i (star T).val y)
    rw [blockCLM_apply,blockCLM_apply,inner_input,← inner_output,(M.isAdjoint_star T)])

theorem block_rankOne (i j : Fin 3) (x y : M.V) :
    blockCLM M i j (M.rankOne x y)=(W).rankOne (input M i x) (input M j y) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [blockCLM_apply,M.rankOne_apply,(W).rankOne_apply,inner_input]
  let b := M.inner y (output M j z)
  fin_cases i
  · change sumMk M (S) (M.right b x) 0 = sumMk M (S) (M.right b x) ((S).right b 0)
    rw [map_zero]
  · apply SumSpace.ext
    · change 0=M.right b 0; rw [map_zero]
    · apply SumSpace.ext
      · rfl
      · change 0=M.right b 0; rw [map_zero]
  · apply SumSpace.ext
    · change 0=M.right b 0; rw [map_zero]
    · apply SumSpace.ext
      · change 0=M.right b 0; rw [map_zero]
      · rfl

theorem block_compact (i j : Fin 3) {T : D} (hT : T.val∈M.compactOperators) :
    (block M i j T).val∈(W).compactOperators := by
  let L := blockCLM M i j
  have hspan : Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤
      (W).compactOperators.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change blockCLM M i j (M.rankOne x y)∈(W).compactOperators
    rw [block_rankOne]
    exact (W).rankOne_mem_compact _ _
  exact closure_minimal (fun _ h => hspan h) ((W).isClosed_compactOperators.preimage L.continuous) hT

def matrix (A : Matrix (Fin 3) (Fin 3) D) : (W).adjointable :=
  ∑ i : Fin 3, ∑ j : Fin 3, block M i j (A i j)

theorem matrix_apply (A : Matrix (Fin 3) (Fin 3) D) (x : (W).V) (i : Fin 3) :
    output M i ((matrix M A).val x)=∑ j : Fin 3, (A i j).val (output M j x) := by
  have he : (matrix M A).val=(∑ m : Fin 3, ∑ n : Fin 3, blockCLM M m n (A m n).val) := by
    change (W).adjointable.val (matrix M A) = _
    simp only [matrix,map_sum]
    rfl
  rw [he]
  simp only [sum_apply,map_sum,blockCLM_apply,output_input]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    exact Finset.sum_eq_zero fun n _ => by rw [ite_eq_right (Ne.symm hm)]
  · simp

theorem matrix_ext {T U : (W).adjointable}
    (h : ∀ x i, output M i (T.val x)=output M i (U.val x)) : T=U := by
  apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
  rw [← input_output M (T.val x),← input_output M (U.val x)]
  exact Finset.sum_congr rfl fun i _ => congrArg (input M i) (h x i)

theorem matrix_mul (A C : Matrix (Fin 3) (Fin 3) D) :
    matrix M (A*C)=matrix M A*matrix M C := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  change _=output M i ((matrix M A).val ((matrix M C).val x))
  rw [matrix_apply]
  simp only [matrix_apply,Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h' : ((∑ k : Fin 3, A i k*C k j).val) (output M j x) =
      ∑ k : Fin 3, (A i k*C k j).val (output M j x) := by
    change (M.adjointable.val (∑ k : Fin 3, A i k*C k j)) (output M j x) = _
    rw [map_sum]
    exact sum_apply _ _ _
  exact h' 

theorem matrix_add (A C : Matrix (Fin 3) (Fin 3) D) :
    matrix M (A+C)=matrix M A+matrix M C := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  change _=output M i ((matrix M A).val x+(matrix M C).val x)
  simp only [map_add,matrix_apply,Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem matrix_smul (r : 𝕜) (A : Matrix (Fin 3) (Fin 3) D) :
    matrix M (r • A)=r • matrix M A := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  change _=output M i (r • (matrix M A).val x)
  rw [map_smul,matrix_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem matrix_neg (A : Matrix (Fin 3) (Fin 3) D) : matrix M (-A)=-matrix M A := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  change _=output M i (-(matrix M A).val x)
  rw [map_neg,matrix_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem matrix_sub (A C : Matrix (Fin 3) (Fin 3) D) :
    matrix M (A-C)=matrix M A-matrix M C := by
  rw [sub_eq_add_neg,sub_eq_add_neg,matrix_add,matrix_neg]

theorem matrix_zero : matrix M 0=0 := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  simp [Matrix.zero_apply]

theorem matrix_one : matrix M 1=1 := by
  apply matrix_ext
  intro x i
  rw [matrix_apply]
  change _=output M i x
  simp only [Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]; rfl
  · intro j _ h; rw [ite_eq_right (Ne.symm h)]; rfl
  · simp

theorem matrix_star (A : Matrix (Fin 3) (Fin 3) D) :
    star (matrix M A)=matrix M Aᴴ := by
  unfold matrix
  simp only [star_sum,block_star,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem matrix_compact (A : Matrix (Fin 3) (Fin 3) D)
    (h : ∀ i j, (A i j).val∈M.compactOperators) :
    (matrix M A).val∈(W).compactOperators := by
  change (W).adjointable.val (matrix M A) ∈ (W).compactOperators
  simp only [matrix,map_sum]
  exact (W).compactOperators.sum_mem fun i _ => (W).compactOperators.sum_mem fun j _ => block_compact M i j (h i j)


section Action

variable {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

abbrev equiv : EquivariantHilbertModule β := sumEquivariant E (sumEquivariant E E)

theorem output_act (g : G) (i : Fin 3) (x : (equiv E).hilbert.V) :
    output E.hilbert i ((equiv E).act g x) = E.act g (output E.hilbert i x) := by
  fin_cases i <;> rfl

theorem matrix_translate (g : G) (A : Matrix (Fin 3) (Fin 3) E.hilbert.adjointable) :
    (equiv E).translate g (matrix E.hilbert A) =
      matrix E.hilbert (A.map (E.translate g)) := by
  apply matrix_ext
  intro x i
  change output E.hilbert i ((equiv E).act g ((matrix E.hilbert A).val ((equiv E).act g⁻¹ x))) = _
  rw [output_act,matrix_apply,matrix_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [output_act]; rfl

theorem matrixCLM_apply (A : Matrix (Fin 3) (Fin 3) E.hilbert.adjointable) :
    (matrix E.hilbert A).val = ∑ i : Fin 3, ∑ j : Fin 3, blockCLM E.hilbert i j (A i j).val := by
  change (sumModule E.hilbert (sumModule E.hilbert E.hilbert)).adjointable.val (matrix E.hilbert A) = _
  simp only [matrix,map_sum]
  rfl

end Action

end Bost.KK.Factorization.TripleModule
