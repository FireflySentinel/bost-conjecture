module

public import Bost.KK.Descent.Factorization.ComparisonDefectCore
public import Bost.KK.Descent.Factorization.ComparisonDefectAlgebra

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)
local notation "Q" => (1-evenProjection c)

local instance cycleComparisonDefectCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

def comparisonDefectMatrix (a : A) (g : G) : Matrix (Fin 3) (Fin 3) D :=
  !![0, star (comparisonOpDefect c g)*evenRep c (Matrix2.entry X a.val.1 1 0),
    star (comparisonOpDefect c g)*evenRep c (Matrix2.entry X a.val.1 1 1);
    0,0,0; comparisonOpDefect c g*a.val.2,0,0]

omit [IsTopologicalGroup G] in
theorem comparison_defect_formula (a : A) (g : G) :
    ((TripleModule.equiv c.E).translate g (comparisonOp c)-comparisonOp c)*comparisonAdjRep c hc a =
      matrix (M) (comparisonDefectMatrix c hc a g) := by
  let f := (translateAction c g).toRingHom
  let T := comparisonOpMatrix c
  let R := comparisonRepMatrix c hc a
  have htr : (TripleModule.equiv c.E).translate g (matrix (M) T)=matrix (M) (T.map f) := matrix_translate c.E g T
  have hR := comparisonRepMatrix_apply c hc a
  have hm : (T.map f-T)*R=comparisonDefectMatrix c hc a g := by
    change ((comparisonOperator P (c.operator*Q)).map f - comparisonOperator P (c.operator*Q))*R=_
    have hstar (x : D) : f (star x)=star (f x) := IsometricAction.PreservesStar.map_star (α:=translateAction c) g x
    have hp : f P=P := translate_evenProjection c g
    have he := comparisonOperator_map_defect f hstar P c.operator a.val.2
      (evenRep c (Matrix2.entry X a.val.1 0 0)) (evenRep c (Matrix2.entry X a.val.1 0 1))
      (evenRep c (Matrix2.entry X a.val.1 1 0)) (evenRep c (Matrix2.entry X a.val.1 1 1)) hp
    exact (congrArg (fun Z => ((comparisonOperator P (c.operator*Q)).map f -
      comparisonOperator P (c.operator*Q))*Z) hR).trans he
  change ((TripleModule.equiv c.E).translate g (matrix (M) T)-matrix (M) T)*matrix (M) R=_
  calc
    _ = (matrix (M) (T.map f)-matrix (M) T)*matrix (M) R :=
      congrArg (fun S => (S-matrix (M) T)*matrix (M) R) htr
    _ = matrix (M) (T.map f-T)*matrix (M) R :=
      congrArg (fun S => S*matrix (M) R) (matrix_sub (M) _ _).symm
    _ = matrix (M) ((T.map f-T)*R) := (matrix_mul (M) _ _).symm
    _ = _ := congrArg (matrix (M)) hm

omit [IsTopologicalGroup G] in
theorem comparison_equivariance_compact (a : A) (g : G) :
    (((TripleModule.equiv c.E).translate g (comparisonOp c)-comparisonOp c)*comparisonAdjRep c hc a).val∈(W).compactOperators := by
  have he (b : X.alg.carrier) :
      (star (comparisonOpDefect c g)*evenRep c b).val∈(M).compactOperators := by
    rw [comparisonDefect_even c hc]
    exact (M).mul_adjointable_mem_compact P
      ((M).adjointable_mul_mem_compact Q (opDefect_rep_compact c g b))
  rw [comparison_defect_formula]
  apply matrix_compact
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [comparisonDefectMatrix] <;>
    first | exact (M).compactOperators.zero_mem
          | exact comparisonDefect_first c hc a g
          | exact he _

theorem comparison_equivariance_continuous (a : A) :
    Continuous fun g => (((TripleModule.equiv c.E).translate g (comparisonOp c)-comparisonOp c)*
      comparisonAdjRep c hc a).val := by
  simp only [comparison_defect_formula c hc a, matrixCLM_apply]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.comp (blockCLM (M) i j).continuous
  apply Continuous.comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;>
    simp only [comparisonDefectMatrix] <;>
    first | exact continuous_const
          | exact comparisonDefect_first_continuous c hc a
          | simp only [comparisonDefect_even c hc]
            exact (continuous_const.mul (opDefect_rep_continuous c _)).mul continuous_const


end Bost.KK.Factorization
