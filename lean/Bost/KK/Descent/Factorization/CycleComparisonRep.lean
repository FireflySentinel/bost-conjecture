module

public import Bost.KK.Descent.Factorization.CycleComparisonRepresentation
public import Bost.KK.Descent.Factorization.ComparisonMatrixCongr

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => (EquivariantHilbertModule.hilbert (TripleModule.equiv c.E))

set_option backward.isDefEq.respectTransparency false

local instance cycleComparisonQuotientCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleComparisonQuotientRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleComparisonQuotientRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def comparisonOpMatrix : Matrix (Fin 3) (Fin 3) D :=
  comparisonOperator P (c.operator*(1-P))

def comparisonOp : (W).adjointable := matrix (M) (comparisonOpMatrix c)

def comparisonGrading : (W).adjointable := matrix (M) comparisonGrade

theorem comparisonOp_star : star (comparisonOp c)=comparisonOp c := by
  rw [comparisonOp,matrix_star,comparisonOpMatrix,comparisonOperator_star]

theorem comparisonGrading_star : star (comparisonGrading c)=comparisonGrading c := by
  rw [comparisonGrading,matrix_star,comparisonGrade_star]

theorem comparisonGrading_sq : comparisonGrading c*comparisonGrading c=1 := by
  rw [comparisonGrading,← matrix_mul,comparisonGrade_square,matrix_one]

theorem comparisonGrading_even (a : A) :
    comparisonGrading c * comparisonAdjRep c hc a = comparisonAdjRep c hc a * comparisonGrading c := by
  change matrix (M) comparisonGrade * matrix (M) (comparisonRepMatrix c hc a) =
    matrix (M) (comparisonRepMatrix c hc a) * matrix (M) comparisonGrade
  rw [← matrix_mul,← matrix_mul,comparisonRepMatrix_apply,comparisonRep_even]

theorem comparisonOp_odd : comparisonGrading c*comparisonOp c= -(comparisonOp c*comparisonGrading c) := by
  rw [comparisonGrading,comparisonOp,← matrix_mul,comparisonOpMatrix,comparisonOperator_odd,matrix_neg,matrix_mul]

abbrev comparisonQ : Matrix (Fin 3) (Fin 3) D →+* Matrix (Fin 3) (Fin 3) (cycleQuotient c) :=
  (q c).toRingHom.mapMatrix

theorem comparisonQ_op :
    comparisonQ c (comparisonOpMatrix c) =
      comparisonOperator ((quotientPair c hc).rowOp 0) ((quotientPair c hc).rowOp 1) := by
  change (comparisonOpMatrix c).map (q c).toRingHom = _
  rw [comparisonOpMatrix,comparisonOperator_map (q c).toRingHom (map_star (q c)),map_mul,map_sub,map_one]
  rfl

theorem comparisonQ_rep (a : A) :
    comparisonQ c (comparisonRepMatrix c hc a) =
      comparisonQuotientRep (quotientPair c hc) (Matrix2.entry X a.val.1) := by
  change (comparisonRepMatrix c hc a).map (q c).toRingHom = _
  rw [comparisonRepMatrix_apply,comparisonRep_map (q c).toRingHom]
  change comparisonRep (q c a.val.2) _ _ _ _ = _
  have h : q c a.val.2=q c (liftMatrix c a.val.1) := a.property
  have h₁ := h.trans (quotient_liftMatrix c hc a.val.1)
  have hp (z : X.alg.carrier) : q c (evenRep c z)=(quotientPair c hc).positiveEntry z := by
    change q c (P*repHom c z)=q c P*q c (repHom c z)
    exact map_mul (q c) _ _
  exact comparisonRep_congr h₁ (hp (Matrix2.entry X a.val.1 0 0))
    (hp (Matrix2.entry X a.val.1 0 1)) (hp (Matrix2.entry X a.val.1 1 0))
    (hp (Matrix2.entry X a.val.1 1 1))

theorem comparisonQ_compact (U : Matrix (Fin 3) (Fin 3) D) (h : comparisonQ c U=0) :
    (matrix (M) U).val ∈ (W).compactOperators := by
  apply matrix_compact
  intro i j
  have hq : q c (U i j)=0 := congrArg (fun Z : Matrix (Fin 3) (Fin 3) (cycleQuotient c) => Z i j) h
  exact (Uniqueness.mem_compactIdealReal c.toKasparovCycle _).mp
    ((ClosedStarIdeal.quotientStarHom_eq_zero _).mp hq)

theorem comparison_commutator (a : A) :
    (comparisonOp c*comparisonAdjRep c hc a-comparisonAdjRep c hc a*comparisonOp c).val∈(W).compactOperators := by
  change (matrix (M) (comparisonOpMatrix c)*matrix (M) (comparisonRepMatrix c hc a)-
    matrix (M) (comparisonRepMatrix c hc a)*matrix (M) (comparisonOpMatrix c)).val∈_
  rw [← matrix_mul,← matrix_mul,← matrix_sub]
  apply comparisonQ_compact
  rw [map_sub,map_mul,map_mul,comparisonQ_op c hc,comparisonQ_rep c hc,comparisonQuotient_comm,sub_self]

theorem comparison_square (a : A) :
    ((comparisonOp c*comparisonOp c-1)*comparisonAdjRep c hc a).val∈(W).compactOperators := by
  change ((matrix (M) (comparisonOpMatrix c)*matrix (M) (comparisonOpMatrix c)-1)*
    matrix (M) (comparisonRepMatrix c hc a)).val∈_
  rw [← matrix_mul,← matrix_one (M),← matrix_sub,← matrix_mul]
  apply comparisonQ_compact
  rw [map_mul,map_sub,map_mul,map_one,comparisonQ_op c hc,comparisonQ_rep c hc,sub_mul,one_mul,
    comparisonQuotient_square,sub_self]

end Bost.KK.Factorization
