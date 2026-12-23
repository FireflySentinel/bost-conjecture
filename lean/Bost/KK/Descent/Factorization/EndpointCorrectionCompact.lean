module

public import Bost.KK.Descent.Factorization.EndpointCorrectionBase

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group TripleModule


universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointCorrectionCompactCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointCorrectionCompactRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

private theorem correction_matrix_zero {R : Type*} [Ring R] [StarRing R] (p q a : R)
    (hp : star p=p) (hpq : p*q=0) :
    comparisonOperator p 0*comparisonRep (q*a) 0 0 0 (p*a)=0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonOperator,comparisonRep,Matrix.mul_apply,Fin.sum_univ_three,hp,← mul_assoc,hpq]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonOneCorrection_right (a : X.alg.carrier) :
    (comparisonOneCorrection c).val*(comparisonAdjRep c hc ((cycleDiag c hc 1).toHom a)).val ∈ (W).compactOperators := by
  let T := comparisonOperator P 0
  let R := comparisonRepMatrix c hc ((cycleDiag c hc 1).toHom a)
  have hR : R=comparisonRep (Q*repHom c a) 0 0 0 (evenRep c a) := comparisonDiag_rep_one c hc a
  have hprod : T*R=0 :=
    (congrArg (fun z => T*z) hR).trans (correction_matrix_zero P Q (repHom c a)
      (evenProjection_star c) (projection_cross_zero c).1)
  have h : matrix (M) T*matrix (M) R=0 :=
    (matrix_mul (M) T R).symm.trans ((congrArg (matrix (M)) hprod).trans (matrix_zero (M)))
  have h' : (matrix (M) T).val*(matrix (M) R).val=0 := congrArg (fun S : (W).adjointable => S.val) h
  change -(matrix (M) T).val*(matrix (M) R).val ∈ _
  rw [neg_mul,h',neg_zero]
  exact (W).compactOperators.zero_mem

private theorem correction_matrix_zero_left {R : Type*} [Ring R] [StarRing R] (p q a : R)
    (hp : star p=p) (hqp : q*p=0) (hcomm : a*p=p*a) :
    comparisonRep (q*a) 0 0 0 (p*a)*comparisonOperator p 0=0 := by
  have h : q*a*p=0 := by rw [mul_assoc,hcomm,← mul_assoc,hqp,zero_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [comparisonRep,comparisonOperator,Matrix.mul_apply,Fin.sum_univ_three,hp,h]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonOneCorrection_left (a : X.alg.carrier) :
    (comparisonAdjRep c hc ((cycleDiag c hc 1).toHom a)).val*(comparisonOneCorrection c).val ∈ (W).compactOperators := by
  let T := comparisonOperator P 0
  let R := comparisonRepMatrix c hc ((cycleDiag c hc 1).toHom a)
  have hR : R=comparisonRep (Q*repHom c a) 0 0 0 (evenRep c a) := comparisonDiag_rep_one c hc a
  have hprod : R*T=0 :=
    (congrArg (fun z => z*T) hR).trans (correction_matrix_zero_left P Q (repHom c a)
      (evenProjection_star c) (projection_cross_zero c).2 (evenProjection_comm c a).symm)
  have h : matrix (M) R*matrix (M) T=0 :=
    (matrix_mul (M) R T).symm.trans ((congrArg (matrix (M)) hprod).trans (matrix_zero (M)))
  have h' : (matrix (M) R).val*(matrix (M) T).val=0 := congrArg (fun S : (W).adjointable => S.val) h
  change (matrix (M) R).val*(-(matrix (M) T).val) ∈ _
  rw [mul_neg,h',neg_zero]
  exact (W).compactOperators.zero_mem

end Bost.KK.Factorization
