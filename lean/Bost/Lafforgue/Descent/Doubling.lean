module

public import Bost.Lafforgue.Descent.IndexMain
public import Bost.Lafforgue.Descent.Pow
public import Bost.Lafforgue.Descent.RegularIndex

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact Bost.TopK
  Bost.Spec

namespace Bost.Lafforgue


universe w w₁ w₂

structure DescCycle (A' : Type*) [NonUnitalNormedRing A'] [NormedSpace ℂ A'] (B' : Type*)
    [NonUnitalNormedRing B'] [NormedSpace ℂ B'] where
  Z : BanachPair.{0, _, w, w} ℂ B'
  rep : A' →L[ℂ] Z.Operator
  rep_module (a : A') : Z.IsModuleOperator (rep a)
  rep_mul (a b : A') : rep (a * b) = composeOperator (rep a) (rep b)
  grading : Z.Operator
  grading_module : Z.IsModuleOperator grading
  grading_sq : composeOperator grading grading = operatorId Z
  grading_rep (a : A') : composeOperator grading (rep a) = composeOperator (rep a) grading
  op : Z.Operator
  op_module : Z.IsModuleOperator op
  op_odd : composeOperator grading op = -composeOperator op grading
  commutator (a : A') :
    composeOperator op (rep a) - composeOperator (rep a) op ∈ Z.compactOperators
  square (a : A') :
    composeOperator (composeOperator op op - operatorId Z) (rep a) ∈ Z.compactOperators

variable {A' : Type*} [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A']
  [SMulCommClass ℂ A' A'] [CompleteSpace A']
  {B' : Type*} [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B']
  [SMulCommClass ℂ B' B'] [CompleteSpace B']
  {B'' : Type*} [NonUnitalNormedRing B''] [NormedSpace ℂ B''] [IsScalarTower ℂ B'' B'']
  [SMulCommClass ℂ B'' B''] [CompleteSpace B'']

local infixr:80 " ∘ₒ " => composeOperator

namespace DescCycle

variable (c : DescCycle.{w} A' B')

def repTilde (t : BanachUnitization ℂ A') : c.Z.Operator :=
  scalarQuotient ℂ (I := A') t • operatorId c.Z + c.rep (idealPart t)

end DescCycle

section OperatorMatrices

variable {B' : Type*} [NonUnitalNormedRing B'] [NormedSpace ℂ B']
  (E : BanachPair ℂ B') {κ : Type} [Fintype κ] [DecidableEq κ]

def moduleOpAddHom : E.moduleOperatorAlgebra →+ E.Operator where
  toFun T := E.operatorComponents T
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem moduleOpAddHom_mk (T : E.Operator) (hT : E.IsModuleOperator T) :
    moduleOpAddHom E (E.moduleOperator T hT) = T := rfl

@[simp] theorem moduleOpAddHom_mul (T S : E.moduleOperatorAlgebra) :
    moduleOpAddHom E (T * S) = composeOperator (moduleOpAddHom E T) (moduleOpAddHom E S) := rfl

@[simp] theorem moduleOpAddHom_one :
    moduleOpAddHom E (1 : E.moduleOperatorAlgebra) = operatorId E := rfl

@[simp] theorem moduleOpAddHom_smul (a : ℂ) (T : E.moduleOperatorAlgebra) :
    moduleOpAddHom E (a • T) = a • moduleOpAddHom E T := rfl

def moduleMatOp (M : Matrix κ κ E.moduleOperatorAlgebra) : (powPair E κ).Operator :=
  matOp fun i j => moduleOpAddHom E (M i j)

set_option backward.isDefEq.respectTransparency false in
theorem moduleMatOp_comp (M N : Matrix κ κ E.moduleOperatorAlgebra) :
    moduleMatOp E (M * N) = composeOperator (moduleMatOp E M) (moduleMatOp E N) := by
  unfold moduleMatOp
  rw [compose_matOp]
  congr 1
  apply Matrix.ext
  intro i j
  change moduleOpAddHom E (∑ k, M i k * N k j) = _
  simp only [map_sum, moduleOpAddHom_mul]

set_option backward.isDefEq.respectTransparency false in
theorem moduleMatOp_sub (M N : Matrix κ κ E.moduleOperatorAlgebra) :
    moduleMatOp E (M - N) = moduleMatOp E M - moduleMatOp E N := by
  unfold moduleMatOp
  rw [← matOp_sub]
  congr 1

theorem moduleMatOp_module (M : Matrix κ κ E.moduleOperatorAlgebra) :
    (powPair E κ).IsModuleOperator (moduleMatOp E M) :=
  isModuleOperator_matOp fun i j => (M i j).property

theorem moduleMatOp_compact (M : Matrix κ κ E.moduleOperatorAlgebra)
    (hM : ∀ i j, M i j ∈ E.compactOperatorIdeal) :
    moduleMatOp E M ∈ (powPair E κ).compactOperators :=
  matOp_mem_compact fun i j => (E.mem_compactOperatorIdeal _).mp (hM i j)

end OperatorMatrices

namespace DescCycle

variable (c : DescCycle.{w} A' B')

local notation "R" => c.Z.moduleOperatorAlgebra

def repR (a : A') : R := c.Z.moduleOperator (c.rep a) (c.rep_module a)

def gradingR : R := c.Z.moduleOperator c.grading c.grading_module

def opR : R := c.Z.moduleOperator c.op c.op_module

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
@[simp] theorem repR_add (a b : A') : c.repR (a + b) = c.repR a + c.repR b := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact map_add c.rep a b

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
@[simp] theorem repR_smul (r : ℂ) (a : A') : c.repR (r • a) = r • c.repR a := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact map_smul c.rep r a

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
@[simp] theorem repR_mul (a b : A') : c.repR (a * b) = c.repR a * c.repR b := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact c.rep_mul a b

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
@[simp] theorem repR_zero : c.repR 0 = 0 := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact map_zero c.rep

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem gradingR_sq : c.gradingR * c.gradingR = 1 := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact c.grading_sq

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem gradingR_rep (a : A') : c.gradingR * c.repR a = c.repR a * c.gradingR := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact c.grading_rep a

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem gradingR_odd : c.gradingR * c.opR = -(c.opR * c.gradingR) := by
  apply Subtype.ext
  apply c.Z.operatorComponents_injective
  exact c.op_odd

def repTildeR (d : BanachUnitization ℂ A') : R :=
  scalarQuotient ℂ (I := A') d • (1 : R) + c.repR (idealPart d)

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
@[simp] theorem moduleOpAddHom_repTildeR (d : BanachUnitization ℂ A') :
    moduleOpAddHom c.Z (c.repTildeR d) = c.repTilde d := rfl

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem repTildeR_mul (d e : BanachUnitization ℂ A') :
    c.repTildeR (d * e) = c.repTildeR d * c.repTildeR e := by
  simp only [repTildeR, map_mul, idealPart_apply, unitization_mul, Unitization.snd_mul,
    scalarQuotient_apply, c.repR_add, c.repR_smul, c.repR_mul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

def plusR : R := (1 / 2 : ℂ) • ((1 : R) + c.gradingR)
def minusR : R := (1 / 2 : ℂ) • ((1 : R) - c.gradingR)
def fwdR : R := c.minusR * (c.opR * c.plusR)
def bwdR : R := c.plusR * (c.opR * c.minusR)

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem plusR_sq : c.plusR * c.plusR = c.plusR := by
  simp only [plusR, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
    one_mul, mul_one, gradingR_sq]
  module

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem minusR_sq : c.minusR * c.minusR = c.minusR := by
  simp only [minusR, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    one_mul, mul_one, gradingR_sq]
  module

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem plusR_rep (a : A') : c.plusR * c.repR a = c.repR a * c.plusR := by
  simp [plusR, add_mul, mul_add, gradingR_rep]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem minusR_rep (a : A') : c.minusR * c.repR a = c.repR a * c.minusR := by
  simp [minusR, sub_mul, mul_sub, gradingR_rep]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem plusR_opR : c.plusR * c.opR = c.opR * c.minusR := by
  simp only [plusR, minusR, smul_mul_assoc, mul_smul_comm, add_mul, one_mul,
    mul_one, gradingR_odd, sub_eq_add_neg, mul_add]
  exact congrArg (fun T : R => (1 / 2 : ℂ) • (c.opR + T))
    (mul_neg c.opR c.gradingR).symm

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem minusR_opR : c.minusR * c.opR = c.opR * c.plusR := by
  simp only [plusR, minusR, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul,
    mul_one, gradingR_odd, sub_neg_eq_add]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem fwdR_plusR : c.fwdR * c.plusR = c.fwdR := by
  simp [fwdR, mul_assoc, plusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem minusR_fwdR : c.minusR * c.fwdR = c.fwdR := by
  simp [fwdR, ← mul_assoc, minusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bwdR_minusR : c.bwdR * c.minusR = c.bwdR := by
  simp [bwdR, mul_assoc, minusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem plusR_bwdR : c.plusR * c.bwdR = c.bwdR := by
  simp [bwdR, ← mul_assoc, plusR_sq]

def bigFR : Matrix (Fin 2) (Fin 2) R :=
  !![c.fwdR, -(c.minusR - c.fwdR * c.bwdR);
    c.plusR - c.bwdR * c.fwdR, (2 : ℂ) • c.bwdR - c.bwdR * (c.fwdR * c.bwdR)]

def bigGR : Matrix (Fin 2) (Fin 2) R :=
  !![(2 : ℂ) • c.bwdR - c.bwdR * (c.fwdR * c.bwdR), c.plusR - c.bwdR * c.fwdR;
    -(c.minusR - c.fwdR * c.bwdR), c.fwdR]

def projXR : Matrix (Fin 2) (Fin 2) R := !![c.plusR, 0; 0, c.minusR]
def projYR : Matrix (Fin 2) (Fin 2) R := !![c.minusR, 0; 0, c.plusR]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bigFR_mul_bigGR : c.bigFR * c.bigGR = c.projYR := by
  have hp (x : R) : c.plusR * (c.plusR * x) = c.plusR * x := by rw [← mul_assoc, c.plusR_sq]
  have hq (x : R) : c.minusR * (c.minusR * x) = c.minusR * x := by rw [← mul_assoc, c.minusR_sq]
  have hqa (x : R) : c.minusR * (c.fwdR * x) = c.fwdR * x := by rw [← mul_assoc, c.minusR_fwdR]
  have hap (x : R) : c.fwdR * (c.plusR * x) = c.fwdR * x := by rw [← mul_assoc, c.fwdR_plusR]
  have hpb (x : R) : c.plusR * (c.bwdR * x) = c.bwdR * x := by rw [← mul_assoc, c.plusR_bwdR]
  have hbq (x : R) : c.bwdR * (c.minusR * x) = c.bwdR * x := by rw [← mul_assoc, c.bwdR_minusR]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bigFR, bigGR, projYR, two_smul] <;>
    noncomm_ring [c.plusR_sq, c.minusR_sq, c.fwdR_plusR, c.minusR_fwdR, c.bwdR_minusR,
      c.plusR_bwdR, hp, hq, hqa, hap, hpb, hbq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bigGR_mul_bigFR : c.bigGR * c.bigFR = c.projXR := by
  have hp (x : R) : c.plusR * (c.plusR * x) = c.plusR * x := by rw [← mul_assoc, c.plusR_sq]
  have hq (x : R) : c.minusR * (c.minusR * x) = c.minusR * x := by rw [← mul_assoc, c.minusR_sq]
  have hqa (x : R) : c.minusR * (c.fwdR * x) = c.fwdR * x := by rw [← mul_assoc, c.minusR_fwdR]
  have hap (x : R) : c.fwdR * (c.plusR * x) = c.fwdR * x := by rw [← mul_assoc, c.fwdR_plusR]
  have hpb (x : R) : c.plusR * (c.bwdR * x) = c.bwdR * x := by rw [← mul_assoc, c.plusR_bwdR]
  have hbq (x : R) : c.bwdR * (c.minusR * x) = c.bwdR * x := by rw [← mul_assoc, c.bwdR_minusR]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bigFR, bigGR, projXR, two_smul] <;>
    noncomm_ring [c.plusR_sq, c.minusR_sq, c.fwdR_plusR, c.minusR_fwdR, c.bwdR_minusR,
      c.plusR_bwdR, hp, hq, hqa, hap, hpb, hbq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bigFR_mul_projXR : c.bigFR * c.projXR = c.bigFR := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bigFR, projXR, sub_mul, mul_assoc,
      c.plusR_sq, c.minusR_sq, c.fwdR_plusR,
      c.bwdR_minusR]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem projYR_sq : c.projYR * c.projYR = c.projYR := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, projYR, c.plusR_sq, c.minusR_sq]


omit [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem repTildeR_add (d e : BanachUnitization ℂ A') :
    c.repTildeR (d + e) = c.repTildeR d + c.repTildeR e := by
  simp [repTildeR, map_add, add_smul]
  abel

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
@[simp] theorem repTildeR_zero : c.repTildeR 0 = 0 := by simp [repTildeR]

omit [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem repTildeR_sum {ι : Type*} (S : Finset ι) (f : ι → BanachUnitization ℂ A') :
    c.repTildeR (∑ i ∈ S, f i) = ∑ i ∈ S, c.repTildeR (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, c.repTildeR_add, ih]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem plusR_repTilde (d : BanachUnitization ℂ A') :
    c.plusR * c.repTildeR d = c.repTildeR d * c.plusR := by
  simp [repTildeR, mul_add, add_mul, plusR_rep]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem minusR_repTilde (d : BanachUnitization ℂ A') :
    c.minusR * c.repTildeR d = c.repTildeR d * c.minusR := by
  simp [repTildeR, mul_add, add_mul, minusR_rep]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def amplR (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2 × κ) (Fin 2 × κ) R :=
  fun u v => if u.2 = v.2 then M u.1 v.1 else 0

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem amplR_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    c.amplR (κ := κ) (M * N) = c.amplR M * c.amplR N := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [amplR, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : a = b
  · subst b
    simp [ite_mul, mul_ite, eq_comm]
  · simp [ite_mul, mul_ite, h, eq_comm]

def repMatR (m : Matrix κ κ (BanachUnitization ℂ A')) :
    Matrix (Fin 2 × κ) (Fin 2 × κ) R :=
  fun u v => if u.1 = v.1 then
    (if u.1 = 0 then c.repTildeR (m u.2 v.2) else scalarQuotient ℂ (I := A') (m u.2 v.2) • (1 : R))
    else 0

omit [DecidableEq κ] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem repMatR_mul (m n : Matrix κ κ (BanachUnitization ℂ A')) :
    c.repMatR (m * n) = c.repMatR m * c.repMatR n := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [repMatR, Matrix.mul_apply, Fintype.sum_prod_type,
      c.repTildeR_mul, c.repTildeR_sum, map_sum,
      Finset.sum_smul, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem amplR_projXR_comm (m : Matrix κ κ (BanachUnitization ℂ A')) :
    c.amplR c.projXR * c.repMatR m = c.repMatR m * c.amplR c.projXR := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [amplR, projXR, repMatR, Matrix.mul_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, Finset.sum_ite_eq', eq_comm, plusR_repTilde]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem amplR_projYR_comm (m : Matrix κ κ (BanachUnitization ℂ A')) :
    c.amplR c.projYR * c.repMatR m = c.repMatR m * c.amplR c.projYR := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [amplR, projYR, repMatR, Matrix.mul_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, Finset.sum_ite_eq', eq_comm, minusR_repTilde]

end DescCycle

namespace DescCycle

variable (c : DescCycle.{w} A' B')

def halfPlus : c.Z.Operator := (1 / 2 : ℂ) • (operatorId c.Z + c.grading)

def halfMinus : c.Z.Operator := (1 / 2 : ℂ) • (operatorId c.Z - c.grading)

def fwd : c.Z.Operator := c.halfMinus ∘ₒ c.op ∘ₒ c.halfPlus

def bwd : c.Z.Operator := c.halfPlus ∘ₒ c.op ∘ₒ c.halfMinus

def bigF : Matrix (Fin 2) (Fin 2) c.Z.Operator :=
  !![c.fwd, -(c.halfMinus - c.fwd ∘ₒ c.bwd);
    c.halfPlus - c.bwd ∘ₒ c.fwd, (2 : ℂ) • c.bwd - c.bwd ∘ₒ c.fwd ∘ₒ c.bwd]

def bigG : Matrix (Fin 2) (Fin 2) c.Z.Operator :=
  !![(2 : ℂ) • c.bwd - c.bwd ∘ₒ c.fwd ∘ₒ c.bwd, c.halfPlus - c.bwd ∘ₒ c.fwd;
    -(c.halfMinus - c.fwd ∘ₒ c.bwd), c.fwd]

def projY : Matrix (Fin 2) (Fin 2) c.Z.Operator := !![c.halfMinus, 0; 0, c.halfPlus]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def ampl (M : Matrix (Fin 2) (Fin 2) c.Z.Operator) : Matrix (Fin 2 × κ) (Fin 2 × κ) c.Z.Operator :=
  fun u v => if u.2 = v.2 then M u.1 v.1 else 0

def repMat (m : Matrix κ κ (BanachUnitization ℂ A')) :
    Matrix (Fin 2 × κ) (Fin 2 × κ) c.Z.Operator :=
  fun u v => if u.1 = v.1 then
    (if u.1 = 0 then c.repTilde (m u.2 v.2) else scalarQuotient ℂ (I := A') (m u.2 v.2) • operatorId c.Z)
    else 0

def dblP (m : Matrix κ κ (BanachUnitization ℂ A')) : (powPair c.Z (Fin 2 × κ)).Operator :=
  matOp (c.ampl c.bigF) ∘ₒ matOp (c.repMat m) ∘ₒ matOp (c.ampl c.bigG)

def dblQ (m : Matrix κ κ (BanachUnitization ℂ A')) : (powPair c.Z (Fin 2 × κ)).Operator :=
  matOp (c.ampl c.projY) ∘ₒ matOp (c.repMat m)

local notation "R" => c.Z.moduleOperatorAlgebra

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem moduleMatOp_bigFR :
    moduleMatOp c.Z (c.amplR (κ := κ) c.bigFR) = matOp (c.ampl c.bigF) := by
  unfold moduleMatOp
  congr 1
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b
  · simp only [amplR, ampl, h, ite_true]
    fin_cases i <;> fin_cases j <;> rfl
  · simp [amplR, ampl, h]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem moduleMatOp_bigGR :
    moduleMatOp c.Z (c.amplR (κ := κ) c.bigGR) = matOp (c.ampl c.bigG) := by
  unfold moduleMatOp
  congr 1
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b
  · simp only [amplR, ampl, h, ite_true]
    fin_cases i <;> fin_cases j <;> rfl
  · simp [amplR, ampl, h]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem moduleMatOp_projYR :
    moduleMatOp c.Z (c.amplR (κ := κ) c.projYR) = matOp (c.ampl c.projY) := by
  unfold moduleMatOp
  congr 1
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b
  · fin_cases i <;> fin_cases j <;> simp [amplR, ampl, h, projYR, projY, plusR, minusR,
      gradingR, halfPlus, halfMinus]
  · simp [amplR, ampl, h]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem moduleMatOp_repMatR (m : Matrix κ κ (BanachUnitization ℂ A')) :
    moduleMatOp c.Z (c.repMatR m) = matOp (c.repMat m) := by
  unfold moduleMatOp
  congr 1
  apply Matrix.ext
  intro u v
  by_cases h : u.1 = v.1
  · by_cases h₀ : v.1 = 0 <;> simp [repMatR, repMat, h, h₀]
  · simp [repMatR, repMat, h]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblP_eq (m : Matrix κ κ (BanachUnitization ℂ A')) :
    c.dblP m = moduleMatOp c.Z (c.amplR c.bigFR * (c.repMatR m * c.amplR c.bigGR)) := by
  rw [dblP, moduleMatOp_comp, moduleMatOp_comp, c.moduleMatOp_bigFR, c.moduleMatOp_repMatR,
    c.moduleMatOp_bigGR]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblQ_eq (m : Matrix κ κ (BanachUnitization ℂ A')) :
    c.dblQ m = moduleMatOp c.Z (c.amplR c.projYR * c.repMatR m) := by
  rw [dblQ, moduleMatOp_comp, c.moduleMatOp_projYR, c.moduleMatOp_repMatR]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblP_module (m : Matrix κ κ (BanachUnitization ℂ A')) :
    (powPair c.Z (Fin 2 × κ)).IsModuleOperator (c.dblP m) := by
  rw [c.dblP_eq]
  exact moduleMatOp_module _ _

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblQ_module (m : Matrix κ κ (BanachUnitization ℂ A')) :
    (powPair c.Z (Fin 2 × κ)).IsModuleOperator (c.dblQ m) := by
  rw [c.dblQ_eq]
  exact moduleMatOp_module _ _

omit [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblP_idem (m : Matrix κ κ (BanachUnitization ℂ A')) (hm : m * m = m) :
    c.dblP m ∘ₒ c.dblP m = c.dblP m := by
  rw [c.dblP_eq, ← moduleMatOp_comp]
  congr 1
  let F := c.amplR (κ := κ) c.bigFR
  let G := c.amplR (κ := κ) c.bigGR
  let P := c.amplR (κ := κ) c.projXR
  let S := c.repMatR m
  have hGF : G * F = P := by
    dsimp [G, F, P]
    rw [← c.amplR_mul, c.bigGR_mul_bigFR]
  have hFP : F * P = F := by
    dsimp [F, P]
    rw [← c.amplR_mul, c.bigFR_mul_projXR]
  have hPS : P * S = S * P := c.amplR_projXR_comm m
  have hSS : S * S = S := by
    dsimp [S]
    rw [← c.repMatR_mul, hm]
  change (F * (S * G)) * (F * (S * G)) = F * (S * G)
  calc
    _ = F * (S * ((G * F) * (S * G))) := by noncomm_ring
    _ = F * (S * ((P * S) * G)) := by rw [hGF]; noncomm_ring
    _ = F * ((S * P) * (S * G)) := by noncomm_ring
    _ = F * ((P * S) * (S * G)) := by rw [← hPS]
    _ = (F * P) * (S * S * G) := by noncomm_ring
    _ = _ := by rw [hFP, hSS]

omit [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblQ_idem (m : Matrix κ κ (BanachUnitization ℂ A')) (hm : m * m = m) :
    c.dblQ m ∘ₒ c.dblQ m = c.dblQ m := by
  rw [c.dblQ_eq, ← moduleMatOp_comp]
  congr 1
  let P := c.amplR (κ := κ) c.projYR
  let S := c.repMatR m
  have hPP : P * P = P := by
    dsimp [P]
    rw [← c.amplR_mul, c.projYR_sq]
  have hPS : P * S = S * P := c.amplR_projYR_comm m
  have hSS : S * S = S := by
    dsimp [S]
    rw [← c.repMatR_mul, hm]
  change (P * S) * (P * S) = P * S
  calc
    _ = P * ((S * P) * S) := by noncomm_ring
    _ = (P * P) * (S * S) := by rw [← hPS]; noncomm_ring
    _ = _ := by rw [hPP, hSS]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem continuous_repTilde : Continuous c.repTilde :=
  ((scalarQuotient ℂ (I := A')).continuous.smul continuous_const).add
    (c.rep.continuous.comp idealPart.continuous)

omit [Fintype κ] [DecidableEq κ] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem continuous_repMat : Continuous (c.repMat (κ := κ)) := by
  refine continuous_pi fun u => continuous_pi fun v => ?_
  have hcont : Continuous fun m : Matrix κ κ (BanachUnitization ℂ A') => m u.2 v.2 :=
    (continuous_apply v.2).comp (continuous_apply u.2)
  by_cases h : u.1 = v.1
  · by_cases h₀ : v.1 = 0
    · simp only [repMat, h, h₀, ite_true]
      exact c.continuous_repTilde.comp hcont
    · simp only [repMat, h, h₀, ite_true, ite_false]
      exact ((scalarQuotient ℂ (I := A')).continuous.comp hcont).smul continuous_const
  · simp only [repMat, h, ite_false]
    exact continuous_const

omit [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem continuous_composeOperator {E : BanachPair ℂ B'} {X : Type*} [TopologicalSpace X]
    {f g : X → E.Operator} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => composeOperator (f x) (g x) :=
  ((continuous_fst.comp hg).clm_comp (continuous_fst.comp hf)).prodMk
    ((continuous_snd.comp hf).clm_comp (continuous_snd.comp hg))

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem continuous_dblP : Continuous (c.dblP (κ := κ)) := by
  unfold dblP
  exact continuous_composeOperator continuous_const
    (continuous_composeOperator (continuous_matOp.comp c.continuous_repMat) continuous_const)

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem continuous_dblQ : Continuous (c.dblQ (κ := κ)) := by
  unfold dblQ
  exact continuous_composeOperator continuous_const (continuous_matOp.comp c.continuous_repMat)

local notation "J" => c.Z.compactOperatorIdeal
local notation "CR" => (c.Z.compactOperatorIdeal.ringCon.Quotient)

def compactQuot : R →+* CR := c.Z.compactOperatorIdeal.ringCon.mk'

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem compactQuot_eq {x y : R} (h : x - y ∈ J) :
    c.compactQuot x = c.compactQuot y :=
  Quotient.sound' (((J).rel_iff x y).2 h)

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem mem_compactIdeal_of_quot_zero {x : R} (h : c.compactQuot x = 0) : x ∈ J :=
  ((J).mem_iff x).2 (Quotient.eq'.1 h)

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem compactQuot_scalar_comm (r : ℂ) (x : R) :
    c.compactQuot (r • (1 : R)) * c.compactQuot x =
    c.compactQuot x * c.compactQuot (r • (1 : R)) := by
  rw [← map_mul, ← map_mul]
  congr 1
  simp

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_opR_rep (a : A') :
    c.compactQuot c.opR * c.compactQuot (c.repR a) =
      c.compactQuot (c.repR a) * c.compactQuot c.opR := by
  rw [← map_mul, ← map_mul]
  exact c.compactQuot_eq ((c.Z.mem_compactOperatorIdeal _).mpr (c.commutator a))

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_square_rep (a : A') :
    (c.compactQuot c.opR * c.compactQuot c.opR) * c.compactQuot (c.repR a) =
      c.compactQuot (c.repR a) := by
  have h : (c.opR * c.opR - 1) * c.repR a ∈ J := (c.Z.mem_compactOperatorIdeal _).mpr (c.square a)
  have hq : c.compactQuot ((c.opR * c.opR - 1) * c.repR a) = 0 :=
    (c.compactQuot_eq (show (c.opR * c.opR - 1) * c.repR a - 0 ∈ J by simpa using h)).trans (map_zero _)
  simpa only [map_mul, map_sub, map_one, sub_mul, one_mul, sub_eq_zero] using hq

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_plusR_rep (a : A') :
    c.compactQuot c.plusR * c.compactQuot (c.repR a) =
      c.compactQuot (c.repR a) * c.compactQuot c.plusR := by
  rw [← map_mul, ← map_mul, c.plusR_rep]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_minusR_rep (a : A') :
    c.compactQuot c.minusR * c.compactQuot (c.repR a) =
      c.compactQuot (c.repR a) * c.compactQuot c.minusR := by
  rw [← map_mul, ← map_mul, c.minusR_rep]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem fwdR_eq : c.fwdR = c.opR * c.plusR := by
  unfold fwdR
  rw [← mul_assoc, c.minusR_opR, mul_assoc, c.plusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bwdR_eq : c.bwdR = c.opR * c.minusR := by
  unfold bwdR
  rw [← mul_assoc, c.plusR_opR, mul_assoc, c.minusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem fwdR_bwdR : c.fwdR * c.bwdR = c.opR * c.opR * c.minusR := by
  rw [c.fwdR_eq, c.bwdR_eq]
  calc
    _ = c.opR * ((c.plusR * c.opR) * c.minusR) := by noncomm_ring
    _ = (c.opR * c.opR) * (c.minusR * c.minusR) := by rw [c.plusR_opR]; noncomm_ring
    _ = _ := by rw [c.minusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bwdR_fwdR : c.bwdR * c.fwdR = c.opR * c.opR * c.plusR := by
  rw [c.fwdR_eq, c.bwdR_eq]
  calc
    _ = c.opR * ((c.minusR * c.opR) * c.plusR) := by noncomm_ring
    _ = (c.opR * c.opR) * (c.plusR * c.plusR) := by rw [c.minusR_opR]; noncomm_ring
    _ = _ := by rw [c.plusR_sq]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_fwdR_rep (a : A') :
    c.compactQuot c.fwdR * c.compactQuot (c.repR a) =
      c.compactQuot (c.repR a) * c.compactQuot c.fwdR := by
  rw [c.fwdR_eq, map_mul, mul_assoc, c.quot_plusR_rep, ← mul_assoc, c.quot_opR_rep, mul_assoc]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_bwdR_rep (a : A') :
    c.compactQuot c.bwdR * c.compactQuot (c.repR a) =
      c.compactQuot (c.repR a) * c.compactQuot c.bwdR := by
  rw [c.bwdR_eq, map_mul, mul_assoc, c.quot_minusR_rep, ← mul_assoc, c.quot_opR_rep, mul_assoc]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_plus_defect_rep (a : A') :
    c.compactQuot (c.plusR - c.bwdR * c.fwdR) * c.compactQuot (c.repR a) = 0 := by
  rw [c.bwdR_fwdR, map_sub, map_mul, map_mul, sub_mul, c.quot_plusR_rep,
    mul_assoc, c.quot_plusR_rep, ← mul_assoc, c.quot_square_rep, sub_self]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem quot_rep_minus_defect (a : A') :
    c.compactQuot (c.repR a) * c.compactQuot (c.minusR - c.fwdR * c.bwdR) = 0 := by
  let r := c.compactQuot (c.repR a)
  let p := c.compactQuot c.minusR
  let f := c.compactQuot c.fwdR
  let b := c.compactQuot c.bwdR
  let t := c.compactQuot c.opR
  have hp : p * r = r * p := c.quot_minusR_rep a
  have hf : f * r = r * f := c.quot_fwdR_rep a
  have hb : b * r = r * b := c.quot_bwdR_rep a
  have ht : t * t * r = r := c.quot_square_rep a
  have hfb : f * b = t * t * p := by
    dsimp [f,b,t,p]
    rw [← map_mul, ← map_mul, ← map_mul, c.fwdR_bwdR]
  have hz : (p - f * b) * r = 0 := by
    calc
      _ = p * r - (t * t) * (p * r) := by rw [hfb]; noncomm_ring
      _ = (r - (t * t) * r) * p := by rw [hp]; noncomm_ring
      _ = _ := by rw [ht, sub_self, zero_mul]
  rw [map_sub, map_mul]
  change r * (p - f * b) = 0
  calc
    _ = r * p - (r * f) * b := by noncomm_ring
    _ = p * r - f * (r * b) := by rw [← hp, ← hf]; noncomm_ring
    _ = (p - f * b) * r := by rw [← hb]; noncomm_ring
    _ = _ := hz

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem amplR_mul_repMatR_apply (M : Matrix (Fin 2) (Fin 2) R)
    (m : Matrix κ κ (BanachUnitization ℂ A')) (u v : Fin 2 × κ) :
    (c.amplR M * c.repMatR m : Matrix (Fin 2 × κ) (Fin 2 × κ) R) u v =
      M u.1 v.1 * (if v.1 = 0 then c.repTildeR (m u.2 v.2)
        else scalarQuotient ℂ (I := A') (m u.2 v.2) • (1 : R)) := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  simp [amplR, repMatR, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
    eq_comm]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem repMatR_mul_amplR_apply (M : Matrix (Fin 2) (Fin 2) R)
    (m : Matrix κ κ (BanachUnitization ℂ A')) (u v : Fin 2 × κ) :
    (c.repMatR m * c.amplR M : Matrix (Fin 2 × κ) (Fin 2 × κ) R) u v =
      (if u.1 = 0 then c.repTildeR (m u.2 v.2)
        else scalarQuotient ℂ (I := A') (m u.2 v.2) • (1 : R)) * M u.1 v.1 := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  simp [amplR, repMatR, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite,
    eq_comm]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem bigFR_repMatR_quot_comm (m : Matrix κ κ (BanachUnitization ℂ A')) :
    c.compactQuot.mapMatrix (c.amplR c.bigFR * c.repMatR m) =
      c.compactQuot.mapMatrix (c.repMatR m * c.amplR c.bigFR) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  change c.compactQuot ((c.amplR c.bigFR * c.repMatR m : Matrix (Fin 2 × κ) (Fin 2 × κ) R) (i,a) (j,b)) =
    c.compactQuot ((c.repMatR m * c.amplR c.bigFR : Matrix (Fin 2 × κ) (Fin 2 × κ) R) (i,a) (j,b))
  rw [c.amplR_mul_repMatR_apply, c.repMatR_mul_amplR_apply]
  let d := m a b
  let s := scalarQuotient ℂ (I := A') d • (1 : R)
  fin_cases i <;> fin_cases j
  · change c.compactQuot (c.fwdR * c.repTildeR d) = c.compactQuot (c.repTildeR d * c.fwdR)
    simp only [repTildeR, map_mul, map_add, mul_add, add_mul]
    change c.compactQuot c.fwdR * c.compactQuot s +
      c.compactQuot c.fwdR * c.compactQuot (c.repR (idealPart d)) =
        c.compactQuot s * c.compactQuot c.fwdR + c.compactQuot (c.repR (idealPart d)) * c.compactQuot c.fwdR
    rw [c.quot_fwdR_rep, c.compactQuot_scalar_comm]
  · let k := c.minusR - c.fwdR * c.bwdR
    change c.compactQuot (-k * s) = c.compactQuot (c.repTildeR d * -k)
    simp only [repTildeR, map_mul, map_neg, map_add, neg_mul, mul_neg, add_mul]
    change -(c.compactQuot k * c.compactQuot s) =
      -(c.compactQuot s * c.compactQuot k) + -(c.compactQuot (c.repR (idealPart d)) * c.compactQuot k)
    have hz : c.compactQuot (c.repR (idealPart d)) * c.compactQuot k = 0 :=
      c.quot_rep_minus_defect (idealPart d)
    have hs : c.compactQuot s * c.compactQuot k = c.compactQuot k * c.compactQuot s :=
      c.compactQuot_scalar_comm _ k
    rw [hz, neg_zero, add_zero]
    exact congrArg Neg.neg hs.symm
  · let k := c.plusR - c.bwdR * c.fwdR
    change c.compactQuot (k * c.repTildeR d) = c.compactQuot (s * k)
    simp only [repTildeR, map_mul, map_add, mul_add]
    change c.compactQuot k * c.compactQuot s +
      c.compactQuot k * c.compactQuot (c.repR (idealPart d)) = c.compactQuot s * c.compactQuot k
    have hz : c.compactQuot k * c.compactQuot (c.repR (idealPart d)) = 0 :=
      c.quot_plus_defect_rep (idealPart d)
    have hs : c.compactQuot s * c.compactQuot k = c.compactQuot k * c.compactQuot s :=
      c.compactQuot_scalar_comm _ k
    rw [hz, add_zero]
    exact hs.symm
  · change c.compactQuot (((2 : ℂ) • c.bwdR - c.bwdR * (c.fwdR * c.bwdR)) * s) =
      c.compactQuot (s * ((2 : ℂ) • c.bwdR - c.bwdR * (c.fwdR * c.bwdR)))
    rw [map_mul, map_mul, c.compactQuot_scalar_comm]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblP_sub_dblQ_compact (m : Matrix κ κ (BanachUnitization ℂ A')) :
    c.dblP m - c.dblQ m ∈ (powPair c.Z (Fin 2 × κ)).compactOperators := by
  rw [c.dblP_eq, c.dblQ_eq, ← moduleMatOp_sub]
  apply moduleMatOp_compact
  intro i j
  apply c.mem_compactIdeal_of_quot_zero
  let F := c.amplR (κ := κ) c.bigFR
  let G := c.amplR (κ := κ) c.bigGR
  let P := c.amplR (κ := κ) c.projYR
  let S := c.repMatR m
  have hFG : F * G = P := by
    dsimp [F,G,P]
    rw [← c.amplR_mul, c.bigFR_mul_bigGR]
  have hPS : P * S = S * P := c.amplR_projYR_comm m
  let q : Matrix (Fin 2 × κ) (Fin 2 × κ) R →+*
      Matrix (Fin 2 × κ) (Fin 2 × κ) CR := c.compactQuot.mapMatrix
  have hcomm : q (F * S) = q (S * F) := c.bigFR_repMatR_quot_comm m
  have h : q (F * (S * G) - P * S) = 0 := by
    rw [map_sub, sub_eq_zero, ← mul_assoc, map_mul, hcomm, ← map_mul, mul_assoc, hFG, ← hPS]
  exact congrArg (fun M : Matrix (Fin 2 × κ) (Fin 2 × κ) CR => M i j) h

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B'] in
theorem dblP_eq_dblQ_of_scalar (m : Matrix κ κ (BanachUnitization ℂ A'))
    (hm : ∀ i j, idealPart (m i j) = 0) : c.dblP m = c.dblQ m := by
  rw [c.dblP_eq, c.dblQ_eq]
  congr 1
  let F := c.amplR (κ := κ) c.bigFR
  let G := c.amplR (κ := κ) c.bigGR
  let P := c.amplR (κ := κ) c.projYR
  let S := c.repMatR m
  have hFG : F * G = P := by
    dsimp [F,G,P]
    rw [← c.amplR_mul, c.bigFR_mul_bigGR]
  have hPS : P * S = S * P := c.amplR_projYR_comm m
  have hcomm : F * S = S * F := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    change (c.amplR c.bigFR * c.repMatR m : Matrix (Fin 2 × κ) (Fin 2 × κ) R) (i,a) (j,b) =
      (c.repMatR m * c.amplR c.bigFR : Matrix (Fin 2 × κ) (Fin 2 × κ) R) (i,a) (j,b)
    rw [c.amplR_mul_repMatR_apply, c.repMatR_mul_amplR_apply]
    fin_cases i <;> fin_cases j <;>
      simp [repTildeR, hm]
  change F * (S * G) = P * S
  rw [← mul_assoc, hcomm, mul_assoc, hFG, ← hPS]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℤ} {a : ℕ}

def problem (p : Cubes (BanachUnitization ℂ A') ι (axis ℂ j (a+1))) :
    IndexProblem (powPair c.Z (Fin 2 × (ι ⊕ ι))) (axis ℂ j (a+1) → unitInterval)
      (Cube.boundary (axis ℂ j (a+1))) where
  P x := c.dblP (p.val x).val
  Q x := c.dblQ (p.val x).val
  continuous_P := c.continuous_dblP.comp p.val.continuous.subtype_val
  continuous_Q := c.continuous_dblQ.comp p.val.continuous.subtype_val
  module_P x := c.dblP_module _
  module_Q x := c.dblQ_module _
  idem_P x := c.dblP_idem _ (p.val x).property
  idem_Q x := c.dblQ_idem _ (p.val x).property
  compact x := c.dblP_sub_dblQ_compact _
  boundary x hx := by
    apply c.dblP_eq_dblQ_of_scalar
    intro i j
    have hb : p.val x = reference (BanachUnitization ℂ A') ι := p.property x hx
    rw [hb]
    rcases i with i | i <;> rcases j with j | j <;> simp [reference, base, Matrix.one_apply, apply_ite]

def sigma (p : Cubes (BanachUnitization ℂ A') ι (axis ℂ j (a+1))) :
    TopK.K ℂ (BanachUnitization ℂ B') j :=
  (c.problem p).cls

structure Hom (c : DescCycle.{w₁} A' B') (c' : DescCycle.{w₂} A' B'') where
  θ : B' →ₙₐ[ℂ] B''
  continuous_θ : Continuous θ
  surjective_θ : Function.Surjective θ
  left : c.Z.Left →L[ℂ] c'.Z.Left
  right : c.Z.Right →L[ℂ] c'.Z.Right
  right_surjective : Function.Surjective right
  right_coeff (b : B') (z : c.Z.Right) : right (c.Z.right b z) = c'.Z.right (θ b) (right z)
  pairing (ξ : c.Z.Left) (z : c.Z.Right) : c'.Z.pairing (left ξ) (right z) = θ (c.Z.pairing ξ z)
  right_rep (a : A') (z : c.Z.Right) : right ((c.rep a).2 z) = (c'.rep a).2 (right z)
  right_grading (z : c.Z.Right) : right (c.grading.2 z) = c'.grading.2 (right z)
  right_op (z : c.Z.Right) : right (c.op.2 z) = c'.op.2 (right z)

namespace Hom

variable {c : DescCycle.{w₁} A' B'} {c' : DescCycle.{w₂} A' B''} (h : c.Hom c')

def powLeft (κ : Type) [Fintype κ] : PiLp 1 (fun _ : κ => c.Z.Left) →L[ℂ] PiLp 1 (fun _ : κ => c'.Z.Left) :=
  (PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => c'.Z.Left)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap fun _ => h.left).comp
      (PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => c.Z.Left)).toContinuousLinearMap)

def powRight (κ : Type) : (κ → c.Z.Right) →L[ℂ] (κ → c'.Z.Right) :=
  ContinuousLinearMap.piMap fun _ => h.right

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
@[simp] theorem powLeft_apply {κ : Type} [Fintype κ] (z : PiLp 1 (fun _ : κ => c.Z.Left)) (k : κ) :
    h.powLeft κ z k = h.left (z k) := rfl

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
@[simp] theorem powRight_apply {κ : Type} (z : κ → c.Z.Right) (k : κ) :
    h.powRight κ z k = h.right (z k) := rfl

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem powRight_surjective (κ : Type) : Function.Surjective (h.powRight κ) := by
  intro z
  choose v hv using fun k => h.right_surjective (z k)
  exact ⟨v, funext hv⟩

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B']
    [IsScalarTower ℂ B'' B''] [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_repTilde (d : BanachUnitization ℂ A') (z : c.Z.Right) :
    h.right ((c.repTilde d).2 z) = (c'.repTilde d).2 (h.right z) := by
  simp [repTilde, operatorId, map_add, map_smul, h.right_rep]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_halfPlus (z : c.Z.Right) :
    h.right (c.halfPlus.2 z) = c'.halfPlus.2 (h.right z) := by
  simp [halfPlus, operatorId, map_add, map_smul, h.right_grading]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_halfMinus (z : c.Z.Right) :
    h.right (c.halfMinus.2 z) = c'.halfMinus.2 (h.right z) := by
  simp [halfMinus, operatorId, map_sub, map_smul, h.right_grading]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_fwd (z : c.Z.Right) :
    h.right (c.fwd.2 z) = c'.fwd.2 (h.right z) := by
  simp only [fwd, composeOperator, mul_apply_eq_comp, h.right_halfPlus, h.right_halfMinus, h.right_op]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_bwd (z : c.Z.Right) :
    h.right (c.bwd.2 z) = c'.bwd.2 (h.right z) := by
  simp only [bwd, composeOperator, mul_apply_eq_comp, h.right_halfPlus, h.right_halfMinus, h.right_op]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_bigF (i j : Fin 2) (z : c.Z.Right) :
    h.right ((c.bigF i j).2 z) = (c'.bigF i j).2 (h.right z) := by
  fin_cases i <;> fin_cases j <;>
    simp [bigF, composeOperator, mul_apply_eq_comp, map_sub, map_smul,
      h.right_fwd, h.right_bwd, h.right_halfPlus, h.right_halfMinus]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_bigG (i j : Fin 2) (z : c.Z.Right) :
    h.right ((c.bigG i j).2 z) = (c'.bigG i j).2 (h.right z) := by
  fin_cases i <;> fin_cases j <;>
    simp [bigG, composeOperator, mul_apply_eq_comp, map_sub, map_smul,
      h.right_fwd, h.right_bwd, h.right_halfPlus, h.right_halfMinus]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_projY (i j : Fin 2) (z : c.Z.Right) :
    h.right ((c.projY i j).2 z) = (c'.projY i j).2 (h.right z) := by
  fin_cases i <;> fin_cases j <;> simp [projY, h.right_halfPlus, h.right_halfMinus]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_matOp {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ c.Z.Operator) (N : Matrix κ κ c'.Z.Operator)
    (hMN : ∀ k l z, h.right ((M k l).2 z) = (N k l).2 (h.right z))
    (z : (powPair c.Z κ).Right) :
    h.powRight κ ((matOp M).2 z) = (matOp N).2 (h.powRight κ z) := by
  funext k
  change h.right ((matOp M).2 z k) = (matOp N).2 (h.powRight κ z) k
  rw [matOp_right_apply M, matOp_right_apply N, map_sum]
  exact Finset.sum_congr rfl fun l _ => hMN k l (z l)

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] [IsScalarTower ℂ B' B']
    [SMulCommClass ℂ B' B'] [CompleteSpace B'] [IsScalarTower ℂ B'' B'']
    [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_ampl {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin 2) (Fin 2) c.Z.Operator) (N : Matrix (Fin 2) (Fin 2) c'.Z.Operator)
    (hMN : ∀ i j z, h.right ((M i j).2 z) = (N i j).2 (h.right z))
    (z : (powPair c.Z (Fin 2 × κ)).Right) :
    h.powRight _ ((matOp (c.ampl M)).2 z) = (matOp (c'.ampl N)).2 (h.powRight _ z) := by
  apply h.right_matOp
  intro u v w
  by_cases hu : u.2 = v.2
  · simp [ampl, hu, hMN]
  · simp [ampl, hu]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B']
    [IsScalarTower ℂ B'' B''] [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_repMat {κ : Type} [Fintype κ] [DecidableEq κ]
    (m : Matrix κ κ (BanachUnitization ℂ A')) (z : (powPair c.Z (Fin 2 × κ)).Right) :
    h.powRight _ ((matOp (c.repMat m)).2 z) = (matOp (c'.repMat m)).2 (h.powRight _ z) := by
  apply h.right_matOp
  intro u v w
  by_cases hu : u.1 = v.1
  · by_cases h₀ : v.1 = 0 <;> simp [repMat, hu, h₀, h.right_repTilde, operatorId, map_smul]
  · simp [repMat, hu]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B']
    [IsScalarTower ℂ B'' B''] [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_dblP {κ : Type} [Fintype κ] [DecidableEq κ] (m : Matrix κ κ (BanachUnitization ℂ A'))
    (z : (powPair c.Z (Fin 2 × κ)).Right) :
    h.powRight _ ((c.dblP m).2 z) = (c'.dblP m).2 (h.powRight _ z) := by
  simp only [dblP, composeOperator, mul_apply_eq_comp]
  rw [h.right_ampl _ _ h.right_bigF, h.right_repMat, h.right_ampl _ _ h.right_bigG]

omit [CompleteSpace A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] [CompleteSpace B']
    [IsScalarTower ℂ B'' B''] [SMulCommClass ℂ B'' B''] [CompleteSpace B''] in
theorem right_dblQ {κ : Type} [Fintype κ] [DecidableEq κ] (m : Matrix κ κ (BanachUnitization ℂ A'))
    (z : (powPair c.Z (Fin 2 × κ)).Right) :
    h.powRight _ ((c.dblQ m).2 z) = (c'.dblQ m).2 (h.powRight _ z) := by
  simp only [dblQ, composeOperator, mul_apply_eq_comp]
  rw [h.right_ampl _ _ h.right_projY, h.right_repMat]

end Hom

theorem Hom.map_sigma {c : DescCycle.{w₁} A' B'} {c' : DescCycle.{w₂} A' B''} (h : c.Hom c')
    (p : Cubes (BanachUnitization ℂ A') ι (axis ℂ j (a+1))) :
    TopK.map (unitizedComparisonContinuous h.θ h.continuous_θ) j (c.sigma p) = c'.sigma p := by
  let κ := Fin 2 × (ι ⊕ ι)
  unfold sigma
  exact (c.problem p).map_cls (c'.problem p) h.θ h.continuous_θ h.surjective_θ
    (h.powLeft κ) (h.powRight κ) (h.powRight_surjective κ)
    (fun b z => funext fun k => h.right_coeff b (z k))
    (fun ξ z => by rw [powPair_pairing_apply, powPair_pairing_apply, map_sum]; simp only [Hom.powLeft_apply, Hom.powRight_apply, h.pairing])
    (fun x z => h.right_dblP _ z)
    (fun x z => h.right_dblQ _ z)

end DescCycle

def homCLM (ψ : A' →ₙₐ[ℂ] B') (hψ : Continuous ψ) : A' →L[ℂ] B' where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' := map_smul ψ
  cont := hψ

def regularDesc (ψ : A' →ₙₐ[ℂ] B') (hψ : Continuous ψ)
    (hc : ∀ a, regularOperator ℂ B' (ψ a) ∈ (regularPair ℂ B').compactOperators) :
    DescCycle A' B' where
  Z := regularPair ℂ B'
  rep := (regularOperator ℂ B').comp (homCLM ψ hψ)
  rep_module a := (regularPair ℂ B').compact_isModuleOperator (hc a)
  rep_mul a b := by
    change regularOperator ℂ B' (ψ (a * b)) =
      composeOperator (regularOperator ℂ B' (ψ a)) (regularOperator ℂ B' (ψ b))
    rw [map_mul, regularOperator_mul]
  grading := operatorId _
  grading_module := isModuleOperator_id _
  grading_sq := compose_id_left _
  grading_rep _ := by rw [compose_id_left, compose_id_right]
  op := 0
  op_module := isModuleOperator_zero _
  op_odd := by simp
  commutator a := by simp
  square a := by
    change composeOperator (composeOperator 0 0 - operatorId (regularPair ℂ B'))
      (regularOperator ℂ B' (ψ a)) ∈ (regularPair ℂ B').compactOperators
    have he : composeOperator (composeOperator 0 0 - operatorId (regularPair ℂ B'))
        (regularOperator ℂ B' (ψ a)) = -regularOperator ℂ B' (ψ a) := by
      rw [compose_zero_left, zero_sub]
      apply Prod.ext
      · change (regularOperator ℂ B' (ψ a)).1 * -(1 : B' →L[ℂ] B') = _
        simp
      · change -(1 : B' →L[ℂ] B') * (regularOperator ℂ B' (ψ a)).2 = _
        simp
    rw [he]
    exact (regularPair ℂ B').compactOperators.neg_mem (hc a)

section RegularDouble

open RegularIndex Matrix

set_option backward.isDefEq.respectTransparency false

variable (ψ : A' →ₙₐ[ℂ] B') (hψ : Continuous ψ)
    (hc : ∀ a, regularOperator ℂ B' (ψ a) ∈ (regularPair ℂ B').compactOperators)
local notation "R" => BanachPair.moduleOperatorAlgebra (regularPair ℂ B')
local notation "D" => BanachUnitization ℂ B'
local notation "f" => unitizedComparisonContinuous ψ hψ

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def twoCopies (κ : Type) : κ ⊕ κ ≃ Fin 2 × κ where
  toFun := Sum.elim (fun k => (1,k)) (fun k => (0,k))
  invFun := fun u => if u.1 = 1 then Sum.inl u.2 else Sum.inr u.2
  left_inv u := by cases u <;> simp
  right_inv u := by rcases u with ⟨i,k⟩; fin_cases i <;> simp

def bottomMat (m : Matrix κ κ D) : Matrix (Fin 2 × κ) (Fin 2 × κ) D :=
  fun u v => if u.1 = 1 ∧ v.1 = 1 then m u.2 v.2 else 0

omit [CompleteSpace B'] [Fintype κ] [DecidableEq κ] in
theorem bottomMat_eq (m : Matrix κ κ D) : bottomMat m =
    (Matrix.fromBlocks m 0 (0 : Matrix κ κ D) (0 : Matrix κ κ D)).submatrix
      (twoCopies κ).symm (twoCopies κ).symm := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨l,n⟩
  fin_cases i <;> fin_cases l <;> simp [bottomMat, twoCopies]

omit [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [CompleteSpace A'] in
theorem regular_half : (regularDesc ψ hψ hc).plusR = (1 : R) ∧ (regularDesc ψ hψ hc).minusR = 0 ∧ (regularDesc ψ hψ hc).fwdR = 0 ∧ (regularDesc ψ hψ hc).bwdR = 0 := by
  have hg : (regularDesc ψ hψ hc).gradingR = (1 : R) := rfl
  have ho : (regularDesc ψ hψ hc).opR = (0 : R) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 / 2 : ℂ) • ((1 : R) + 1) = 1
    rw [← two_smul ℂ (1 : R), smul_smul]
    norm_num
  · change (1 / 2 : ℂ) • ((1 : R) - 1) = 0
    rw [sub_self, smul_zero]
  · change (regularDesc ψ hψ hc).minusR * ((regularDesc ψ hψ hc).opR * (regularDesc ψ hψ hc).plusR) = (0 : R)
    rw [ho, zero_mul, mul_zero]
  · change (regularDesc ψ hψ hc).plusR * ((regularDesc ψ hψ hc).opR * (regularDesc ψ hψ hc).minusR) = (0 : R)
    rw [ho, zero_mul, mul_zero]

omit [CompleteSpace A'] in
theorem regularP_entry (m : Matrix κ κ (BanachUnitization ℂ A')) (u v : Fin 2 × κ) :
    ((regularDesc ψ hψ hc).amplR (regularDesc ψ hψ hc).bigFR * ((regularDesc ψ hψ hc).repMatR m * (regularDesc ψ hψ hc).amplR (regularDesc ψ hψ hc).bigGR) : Matrix (Fin 2 × κ) (Fin 2 × κ) R) u v =
    if u.1 = 1 ∧ v.1 = 1 then (regularDesc ψ hψ hc).repTildeR (m u.2 v.2) else 0 := by
  obtain ⟨hp, hm, hf, hb⟩ := regular_half ψ hψ hc
  rcases u with ⟨i,k⟩
  rcases v with ⟨l,n⟩
  rw [← mul_assoc, Matrix.mul_apply]
  simp_rw [(regularDesc ψ hψ hc).amplR_mul_repMatR_apply]
  fin_cases i <;> fin_cases l <;>
    simp [DescCycle.bigFR, DescCycle.bigGR, DescCycle.amplR, hp, hm, hf, hb,
      Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, mul_ite, eq_comm]

omit [CompleteSpace A'] in
theorem regularQ_entry (m : Matrix κ κ (BanachUnitization ℂ A')) (u v : Fin 2 × κ) :
    ((regularDesc ψ hψ hc).amplR (regularDesc ψ hψ hc).projYR * (regularDesc ψ hψ hc).repMatR m : Matrix (Fin 2 × κ) (Fin 2 × κ) R) u v =
    if u.1 = 1 ∧ v.1 = 1 then scalarQuotient ℂ (m u.2 v.2) • (1 : R) else 0 := by
  obtain ⟨hp, hm, _, _⟩ := regular_half ψ hψ hc
  rw [(regularDesc ψ hψ hc).amplR_mul_repMatR_apply]
  rcases u with ⟨i,k⟩
  rcases v with ⟨l,n⟩
  fin_cases i <;> fin_cases l <;> simp [DescCycle.projYR, hp, hm]

omit [CompleteSpace A'] in
theorem regularTilde_right (d : BanachUnitization ℂ A') :
    ((regularDesc ψ hψ hc).repTilde d).2 = (regEntry (f d)).2 := by
  apply ContinuousLinearMap.ext
  intro b
  change B' at b
  change (ofLp d).fst • b + ψ (ofLp d).snd * b =
    (ofLp (f d)).fst • b + (ofLp (f d)).snd * b
  rw [show ofLp (f d) = ⟨(ofLp d).fst, ψ (ofLp d).snd⟩ from unitizedComparison_apply ψ d]

omit [CompleteSpace A'] in
theorem regularP_right (m : Matrix κ κ (BanachUnitization ℂ A')) :
    ((regularDesc ψ hψ hc).dblP m).2 = (regMat (bottomMat (onMatrix f m))).2 := by
  rw [(regularDesc ψ hψ hc).dblP_eq]
  apply ContinuousLinearMap.ext
  intro b
  change (Fin 2 × κ → B') at b
  funext u
  let M : Matrix (Fin 2 × κ) (Fin 2 × κ) R := (regularDesc ψ hψ hc).amplR (regularDesc ψ hψ hc).bigFR * ((regularDesc ψ hψ hc).repMatR m * (regularDesc ψ hψ hc).amplR (regularDesc ψ hψ hc).bigGR)
  change (matOp (Z := regularPair ℂ B') (fun i j => moduleOpAddHom (regularPair ℂ B') (M i j))).2 b u = _
  rw [matOp_right_apply]
  refine Eq.trans ?_ (regMat_right (bottomMat (onMatrix f m)) b u).symm
  apply Finset.sum_congr rfl
  intro v _
  have hM : M u v = _ := regularP_entry ψ hψ hc m u v
  refine (congrArg (fun T : R => (moduleOpAddHom (regularPair ℂ B') T).2 (b v)) hM).trans ?_
  by_cases h : u.1 = 1 ∧ v.1 = 1
  · simp only [h, bottomMat]
    exact congrArg (fun T : B' →L[ℂ] B' => T (b v)) (regularTilde_right ψ hψ hc (m u.2 v.2))
  · simp only [h, ite_false, bottomMat]
    change (0 : B') = (0 : ℂ) • b v + (0 : B') * b v
    simp

omit [CompleteSpace A'] in
theorem regularQ_right (m : Matrix κ κ (BanachUnitization ℂ A')) :
    ((regularDesc ψ hψ hc).dblQ m).2 = (regMat (bottomMat (m.map (fun d => scalarSection ℂ (I := B') (scalarQuotient ℂ d))))).2 := by
  rw [(regularDesc ψ hψ hc).dblQ_eq]
  apply ContinuousLinearMap.ext
  intro b
  change (Fin 2 × κ → B') at b
  funext u
  let M : Matrix (Fin 2 × κ) (Fin 2 × κ) R := (regularDesc ψ hψ hc).amplR (regularDesc ψ hψ hc).projYR * (regularDesc ψ hψ hc).repMatR m
  change (matOp (Z := regularPair ℂ B') (fun i j => moduleOpAddHom (regularPair ℂ B') (M i j))).2 b u = _
  rw [matOp_right_apply]
  refine Eq.trans ?_ (regMat_right (bottomMat (m.map (fun d => scalarSection ℂ (I := B') (scalarQuotient ℂ d)))) b u).symm
  apply Finset.sum_congr rfl
  intro v _
  have hM : M u v = _ := regularQ_entry ψ hψ hc m u v
  refine (congrArg (fun T : R => (moduleOpAddHom (regularPair ℂ B') T).2 (b v)) hM).trans ?_
  by_cases h : u.1 = 1 ∧ v.1 = 1
  · simp only [h, bottomMat, Matrix.map_apply]
    change (ofLp (m u.2 v.2)).fst • b v = (ofLp (m u.2 v.2)).fst • b v + (0 : B') * b v
    simp
  · simp only [h, ite_false, bottomMat]
    change (0 : B') = (0 : ℂ) • b v + (0 : B') * b v
    simp

end RegularDouble


set_option backward.isDefEq.respectTransparency false in
theorem regularDesc_sigma (ψ : A' →ₙₐ[ℂ] B') (hψ : Continuous ψ)
    (hc : ∀ a, regularOperator ℂ B' (ψ a) ∈ (regularPair ℂ B').compactOperators) {ι : Type} [Fintype ι]
    [DecidableEq ι] {j : ℤ} {a : ℕ} (p : Cubes (BanachUnitization ℂ A') ι (axis ℂ j (a+1)))
    (hp : IsNormalized (scalarQuotient ℂ (I := A')) p) :
    (regularDesc ψ hψ hc).sigma p =
      TopK.map (unitizedComparisonContinuous ψ hψ) j (classAt a p) := by
  let f := unitizedComparisonContinuous ψ hψ
  let c := regularDesc ψ hψ hc
  let e := twoCopies (ι ⊕ ι)
  let P₀ := mapFamily f p.val
  let Q₀ := reference (BanachUnitization ℂ B') ι
  let W := ContinuousMap.const (axis ℂ j (a+1) → unitInterval) (zeroIdem (BanachUnitization ℂ B') (ι ⊕ ι))
  let P := reindexFamily e (blockFamily P₀ W)
  let Q := reindexIdempotent e (blockIdempotent Q₀ (zeroIdem (BanachUnitization ℂ B') (ι ⊕ ι)))
  have hb₀ (x : axis ℂ j (a+1) → unitInterval) (hx : x ∈ Cube.boundary _) : P₀ x = Q₀ := by
    change onProj f (p.val x) = _
    rw [p.property x hx, onProj_ref]
  have hb (x : axis ℂ j (a+1) → unitInterval) (hx : x ∈ Cube.boundary _) : P x = Q := by
    change reindexIdempotent e (blockIdempotent (P₀ x) (W x)) = _
    rw [hb₀ x hx]
    rfl
  have hPmat (x : axis ℂ j (a+1) → unitInterval) : (P x).val = bottomMat (onMatrix f (p x).val) :=
    (bottomMat_eq _).symm
  have hQmat : Q.val = bottomMat Q₀.val := (bottomMat_eq _).symm
  have hnorm (x : axis ℂ j (a+1) → unitInterval) :
      ((p x).val).map (fun d => scalarSection ℂ (I := B') (scalarQuotient ℂ d)) = Q₀.val := by
    change onMatrix (scalarSection ℂ (I := B')) (onMatrix (scalarQuotient ℂ (I := A')) (p x).val) = _
    rw [show onMatrix (scalarQuotient ℂ (I := A')) (p x).val = (reference ℂ ι).val from congrArg Subtype.val (hp x)]
    exact congrArg Subtype.val (onProj_ref (scalarSection ℂ (I := B')))
  have hP (x : axis ℂ j (a+1) → unitInterval) : ((c.problem p).P x).2 = (RegularIndex.regMat (P x).val).2 := by
    rw [hPmat]
    exact regularP_right ψ hψ hc (p x).val
  have hQ (x : axis ℂ j (a+1) → unitInterval) : ((c.problem p).Q x).2 = (RegularIndex.regMat Q.val).2 := by
    rw [hQmat, ← hnorm x]
    exact regularQ_right ψ hψ hc (p x).val
  have hs (x : axis ℂ j (a+1) → unitInterval) (u v : Fin 2 × (ι ⊕ ι)) :
      scalarQuotient ℂ ((P x).val u v) = scalarQuotient ℂ (Q.val u v) := by
    rw [hPmat, hQmat]
    by_cases he : u.1 = 1 ∧ v.1 = 1
    · simp only [bottomMat, he]
      change scalarQuotient ℂ (f ((p x).val u.2 v.2)) = scalarQuotient ℂ (Q₀.val u.2 v.2)
      rw [show scalarQuotient ℂ (f ((p x).val u.2 v.2)) = scalarQuotient ℂ ((p x).val u.2 v.2) from
        unitizedComparison_square ψ _]
      rw [← hnorm x]
      rfl
    · simp [bottomMat, he]
  have hclass := RegularIndex.exact_class (j := j) (a := a) (c.problem p) P Q hb hP hQ hs
  change (c.problem p).cls = _
  refine hclass.trans ?_
  let q := ContinuousMap.const (axis ℂ j (a+1) → unitInterval) Q₀
  have hbr : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), blockFamily P₀ W x = blockFamily q W x := by
    intro x hx
    change blockIdempotent (P₀ x) (W x) = blockIdempotent Q₀ (W x)
    rw [hb₀ x hx]
  calc
    _ = classAt a (pairDifferenceCube (blockFamily P₀ W) (blockFamily q W) hbr) :=
      classAt_pairDifferenceCube_reindex (𝕜 := ℂ) (j := j) a e hbr hb
    _ = classAt a (pairDifferenceCube P₀ q hb₀) :=
      classAt_pairDifferenceCube_block (𝕜 := ℂ) (j := j) a W hb₀ hbr
    _ = classAt a (onCubes f p) := classAt_pairDifferenceCube_reference (𝕜 := ℂ) (j := j) a (onCubes f p) hb₀
    _ = _ := (map_classAt f a p).symm

end Bost.Lafforgue
