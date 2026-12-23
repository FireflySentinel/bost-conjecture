module

public import Bost.Amenable.Asymptotic.SymbolCompact
public import Bost.Amenable.Asymptotic.SymbolAlgebra
public import Bost.Amenable.Asymptotic.OddProductScalar
public import Bost.Amenable.Asymptotic.ScalarCycle
public import Bost.Amenable.Asymptotic.EvenKK
public import Bost.KK.Excision.Perturb

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance symbolCycle1 : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

def symbolGradeOp : (outerModule.{u} G).module.hilbert.adjointable :=
  symbolOperator G quaternionGrade

def symbolFullOp (a b : SymbolRing) : (outerModule.{u} G).module.hilbert.adjointable :=
  symbolOperator G (quaternionFull a b)

def symbolScalar : (cplxUnit.{u} G).alg.carrier →⋆ₙₐ[ℂ]
    (outerModule.{u} G).module.hilbert.adjointable :=
  scalarRepresentation (outerModule.{u} G)

theorem symbolFullOp_star (a b : SymbolRing) :
    star (symbolFullOp.{u} G a b) = symbolFullOp G a b :=
  (symbolOperator_star G (quaternionFull a b)).symm.trans
    (congrArg (symbolOperator G) (star_quaternionFull (R := SymbolRing) a b))

theorem symbolGradeOp_star : star (symbolGradeOp.{u} G) = symbolGradeOp G :=
  (symbolOperator_star G quaternionGrade).symm.trans
    (congrArg (symbolOperator G) (star_quaternionGrade (R := SymbolRing)))

theorem symbolGradeOp_square : symbolGradeOp.{u} G * symbolGradeOp G = 1 :=
  (symbolOperator_mul G quaternionGrade quaternionGrade).symm.trans
    ((congrArg (symbolOperator G) (quaternionGrade_square (R := SymbolRing))).trans (symbolOperator_one G))

theorem symbolOperator_zero :
    symbolOperator.{u} G 0 = 0 := by
  have h := symbolOperator_add.{u} G 0 0
  have e : symbolOperator.{u} G (0 + 0) = symbolOperator G 0 :=
    congrArg (symbolOperator G) (add_zero 0)
  exact left_eq_add.mp (e.symm.trans h)

theorem symbolOperator_neg (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    symbolOperator.{u} G (-M) = -symbolOperator G M := by
  have h := symbolOperator_add.{u} G M (-M)
  have e : symbolOperator.{u} G (M + -M) = 0 :=
    (congrArg (symbolOperator G) (add_neg_cancel M)).trans (symbolOperator_zero G)
  exact eq_neg_of_add_eq_zero_right (h.symm.trans e)

theorem symbolOperator_sub (M N : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) SymbolRing)) :
    symbolOperator.{u} G (M - N) = symbolOperator G M - symbolOperator G N := by
  have h : symbolOperator.{u} G (M - N) = symbolOperator G (M + -N) :=
    congrArg (symbolOperator G) (sub_eq_add_neg M N)
  rw [h, symbolOperator_add, symbolOperator_neg, ← sub_eq_add_neg]

theorem symbolFullOp_odd (a b : SymbolRing) :
    symbolGradeOp.{u} G * symbolFullOp G a b = -(symbolFullOp G a b * symbolGradeOp G) :=
  (symbolOperator_mul G quaternionGrade (quaternionFull a b)).symm.trans
    ((congrArg (symbolOperator G) (quaternionGrade_odd (R := SymbolRing) a b)).trans
      ((symbolOperator_neg G _).trans
        (congrArg Neg.neg (symbolOperator_mul G (quaternionFull a b) quaternionGrade))))

theorem symbolVanishes_zero : SymbolVanishes 0 := by
  change Tendsto (fun _ : openCube 1 × (openCube 1 × Square) => (0 : ℂ)) (cocompact _) (𝓝 0)
  exact tendsto_const_nhds

theorem symbolFullOp_square_mem (a b : SymbolRing)
    (h : SymbolVanishes (star a * a + star b * b - 1)) :
    (symbolFullOp.{u} G a b * symbolFullOp G a b - 1).val ∈
      (outerModule.{u} G).module.hilbert.compactOperators := by
  have e : symbolFullOp.{u} G a b * symbolFullOp G a b - 1 =
      symbolOperator G (scalarBlocks (star a * a + star b * b - 1)) := by
    have e1 : symbolFullOp.{u} G a b * symbolFullOp G a b - 1 =
        symbolOperator G (quaternionFull a b * quaternionFull a b - 1) := by
      rw [symbolOperator_sub, symbolOperator_mul, symbolOperator_one]
      rfl
    exact e1.trans (congrArg (symbolOperator G) (quaternionFull_square_sub_one (R := SymbolRing) a b))
  rw [e]
  refine symbolOperator_mem G _ fun i j k l => ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
      | exact h
      | exact symbolVanishes_zero

def symbolCycle (a b : SymbolRing) (h : SymbolVanishes (star a * a + star b * b - 1)) :
    (cplxUnit.{u} G).Cycle (plane2.{u} G).susp.susp where
  E := (outerModule.{u} G).module
  countablyGenerated := countablyGenerated_target (outerModule.{u} G)
  grading := symbolGradeOp G
  grading_star := symbolGradeOp_star G
  grading_square := symbolGradeOp_square G
  grading_equivariant g := translate_symbolOperator G g _
  representation := ((outerModule.{u} G).module.hilbert.adjointable.val.toNonUnitalAlgHom).comp
    (NonUnitalStarAlgHom.toNonUnitalAlgHom (symbolScalar G))
  representation_star a := by
    change (outerModule.{u} G).module.hilbert.IsAdjoint (symbolScalar G a).val
      (symbolScalar G (star a)).val
    rw [map_star]
    exact (outerModule.{u} G).module.hilbert.isAdjoint_star (symbolScalar G a)
  representation_bound a := NonUnitalStarAlgHom.norm_apply_le (symbolScalar G) a
  representation_even x := by
    have e : symbolGradeOp G * symbolScalar G x = symbolScalar G x * symbolGradeOp G :=
      (sub_eq_zero.mp
        (scalarRepresentation_commute (outerModule.{u} G) x (symbolGradeOp G))).symm
    exact congrArg Subtype.val e
  representation_equivariant g x :=
    congrArg Subtype.val (scalarRepresentation_equivariant (outerModule.{u} G) g x)
  operator := symbolFullOp G a b
  operator_odd := symbolFullOp_odd G a b
  compact_commutator x := by
    have e : symbolFullOp G a b * symbolScalar G x - symbolScalar G x * symbolFullOp G a b = 0 := by
      have h := scalarRepresentation_commute (outerModule.{u} G) x (symbolFullOp G a b)
      rw [← neg_sub]
      exact neg_eq_zero.mpr h
    change (symbolFullOp G a b * symbolScalar G x - symbolScalar G x * symbolFullOp G a b).val ∈
      (outerModule.{u} G).module.hilbert.compactOperators
    rw [e]
    exact (outerModule.{u} G).module.hilbert.compactOperators.zero_mem
  compact_square x := by
    change ((symbolFullOp G a b * symbolFullOp G a b - 1) * symbolScalar G x).val ∈
      (outerModule.{u} G).module.hilbert.compactOperators
    exact (outerModule.{u} G).module.hilbert.mul_adjointable_mem_compact (symbolScalar G x)
      (symbolFullOp_square_mem G a b h)
  compact_adjoint x := by
    change ((symbolFullOp G a b - star (symbolFullOp G a b)) * symbolScalar G x).val ∈
      (outerModule.{u} G).module.hilbert.compactOperators
    rw [symbolFullOp_star, sub_self, zero_mul]
    exact (outerModule.{u} G).module.hilbert.compactOperators.zero_mem
  compact_equivariance g x := by
    change (((outerModule.{u} G).module.translate g (symbolFullOp G a b) -
      symbolFullOp G a b) * symbolScalar G x).val ∈
      (outerModule.{u} G).module.hilbert.compactOperators
    rw [show (outerModule.{u} G).module.translate g (symbolFullOp G a b) = symbolFullOp G a b from
      translate_symbolOperator G g _, sub_self, zero_mul]
    exact (outerModule.{u} G).module.hilbert.compactOperators.zero_mem
  continuous_domain := (cplxUnit.{u} G).continuous
  continuous_codomain := (plane2.{u} G).susp.susp.continuous
  continuous_module := (outerModule.{u} G).continuous
  continuous_equivariance_defect x := by
    change Continuous fun g => (((outerModule.{u} G).module.translate g (symbolFullOp G a b) -
      symbolFullOp G a b) * symbolScalar G x).val
    have e : (fun g => (((outerModule.{u} G).module.translate g (symbolFullOp G a b) -
        symbolFullOp G a b) * symbolScalar G x).val) = fun _ => 0 := funext fun g => by
      rw [show (outerModule.{u} G).module.translate g (symbolFullOp G a b) = symbolFullOp G a b
        from translate_symbolOperator G g _, sub_self, zero_mul]
      rfl
    rw [e]
    exact continuous_const

end Bost.Asymptotic
