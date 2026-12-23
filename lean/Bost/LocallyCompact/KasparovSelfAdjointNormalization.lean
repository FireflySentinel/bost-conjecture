module

public import Bost.Analytic.KasparovLocalizedPerturbation
public import Bost.LocallyCompact.KasparovUnitization
public import Bost.LocallyCompact.NormContinuousEndomorphisms
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : KasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "J" => c.E.hilbert.compactClosedStarIdeal
local notation "F" => c.operator
local notation "Γ" => c.grading
local notation "half" => ((1/2 : ℝ) : ℂ)

def selfAdjointPerturbation : D := half • (star F-F)

private theorem selfAdjointPerturbation_star : star c.selfAdjointPerturbation= -c.selfAdjointPerturbation := by
  unfold selfAdjointPerturbation
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,star_sub,star_star,← smul_neg,neg_sub]

theorem selfAdjointPerturbation_odd : (Γ)*c.selfAdjointPerturbation=-(c.selfAdjointPerturbation*(Γ)) := by
  have h : (Γ)*star F=-(star F*(Γ)) := by
    have he := congrArg star c.operator_odd
    rw [star_mul,star_neg,star_mul,c.grading_star] at he
    rw [he,neg_neg]
  rw [selfAdjointPerturbation,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h,c.operator_odd,← smul_neg,neg_sub]
  abel_nf

theorem selfAdjointPerturbation_right (a : A) :
    c.selfAdjointPerturbation.val*c.representation a ∈ (M).compactOperators := by
  change (half • ((star F).val-(F).val))*c.representation a ∈ (M).compactOperators
  rw [smul_mul_assoc,← neg_sub,neg_mul]
  exact (M).compactOperators.smul_mem _ ((M).compactOperators.neg_mem (c.compact_adjoint a))

theorem selfAdjointPerturbation_left (a : A) :
    c.representation a*c.selfAdjointPerturbation.val ∈ (M).compactOperators := by
  let a' := c.adjointableRepresentation (star a)
  have h : c.selfAdjointPerturbation*a' ∈ (M).compactIdeal :=
    ((M).mem_compactIdeal _).mpr (c.selfAdjointPerturbation_right (star a))
  have h' := (J).star_mem h
  rw [star_mul,c.selfAdjointPerturbation_star,show star a'=c.adjointableRepresentation a by
    simp only [a',← map_star,star_star],mul_neg] at h'
  have h'' := (M).compactIdeal.neg_mem h'
  rw [neg_neg] at h''
  exact ((M).mem_compactIdeal _).mp h''

def selfAdjointCycle : KasparovCycle α β :=
  c.ofOperator ⟨F+c.selfAdjointPerturbation,c.admissibleOperator_add_locallyCompact c.selfAdjointPerturbation
    c.selfAdjointPerturbation_odd c.selfAdjointPerturbation_left c.selfAdjointPerturbation_right⟩

def selfAdjointCycle_operatorPath : Path c.operatorPoint
    ⟨c.selfAdjointCycle.operator,c.selfAdjointCycle.operatorPoint.property⟩ :=
  c.locallyCompactPerturbationPath c.selfAdjointPerturbation c.selfAdjointPerturbation_odd
    c.selfAdjointPerturbation_left c.selfAdjointPerturbation_right

theorem selfAdjointCycle_operator_eq : c.selfAdjointCycle.operator=half • (F+star F) := by
  change F+half • (star F-F)=half • (F+star F)
  module

theorem selfAdjointCycle_selfAdjoint : IsSelfAdjoint c.selfAdjointCycle.operator := by
  let x : D := c.selfAdjointCycle.operator
  change star x=x
  rw [show x=half • (F+star F) from c.selfAdjointCycle_operator_eq,
    star_smul,Complex.star_def,Complex.conj_ofReal,star_add,star_star,add_comm]

end Bost.Analytic.KasparovCycle
