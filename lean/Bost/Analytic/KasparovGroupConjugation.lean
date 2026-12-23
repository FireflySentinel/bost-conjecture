module

public import Bost.Analytic.KasparovLocalizedPerturbation
public import Bost.Analytic.KasparovHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : KasparovCycle α β)

local notation "K" => c.E.hilbert.compactOperators

private theorem conjugation_mul (g : G) (S T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V) :
    c.E.translateMap g (S * T) = c.E.translateMap g S * c.E.translateMap g T := by
  ext x
  simp only [_root_.mul_apply_eq_comp, c.E.translateMap_apply, ← c.E.act_mul,
    inv_mul_cancel, c.E.act_one]

def conjugationDifference (g : G) : c.E.hilbert.adjointable := c.E.translate g c.operator - c.operator

theorem conjugationDifference_odd (g : G) :
    c.grading * c.conjugationDifference g = -(c.conjugationDifference g * c.grading) := by
  apply Subtype.ext
  have hg : c.E.translateMap g c.grading.val = c.grading.val :=
    congrArg Subtype.val (c.grading_equivariant g)
  have h : c.grading.val * c.operator.val = -(c.operator.val * c.grading.val) :=
    congrArg Subtype.val c.operator_odd
  have h' := congrArg (c.E.translateMap g) h
  rw [c.conjugation_mul, map_neg, c.conjugation_mul, hg] at h'
  change c.grading.val * (c.E.translateMap g c.operator.val - c.operator.val) =
    -((c.E.translateMap g c.operator.val - c.operator.val) * c.grading.val)
  rw [mul_sub, sub_mul, h, h']
  abel

theorem conjugationDifference_right_compact (g : G) (a : A) :
    (c.conjugationDifference g).val * c.representation a ∈ K := c.compact_equivariance g a

theorem conjugationDifference_left_compact (g : G) (a : A) :
    c.representation a * (c.conjugationDifference g).val ∈ K := by
  let F := c.operator.val
  let T := c.E.translateMap g F
  let P := c.representation a
  have h : T * P - P * T ∈ K := by
    have hp := c.E.translate_mem_compact g (c.compact_commutator (α g⁻¹ a))
    rw [map_sub, c.conjugation_mul, c.conjugation_mul, c.representation_equivariant,
      ← α.mul_apply, mul_inv_cancel, α.one_apply] at hp
    exact hp
  have hc : (T - F) * P - P * (T - F) ∈ K := by
    rw [show (T - F) * P - P * (T - F) = (T * P - P * T) - (F * P - P * F) by noncomm_ring]
    exact (K).sub_mem h (c.compact_commutator a)
  have hr : (T - F) * P ∈ K := c.conjugationDifference_right_compact g a
  change P * (T - F) ∈ K
  rw [← sub_sub_cancel ((T - F) * P) (P * (T - F))]
  exact (K).sub_mem hr hc

def conjugatedOperator (g : G) : c.Operator :=
  ⟨c.operator + c.conjugationDifference g, c.admissibleOperator_add_locallyCompact _
    (c.conjugationDifference_odd g) (c.conjugationDifference_left_compact g)
    (c.conjugationDifference_right_compact g)⟩

theorem conjugatedOperator_apply (g : G) :
    (c.conjugatedOperator g).val = c.E.translate g c.operator := by
  change c.operator + (c.E.translate g c.operator - c.operator) = c.E.translate g c.operator
  abel

def conjugatedOperatorPath (g : G) : Path c.operatorPoint (c.conjugatedOperator g) :=
  c.locallyCompactPerturbationPath _ (c.conjugationDifference_odd g)
    (c.conjugationDifference_left_compact g) (c.conjugationDifference_right_compact g)

variable [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I, B)]

def conjugatedOperatorHomotopy (g : G) :
    KasparovHomotopy (c.ofOperator c.operatorPoint) (c.ofOperator (c.conjugatedOperator g)) :=
  c.homotopyOfOperatorPath (c.conjugatedOperatorPath g)

end Bost.Analytic.KasparovCycle
