module

public import Bost.Analytic.KasparovCompactIdeal
public import Bost.Analytic.KasparovOperatorHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval


namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : KasparovCycle α β)

local notation "K" => c.E.hilbert.compactOperators

private def adjointableRepresentation (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

private theorem adjointableRepresentation_star (a : A) :
    star (c.adjointableRepresentation a) = c.adjointableRepresentation (star a) := by
  apply Subtype.ext
  exact (c.E.hilbert.isAdjoint_star (c.adjointableRepresentation a)).unique (c.representation_star a)

private theorem locallyCompact_star_right (D : c.E.hilbert.adjointable)
    (hD : ∀ a, c.representation a * D.val ∈ K) (a : A) :
    (star D).val * c.representation a ∈ K := by
  let J := c.E.hilbert.compactClosedStarIdeal
  let u := c.adjointableRepresentation (star a) * D
  have hu : u ∈ J.ideal := (c.E.hilbert.mem_compactIdeal u).mpr (hD (star a))
  have h := (c.E.hilbert.mem_compactIdeal (star u)).mp (J.star_mem hu)
  rw [show star u = star D * c.adjointableRepresentation a by
    simp only [u,star_mul,c.adjointableRepresentation_star,star_star]] at h
  exact h

theorem star_mul_representation_mem_compact (D : c.E.hilbert.adjointable)
    (hD : ∀ a, c.representation a * D.val ∈ K) (a : A) :
    (star D).val * c.representation a ∈ K :=
  c.locallyCompact_star_right D hD a

theorem admissibleOperator_add_locallyCompact (D : c.E.hilbert.adjointable)
    (ho : c.grading * D = -(D * c.grading))
    (hl : ∀ a, c.representation a * D.val ∈ K)
    (hr : ∀ a, D.val * c.representation a ∈ K) : c.admissibleOperator (c.operator + D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_add, add_mul, c.operator_odd, ho, neg_add]
  · intro a
    change (c.operator.val+D.val)*c.representation a - c.representation a*(c.operator.val+D.val) ∈ K
    have he : (c.operator.val+D.val)*c.representation a - c.representation a*(c.operator.val+D.val) =
        (c.operator.val*c.representation a-c.representation a*c.operator.val) +
          (D.val*c.representation a-c.representation a*D.val) := by noncomm_ring
    exact he.symm ▸ (K).add_mem (c.compact_commutator a) ((K).sub_mem (hr a) (hl a))
  · intro a
    let F := c.operator.val
    let P := c.representation a
    change ((F+D.val)*(F+D.val)-1)*P ∈ K
    have he : ((F+D.val)*(F+D.val)-1)*P = (F*F-1)*P +
        (F*(D.val*P) + D.val*(F*P-P*F) + (D.val*P)*F + D.val*(D.val*P)) := by noncomm_ring
    rw [he]
    exact (K).add_mem (c.compact_square a) ((K).add_mem ((K).add_mem
      ((K).add_mem (c.E.hilbert.adjointable_mul_mem_compact c.operator (hr a))
        (c.E.hilbert.adjointable_mul_mem_compact D (c.compact_commutator a)))
      (c.E.hilbert.mul_adjointable_mem_compact c.operator (hr a)))
      (c.E.hilbert.adjointable_mul_mem_compact D (hr a)))
  · intro a
    rw [star_add]
    change ((c.operator.val + D.val) - ((star c.operator).val + (star D).val)) * c.representation a ∈ K
    have he : ((c.operator.val + D.val) - ((star c.operator).val + (star D).val)) * c.representation a =
        (c.operator.val - (star c.operator).val) * c.representation a +
          (D.val * c.representation a - (star D).val * c.representation a) := by noncomm_ring
    exact he.symm ▸ (K).add_mem (c.compact_adjoint a) ((K).sub_mem (hr a) (c.locallyCompact_star_right D hl a))
  · intro g a
    let F := c.operator.val
    let R := c.E.translateMap g
    let P := c.representation a
    have hmul (T S : c.E.hilbert.V →L[ℂ] c.E.hilbert.V) :
        c.E.translateMap g (T*S) = c.E.translateMap g T * c.E.translateMap g S := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [mul_apply_eq_comp, c.E.translateMap_apply, ← c.E.act_mul,
        inv_mul_cancel, c.E.act_one]
    have h : c.E.translateMap g D.val * P ∈ K := by
      have h' := c.E.translate_mem_compact g (hr (α g⁻¹ a))
      rw [hmul, c.representation_equivariant, ← α.mul_apply, mul_inv_cancel, α.one_apply] at h'
      exact h'
    change (R (F+D.val) - (F+D.val))*P ∈ K
    rw [map_add]
    have he : (R F+R D.val-(F+D.val))*P = (R F-F)*P+(R D.val*P-D.val*P) := by noncomm_ring
    exact he.symm ▸ (K).add_mem (c.compact_equivariance g a) ((K).sub_mem h (hr a))

def locallyCompactPerturbationPath (D : c.E.hilbert.adjointable)
    (ho : c.grading * D = -(D * c.grading))
    (hl : ∀ a, c.representation a * D.val ∈ K)
    (hr : ∀ a, D.val * c.representation a ∈ K) :
    Path c.operatorPoint ⟨c.operator+D, c.admissibleOperator_add_locallyCompact D ho hl hr⟩ := by
  let : Algebra ℂ c.E.hilbert.adjointable := c.E.hilbert.adjointable.algebra
  let : Module ℂ c.E.hilbert.adjointable := Algebra.toModule
  let : DistribSMul ℂ c.E.hilbert.adjointable := DistribMulAction.toDistribSMul
  let S (t : I) : ℂ := (t : ℝ)
  have hS : Continuous S := Complex.continuous_ofReal.comp continuous_subtype_val
  have hadm (t : I) : c.admissibleOperator (c.operator + S t • D) := by
    apply c.admissibleOperator_add_locallyCompact
    · rw [mul_smul_comm, smul_mul_assoc, ho, smul_neg]
    · intro a
      change c.representation a * (S t • D.val) ∈ K
      rw [mul_smul_comm]
      exact (K).smul_mem _ (hl a)
    · intro a
      change (S t • D.val) * c.representation a ∈ K
      rw [smul_mul_assoc]
      exact (K).smul_mem _ (hr a)
  refine ⟨⟨fun t => ⟨c.operator + S t • D, hadm t⟩,
    (continuous_const.add (hS.smul continuous_const)).subtype_mk _⟩, ?_, ?_⟩
  · apply Subtype.ext
    change c.operator + ((0 : ℝ) : ℂ) • D = c.operator
    have h : (0:ℂ) • D = 0 := (Algebra.toModule : Module ℂ c.E.hilbert.adjointable).zero_smul D
    rw [Complex.ofReal_zero,h,add_zero]
  · apply Subtype.ext
    change c.operator + ((1 : ℝ) : ℂ) • D = c.operator+D
    rw [Complex.ofReal_one,one_smul]

end Bost.Analytic.KasparovCycle
