module

public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

local notation "M" => c.E.hilbert

def cycleAdjointableRepresentation (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

omit [CStarRing A] in
@[simp] theorem cycleAdjointableRepresentation_star (a : A) :
    star (c.cycleAdjointableRepresentation a) = c.cycleAdjointableRepresentation (star a) := by
  apply Subtype.ext
  exact ((M).isAdjoint_star (c.cycleAdjointableRepresentation a)).unique (c.representation_star a)

omit [CStarRing A] in
private theorem compact_adjoint_mul_operator (a : A) :
    ((c.operator - star c.operator) * c.operator * c.cycleAdjointableRepresentation a).val ∈ (M).compactOperators := by
  let Q := c.cycleAdjointableRepresentation a
  let F := c.operator
  have h₁ : ((F - star F) * (F * Q - Q * F)).val ∈ (M).compactOperators :=
    (M).adjointable_mul_mem_compact (F - star F) (c.compact_commutator a)
  have h₂ : ((F - star F) * Q * F).val ∈ (M).compactOperators :=
    (M).mul_adjointable_mem_compact F (c.compact_adjoint a)
  have he : (F - star F) * F * Q = (F - star F) * (F * Q - Q * F) + (F - star F) * Q * F := by
    rw [mul_sub, mul_assoc (F - star F) Q F, sub_add_cancel, mul_assoc]
  rw [he]
  exact (M).compactOperators.add_mem h₁ h₂

omit [CStarRing A] in
theorem localized_selfAnticommutator_positive (a : A) :
    ∃ S : c.E.hilbert.adjointable,
      (((c.cycleAdjointableRepresentation a) * (c.operator * c.operator + c.operator * c.operator) *
        c.cycleAdjointableRepresentation (star a)) - star S * S).val ∈ (M).compactOperators := by
  let Q := c.cycleAdjointableRepresentation (star a)
  let F := c.operator
  let r : 𝕜 := (Real.sqrt 2 : ℝ)
  let S := r • (F * Q)
  have hr : star r * r = 2 := by
    change star ((Real.sqrt 2 : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜) = 2
    rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num), RCLike.ofReal_ofNat]
  have hS : star S * S = (2 : 𝕜) • (star Q * (star F * F) * Q) := by
    simp only [S, star_smul, star_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [mul_comm r (star r), hr]
  refine ⟨S, ?_⟩
  have hQ : c.cycleAdjointableRepresentation a = star Q := by
    change c.cycleAdjointableRepresentation a = star (c.cycleAdjointableRepresentation (star a))
    rw [c.cycleAdjointableRepresentation_star, star_star]
  rw [hQ, hS]
  change (star Q * (F * F + F * F) * Q - (2 : 𝕜) • (star Q * (star F * F) * Q)).val ∈ _
  have he : star Q * (F * F + F * F) * Q - (2 : 𝕜) • (star Q * (star F * F) * Q) =
      (2 : 𝕜) • (star Q * ((F - star F) * F * Q)) := by
    simp only [two_smul, mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
    abel
  rw [he]
  exact (M).compactOperators.smul_mem (2 : 𝕜) ((M).adjointable_mul_mem_compact (star Q)
    (c.compact_adjoint_mul_operator (star a)))

end Bost.Analytic.KasparovCycle
