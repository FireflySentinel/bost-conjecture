module

public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

local notation "K" => c.E.hilbert.compactOperators
local notation "Γ" => c.grading
local notation "F" => c.operator

def opposite : KasparovCycle α β :=
  { c with
    grading := -Γ
    grading_star := (star_neg _).trans (congrArg Neg.neg c.grading_star)
    grading_square := (neg_mul_neg _ _).trans c.grading_square
    grading_equivariant := fun g => by
      apply Subtype.ext
      change c.E.translateMap g (-(Γ).val)=-(Γ).val
      rw [map_neg]
      exact congrArg Neg.neg (congrArg Subtype.val (c.grading_equivariant g))
    representation_even := fun a => by
      change (-(Γ).val)*c.representation a=c.representation a*(-(Γ).val)
      rw [neg_mul,mul_neg,c.representation_even a]
    operator := -F
    operator_odd := (neg_mul_neg _ _).trans (c.operator_odd.trans (congrArg Neg.neg (neg_mul_neg _ _).symm))
    compact_commutator := fun a => by
      change (-(F).val)*c.representation a-c.representation a*(-(F).val) ∈ K
      have h : (-(F).val)*c.representation a-c.representation a*(-(F).val) =
          -((F).val*c.representation a-c.representation a*(F).val) := by
        rw [neg_mul,mul_neg,neg_sub_neg,neg_sub]
      exact h.symm ▸ (K).neg_mem (c.compact_commutator a)
    compact_square := fun a => by
      change ((-(F).val)*(-(F).val)-1)*c.representation a ∈ K
      rw [neg_mul_neg]
      exact c.compact_square a
    compact_adjoint := fun a => by
      rw [star_neg]
      change (-(F).val - -(star (F)).val)*c.representation a ∈ K
      rw [neg_sub_neg,← neg_sub,neg_mul]
      exact (K).neg_mem (c.compact_adjoint a)
    compact_equivariance := fun g a => by
      change (c.E.translateMap g (-(F).val)-(-(F).val))*c.representation a ∈ K
      rw [map_neg,neg_sub_neg,← neg_sub,neg_mul]
      exact (K).neg_mem (c.compact_equivariance g a) }

end Bost.Analytic.KasparovCycle

namespace Bost.Analytic.ContinuousKasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

def opposite : ContinuousKasparovCycle α β where
  toKasparovCycle := c.toKasparovCycle.opposite
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect a := ((c.continuous_equivariance_defect a).neg).congr (fun g => by
    change -((c.E.translateMap g c.operator.val-c.operator.val)*c.representation a) =
      (c.E.translateMap g (-c.operator.val)-(-c.operator.val))*c.representation a
    rw [map_neg,neg_sub_neg,← neg_mul,neg_sub])

end Bost.Analytic.ContinuousKasparovCycle
