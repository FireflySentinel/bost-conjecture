module

public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

def admissibleOperator (T : c.E.hilbert.adjointable) : Prop :=
  c.grading * T = -(T * c.grading) ∧
  (∀ a, T.val * c.representation a - c.representation a * T.val ∈ c.E.hilbert.compactOperators) ∧
  (∀ a, (T.val * T.val - 1) * c.representation a ∈ c.E.hilbert.compactOperators) ∧
  (∀ a, (T.val - (star T).val) * c.representation a ∈ c.E.hilbert.compactOperators) ∧
  (∀ g a, (c.E.translateMap g T.val - T.val) * c.representation a ∈ c.E.hilbert.compactOperators)

abbrev Operator := {T : c.E.hilbert.adjointable // c.admissibleOperator T}

def operatorPoint : c.Operator :=
  ⟨c.operator, c.operator_odd, c.compact_commutator, c.compact_square, c.compact_adjoint, c.compact_equivariance⟩

def ofOperator (T : c.Operator) : KasparovCycle α β :=
  { c with
    operator := T.val
    operator_odd := T.property.1
    compact_commutator := T.property.2.1
    compact_square := T.property.2.2.1
    compact_adjoint := T.property.2.2.2.1
    compact_equivariance := T.property.2.2.2.2 }

omit [CStarRing A] in
@[simp] theorem ofOperator_operatorPoint : c.ofOperator c.operatorPoint = c := by
  cases c
  rfl

def operatorHomotopySetoid : Setoid c.Operator := pathSetoid c.Operator

abbrev OperatorHomotopyClass := Quotient c.operatorHomotopySetoid

def operatorBlend (F H : c.E.hilbert.adjointable) (t : I) : c.E.hilbert.adjointable :=
  (RCLike.ofReal (1 - (t : ℝ)) : 𝕜) • F + (RCLike.ofReal (t : ℝ) : 𝕜) • H

omit [CStarRing A] in
theorem continuous_operatorBlend (F H : c.E.hilbert.adjointable) : Continuous (c.operatorBlend F H) := by
  unfold operatorBlend
  fun_prop

omit [CStarRing A] in
theorem operatorBlend_admissible_of_compact (F H : c.Operator)
    (hk : H.val.val - F.val.val ∈ c.E.hilbert.compactOperators) (t : I) :
    c.admissibleOperator (c.operatorBlend F.val H.val t) := by
  let r : 𝕜 := RCLike.ofReal (t : ℝ)
  let s : 𝕜 := RCLike.ofReal (1 - (t : ℝ))
  let K := c.operatorBlend F.val H.val t
  have hs : s = 1 - r := by simp [s, r]
  have hsr : star s = s := RCLike.conj_ofReal _
  have hrr : star r = r := RCLike.conj_ofReal _
  have hdiff : K.val - F.val.val ∈ c.E.hilbert.compactOperators := by
    change (s • F.val.val + r • H.val.val) - F.val.val ∈ _
    have he : (s • F.val.val + r • H.val.val) - F.val.val = r • (H.val.val - F.val.val) := by
      rw [hs, sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact c.E.hilbert.compactOperators.smul_mem r hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change c.grading * (s • F.val + r • H.val) = -((s • F.val + r • H.val) * c.grading)
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      F.property.1, H.property.1, smul_neg, smul_neg, neg_add]
  · intro a
    change (s • F.val.val + r • H.val.val) * c.representation a -
      c.representation a * (s • F.val.val + r • H.val.val) ∈ _
    have he : (s • F.val.val + r • H.val.val) * c.representation a -
        c.representation a * (s • F.val.val + r • H.val.val) =
      s • (F.val.val * c.representation a - c.representation a * F.val.val) +
        r • (H.val.val * c.representation a - c.representation a * H.val.val) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.E.hilbert.compactOperators.smul_mem s (F.property.2.1 a))
      (c.E.hilbert.compactOperators.smul_mem r (H.property.2.1 a))
  · intro a
    change (K.val * K.val - 1) * c.representation a ∈ _
    let P : c.E.hilbert.adjointable :=
      ⟨c.representation a, c.representation (star a), c.representation_star a⟩
    have hK : (K.val - F.val.val) * K.val + F.val.val * (K.val - F.val.val) ∈ c.E.hilbert.compactOperators :=
      c.E.hilbert.compactOperators.add_mem (c.E.hilbert.mul_adjointable_mem_compact K hdiff)
        (c.E.hilbert.adjointable_mul_mem_compact F.val hdiff)
    have he : (K.val * K.val - 1) * c.representation a =
      (F.val.val * F.val.val - 1) * c.representation a +
        ((K.val - F.val.val) * K.val + F.val.val * (K.val - F.val.val)) * c.representation a := by
      noncomm_ring
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (F.property.2.2.1 a) (c.E.hilbert.mul_adjointable_mem_compact P hK)
  · intro a
    change ((s • F.val + r • H.val).val - (star (s • F.val + r • H.val)).val) * c.representation a ∈ _
    rw [star_add, star_smul, star_smul, hsr, hrr]
    change ((s • F.val.val + r • H.val.val) - (s • (star F.val).val + r • (star H.val).val)) *
      c.representation a ∈ _
    have he : ((s • F.val.val + r • H.val.val) - (s • (star F.val).val + r • (star H.val).val)) *
        c.representation a =
      s • ((F.val.val - (star F.val).val) * c.representation a) +
        r • ((H.val.val - (star H.val).val) * c.representation a) := by
      simp only [sub_mul, add_mul, smul_mul_assoc, smul_sub]
      abel
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.E.hilbert.compactOperators.smul_mem s (F.property.2.2.2.1 a))
      (c.E.hilbert.compactOperators.smul_mem r (H.property.2.2.2.1 a))
  · intro g a
    change (c.E.translateMap g (s • F.val.val + r • H.val.val) - (s • F.val.val + r • H.val.val)) *
      c.representation a ∈ _
    have he : (c.E.translateMap g (s • F.val.val + r • H.val.val) - (s • F.val.val + r • H.val.val)) *
        c.representation a =
      s • ((c.E.translateMap g F.val.val - F.val.val) * c.representation a) +
        r • ((c.E.translateMap g H.val.val - H.val.val) * c.representation a) := by
      simp only [map_add, map_smul, sub_mul, add_mul, smul_mul_assoc, smul_sub]
      abel
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.E.hilbert.compactOperators.smul_mem s (F.property.2.2.2.2 g a))
      (c.E.hilbert.compactOperators.smul_mem r (H.property.2.2.2.2 g a))

def compactPerturbationPath (F H : c.Operator) (h : H.val.val - F.val.val ∈ c.E.hilbert.compactOperators) : Path F H :=
  ⟨⟨fun t => ⟨c.operatorBlend F.val H.val t, c.operatorBlend_admissible_of_compact F H h t⟩,
    (c.continuous_operatorBlend F.val H.val).subtype_mk _⟩,
    Subtype.ext (by simp [operatorBlend]), Subtype.ext (by simp [operatorBlend])⟩

omit [CStarRing A] in
theorem operatorHomotopy_of_compactPerturbation (F H : c.Operator)
    (h : H.val.val - F.val.val ∈ c.E.hilbert.compactOperators) : c.operatorHomotopySetoid.r F H :=
  ⟨c.compactPerturbationPath F H h⟩

end Bost.Analytic.KasparovCycle
