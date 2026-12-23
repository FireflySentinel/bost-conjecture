module

public import Bost.KK.Uniqueness.Module
public import Bost.LocallyCompact.HaarDescentCompactKernel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open scoped unitInterval
open Set

namespace Bost.KK.Uniqueness

open Bost.Analytic

section Compact

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

theorem adjointableRankOne_star (x y : M.V) :
    star (M.adjointableRankOne x y) = M.adjointableRankOne y x :=
  Subtype.ext ((M.isAdjoint_star (M.adjointableRankOne x y)).unique (M.isAdjoint_rankOne x y))

theorem star_val_mem_compact {T : M.adjointable} (hT : T.val ∈ M.compactOperators) :
    (star T).val ∈ M.compactOperators := by
  let W := Submodule.span 𝕜 (range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2)
  have hW : ∀ Z ∈ W, (star Z).val ∈ M.compactOperators := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hZ
      rw [adjointableRankOne_star]
      exact M.rankOne_mem_compact y x
    | zero =>
      rw [star_zero]
      exact M.compactOperators.zero_mem
    | add x y _ _ hx hy =>
      rw [star_add]
      exact M.compactOperators.add_mem hx hy
    | smul r x _ hx =>
      rw [star_smul]
      exact M.compactOperators.smul_mem (star r) hx
  exact closure_minimal hW (M.isClosed_compactOperators.preimage
    (continuous_subtype_val.comp continuous_star)) ((M.mem_closure_adjointableRankOne T).mpr hT)

end Compact

section Cycle

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

def repAdj (a : A) : c.E.hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

omit [CStarRing A] in
theorem repAdj_star (a : A) : star (repAdj c a) = repAdj c (star a) :=
  Subtype.ext ((c.E.hilbert.isAdjoint_star (repAdj c a)).unique (c.representation_star a))

omit [CStarRing A] in
theorem star_mul_rep_mem_compact (D : c.E.hilbert.adjointable)
    (hD : ∀ a, c.representation a * D.val ∈ c.E.hilbert.compactOperators) (a : A) :
    (star D).val * c.representation a ∈ c.E.hilbert.compactOperators := by
  have h := star_val_mem_compact c.E.hilbert (T := repAdj c (star a) * D) (hD (star a))
  rw [star_mul, repAdj_star, star_star] at h
  exact h

omit [CStarRing A] in
theorem rep_mul_star_mem_compact (D : c.E.hilbert.adjointable)
    (hD : ∀ a, D.val * c.representation a ∈ c.E.hilbert.compactOperators) (a : A) :
    c.representation a * (star D).val ∈ c.E.hilbert.compactOperators := by
  have h := star_val_mem_compact c.E.hilbert (T := D * repAdj c (star a)) (hD (star a))
  rw [star_mul, repAdj_star, star_star] at h
  exact h

omit [CStarRing A] in
theorem admissible_add_local (D : c.E.hilbert.adjointable)
    (ho : c.grading * D = -(D * c.grading))
    (hl : ∀ a, c.representation a * D.val ∈ c.E.hilbert.compactOperators)
    (hr : ∀ a, D.val * c.representation a ∈ c.E.hilbert.compactOperators) :
    c.admissibleOperator (c.operator + D) := by
  have K := c.E.hilbert.compactOperators
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_add, add_mul, c.operator_odd, ho, neg_add]
  · intro a
    change (c.operator.val + D.val) * c.representation a -
      c.representation a * (c.operator.val + D.val) ∈ c.E.hilbert.compactOperators
    have he : (c.operator.val + D.val) * c.representation a -
        c.representation a * (c.operator.val + D.val) =
        (c.operator.val * c.representation a - c.representation a * c.operator.val) +
          (D.val * c.representation a - c.representation a * D.val) := by noncomm_ring
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.compact_commutator a)
      (c.E.hilbert.compactOperators.sub_mem (hr a) (hl a))
  · intro a
    change ((c.operator.val + D.val) * (c.operator.val + D.val) - 1) * c.representation a ∈
      c.E.hilbert.compactOperators
    have he : ((c.operator.val + D.val) * (c.operator.val + D.val) - 1) * c.representation a =
        (c.operator.val * c.operator.val - 1) * c.representation a +
        (c.operator.val * (D.val * c.representation a) +
          D.val * (c.operator.val * c.representation a - c.representation a * c.operator.val) +
          (D.val * c.representation a) * c.operator.val +
          D.val * (D.val * c.representation a)) := by noncomm_ring
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.compact_square a)
      (c.E.hilbert.compactOperators.add_mem (c.E.hilbert.compactOperators.add_mem
        (c.E.hilbert.compactOperators.add_mem
          (c.E.hilbert.adjointable_mul_mem_compact c.operator (hr a))
          (c.E.hilbert.adjointable_mul_mem_compact D (c.compact_commutator a)))
        (c.E.hilbert.mul_adjointable_mem_compact c.operator (hr a)))
        (c.E.hilbert.adjointable_mul_mem_compact D (hr a)))
  · intro a
    rw [star_add]
    change ((c.operator.val + D.val) - ((star c.operator).val + (star D).val)) *
      c.representation a ∈ c.E.hilbert.compactOperators
    have he : ((c.operator.val + D.val) - ((star c.operator).val + (star D).val)) *
        c.representation a = (c.operator.val - (star c.operator).val) * c.representation a +
          (D.val * c.representation a - (star D).val * c.representation a) := by noncomm_ring
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.compact_adjoint a)
      (c.E.hilbert.compactOperators.sub_mem (hr a) (star_mul_rep_mem_compact c D hl a))
  · intro g a
    have h : c.E.translateMap g D.val * c.representation a ∈ c.E.hilbert.compactOperators := by
      have h' := c.E.translate_mem_compact g (hr (α g⁻¹ a))
      rw [c.E.translateMap_mul, c.representation_equivariant, ← α.mul_apply, mul_inv_cancel,
        α.one_apply] at h'
      exact h'
    change (c.E.translateMap g (c.operator.val + D.val) - (c.operator.val + D.val)) *
      c.representation a ∈ c.E.hilbert.compactOperators
    rw [map_add]
    have he : (c.E.translateMap g c.operator.val + c.E.translateMap g D.val -
        (c.operator.val + D.val)) * c.representation a =
        (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a +
          (c.E.translateMap g D.val * c.representation a - D.val * c.representation a) := by
      noncomm_ring
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.compact_equivariance g a)
      (c.E.hilbert.compactOperators.sub_mem h (hr a))

def saPerturbation : c.E.hilbert.adjointable := (2⁻¹ : 𝕜) • (star c.operator - c.operator)

omit [CStarRing A] in
theorem star_operator_odd : c.grading * star c.operator = -(star c.operator * c.grading) := by
  have he := congrArg star c.operator_odd
  rw [star_mul, star_neg, star_mul, c.grading_star] at he
  rw [he, neg_neg]

omit [CStarRing A] in
theorem saPerturbation_odd :
    c.grading * saPerturbation c = -(saPerturbation c * c.grading) := by
  rw [saPerturbation, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, star_operator_odd,
    c.operator_odd, ← smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

omit [CStarRing A] in
theorem saPerturbation_right (a : A) :
    (saPerturbation c).val * c.representation a ∈ c.E.hilbert.compactOperators := by
  change ((2⁻¹ : 𝕜) • ((star c.operator).val - c.operator.val)) * c.representation a ∈ _
  rw [smul_mul_assoc, ← neg_sub, neg_mul]
  exact c.E.hilbert.compactOperators.smul_mem _
    (c.E.hilbert.compactOperators.neg_mem (c.compact_adjoint a))

omit [CStarRing A] in
theorem star_saPerturbation : star (saPerturbation c) = -saPerturbation c := by
  rw [saPerturbation, star_smul, star_sub, star_star, ← smul_neg, neg_sub]
  congr 1
  simp

omit [CStarRing A] in
theorem saPerturbation_left (a : A) :
    c.representation a * (saPerturbation c).val ∈ c.E.hilbert.compactOperators := by
  have h := rep_mul_star_mem_compact c (saPerturbation c) (saPerturbation_right c) a
  rw [star_saPerturbation] at h
  have h' := c.E.hilbert.compactOperators.neg_mem h
  change -(c.representation a * -(saPerturbation c).val) ∈ _ at h'
  rw [mul_neg, neg_neg] at h'
  exact h'

def saPoint : c.Operator :=
  ⟨c.operator + saPerturbation c, admissible_add_local c _ (saPerturbation_odd c)
    (saPerturbation_left c) (saPerturbation_right c)⟩

omit [CStarRing A] in
theorem saPoint_val : (saPoint c).val = (2⁻¹ : 𝕜) • (c.operator + star c.operator) := by
  change c.operator + (2⁻¹ : 𝕜) • (star c.operator - c.operator) = _
  module

omit [CStarRing A] in
theorem star_saPoint : star (saPoint c).val = (saPoint c).val := by
  rw [saPoint_val, star_smul, star_add, star_star, add_comm]
  congr 1
  simp

omit [CStarRing A] in
theorem saPoint_eq (h : star c.operator = c.operator) : (saPoint c).val = c.operator := by
  rw [saPoint_val, h, ← two_smul 𝕜, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [CStarRing A] in
theorem fiber_star {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {d : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t d) (x : P.E.hilbert.V) :
    e.map ((star P.operator).val x) = (star d.operator).val (e.map x) := by
  apply d.E.hilbert.eq_of_inner_eq
  intro w
  refine e.dense.induction_on w (isClosed_eq (d.E.hilbert.continuous_inner_left _)
    (d.E.hilbert.continuous_inner_left _)) (fun y => ?_)
  rw [e.inner, ← (P.E.hilbert.isAdjoint_star P.operator) y x, ← e.inner, e.operator,
    (d.E.hilbert.isAdjoint_star d.operator)]

def saEvaluation {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {d : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t d) :
    KasparovFiberEvaluation (P.ofOperator (saPoint P)) t (d.ofOperator (saPoint d)) where
  map := e.map
  dense := e.dense
  right := e.right
  inner := e.inner
  action := e.action
  grading := e.grading
  representation := e.representation
  operator x := by
    have h1 : e.map (P.operator.val x) = d.operator.val (e.map x) := e.operator x
    have h2 : e.map ((star P.operator).val x) = (star d.operator).val (e.map x) := fiber_star e x
    have h3 : e.map (P.operator.val x + (2⁻¹ : 𝕜) • ((star P.operator).val x - P.operator.val x)) =
        d.operator.val (e.map x) +
          (2⁻¹ : 𝕜) • ((star d.operator).val (e.map x) - d.operator.val (e.map x)) := by
      rw [map_add, map_smul, map_sub, h1, h2]
    exact h3

end Cycle

section Continuous

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem star_translate (E : EquivariantHilbertModule β) (g : G) (T : E.hilbert.adjointable) :
    star (E.translate g T) = E.translate g (star T) :=
  Subtype.ext ((E.hilbert.isAdjoint_star (E.translate g T)).unique
    (E.translate_isAdjoint g (E.hilbert.isAdjoint_star T)))

omit [CStarRing A] in
theorem continuous_rep_mul_defect (c : ContinuousKasparovCycle α β) (b : A) :
    Continuous fun g : G => c.representation b *
      (c.E.translateMap g c.operator.val - c.operator.val) := by
  have h : Continuous fun g : G => c.operator.val * c.representation b -
      c.haarTwistedCommutator g b - c.representation b * c.operator.val :=
    (continuous_const.sub (c.continuous_haarTwistedCommutator.comp
      (continuous_id.prodMk continuous_const))).sub continuous_const
  refine h.congr fun g => ?_
  rw [ContinuousKasparovCycle.haarTwistedCommutator]
  noncomm_ring

omit [CStarRing A] in
theorem continuous_sa_defect (c : ContinuousKasparovCycle α β) (a : A) :
    Continuous fun g : G => (c.E.translateMap g (saPoint c.toKasparovCycle).val.val -
      (saPoint c.toKasparovCycle).val.val) * c.representation a := by
  let X : G → c.E.hilbert.adjointable := fun g =>
    repAdj c.toKasparovCycle (star a) * (c.E.translate g c.operator - c.operator)
  have hX : Continuous X := by
    apply Continuous.subtype_mk
    exact continuous_rep_mul_defect c (star a)
  have hY : Continuous fun g => (star (X g)).val := continuous_subtype_val.comp (continuous_star.comp hX)
  have h : Continuous fun g : G =>
      (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a +
        ((2⁻¹ : 𝕜) • (star (X g)).val - (2⁻¹ : 𝕜) •
          ((c.E.translateMap g c.operator.val - c.operator.val) * c.representation a)) :=
    (c.continuous_equivariance_defect a).add ((hY.const_smul (2⁻¹ : 𝕜)).sub
      ((c.continuous_equivariance_defect a).const_smul (2⁻¹ : 𝕜)))
  refine h.congr fun g => ?_
  have hs : (star (X g)).val = (c.E.translateMap g (star c.operator).val - (star c.operator).val) *
      c.representation a := by
    change (star (repAdj c.toKasparovCycle (star a) * (c.E.translate g c.operator - c.operator))).val = _
    rw [star_mul, star_sub, star_translate, repAdj_star, star_star]
    rfl
  rw [hs]
  change _ = (c.E.translateMap g (c.operator.val + (2⁻¹ : 𝕜) • ((star c.operator).val -
    c.operator.val)) - (c.operator.val + (2⁻¹ : 𝕜) • ((star c.operator).val - c.operator.val))) *
      c.representation a
  rw [map_add, map_smul, map_sub]
  simp only [smul_mul_assoc, sub_mul, add_mul, smul_sub]
  abel

def saCycle (c : ContinuousKasparovCycle α β) : ContinuousKasparovCycle α β :=
  withOperator c (saPoint c.toKasparovCycle) (continuous_sa_defect c)

def IsSA (c : ContinuousKasparovCycle α β) : Prop := star c.operator = c.operator

omit [CStarRing A] in
theorem saCycle_isSA (c : ContinuousKasparovCycle α β) : IsSA (saCycle c) :=
  star_saPoint c.toKasparovCycle

omit [IsTopologicalGroup G] [CStarRing A] in
theorem withOperator_self (c : ContinuousKasparovCycle α β) (F : c.toKasparovCycle.Operator)
    (hF : ∀ a, Continuous fun g : G =>
      (c.E.translateMap g F.val.val - F.val.val) * c.representation a)
    (h : F.val = c.operator) : withOperator c F hF = c := by
  rcases F with ⟨F, hF'⟩
  change F = c.operator at h
  subst h
  rfl

omit [CStarRing A] in
theorem saCycle_eq (c : ContinuousKasparovCycle α β) (h : IsSA c) :
    saCycle c = c :=
  withOperator_self c _ _ (saPoint_eq c.toKasparovCycle h)

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (Statement.IsCStar 𝕜 B)]

def saHomotopy {c d : ContinuousKasparovCycle α β} (H : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (saCycle c) (saCycle d) :=
  ⟨saCycle H.pathCycle, saEvaluation H.start, saEvaluation H.finish⟩

end Continuous

end Bost.KK.Uniqueness
