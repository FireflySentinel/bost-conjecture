module

public import Bost.KK.Uniqueness.SelfAdjoint

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.KK.Uniqueness

open Bost.Analytic

section Cycle

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

def saPath : Path c.operatorPoint (saPoint c) := by
  let S (t : I) : 𝕜 := ((t : ℝ) : 𝕜)
  have hS : Continuous S := RCLike.continuous_ofReal.comp continuous_subtype_val
  have hadm (t : I) : c.admissibleOperator (c.operator + S t • saPerturbation c) := by
    apply admissible_add_local c
    · rw [mul_smul_comm, smul_mul_assoc, saPerturbation_odd, smul_neg]
    · intro a
      change c.representation a * (S t • (saPerturbation c).val) ∈ _
      rw [mul_smul_comm]
      exact c.E.hilbert.compactOperators.smul_mem _ (saPerturbation_left c a)
    · intro a
      change (S t • (saPerturbation c).val) * c.representation a ∈ _
      rw [smul_mul_assoc]
      exact c.E.hilbert.compactOperators.smul_mem _ (saPerturbation_right c a)
  refine ⟨⟨fun t => ⟨c.operator + S t • saPerturbation c, hadm t⟩,
    (continuous_const.add (hS.smul continuous_const)).subtype_mk _⟩, ?_, ?_⟩
  · apply Subtype.ext
    change c.operator + ((0 : ℝ) : 𝕜) • saPerturbation c = c.operator
    simp
  · apply Subtype.ext
    change c.operator + ((1 : ℝ) : 𝕜) • saPerturbation c = c.operator + saPerturbation c
    simp

end Cycle

section Continuous

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

omit [CStarRing A] in
theorem continuous_saPerturbation_defect (c : ContinuousKasparovCycle α β) (a : A) :
    Continuous fun g : G => (c.E.translateMap g (saPerturbation c.toKasparovCycle).val -
      (saPerturbation c.toKasparovCycle).val) * c.representation a := by
  refine ((continuous_sa_defect c a).sub (c.continuous_equivariance_defect a)).congr fun g => ?_
  change (c.E.translateMap g (c.operator.val + (saPerturbation c.toKasparovCycle).val) -
      (c.operator.val + (saPerturbation c.toKasparovCycle).val)) * c.representation a -
      (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a = _
  simp only [map_add, sub_mul, add_mul]
  abel

omit [CStarRing A] in
theorem continuous_saPath_defect (c : ContinuousKasparovCycle α β) (a : A) :
    Continuous fun p : G × I => (c.E.translateMap p.1 (saPath c.toKasparovCycle p.2).val.val -
      (saPath c.toKasparovCycle p.2).val.val) * c.representation a := by
  let r (p : G × I) : 𝕜 := ((p.2 : ℝ) : 𝕜)
  have hr : Continuous r :=
    RCLike.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  refine (((c.continuous_equivariance_defect a).comp continuous_fst).add
    (hr.smul ((continuous_saPerturbation_defect c a).comp continuous_fst))).congr fun p => ?_
  change (c.E.translateMap p.1 c.operator.val - c.operator.val) * c.representation a +
      r p • ((c.E.translateMap p.1 (saPerturbation c.toKasparovCycle).val -
        (saPerturbation c.toKasparovCycle).val) * c.representation a) =
    (c.E.translateMap p.1 (c.operator.val + r p • (saPerturbation c.toKasparovCycle).val) -
      (c.operator.val + r p • (saPerturbation c.toKasparovCycle).val)) * c.representation a
  simp only [map_add, map_smul, sub_mul, add_mul, smul_mul_assoc, smul_sub]
  abel

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (Statement.IsCStar 𝕜 B)]

def saOperatorHomotopy (c : ContinuousKasparovCycle α β) :
    ContinuousKasparovHomotopy c (saCycle c) := by
  let P := saPath c.toKasparovCycle
  refine ⟨Group.realizeContinuousOperatorPath c P (continuous_saPath_defect c), ?_, ?_⟩
  · have h := Group.realizeOperatorEvaluation c.toKasparovCycle P 0
    change KasparovFiberEvaluation (Group.realizeOperatorHomotopy c.toKasparovCycle P) 0
      c.toKasparovCycle
    simpa only [P.source, KasparovCycle.ofOperator_operatorPoint] using h
  · have h := Group.realizeOperatorEvaluation c.toKasparovCycle P 1
    change KasparovFiberEvaluation (Group.realizeOperatorHomotopy c.toKasparovCycle P) 1
      (c.toKasparovCycle.ofOperator (saPoint c.toKasparovCycle))
    simpa only [P.target] using h

end Continuous

end Bost.KK.Uniqueness
