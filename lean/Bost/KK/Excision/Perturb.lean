module

public import Bost.KK.Category
public import Bost.Analytic.KasparovOperatorHomotopy
public import Bost.Analytic.KasparovCompactIdeal
public import Bost.LocallyCompact.KasparovContinuousOperatorPath
public import Bost.Analytic.KasparovPathPointwiseOrder

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory
open scoped unitInterval

namespace Bost.KK.Excision

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}
  (c : A.Cycle B)

local instance perturbOrder : PartialOrder B.alg.carrier := CStarAlgebra.spectralOrder _
local instance perturbStarOrder : StarOrderedRing B.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance perturbPathStarOrder : StarOrderedRing C(I, B.alg.carrier) :=
  pathCoefficientsPointwiseStarOrdered

def invariantOp (T : c.E.hilbert.adjointable) (hT : c.toKasparovCycle.admissibleOperator T)
    (hinv : ∀ g, c.E.translateMap g T.val = T.val) : A.Cycle B where
  toKasparovCycle := c.toKasparovCycle.ofOperator ⟨T, hT⟩
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect a := by
    change Continuous fun g => (c.E.translateMap g T.val - T.val) * c.representation a
    have h : (fun g => (c.E.translateMap g T.val - T.val) * c.representation a) = fun _ => 0 :=
      funext fun g => by rw [hinv, sub_self, zero_mul]
    rw [h]
    exact continuous_const

theorem cls_eq_of_operatorPath (T : c.toKasparovCycle.Operator)
    (P : Path c.toKasparovCycle.operatorPoint T)
    (hinv : ∀ t g, c.E.translateMap g (P t).val.val = (P t).val.val)
    (hT : ∀ g, c.E.translateMap g T.val.val = T.val.val) :
    cls c = cls (invariantOp c T.val T.property hT) := by
  have hb (a : A.alg.carrier) : Continuous fun z : G × I =>
      (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a := by
    have h : (fun z : G × I =>
        (c.E.translateMap z.1 (P z.2).val.val - (P z.2).val.val) * c.representation a) =
        fun _ => 0 := funext fun z => by rw [hinv, sub_self, zero_mul]
    rw [h]
    exact continuous_const
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨⟨c.realizeContinuousOperatorPath P hb, ?_, ?_⟩⟩)
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 0 c.toKasparovCycle
    simpa only [P.source, KasparovCycle.ofOperator_operatorPoint] using
      c.toKasparovCycle.realizeOperatorEvaluation P 0
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 1
      (c.toKasparovCycle.ofOperator T)
    simpa only [P.target] using c.toKasparovCycle.realizeOperatorEvaluation P 1

section Local

variable (H : c.E.hilbert.adjointable) (hc : star c.operator = c.operator) (hH : star H = H)
  (hodd : c.grading * H = -(H * c.grading))
  (hk : ∀ a, (H.val - c.operator.val) * c.representation a ∈ c.E.hilbert.compactOperators)
  (hinv : ∀ g, c.E.translateMap g H.val = H.val)
  (h0 : ∀ g, c.E.translateMap g c.operator.val = c.operator.val)

include hc hH hodd hk hinv h0

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem local_admissible (t : I) :
    c.toKasparovCycle.admissibleOperator
      (c.toKasparovCycle.operatorBlend c.operator H t) := by
  let s : ℂ := ((t : ℝ) : ℂ)
  let K : c.E.hilbert.adjointable := H - c.operator
  have hb : c.toKasparovCycle.operatorBlend c.operator H t = c.operator + s • K := by
    change (((1 - (t : ℝ)) : ℝ) : ℂ) • c.operator + s • H = c.operator + s • (H - c.operator)
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  have hKsa : star K = K := by rw [star_sub, hH, hc]
  have hs : star s = s := Complex.conj_ofReal _
  have hr (a : A.alg.carrier) :
      c.representation a ∈ c.E.hilbert.adjointable :=
    ⟨c.representation (star a), c.representation_star a⟩
  have hKπ (a : A.alg.carrier) : K.val * c.representation a ∈ c.E.hilbert.compactOperators := hk a
  have hπK (a : A.alg.carrier) : c.representation a * K.val ∈ c.E.hilbert.compactOperators := by
    let P : c.E.hilbert.adjointable := ⟨c.representation (star a), hr (star a)⟩
    let T : c.E.hilbert.adjointable := K * P
    have hT : T ∈ c.E.hilbert.compactIdeal := (c.E.hilbert.mem_compactIdeal T).mpr (hKπ (star a))
    have h := (c.E.hilbert.mem_compactIdeal _).mp (c.E.hilbert.star_mem_compactIdeal hT)
    have hP : (star P).val = c.representation a := by
      refine (c.E.hilbert.isAdjoint_star P).unique ?_
      change c.E.hilbert.IsAdjoint (c.representation (star a)) (c.representation a)
      have := c.representation_star (star a)
      rwa [star_star] at this
    have he : (star T).val = c.representation a * K.val := by
      rw [show star T = star P * star K from star_mul K P, hKsa]
      exact congrArg (· * K.val) hP
    rwa [he] at h
  have hcomm (a : A.alg.carrier) : K.val * c.representation a - c.representation a * K.val ∈
      c.E.hilbert.compactOperators := c.E.hilbert.compactOperators.sub_mem (hKπ a) (hπK a)
  rw [hb]
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a => ?_, fun g a => ?_⟩
  · have hK : c.grading * K = -(K * c.grading) := by
      rw [mul_sub, sub_mul, hodd, c.operator_odd]
      abel
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, c.operator_odd, hK, smul_neg, neg_add]
  · change (c.operator.val + s • K.val) * c.representation a -
      c.representation a * (c.operator.val + s • K.val) ∈ _
    have he : (c.operator.val + s • K.val) * c.representation a -
        c.representation a * (c.operator.val + s • K.val) =
        (c.operator.val * c.representation a - c.representation a * c.operator.val) +
          s • (K.val * c.representation a - c.representation a * K.val) := by
      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [he]
    exact c.E.hilbert.compactOperators.add_mem (c.compact_commutator a)
      (c.E.hilbert.compactOperators.smul_mem s (hcomm a))
  · change ((c.operator.val + s • K.val) * (c.operator.val + s • K.val) - 1) *
      c.representation a ∈ _
    let B : c.E.hilbert.adjointable := c.operator + s • K
    let P : c.E.hilbert.adjointable := ⟨c.representation a, hr a⟩
    have hB : B.val * c.representation a - c.representation a * B.val ∈
        c.E.hilbert.compactOperators := by
      have he : B.val * c.representation a - c.representation a * B.val =
          (c.operator.val * c.representation a - c.representation a * c.operator.val) +
            s • (K.val * c.representation a - c.representation a * K.val) := by
        change (c.operator.val + s • K.val) * c.representation a -
          c.representation a * (c.operator.val + s • K.val) = _
        rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
      rw [he]
      exact c.E.hilbert.compactOperators.add_mem (c.compact_commutator a)
        (c.E.hilbert.compactOperators.smul_mem s (hcomm a))
    have he : (B.val * B.val - 1) * c.representation a =
        (c.operator.val * c.operator.val - 1) * c.representation a +
          s • ((K.val * c.representation a) * B.val +
            K.val * (B.val * c.representation a - c.representation a * B.val) +
            c.operator.val * (K.val * c.representation a)) := by
      change ((c.operator.val + s • K.val) * (c.operator.val + s • K.val) - 1) *
        c.representation a = _ + s • (_ + K.val * ((c.operator.val + s • K.val) *
          c.representation a - c.representation a * (c.operator.val + s • K.val)) + _)
      have hmid : K.val * c.representation a * (c.operator.val + s • K.val) +
          K.val * ((c.operator.val + s • K.val) * c.representation a -
            c.representation a * (c.operator.val + s • K.val)) =
          K.val * (c.operator.val + s • K.val) * c.representation a := by
        rw [mul_sub]
        simp only [mul_assoc]
        abel
      change _ = _ + s • (K.val * c.representation a * (c.operator.val + s • K.val) +
        K.val * ((c.operator.val + s • K.val) * c.representation a -
          c.representation a * (c.operator.val + s • K.val)) +
        c.operator.val * (K.val * c.representation a))
      rw [hmid]
      simp only [add_mul, mul_add, sub_mul, one_mul, smul_add, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
      abel
    change (B.val * B.val - 1) * c.representation a ∈ _
    rw [he]
    refine c.E.hilbert.compactOperators.add_mem (c.compact_square a)
      (c.E.hilbert.compactOperators.smul_mem s (c.E.hilbert.compactOperators.add_mem
        (c.E.hilbert.compactOperators.add_mem ?_ ?_) ?_))
    · exact c.E.hilbert.mul_adjointable_mem_compact B (hKπ a)
    · exact c.E.hilbert.adjointable_mul_mem_compact K hB
    · exact c.E.hilbert.adjointable_mul_mem_compact c.operator (hKπ a)
  · have hsa : star (c.operator + s • K) = c.operator + s • K := by
      rw [star_add, star_smul, hc, hs, hKsa]
    rw [hsa, sub_self, zero_mul]
    exact Submodule.zero_mem _
  · have he : c.E.translateMap g (c.operator + s • K).val = (c.operator + s • K).val := by
      change c.E.translateMap g (c.operator.val + s • (H.val - c.operator.val)) =
        c.operator.val + s • (H.val - c.operator.val)
      rw [map_add, map_smul, map_sub, hinv, h0]
    rw [he, sub_self, zero_mul]
    exact Submodule.zero_mem _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem local_admissible_target :c.toKasparovCycle.admissibleOperator H := by
  have h := local_admissible c H hc hH hodd hk hinv h0 1
  have he : c.toKasparovCycle.operatorBlend c.operator H 1 = H := by
    simp [KasparovCycle.operatorBlend]
  rwa [he] at h

theorem cls_eq_of_local :
    cls c = cls (invariantOp c H (local_admissible_target c H hc hH hodd hk hinv h0) hinv) := by
  let T : c.toKasparovCycle.Operator := ⟨H, local_admissible_target c H hc hH hodd hk hinv h0⟩
  let P : Path c.toKasparovCycle.operatorPoint T :=
    ⟨⟨fun t => ⟨c.toKasparovCycle.operatorBlend c.operator H t,
        local_admissible c H hc hH hodd hk hinv h0 t⟩,
      (c.toKasparovCycle.continuous_operatorBlend c.operator H).subtype_mk _⟩,
      Subtype.ext (by simp [KasparovCycle.operatorBlend, KasparovCycle.operatorPoint]),
      Subtype.ext (by simp [KasparovCycle.operatorBlend, T])⟩
  refine cls_eq_of_operatorPath c T P (fun t g => ?_) hinv
  change c.E.translateMap g ((((1 - (t : ℝ)) : ℝ) : ℂ) • c.operator.val +
    (((t : ℝ)) : ℂ) • H.val) =
    (((1 - (t : ℝ)) : ℝ) : ℂ) • c.operator.val + (((t : ℝ)) : ℂ) • H.val
  rw [map_add, map_smul, map_smul, h0, hinv]

end Local

end Bost.KK.Excision
