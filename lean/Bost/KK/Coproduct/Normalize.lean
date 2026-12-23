module

public import Bost.KK.Coproduct.Intertwining
public import Bost.KK.Descent.Factorization.ComparisonPerturbation

@[expose] public noncomputable section

namespace Bost.KK.Coproduct

open Analytic Statement Factorization

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : star c.operator = c.operator)

local instance coeffStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩


def delta : c.E.hilbert.adjointable := transform c.operator - c.operator

include hc in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem delta_odd : c.grading * delta c = -(delta c * c.grading) := by
  rw [delta, mul_sub, sub_mul, transform_odd c.operator (denominator_unit c.operator hc)
    c.operator_odd, c.operator_odd]
  abel

include hc in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem delta_sa : star (delta c) = delta c := by
  rw [delta, star_sub, transform_star c.operator (denominator_unit c.operator hc) hc, hc]

include hc in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem delta_right (a : X.alg.carrier) :
    (delta c).val * c.representation a ∈ c.E.hilbert.compactOperators := by
  let B := -(Ring.inverse (1 + c.operator*c.operator) * c.operator)
  have e : delta c = B * (c.operator*c.operator - 1) :=
    transform_sub c.operator (denominator_unit c.operator hc)
  rw [e]
  change B.val * (c.operator.val * c.operator.val - 1) * c.representation a ∈ _
  rw [mul_assoc]
  exact c.E.hilbert.adjointable_mul_mem_compact B (c.compact_square a)

include hc in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem delta_left (a : X.alg.carrier) :
    c.representation a * (delta c).val ∈ c.E.hilbert.compactOperators := by
  have h := Uniqueness.rep_mul_star_mem_compact c.toKasparovCycle (delta c) (delta_right c hc) a
  rwa [delta_sa c hc] at h

def normalize : X.Cycle Y :=
  localPerturbationCycle c (delta c) (delta_odd c hc) (delta_left c hc) (delta_right c hc)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalize_op : (normalize c hc).operator = transform c.operator := by
  change c.operator + (transform c.operator - c.operator) = _
  abel

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalize_sa : star (normalize c hc).operator = (normalize c hc).operator := by
  rw [normalize_op]
  exact transform_star c.operator (denominator_unit c.operator hc) hc

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalize_bound : ‖(normalize c hc).operator‖ ≤ 1 := by
  rw [normalize_op]
  exact transform_norm c.operator hc

theorem normalize_class : cls (normalize c hc) = cls c :=
  (localPerturbation_class c (delta c) (delta_odd c hc) (delta_left c hc) (delta_right c hc)).symm

open CategoryTheory

theorem bounded_rep (x : X ⟶ Y) :
    ∃ d : X.Cycle Y, cls d = x ∧ star d.operator = d.operator ∧ ‖d.operator‖ ≤ 1 := by
  obtain ⟨b,rfl⟩ := cls_surjective x
  let d := Uniqueness.saCycle b
  have hs : star d.operator = d.operator := Uniqueness.saCycle_isSA b
  have he : cls b = cls d :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨Uniqueness.saOperatorHomotopy b⟩)
  exact ⟨normalize d hs,(normalize_class d hs).trans he.symm,normalize_sa d hs,normalize_bound d hs⟩

end Bost.KK.Coproduct
