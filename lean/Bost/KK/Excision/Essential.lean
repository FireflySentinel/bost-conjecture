module

public import Bost.KK.BottNaturalityBridge
public import Bost.KK.Excision.Perturb

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Excision

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {X Z : Obj.{u} ℂ G}

theorem cls_eq_of_comparison (c e : X.Cycle Z) (P : PushComparison c e (EquivHom.id Z))
    (hc : Essential c) (hcs : star c.operator = c.operator) (hes : star e.operator = e.operator)
    (hcomm : ∀ a, e.operator.val * e.representation a = e.representation a * e.operator.val) :
    cls e = cls c := by
  obtain ⟨d, hd, ⟨w⟩⟩ := exists_push c hcs (EquivHom.id Z)
  rw [P.class_eq w hc hcs hes hcomm, hd, ofHom_id, Category.comp_id]

section Invariant

variable (c : X.Cycle Z) (T : c.E.hilbert.adjointable)
  (hT : c.toKasparovCycle.admissibleOperator T) (hinv : ∀ g, c.E.translateMap g T.val = T.val)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem essential_invariantOp (h : Essential c) : Essential (invariantOp c T hT hinv) := h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem invariantOp_star (h : star T = T) :
    star (invariantOp c T hT hinv).operator = (invariantOp c T hT hinv).operator := h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem invariantOp_commutes (h : ∀ a, T.val * c.representation a = c.representation a * T.val)
    (a : X.alg.carrier) :
    (invariantOp c T hT hinv).operator.val * (invariantOp c T hT hinv).representation a =
      (invariantOp c T hT hinv).representation a * (invariantOp c T hT hinv).operator.val := h a

end Invariant

end Bost.KK.Excision
