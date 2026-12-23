module

public import Definitions.Analytic.KasparovHomotopy

public import Bost.Analytic.KasparovPathCycle

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

universe w

section PathData

variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

namespace KasparovFiberEvaluation

variable {P : KasparovCycle.{w} α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle.{w} α β}
  (e : KasparovFiberEvaluation P t c)

omit [CStarRing A] in
theorem norm_sq (x : P.E.hilbert.V) : ‖e.map x‖ ^ 2 = ‖P.E.hilbert.inner x x t‖ := by
  rw [← c.E.hilbert.inner_norm, e.inner]

omit [CStarRing A] in
theorem map_eq_zero_iff (x : P.E.hilbert.V) : e.map x = 0 ↔ P.E.hilbert.inner x x t = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [← e.norm_sq, h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · intro h
    have he := e.norm_sq x
    rw [h, norm_zero, pow_two] at he
    exact norm_eq_zero.mp (mul_self_eq_zero.mp he)

end KasparovFiberEvaluation

structure KasparovHomotopy (c d : KasparovCycle.{w} α β) where
  pathCycle : KasparovCycle.{w} α (sectionAction (J := I) β)
  start : KasparovFiberEvaluation pathCycle 0 c
  finish : KasparovFiberEvaluation pathCycle 1 d

def kasparovHomotopySetoid (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) :
    Setoid (KasparovCycle.{w} α β) where
  r := Relation.EqvGen (fun c d => Nonempty (KasparovHomotopy c d))
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev KasparovHomotopyClasses (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) :=
  Quotient (kasparovHomotopySetoid.{w} α β)

end PathData

namespace KasparovCycle

variable {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I, B)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

variable (c : KasparovCycle.{w} α β) {F H : c.Operator}

def realizeOperatorEvaluation (P : Path F H) (t : I) :
    KasparovFiberEvaluation (c.realizeOperatorHomotopy P) t (c.ofOperator (P t)) where
  map := ContinuousMap.evalCLM ℂ (M := c.E.hilbert.V) t
  dense := fun x => subset_closure ⟨ContinuousMap.const I x, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

def homotopyOfOperatorPath (P : Path F H) : KasparovHomotopy (c.ofOperator F) (c.ofOperator H) where
  pathCycle := c.realizeOperatorHomotopy P
  start := by simpa only [P.source] using c.realizeOperatorEvaluation P 0
  finish := by simpa only [P.target] using c.realizeOperatorEvaluation P 1

theorem homotopyClass_eq_of_compactPerturbation (F H : c.Operator)
    (h : H.val.val - F.val.val ∈ c.E.hilbert.compactOperators) :
    (Quotient.mk (kasparovHomotopySetoid.{w} α β) (c.ofOperator F)) =
    Quotient.mk (kasparovHomotopySetoid.{w} α β) (c.ofOperator H) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.homotopyOfOperatorPath (c.compactPerturbationPath F H h)⟩)

end KasparovCycle
end Bost.Analytic
