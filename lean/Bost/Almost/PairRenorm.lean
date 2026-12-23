module

public import Bost.LocallyCompact.HaarBanachOperator
public import Bost.Lafforgue.Banach.Cycle
public import Bost.Almost.OrbitNorm

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  (E : BanachPair ℂ B)
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (l : E.Left ≃L[ℂ] X) (r : E.Right ≃L[ℂ] Y)
  (hl : ∀ x, ‖l.symm x‖ ≤ ‖x‖) (hr : ∀ y, ‖r.symm y‖ ≤ ‖y‖)

def renormConjugation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) :
      (X →L[ℂ] X) →L[ℂ] Y →L[ℂ] Y :=
  ((ContinuousLinearMap.compL ℂ Y X Y) e.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ Y X X).flip e.symm.toContinuousLinearMap)

@[simp] theorem renormConjugation_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) (x : Y) :
    renormConjugation e T x = e (T (e.symm x)) := rfl

def renormPair : BanachPair ℂ B where
  Left := X
  Right := Y
  left := (renormConjugation l).comp E.left
  right := (renormConjugation r).comp E.right
  pairing := E.pairing.bilinearComp l.symm.toContinuousLinearMap r.symm.toContinuousLinearMap
  left_mul a b x := by
    change l (E.left (a*b) (l.symm x)) = l (E.left a (l.symm (l (E.left b (l.symm x)))))
    rw [ContinuousLinearEquiv.symm_apply_apply,E.left_mul]
  right_mul a b y := by
    change r (E.right (a*b) (r.symm y)) = r (E.right b (r.symm (r (E.right a (r.symm y)))))
    rw [ContinuousLinearEquiv.symm_apply_apply,E.right_mul]
  pairing_left a x y := by
    change E.pairing (l.symm (l (E.left a (l.symm x)))) (r.symm y) = a * E.pairing (l.symm x) (r.symm y)
    rw [ContinuousLinearEquiv.symm_apply_apply,E.pairing_left]
  pairing_right a x y := by
    change E.pairing (l.symm x) (r.symm (r (E.right a (r.symm y)))) = E.pairing (l.symm x) (r.symm y)*a
    rw [ContinuousLinearEquiv.symm_apply_apply,E.pairing_right]
  pairing_bound x y := (E.pairing_bound (l.symm x) (r.symm y)).trans (mul_le_mul (hl x) (hr y) (norm_nonneg _) (norm_nonneg _))

local notation "F" => renormPair E l r hl hr

def renormOperator : E.Operator →L[ℂ] (F).Operator :=
  ((renormConjugation l).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    ((renormConjugation r).comp (ContinuousLinearMap.snd ℂ _ _))

@[simp] theorem renormOperator_left (T : E.Operator) (x : X) :
    (renormOperator E l r hl hr T).1 x = l (T.1 (l.symm x)) := rfl

@[simp] theorem renormOperator_right (T : E.Operator) (x : Y) :
    (renormOperator E l r hl hr T).2 x = r (T.2 (r.symm x)) := rfl

theorem renormOperator_compose (T S : E.Operator) :
    renormOperator E l r hl hr (composeOperator T S) =
      composeOperator (renormOperator E l r hl hr T) (renormOperator E l r hl hr S) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    change l (S.1 (T.1 (l.symm x))) = l (S.1 (l.symm (l (T.1 (l.symm x)))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · intro y
    change r (T.2 (S.2 (r.symm y))) = r (T.2 (r.symm (r (S.2 (r.symm y)))))
    rw [ContinuousLinearEquiv.symm_apply_apply]

theorem renormOperator_module (T : E.Operator) (hT : E.IsModuleOperator T) :
    (F).IsModuleOperator (renormOperator E l r hl hr T) := by
  constructor
  · intro a x
    change l (T.1 (l.symm (l (E.left a (l.symm x)))) ) = l (E.left a (l.symm (l (T.1 (l.symm x)))))
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,hT.left_linear]
  · intro a y
    change r (T.2 (r.symm (r (E.right a (r.symm y))))) = r (E.right a (r.symm (r (T.2 (r.symm y)))))
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,hT.right_linear]
  · intro x y
    change E.pairing (l.symm (l (T.1 (l.symm x)))) (r.symm y) = E.pairing (l.symm x) (r.symm (r (T.2 (r.symm y))))
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,hT.pairing]

theorem renormOperator_rankOne (x : E.Right) (y : E.Left) :
    renormOperator E l r hl hr (E.rankOne x y) = (F).rankOne (r x) (l y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro w
    change l (E.left (E.pairing (l.symm w) x) y) = l (E.left (E.pairing (l.symm w) (r.symm (r x))) (l.symm (l y)))
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  · intro w
    change r (E.right (E.pairing y (r.symm w)) x) = r (E.right (E.pairing (l.symm (l y)) (r.symm w)) (r.symm (r x)))
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem renormOperator_compact (T : E.Operator) (hT : T ∈ E.compactOperators) :
    renormOperator E l r hl hr T ∈ (F).compactOperators := by
  have h : Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
      (F).compactOperators.comap (renormOperator E l r hl hr).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change renormOperator E l r hl hr (E.rankOne x y) ∈ (F).compactOperators
    rw [renormOperator_rankOne]
    exact (F).rankOne_mem_compact _ _
  exact closure_minimal h ((F).isClosed_compactOperators.preimage (renormOperator E l r hl hr).continuous) hT

theorem renorm_left_intertwine (a : B) (x : E.Left) : l (E.left a x) = (F).left a (l x) := by
  change l (E.left a x) = l (E.left a (l.symm (l x)))
  rw [l.symm_apply_apply]

theorem renorm_right_intertwine (a : B) (x : E.Right) : r (E.right a x) = (F).right a (r x) := by
  change r (E.right a x) = r (E.right a (r.symm (r x)))
  rw [r.symm_apply_apply]

theorem renorm_leftSpan (S : Set B) (x : E.Left) (hx : x ∈ (leftSpan E S).topologicalClosure) :
    l x ∈ (leftSpan F S).topologicalClosure := by
  have h : leftSpan E S ≤ ((leftSpan F S).topologicalClosure).comap l.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a,ha,y,rfl⟩
    change l (E.left a y) ∈ (leftSpan F S).topologicalClosure
    rw [renorm_left_intertwine E l r hl hr]
    have hy : (F).left a (l y) ∈ leftSpan F S := Submodule.subset_span ⟨a,ha,l y,rfl⟩
    exact (leftSpan F S).le_topologicalClosure hy
  have hc : IsClosed ((leftSpan F S).topologicalClosure : Set (F).Left) := Submodule.isClosed_topologicalClosure _
  exact closure_minimal (show (leftSpan E S : Set E.Left) ⊆ l ⁻¹' ((leftSpan F S).topologicalClosure : Set (F).Left) from h) (hc.preimage l.continuous) hx

theorem renorm_rightSpan (S : Set B) (x : E.Right) (hx : x ∈ (rightSpan E S).topologicalClosure) :
    r x ∈ (rightSpan F S).topologicalClosure := by
  have h : rightSpan E S ≤ ((rightSpan F S).topologicalClosure).comap r.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a,ha,y,rfl⟩
    change r (E.right a y) ∈ (rightSpan F S).topologicalClosure
    rw [renorm_right_intertwine E l r hl hr]
    have hy : (F).right a (r y) ∈ rightSpan F S := Submodule.subset_span ⟨a,ha,r y,rfl⟩
    exact (rightSpan F S).le_topologicalClosure hy
  have hc : IsClosed ((rightSpan F S).topologicalClosure : Set (F).Right) := Submodule.isClosed_topologicalClosure _
  exact closure_minimal (show (rightSpan E S : Set E.Right) ⊆ r ⁻¹' ((rightSpan F S).topologicalClosure : Set (F).Right) from h) (hc.preimage r.continuous) hx

end Bost.Lafforgue
