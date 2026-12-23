module

public import Bost.Lafforgue.Homotopy.Perturb

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact ContinuousLinearMap

namespace Bost.Lafforgue

variable {E M : BanachPair ℂ ℂ}

structure ScalarPairRetract (E M : BanachPair ℂ ℂ) where
  leftIn : M.Left →L[ℂ] E.Left
  leftOut : E.Left →L[ℂ] M.Left
  rightIn : M.Right →L[ℂ] E.Right
  rightOut : E.Right →L[ℂ] M.Right
  left_split : ∀ y, leftOut (leftIn y) = y
  right_split : ∀ x, rightOut (rightIn x) = x
  left_pair : ∀ y x, M.pairing (leftOut y) x = E.pairing y (rightIn x)
  right_pair : ∀ y x, M.pairing y (rightOut x) = E.pairing (leftIn y) x

namespace ScalarPairRetract

variable (r : ScalarPairRetract E M)
    (hL : ∀ a y, E.left a y = a • y) (hR : ∀ a x, E.right a x = a • x)
    (hML : ∀ a y, M.left a y = a • y) (hMR : ∀ a x, M.right a x = a • x)

def compress : E.Operator →L[ℂ] M.Operator :=
  (((ContinuousLinearMap.compL ℂ M.Left E.Left M.Left) r.leftOut).comp
    (((ContinuousLinearMap.compL ℂ M.Left E.Left E.Left).flip r.leftIn).comp (ContinuousLinearMap.fst ℂ _ _))).prod
  (((ContinuousLinearMap.compL ℂ M.Right E.Right M.Right) r.rightOut).comp
    (((ContinuousLinearMap.compL ℂ M.Right E.Right E.Right).flip r.rightIn).comp (ContinuousLinearMap.snd ℂ _ _)))

@[simp] theorem compress_left (T : E.Operator) (y : M.Left) : (r.compress T).1 y = r.leftOut (T.1 (r.leftIn y)) := rfl
@[simp] theorem compress_right (T : E.Operator) (x : M.Right) : (r.compress T).2 x = r.rightOut (T.2 (r.rightIn x)) := rfl

include hML hMR in
theorem compress_module (T : E.Operator) (hT : E.IsModuleOperator T) : M.IsModuleOperator (r.compress T) where
  left_linear a y := by rw [hML,hML,map_smul]
  right_linear a x := by rw [hMR,hMR,map_smul]
  pairing y x := by rw [compress_left,compress_right,r.left_pair,hT.pairing,r.right_pair]

include hL hR hML hMR in
theorem compress_rankOne (x : E.Right) (y : E.Left) : r.compress (E.rankOne x y) = M.rankOne (r.rightOut x) (r.leftOut y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro w
    change r.leftOut (E.left (E.pairing (r.leftIn w) x) y) = M.left (M.pairing w (r.rightOut x)) (r.leftOut y)
    rw [hL,hML,r.right_pair,map_smul]
  · intro w
    change r.rightOut (E.right (E.pairing y (r.rightIn w)) x) = M.right (M.pairing (r.leftOut y) w) (r.rightOut x)
    rw [hR,hMR,r.left_pair,map_smul]

include hL hR hML hMR in
theorem compress_compact (T : E.Operator) (hT : T ∈ E.compactOperators) : r.compress T ∈ M.compactOperators := by
  have h : Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤ M.compactOperators.comap r.compress.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change r.compress (E.rankOne x y) ∈ M.compactOperators
    rw [r.compress_rankOne hL hR hML hMR]
    exact M.rankOne_mem_compact _ _
  exact closure_minimal h (M.isClosed_compactOperators.preimage r.compress.continuous) hT

def projection : E.Operator := (r.leftIn.comp r.leftOut,r.rightIn.comp r.rightOut)

theorem projection_sq : composeOperator r.projection r.projection = r.projection := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · change r.leftIn (r.leftOut (r.leftIn (r.leftOut x))) = r.leftIn (r.leftOut x)
    rw [r.left_split]
  · change r.rightIn (r.rightOut (r.rightIn (r.rightOut x))) = r.rightIn (r.rightOut x)
    rw [r.right_split]

include hL hR in
theorem projection_module : E.IsModuleOperator r.projection where
  left_linear a x := by rw [hL,hL,map_smul]
  right_linear a x := by rw [hR,hR,map_smul]
  pairing y x := by
    change E.pairing (r.leftIn (r.leftOut y)) x = E.pairing y (r.rightIn (r.rightOut x))
    rw [← r.right_pair,← r.left_pair]

theorem compress_id : r.compress (operatorId E) = operatorId M := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · exact r.left_split x
  · exact r.right_split x

theorem compress_compose (T S : E.Operator) : composeOperator (r.compress T) (r.compress S) =
    r.compress (composeOperator T (composeOperator r.projection S)) := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (U : WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
    (V : WeightedBanachPairAction L M (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom)
    (hLi : ∀ g y, r.leftIn (V.leftAction.action g y) = U.leftAction.action g (r.leftIn y))
    (hLo : ∀ g y, r.leftOut (U.leftAction.action g y) = V.leftAction.action g (r.leftOut y))
    (hRi : ∀ g x, r.rightIn (V.rightAction.action g x) = U.rightAction.action g (r.rightIn x))
    (hRo : ∀ g x, r.rightOut (U.rightAction.action g x) = V.rightAction.action g (r.rightOut x))

include hLi hLo hRi hRo in
theorem compress_translate (T : E.Operator) (g : G) : V.translate g (r.compress T) = r.compress (U.translate g T) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro y
    change V.leftAction.action g (r.leftOut (T.1 (r.leftIn (V.leftAction.action g⁻¹ y)))) =
      r.leftOut (U.leftAction.action g (T.1 (U.leftAction.action g⁻¹ (r.leftIn y))))
    rw [hLi,hLo]
  · intro x
    change V.rightAction.action g (r.rightOut (T.2 (r.rightIn (V.rightAction.action g⁻¹ x)))) =
      r.rightOut (U.rightAction.action g (T.2 (U.rightAction.action g⁻¹ (r.rightIn x))))
    rw [hRi,hRo]

end ScalarPairRetract
end Bost.Lafforgue
