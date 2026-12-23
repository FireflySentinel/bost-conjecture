module

public import Bost.Analytic.WeightedAction
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

structure BanachPair (𝕜 B : Type*) [NontriviallyNormedField 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B] where
  Left : Type*
  Right : Type*
  [leftNorm : NormedAddCommGroup Left]
  [rightNorm : NormedAddCommGroup Right]
  [leftSpace : NormedSpace 𝕜 Left]
  [rightSpace : NormedSpace 𝕜 Right]
  [leftComplete : CompleteSpace Left]
  [rightComplete : CompleteSpace Right]
  left : B →L[𝕜] Left →L[𝕜] Left
  right : B →L[𝕜] Right →L[𝕜] Right
  pairing : Left →L[𝕜] Right →L[𝕜] B
  left_mul (a b : B) (x : Left) : left (a * b) x = left a (left b x)
  right_mul (a b : B) (x : Right) : right (a * b) x = right b (right a x)
  pairing_left (a : B) (x : Left) (y : Right) : pairing (left a x) y = a * pairing x y
  pairing_right (a : B) (x : Left) (y : Right) : pairing x (right a y) = pairing x y * a
  pairing_bound (x : Left) (y : Right) : ‖pairing x y‖ ≤ ‖x‖ * ‖y‖

attribute [instance] BanachPair.leftNorm BanachPair.rightNorm BanachPair.leftSpace BanachPair.rightSpace
  BanachPair.leftComplete BanachPair.rightComplete

namespace BanachPair

variable (E : BanachPair 𝕜 B)

abbrev Operator := (E.Left →L[𝕜] E.Left) × (E.Right →L[𝕜] E.Right)

def rankOne (x : E.Right) (y : E.Left) : E.Operator :=
  ⟨((ContinuousLinearMap.apply 𝕜 E.Left y).comp E.left).comp (E.pairing.flip x),
    ((ContinuousLinearMap.apply 𝕜 E.Right x).comp E.right).comp (E.pairing y)⟩

@[simp] theorem rankOne_left (x : E.Right) (y z : E.Left) :
    (E.rankOne x y).1 z = E.left (E.pairing z x) y := rfl

@[simp] theorem rankOne_right (x : E.Right) (y : E.Left) (z : E.Right) :
    (E.rankOne x y).2 z = E.right (E.pairing y z) x := rfl

theorem rankOne_pairing (x : E.Right) (y z : E.Left) (v : E.Right) :
    E.pairing ((E.rankOne x y).1 z) v = E.pairing z ((E.rankOne x y).2 v) := by
  rw [E.rankOne_left, E.rankOne_right, E.pairing_left, E.pairing_right]

def compactOperators : Submodule 𝕜 E.Operator :=
  (Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2)).topologicalClosure

theorem rankOne_mem_compact (x : E.Right) (y : E.Left) : E.rankOne x y ∈ E.compactOperators :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,y), rfl⟩)

theorem isClosed_compactOperators : IsClosed (E.compactOperators : Set E.Operator) :=
  Submodule.isClosed_topologicalClosure _

end BanachPair

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

structure WeightedBanachPairAction (L : ContinuousLength G) (E : BanachPair 𝕜 B) (β : G →* (B ≃+* B)) where
  leftAction : WeightedAction (𝕜 := 𝕜) L E.Left
  rightAction : WeightedAction (𝕜 := 𝕜) L E.Right
  left_compatible (g : G) (a : B) (x : E.Left) :
    leftAction.action g (E.left a x) = E.left (β g a) (leftAction.action g x)
  right_compatible (g : G) (a : B) (x : E.Right) :
    rightAction.action g (E.right a x) = E.right (β g a) (rightAction.action g x)
  pairing_compatible (g : G) (x : E.Left) (y : E.Right) :
    E.pairing (leftAction.action g x) (rightAction.action g y) = β g (E.pairing x y)

namespace WeightedBanachPairAction

variable {E : BanachPair 𝕜 B} {L : ContinuousLength G} {β : G →* (B ≃+* B)}
  (U : WeightedBanachPairAction L E β)

def pullback (q : H →* G) (hq : Continuous q) : WeightedBanachPairAction (L.pullback q hq) E (β.comp q) where
  leftAction := U.leftAction.pullback q hq
  rightAction := U.rightAction.pullback q hq
  left_compatible g := U.left_compatible (q g)
  right_compatible g := U.right_compatible (q g)
  pairing_compatible g := U.pairing_compatible (q g)

def enlargeLength {M : ContinuousLength G} (h : ∀ g, L g ≤ M g) : WeightedBanachPairAction M E β where
  leftAction := U.leftAction.enlargeLength h
  rightAction := U.rightAction.enlargeLength h
  left_compatible := U.left_compatible
  right_compatible := U.right_compatible
  pairing_compatible := U.pairing_compatible

def conjugate {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (A : G →* (W ≃L[𝕜] W)) (g : G) : (W →L[𝕜] W) →L[𝕜] (W →L[𝕜] W) :=
  (ContinuousLinearMap.mul 𝕜 _ (A g).toContinuousLinearMap).comp
    ((ContinuousLinearMap.mul 𝕜 _).flip (A g⁻¹).toContinuousLinearMap)

def translate (g : G) : E.Operator →L[𝕜] E.Operator :=
  (conjugate U.leftAction.action g).prodMap (conjugate U.rightAction.action g)

@[simp] theorem translate_left (g : G) (T : E.Operator) (x : E.Left) :
    (U.translate g T).1 x = U.leftAction.action g (T.1 (U.leftAction.action g⁻¹ x)) := rfl

@[simp] theorem translate_right (g : G) (T : E.Operator) (x : E.Right) :
    (U.translate g T).2 x = U.rightAction.action g (T.2 (U.rightAction.action g⁻¹ x)) := rfl

theorem translate_pullback (q : H →* G) (hq : Continuous q) (g : H) (T : E.Operator) :
    (U.pullback q hq).translate g T = U.translate (q g) T := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · change U.leftAction.action (q g) (T.1 (U.leftAction.action (q g⁻¹) x)) =
      U.leftAction.action (q g) (T.1 (U.leftAction.action (q g)⁻¹ x))
    rw [map_inv]
  · change U.rightAction.action (q g) (T.2 (U.rightAction.action (q g⁻¹) x)) =
      U.rightAction.action (q g) (T.2 (U.rightAction.action (q g)⁻¹ x))
    rw [map_inv]

theorem pullback_localizedDefect (q : H →* G) (hq : Continuous q) (T : E.Operator)
    (F : E.Operator →L[𝕜] E.Operator)
    (hc : Continuous (fun g => F (U.translate g T - T)))
    (hK : ∀ g, F (U.translate g T - T) ∈ E.compactOperators) :
    Continuous (fun g => F ((U.pullback q hq).translate g T - T)) ∧
      ∀ g, F ((U.pullback q hq).translate g T - T) ∈ E.compactOperators := by
  simp only [U.translate_pullback]
  exact ⟨hc.comp hq, fun g => hK (q g)⟩

theorem translate_rankOne (g : G) (x : E.Right) (y : E.Left) :
    U.translate g (E.rankOne x y) = E.rankOne (U.rightAction.action g x) (U.leftAction.action g y) := by
  have hl (z : E.Left) : U.leftAction.action g (U.leftAction.action g⁻¹ z) = z := by
    change (U.leftAction.action g * U.leftAction.action g⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hr (z : E.Right) : U.rightAction.action g (U.rightAction.action g⁻¹ z) = z := by
    change (U.rightAction.action g * U.rightAction.action g⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro z
    simp only [translate_left, E.rankOne_left, U.left_compatible, ← U.pairing_compatible, hl]
  · apply ContinuousLinearMap.ext
    intro z
    simp only [translate_right, E.rankOne_right, U.right_compatible, ← U.pairing_compatible, hr]

theorem translate_mem_compact (g : G) {T : E.Operator} (hT : T ∈ E.compactOperators) :
    U.translate g T ∈ E.compactOperators := by
  let F := Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2)
  suffices h : closure (F : Set E.Operator) ⊆ (U.translate g) ⁻¹' (E.compactOperators : Set E.Operator) from h hT
  apply closure_minimal _ (E.isClosed_compactOperators.preimage (U.translate g).continuous)
  intro S hS
  change U.translate g S ∈ E.compactOperators
  change S ∈ Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) at hS
  induction hS using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨⟨x,y⟩, rfl⟩ := hS
    rw [U.translate_rankOne]
    exact E.rankOne_mem_compact (U.rightAction.action g x) (U.leftAction.action g y)
  | zero => rw [map_zero]; exact E.compactOperators.zero_mem
  | add S T _ _ hS hT => rw [map_add]; exact E.compactOperators.add_mem hS hT
  | smul a S _ hS => rw [map_smul]; exact E.compactOperators.smul_mem _ hS

end WeightedBanachPairAction

end Bost.Analytic
