module

public import Bost.LocallyCompact.RegularWeightedCycle
public import Bost.Analytic.KasparovPathAction

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w w₁ w₂

section Pairs

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

def operatorId (E : BanachPair 𝕜 B) : E.Operator :=
  (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right)

def leftSpan (E : BanachPair 𝕜 B) (S : Set B) : Submodule 𝕜 E.Left :=
  Submodule.span 𝕜 {x | ∃ b ∈ S, ∃ y, E.left b y = x}

def rightSpan (E : BanachPair 𝕜 B) (S : Set B) : Submodule 𝕜 E.Right :=
  Submodule.span 𝕜 {x | ∃ b ∈ S, ∃ y, E.right b y = x}

theorem isModuleOperator_id (E : BanachPair 𝕜 B) : E.IsModuleOperator (operatorId E) where
  left_linear _ _ := rfl
  right_linear _ _ := rfl
  pairing _ _ := rfl

theorem isModuleOperator_zero (E : BanachPair 𝕜 B) : E.IsModuleOperator 0 where
  left_linear _ _ := by simp
  right_linear _ _ := by simp
  pairing _ _ := by simp

@[simp] theorem compose_id_left {E : BanachPair 𝕜 B} (T : E.Operator) :
    composeOperator (operatorId E) T = T := by
  apply Prod.ext
  · exact mul_one T.1
  · exact one_mul T.2

@[simp] theorem compose_id_right {E : BanachPair 𝕜 B} (T : E.Operator) :
    composeOperator T (operatorId E) = T := by
  apply Prod.ext
  · exact one_mul T.1
  · exact mul_one T.2

@[simp] theorem compose_zero_left {E : BanachPair 𝕜 B} (T : E.Operator) :
    composeOperator 0 T = 0 := by
  apply Prod.ext
  · exact mul_zero T.1
  · exact zero_mul T.2

@[simp] theorem compose_zero_right {E : BanachPair 𝕜 B} (T : E.Operator) :
    composeOperator T 0 = 0 := by
  apply Prod.ext
  · exact zero_mul T.1
  · exact mul_zero T.2

end Pairs

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

structure BanachCycle (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
    (L : ContinuousLength G) where
  E : BanachPair.{0, _, w, w} 𝕜 B
  cov : WeightedPairedCovariance α β L E
  dense_left : Dense ((leftSpan E Set.univ : Submodule 𝕜 E.Left) : Set E.Left)
  dense_right : Dense ((rightSpan E Set.univ : Submodule 𝕜 E.Right) : Set E.Right)
  grading : E.Operator
  grading_module : E.IsModuleOperator grading
  grading_sq : composeOperator grading grading = operatorId E
  grading_source (a : A) :
    composeOperator grading (cov.sourceOperator a) = composeOperator (cov.sourceOperator a) grading
  grading_translate (g : G) : cov.group.translate g grading = grading
  op : E.Operator
  op_module : E.IsModuleOperator op
  op_odd : composeOperator grading op = -composeOperator op grading
  defects : cov.HasCompactDefects op
  square (a : A) :
    composeOperator (composeOperator op op - operatorId E) (cov.sourceOperator a) ∈ E.compactOperators

variable {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {L : ContinuousLength G}

structure BanachCycle.Evaluation (z : BanachCycle.{w} α (sectionAction (J := I) β) L) (t : I)
    (x : BanachCycle.{w} α β L) where
  left : z.E.Left →L[𝕜] x.E.Left
  right : z.E.Right →L[𝕜] x.E.Right
  left_surjective : Function.Surjective left
  right_surjective : Function.Surjective right
  left_ker (ξ : z.E.Left) : left ξ = 0 → ξ ∈ (leftSpan z.E {b | b t = 0}).topologicalClosure
  right_ker (y : z.E.Right) : right y = 0 → y ∈ (rightSpan z.E {b | b t = 0}).topologicalClosure
  left_coeff (b : C(I, B)) (ξ : z.E.Left) : left (z.E.left b ξ) = x.E.left (b t) (left ξ)
  right_coeff (b : C(I, B)) (y : z.E.Right) : right (z.E.right b y) = x.E.right (b t) (right y)
  pairing (ξ : z.E.Left) (y : z.E.Right) : x.E.pairing (left ξ) (right y) = z.E.pairing ξ y t
  left_group (g : G) (ξ : z.E.Left) :
    left (z.cov.group.leftAction.action g ξ) = x.cov.group.leftAction.action g (left ξ)
  right_group (g : G) (y : z.E.Right) :
    right (z.cov.group.rightAction.action g y) = x.cov.group.rightAction.action g (right y)
  left_source (a : A) (ξ : z.E.Left) : left (z.cov.left a ξ) = x.cov.left a (left ξ)
  right_source (a : A) (y : z.E.Right) :
    right (z.cov.right.representation a y) = x.cov.right.representation a (right y)
  left_grading (ξ : z.E.Left) : left (z.grading.1 ξ) = x.grading.1 (left ξ)
  right_grading (y : z.E.Right) : right (z.grading.2 y) = x.grading.2 (right y)
  left_op (ξ : z.E.Left) : left (z.op.1 ξ) = x.op.1 (left ξ)
  right_op (y : z.E.Right) : right (z.op.2 y) = x.op.2 (right y)

structure BanachHomotopy (x y : BanachCycle.{w} α β L) where
  path : BanachCycle.{w} α (sectionAction (J := I) β) L
  start : path.Evaluation 0 x
  finish : path.Evaluation 1 y

structure BanachCycle.Iso (x : BanachCycle.{w₁} α β L) (y : BanachCycle.{w₂} α β L) where
  left : x.E.Left ≃L[𝕜] y.E.Left
  right : x.E.Right ≃L[𝕜] y.E.Right
  left_coeff (b : B) (ξ : x.E.Left) : left (x.E.left b ξ) = y.E.left b (left ξ)
  right_coeff (b : B) (v : x.E.Right) : right (x.E.right b v) = y.E.right b (right v)
  pairing (ξ : x.E.Left) (v : x.E.Right) : y.E.pairing (left ξ) (right v) = x.E.pairing ξ v
  left_group (g : G) (ξ : x.E.Left) :
    left (x.cov.group.leftAction.action g ξ) = y.cov.group.leftAction.action g (left ξ)
  right_group (g : G) (v : x.E.Right) :
    right (x.cov.group.rightAction.action g v) = y.cov.group.rightAction.action g (right v)
  left_source (a : A) (ξ : x.E.Left) : left (x.cov.left a ξ) = y.cov.left a (left ξ)
  right_source (a : A) (v : x.E.Right) :
    right (x.cov.right.representation a v) = y.cov.right.representation a (right v)
  left_grading (ξ : x.E.Left) : left (x.grading.1 ξ) = y.grading.1 (left ξ)
  right_grading (v : x.E.Right) : right (x.grading.2 v) = y.grading.2 (right v)
  left_op (ξ : x.E.Left) : left (x.op.1 ξ) = y.op.1 (left ξ)
  right_op (v : x.E.Right) : right (x.op.2 v) = y.op.2 (right v)

def banachRel (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) (L : ContinuousLength G)
    (x y : BanachCycle.{w} α β L) : Prop :=
  Nonempty (BanachHomotopy x y) ∨ Nonempty (x.Iso y)

def banachSetoid (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) (L : ContinuousLength G) :
    Setoid (BanachCycle.{w} α β L) :=
  Relation.EqvGen.setoid (banachRel α β L)

def BanachKK (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) (L : ContinuousLength G) :=
  Quotient (banachSetoid.{w} α β L)

def BanachCycle.toKK (x : BanachCycle.{w} α β L) : BanachKK.{w} α β L :=
  Quotient.mk (banachSetoid α β L) x

theorem BanachCycle.toKK_eq_of_homotopy {x y : BanachCycle.{w} α β L} (h : BanachHomotopy x y) :
    x.toKK = y.toKK :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨h⟩))

theorem BanachCycle.toKK_eq_of_iso {x y : BanachCycle.{w} α β L} (h : x.Iso y) :
    x.toKK = y.toKK :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨h⟩))

theorem BanachCycle.eq_of_toKK_eq {X : Sort*} (f : BanachCycle.{w} α β L → X)
    (hh : ∀ x y, BanachHomotopy x y → f x = f y) (hi : ∀ x y, x.Iso y → f x = f y)
    {x y : BanachCycle.{w} α β L} (h : x.toKK = y.toKK) : f x = f y := by
  have he : Relation.EqvGen (banachRel α β L) x y := Quotient.exact h
  clear h
  induction he with
  | rel a b hab =>
    rcases hab with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩
    · exact hh a b k
    · exact hi a b k
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact hab.trans hbc

def BanachKK.lift {X : Sort*} (f : BanachCycle.{w} α β L → X)
    (hh : ∀ x y, BanachHomotopy x y → f x = f y) (hi : ∀ x y, x.Iso y → f x = f y) :
    BanachKK.{w} α β L → X :=
  Quotient.lift f fun _ _ hxy => BanachCycle.eq_of_toKK_eq f hh hi (Quotient.sound hxy)

@[simp] theorem BanachKK.lift_toKK {X : Sort*} (f : BanachCycle.{w} α β L → X)
    (hh : ∀ x y, BanachHomotopy x y → f x = f y) (hi : ∀ x y, x.Iso y → f x = f y)
    (x : BanachCycle.{w} α β L) : BanachKK.lift f hh hi x.toKK = f x :=
  rfl

section Zero

def zeroPair : BanachPair.{0, _, w, w} 𝕜 B where
  Left := PUnit
  Right := PUnit
  left := 0
  right := 0
  pairing := 0
  left_mul _ _ _ := Subsingleton.elim _ _
  right_mul _ _ _ := Subsingleton.elim _ _
  pairing_left _ _ _ := by simp
  pairing_right _ _ _ := by simp
  pairing_bound _ _ := by simp

instance zeroPair_left_subsingleton : Subsingleton (zeroPair.{w} (𝕜 := 𝕜) (B := B)).Left :=
  inferInstanceAs (Subsingleton PUnit)

instance zeroPair_right_subsingleton : Subsingleton (zeroPair.{w} (𝕜 := 𝕜) (B := B)).Right :=
  inferInstanceAs (Subsingleton PUnit)

theorem zeroPair_operator_eq (T S : (zeroPair.{w} (𝕜 := 𝕜) (B := B)).Operator) : T = S :=
  Prod.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
    (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)

theorem zeroPair_mem_compact (T : (zeroPair.{w} (𝕜 := 𝕜) (B := B)).Operator) :
    T ∈ (zeroPair.{w} (𝕜 := 𝕜) (B := B)).compactOperators := by
  rw [zeroPair_operator_eq T 0]
  exact Submodule.zero_mem _

def trivialWeightedAction (L : ContinuousLength G) : WeightedAction (𝕜 := 𝕜) L PUnit.{w + 1} where
  action := 1
  continuous_orbit _ := continuous_const
  growth _ _ := by simp

def zeroCovariance (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) (L : ContinuousLength G) :
    WeightedPairedCovariance α β L (zeroPair.{w} (𝕜 := 𝕜) (B := B)) where
  group :=
    { leftAction := trivialWeightedAction L
      rightAction := trivialWeightedAction L
      left_compatible _ _ _ := Subsingleton.elim _ _
      right_compatible _ _ _ := Subsingleton.elim _ _
      pairing_compatible _ _ _ := by
        change (0 : B) = _
        exact (map_zero _).symm }
  right :=
    { action := trivialWeightedAction L
      representation := 0
      representation_bound _ := by simp
      covariant _ _ _ := Subsingleton.elim _ _ }
  right_group := rfl
  left := 0
  left_bound _ := by simp
  left_mul _ _ _ := Subsingleton.elim _ _
  left_covariance _ _ _ := Subsingleton.elim _ _
  module_operator _ :=
    { left_linear := fun _ _ => Subsingleton.elim _ _
      right_linear := fun _ _ => Subsingleton.elim _ _
      pairing := fun _ _ => rfl }

def BanachCycle.zero (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B) (L : ContinuousLength G) :
    BanachCycle.{w} α β L where
  E := zeroPair
  cov := zeroCovariance α β L
  dense_left x := subset_closure (by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
  dense_right x := subset_closure (by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
  grading := 0
  grading_module := isModuleOperator_zero _
  grading_sq := zeroPair_operator_eq _ _
  grading_source _ := zeroPair_operator_eq _ _
  grading_translate _ := zeroPair_operator_eq _ _
  op := 0
  op_module := isModuleOperator_zero _
  op_odd := zeroPair_operator_eq _ _
  defects :=
    { commutator := fun _ => zeroPair_mem_compact _
      localizedConjugate := fun _ _ => zeroPair_mem_compact _
      continuous_localizedConjugate := fun _ =>
        (continuous_const (y := (0 : (zeroPair.{w} (𝕜 := 𝕜) (B := B)).Operator))).congr
          fun _ => zeroPair_operator_eq _ _ }
  square _ := zeroPair_mem_compact _

end Zero

section Unit

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

theorem regularPair_dense_left
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε) :
    Dense ((leftSpan (regularPair 𝕜 B) Set.univ : Submodule 𝕜 B) : Set B) := by
  refine Metric.dense_iff.mpr fun b ε hε => ?_
  obtain ⟨e, -, he⟩ := hl b hε
  refine ⟨e * b, ?_, Submodule.subset_span ⟨e, Set.mem_univ _, b, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact he

theorem regularPair_dense_right
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    Dense ((rightSpan (regularPair 𝕜 B) Set.univ : Submodule 𝕜 B) : Set B) := by
  refine Metric.dense_iff.mpr fun b ε hε => ?_
  obtain ⟨e, -, he⟩ := hr b hε
  refine ⟨b * e, ?_, Submodule.subset_span ⟨e, Set.mem_univ _, b, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact he


def BanachCycle.unit (β : IsometricAction 𝕜 G B) [β.StronglyContinuous] (L : ContinuousLength G)
    (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
    (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε) :
    BanachCycle β β L where
  E := regularPair 𝕜 B
  cov := regularWeightedCovariance β L
  dense_left := regularPair_dense_left hl
  dense_right := regularPair_dense_right hr
  grading := operatorId _
  grading_module := isModuleOperator_id _
  grading_sq := compose_id_left _
  grading_source a := by rw [compose_id_left, compose_id_right]
  grading_translate g := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
    · change β g (β g⁻¹ x) = x
      rw [← β.mul_apply, mul_inv_cancel, β.one_apply]
    · change β g (β g⁻¹ x) = x
      rw [← β.mul_apply, mul_inv_cancel, β.one_apply]
  op := 0
  op_module := isModuleOperator_zero _
  op_odd := by simp
  defects :=
    { commutator := fun _ => by simp
      localizedConjugate := fun _ _ => by simp
      continuous_localizedConjugate := fun _ => by simpa using continuous_const }
  square a := regularWeightedCovariance_zero_squareDefect β L hr a

end Unit

end Bost.Lafforgue
