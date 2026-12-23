module

public import Bost.Lafforgue.Banach.Cycle
public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w w₁ w₂

variable {𝕜 : Type} [RCLike 𝕜] {G H A B : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {L : ContinuousLength G}
  (q : H →* G) (hq : Continuous q)
  {α' : IsometricAction 𝕜 H A} {β' : IsometricAction 𝕜 H B}
  (hα : ∀ g a, α' g a = α (q g) a) (hβ : ∀ g b, β' g b = β (q g) b)

def pullbackCovariance {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E) :
    WeightedPairedCovariance α' β' (L.pullback q hq) E where
  group :=
    { leftAction := P.group.leftAction.pullback q hq
      rightAction := P.group.rightAction.pullback q hq
      left_compatible := fun g a x =>
        (P.group.left_compatible (q g) a x).trans (congrArg (fun c => E.left c _) (hβ g a).symm)
      right_compatible := fun g a x =>
        (P.group.right_compatible (q g) a x).trans (congrArg (fun c => E.right c _) (hβ g a).symm)
      pairing_compatible := fun g x y => (P.group.pairing_compatible (q g) x y).trans (hβ g _).symm }
  right :=
    { action := P.right.action.pullback q hq
      representation := P.right.representation
      representation_bound := P.right.representation_bound
      covariant := fun g a x =>
        (P.right.covariant (q g) a x).trans
          (congrArg (fun c => P.right.representation c _) (hα g a).symm) }
  right_group := congrArg (fun U : WeightedAction (𝕜 := 𝕜) L E.Right => U.pullback q hq) P.right_group
  left := P.left
  left_bound := P.left_bound
  left_mul := P.left_mul
  left_covariance g a x :=
    (P.left_covariance (q g) a x).trans (congrArg (fun c => P.left c _) (hα g a).symm)
  module_operator := P.module_operator

theorem pullbackCovariance_translate {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E)
    (g : H) (T : E.Operator) :
    (pullbackCovariance q hq hα hβ P).group.translate g T = P.group.translate (q g) T := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · change P.group.leftAction.action (q g) (T.1 (P.group.leftAction.action (q g⁻¹) x)) =
      P.group.leftAction.action (q g) (T.1 (P.group.leftAction.action (q g)⁻¹ x))
    rw [map_inv]
  · change P.group.rightAction.action (q g) (T.2 (P.group.rightAction.action (q g⁻¹) x)) =
      P.group.rightAction.action (q g) (T.2 (P.group.rightAction.action (q g)⁻¹ x))
    rw [map_inv]

def BanachCycle.pullbackAs (x : BanachCycle.{w} α β L) : BanachCycle.{w} α' β' (L.pullback q hq) where
  E := x.E
  cov := pullbackCovariance q hq hα hβ x.cov
  dense_left := x.dense_left
  dense_right := x.dense_right
  grading := x.grading
  grading_module := x.grading_module
  grading_sq := x.grading_sq
  grading_source := x.grading_source
  grading_translate g :=
    (pullbackCovariance_translate q hq hα hβ x.cov g _).trans (x.grading_translate (q g))
  op := x.op
  op_module := x.op_module
  op_odd := x.op_odd
  defects :=
    { commutator := x.defects.commutator
      localizedConjugate := fun g a => by
        rw [pullbackCovariance_translate]
        exact x.defects.localizedConjugate (q g) a
      continuous_localizedConjugate := fun a =>
        ((x.defects.continuous_localizedConjugate a).comp hq).congr fun g =>
          (congrArg (fun T => composeOperator (T - x.op) (x.cov.sourceOperator a))
            (pullbackCovariance_translate q hq hα hβ x.cov g x.op)).symm }
  square := x.square

omit [TopologicalSpace G] [TopologicalSpace H] in
include hβ in
theorem sectionAction_pullbackAs (g : H) (f : C(I, B)) :
    sectionAction (J := I) β' g f = sectionAction (J := I) β (q g) f :=
  ContinuousMap.ext fun s => hβ g (f s)

def BanachCycle.Evaluation.pullbackAs {z : BanachCycle.{w} α (sectionAction (J := I) β) L} {t : I}
    {x : BanachCycle.{w} α β L} (e : z.Evaluation t x) :
    (z.pullbackAs q hq hα (sectionAction_pullbackAs q hβ)).Evaluation t (x.pullbackAs q hq hα hβ) where
  left := e.left
  right := e.right
  left_surjective := e.left_surjective
  right_surjective := e.right_surjective
  left_ker := e.left_ker
  right_ker := e.right_ker
  left_coeff := e.left_coeff
  right_coeff := e.right_coeff
  pairing := e.pairing
  left_group g := e.left_group (q g)
  right_group g := e.right_group (q g)
  left_source := e.left_source
  right_source := e.right_source
  left_grading := e.left_grading
  right_grading := e.right_grading
  left_op := e.left_op
  right_op := e.right_op

def BanachHomotopy.pullbackAs {x y : BanachCycle.{w} α β L} (h : BanachHomotopy x y) :
    BanachHomotopy (x.pullbackAs q hq hα hβ) (y.pullbackAs q hq hα hβ) where
  path := h.path.pullbackAs q hq hα (sectionAction_pullbackAs q hβ)
  start := h.start.pullbackAs q hq hα hβ
  finish := h.finish.pullbackAs q hq hα hβ

def BanachCycle.Iso.pullbackAs {x : BanachCycle.{w₁} α β L} {y : BanachCycle.{w₂} α β L}
    (h : x.Iso y) : (x.pullbackAs q hq hα hβ).Iso (y.pullbackAs q hq hα hβ) where
  left := h.left
  right := h.right
  left_coeff := h.left_coeff
  right_coeff := h.right_coeff
  pairing := h.pairing
  left_group g := h.left_group (q g)
  right_group g := h.right_group (q g)
  left_source := h.left_source
  right_source := h.right_source
  left_grading := h.left_grading
  right_grading := h.right_grading
  left_op := h.left_op
  right_op := h.right_op

def BanachKK.pullbackAs : BanachKK.{w} α β L → BanachKK.{w} α' β' (L.pullback q hq) :=
  BanachKK.lift (fun x => (x.pullbackAs q hq hα hβ).toKK)
    (fun _ _ h => BanachCycle.toKK_eq_of_homotopy (h.pullbackAs q hq hα hβ))
    (fun _ _ h => BanachCycle.toKK_eq_of_iso (h.pullbackAs q hq hα hβ))

@[simp] theorem BanachKK.pullbackAs_toKK (x : BanachCycle.{w} α β L) :
    BanachKK.pullbackAs q hq hα hβ x.toKK = (x.pullbackAs q hq hα hβ).toKK :=
  rfl

def BanachCycle.pullback (x : BanachCycle.{w} α β L) :
    BanachCycle.{w} (α.pullbackGroup q) (β.pullbackGroup q) (L.pullback q hq) :=
  x.pullbackAs q hq (fun _ _ => rfl) (fun _ _ => rfl)

def BanachKK.pullback : BanachKK.{w} α β L →
    BanachKK.{w} (α.pullbackGroup q) (β.pullbackGroup q) (L.pullback q hq) :=
  BanachKK.pullbackAs q hq (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem BanachKK.pullback_toKK (x : BanachCycle.{w} α β L) :
    BanachKK.pullback q hq x.toKK = (x.pullback q hq).toKK :=
  rfl

section Unit

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  (hl : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖e * b - b‖ < ε)
  (hr : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ e : B, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)

def BanachCycle.unit_pullbackAs [β.StronglyContinuous] [β'.StronglyContinuous] :
    ((BanachCycle.unit β L hl hr).pullbackAs q hq hβ hβ).Iso
      (BanachCycle.unit β' (L.pullback q hq) hl hr) where
  left := ContinuousLinearEquiv.refl 𝕜 _
  right := ContinuousLinearEquiv.refl 𝕜 _
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group g ξ := (hβ g ξ).symm
  right_group g v := (hβ g v).symm
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

end Unit

end Bost.Lafforgue
