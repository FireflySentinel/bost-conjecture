module

public import Bost.Analytic.KasparovHomotopy

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost

namespace IsometricAction

variable {𝕜 G H A : Type*} [NormedField 𝕜] [Group G] [Group H] [NonUnitalNormedRing A]
  [NormedSpace 𝕜 A]

def pullbackGroup (α : IsometricAction 𝕜 H A) (q : G →* H) : IsometricAction 𝕜 G A where
  toMonoidHom := α.toMonoidHom.comp q
  smul_toMonoidHom g r a := α.smul_toMonoidHom (q g) r a
  norm_toMonoidHom g a := α.norm_toMonoidHom (q g) a

@[simp] theorem pullbackGroup_apply (α : IsometricAction 𝕜 H A) (q : G →* H) (g : G) (a : A) :
    α.pullbackGroup q g a = α (q g) a := rfl

end IsometricAction

namespace Analytic

universe w

variable {𝕜 G H A B : Type*} [RCLike 𝕜] [Group G] [Group H]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  {α : IsometricAction 𝕜 H A} {β : IsometricAction 𝕜 H B}

abbrev EquivariantHilbertModule.pullbackGroupAs (E : EquivariantHilbertModule.{w} β) (q : G →* H)
    (β' : IsometricAction 𝕜 G B) (hβ : ∀ g b, β' g b = β (q g) b) :
    EquivariantHilbertModule.{w} β' where
  hilbert := E.hilbert
  act g := E.act (q g)
  act_one x := by rw [map_one]; exact E.act_one x
  act_mul g h x := by rw [map_mul]; exact E.act_mul (q g) (q h) x
  act_right g x b := by rw [hβ]; exact E.act_right (q g) x b
  act_inner g x y := by rw [hβ]; exact E.act_inner (q g) x y

abbrev EquivariantHilbertModule.pullbackGroup (E : EquivariantHilbertModule.{w} β) (q : G →* H) :
    EquivariantHilbertModule.{w} (β.pullbackGroup q) := E.pullbackGroupAs q _ fun _ _ => rfl

@[simp] theorem EquivariantHilbertModule.pullbackGroupAs_translateMap (E : EquivariantHilbertModule.{w} β)
    (q : G →* H) (β' : IsometricAction 𝕜 G B) (hβ : ∀ g b, β' g b = β (q g) b)
    (g : G) (T : E.hilbert.V →L[𝕜] E.hilbert.V) :
    (E.pullbackGroupAs q β' hβ).translateMap g T = E.translateMap (q g) T := by
  ext x
  change E.act (q g) (T (E.act (q g⁻¹) x)) = E.act (q g) (T (E.act (q g)⁻¹ x))
  rw [map_inv]

variable [StarModule 𝕜 B]

@[simp] theorem EquivariantHilbertModule.pullbackGroupAs_translate (E : EquivariantHilbertModule.{w} β)
    (q : G →* H) (β' : IsometricAction 𝕜 G B) (hβ : ∀ g b, β' g b = β (q g) b)
    (g : G) (T : E.hilbert.adjointable) :
    (E.pullbackGroupAs q β' hβ).translate g T = E.translate (q g) T := by
  apply Subtype.ext
  exact E.pullbackGroupAs_translateMap q _ _ g T.val

def KasparovCycle.pullbackGroupAs (c : KasparovCycle.{w} α β) (q : G →* H)
    (β' : IsometricAction 𝕜 G B) (hβ : ∀ g b, β' g b = β (q g) b) :
    KasparovCycle.{w} (α.pullbackGroup q) β' where
  E := c.E.pullbackGroupAs q β' hβ
  countablyGenerated := c.countablyGenerated
  grading := c.grading
  grading_star := c.grading_star
  grading_square := c.grading_square
  grading_equivariant g := (c.E.pullbackGroupAs_translate q _ _ g _).trans (c.grading_equivariant (q g))
  representation := c.representation
  representation_star := c.representation_star
  representation_bound := c.representation_bound
  representation_even := c.representation_even
  representation_equivariant g a :=
    (c.E.pullbackGroupAs_translateMap q _ _ g _).trans (c.representation_equivariant (q g) a)
  operator := c.operator
  operator_odd := c.operator_odd
  compact_commutator := c.compact_commutator
  compact_square := c.compact_square
  compact_adjoint := c.compact_adjoint
  compact_equivariance g a := by
    change (((c.E.pullbackGroupAs q β' hβ).translateMap g c.operator.val - c.operator.val) * c.representation a) ∈
      c.E.hilbert.compactOperators
    rw [c.E.pullbackGroupAs_translateMap]
    exact c.compact_equivariance (q g) a

abbrev KasparovCycle.pullbackGroup (c : KasparovCycle.{w} α β) (q : G →* H) :
    KasparovCycle.{w} (α.pullbackGroup q) (β.pullbackGroup q) := c.pullbackGroupAs q _ fun _ _ => rfl

omit [CStarRing A] in
theorem KasparovCycle.Degenerate.pullbackGroup {c : KasparovCycle.{w} α β} (hc : c.Degenerate) (q : G →* H) :
    (c.pullbackGroup q).Degenerate := by
  refine ⟨hc.1, hc.2.1, hc.2.2.1, fun g a => ?_⟩
  change ((c.E.pullbackGroup q).translateMap g c.operator.val - c.operator.val) * c.representation a = 0
  rw [c.E.pullbackGroupAs_translateMap]
  exact hc.2.2.2 (q g) a

section Homotopies

variable {A₀ B₀ : Type*} [NonUnitalNormedRing A₀] [NormedSpace 𝕜 A₀] [StarRing A₀] [CStarRing A₀]
  [NonUnitalNormedRing B₀] [NormedSpace 𝕜 B₀] [StarRing B₀] [CStarRing B₀] [StarModule 𝕜 B₀]
  {α₀ : IsometricAction 𝕜 H A₀} {β₀ : IsometricAction 𝕜 H B₀}

def KasparovCycle.pullbackGroupPath (P : KasparovCycle.{w} α₀ (sectionAction (J := I) β₀)) (q : G →* H) :
    KasparovCycle.{w} (α₀.pullbackGroup q) (sectionAction (J := I) (β₀.pullbackGroup q)) :=
  P.pullbackGroupAs q _ fun _ _ => ContinuousMap.ext fun _ => rfl

def KasparovFiberEvaluation.pullbackGroup {P : KasparovCycle.{w} α₀ (sectionAction (J := I) β₀)}
    {t : I} {c : KasparovCycle.{w} α₀ β₀} (e : KasparovFiberEvaluation P t c) (q : G →* H) :
    KasparovFiberEvaluation (P.pullbackGroupPath q) t (c.pullbackGroup q) where
  map := e.map
  dense := e.dense
  right := e.right
  inner := e.inner
  action g := e.action (q g)
  grading := e.grading
  representation := e.representation
  operator := e.operator

def KasparovHomotopy.pullbackGroup {c d : KasparovCycle.{w} α₀ β₀}
    (P : KasparovHomotopy c d) (q : G →* H) : KasparovHomotopy (c.pullbackGroup q) (d.pullbackGroup q) where
  pathCycle := P.pathCycle.pullbackGroupPath q
  start := P.start.pullbackGroup q
  finish := P.finish.pullbackGroup q

def KasparovHomotopyClasses.pullbackGroup (q : G →* H) : KasparovHomotopyClasses.{w} α₀ β₀ →
    KasparovHomotopyClasses.{w} (α₀.pullbackGroup q) (β₀.pullbackGroup q) :=
  Quotient.map (fun c => c.pullbackGroup q) fun c d h => by
    change Relation.EqvGen (fun p r => Nonempty (KasparovHomotopy p r)) c d at h
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨h.some.pullbackGroup q⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Homotopies

end Analytic
end Bost
