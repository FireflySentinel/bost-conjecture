module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Limits Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

def basicClosure (B : Set (Triangle C)) : Set (Triangle C) :=
  {T | ∃ T₀ ∈ B, Nonempty (T ≅ T₀)}

variable (B : Set (Triangle C))

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem basicClosure_of_iso {T T' : Triangle C} (e : T ≅ T') (h : T' ∈ basicClosure B) :
    T ∈ basicClosure B := by
  obtain ⟨T₀, hT₀, ⟨e'⟩⟩ := h
  exact ⟨T₀, hT₀, ⟨e ≪≫ e'⟩⟩

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem mem_basicClosure {T : Triangle C} (h : T ∈ B) : T ∈ basicClosure B :=
  ⟨T, h, ⟨Iso.refl _⟩⟩

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem basicClosure_map (F : Triangle C ⥤ Triangle C)
    (hF : ∀ T ∈ B, F.obj T ∈ basicClosure B) {T : Triangle C} (h : T ∈ basicClosure B) :
    F.obj T ∈ basicClosure B := by
  obtain ⟨T₀, hT₀, ⟨e⟩⟩ := h
  exact basicClosure_of_iso B (F.mapIso e) (hF T₀ hT₀)

variable (hinv : ∀ T ∈ B, T.invRotate ∈ basicClosure B)
  (hshift : ∀ T ∈ B, (Triangle.shiftFunctor C 1).obj T ∈ basicClosure B)

include hinv hshift in
omit [HasZeroObject C] in
theorem basicClosure_rotate {T : Triangle C} (h : T ∈ basicClosure B) :
    T.rotate ∈ basicClosure B := by
  have h₁ : (Triangle.shiftFunctor C 1).obj T ∈ basicClosure B :=
    basicClosure_map B _ hshift h
  have h₂ : T.rotate.rotate.rotate ∈ basicClosure B :=
    basicClosure_of_iso B ((rotateRotateRotateIso C).app T) h₁
  have h₃ : T.rotate.rotate.rotate.invRotate.invRotate ∈ basicClosure B :=
    basicClosure_map B (invRotate C) hinv (basicClosure_map B (invRotate C) hinv h₂)
  refine basicClosure_of_iso B ?_ h₃
  exact (rotCompInvRot.app T.rotate) ≪≫
    (invRotate C).mapIso (rotCompInvRot.app T.rotate.rotate)

def Complete₃ (T₁ T₂ : Triangle C) : Prop :=
  ∀ (a : T₁.obj₁ ⟶ T₂.obj₁) (c : T₁.obj₃ ⟶ T₂.obj₃), T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃ →
    ∃ b : T₁.obj₂ ⟶ T₂.obj₂, T₁.mor₁ ≫ b = a ≫ T₂.mor₁ ∧ T₁.mor₂ ≫ c = b ≫ T₂.mor₂

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem Complete₃.of_iso {T₁ T₂ S₁ S₂ : Triangle C} (e₁ : T₁ ≅ S₁) (e₂ : T₂ ≅ S₂)
    (h : Complete₃ S₁ S₂) : Complete₃ T₁ T₂ := by
  intro a c hac
  obtain ⟨b, hb₁, hb₂⟩ := h (e₁.inv.hom₁ ≫ a ≫ e₂.hom.hom₁)
    (e₁.inv.hom₃ ≫ c ≫ e₂.hom.hom₃) (by
      have w₁ := e₁.inv.comm₃
      have w₂ := e₂.hom.comm₃
      simp only [Functor.map_comp]
      rw [reassoc_of% w₁, reassoc_of% hac, w₂]
      simp only [Category.assoc])
  refine ⟨e₁.hom.hom₂ ≫ b ≫ e₂.inv.hom₂, ?_, ?_⟩
  · have w₁ := e₁.hom.comm₁
    have w₂ := e₂.inv.comm₁
    rw [reassoc_of% w₁, reassoc_of% hb₁]
    simp only [Iso.hom_inv_id_triangle_hom₁_assoc]
    rw [w₂, Iso.hom_inv_id_triangle_hom₁_assoc]
  · have w₁ := e₁.hom.comm₂
    have w₂ := e₂.inv.comm₂
    calc T₁.mor₂ ≫ c = T₁.mor₂ ≫ e₁.hom.hom₃ ≫ (e₁.inv.hom₃ ≫ c ≫ e₂.hom.hom₃) ≫ e₂.inv.hom₃ := by
          simp
      _ = e₁.hom.hom₂ ≫ (S₁.mor₂ ≫ e₁.inv.hom₃ ≫ c ≫ e₂.hom.hom₃) ≫ e₂.inv.hom₃ := by
          rw [reassoc_of% w₁]; simp only [Category.assoc]
      _ = (e₁.hom.hom₂ ≫ b ≫ e₂.inv.hom₂) ≫ T₂.mor₂ := by
          rw [hb₂]; simp only [Category.assoc]; rw [w₂]

variable (hcontr : ∀ X : C, contractibleTriangle X ∈ basicClosure B)
  (hcocone : ∀ {X Y : C} (f : X ⟶ Y), ∃ T ∈ B, Nonempty (Arrow.mk f ≅ Arrow.mk T.mor₃))
  (hcomplete : ∀ T₁ ∈ B, ∀ T₂ ∈ B, Complete₃ T₁ T₂)

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem basicClosure_cocone_of {X Y : C} (f : X ⟶ Y) {T : Triangle C} (hT : T ∈ basicClosure B)
    (e : Arrow.mk f ≅ Arrow.mk T.mor₁) :
    ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ basicClosure B := by
  refine ⟨T.obj₃, e.hom.right ≫ T.mor₂, T.mor₃ ≫ (e.inv.left)⟦(1 : ℤ)⟧', ?_⟩
  refine basicClosure_of_iso B ?_ hT
  refine Triangle.isoMk _ _ (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) (Iso.refl _)
    ?_ ?_ ?_
  · have := e.hom.w
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom] at this
    simp [this]
  · simp only [Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₂, Functor.mapIso_hom,
      Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [Triangle.mk_obj₃, Triangle.mk_obj₁, Triangle.mk_mor₃, Iso.refl_hom,
      Category.id_comp, Category.assoc, Functor.mapIso_hom]
    rw [← Functor.map_comp]
    change T.mor₃ ≫ ((Arrow.leftFunc.mapIso e).inv ≫ (Arrow.leftFunc.mapIso e).hom)⟦(1 : ℤ)⟧' = _
    simp

include hinv hshift hcocone in
omit [HasZeroObject C] in
theorem basicClosure_cocone {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ basicClosure B := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hcocone f
  exact basicClosure_cocone_of B f (basicClosure_rotate B hinv hshift
    (basicClosure_rotate B hinv hshift (mem_basicClosure B hT))) e

include hcomplete in
omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
theorem basicClosure_complete₃ (T₁ : Triangle C) (h₁ : T₁ ∈ basicClosure B)
    (T₂ : Triangle C) (h₂ : T₂ ∈ basicClosure B) : Complete₃ T₁ T₂ := by
  obtain ⟨S₁, hS₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨S₂, hS₂, ⟨e₂⟩⟩ := h₂
  exact Complete₃.of_iso e₁ e₂ (hcomplete S₁ hS₁ S₂ hS₂)

include hinv hshift hcomplete in
omit [HasZeroObject C] in
theorem basicClosure_complete (T₁ : Triangle C) (h₁ : T₁ ∈ basicClosure B)
    (T₂ : Triangle C) (h₂ : T₂ ∈ basicClosure B)
    (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂) (hab : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃ := by
  obtain ⟨c, hc₁, hc₂⟩ := basicClosure_complete₃ B hcomplete T₁.rotate
    (basicClosure_rotate B hinv hshift h₁) T₂.rotate (basicClosure_rotate B hinv hshift h₂) b
    (a⟦(1 : ℤ)⟧') (by
      change (-T₁.mor₁⟦(1 : ℤ)⟧') ≫ b⟦(1 : ℤ)⟧' = a⟦(1 : ℤ)⟧' ≫ (-T₂.mor₁⟦(1 : ℤ)⟧')
      rw [Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp, ← Functor.map_comp,
        hab])
  exact ⟨c, hc₁, hc₂⟩

include hinv hshift hcontr hcocone hcomplete in
@[instance_reducible]
def pretriangulatedOfBasic : Pretriangulated C where
  distinguishedTriangles := basicClosure B
  isomorphic_distinguished _ h₁ _ e := basicClosure_of_iso B e h₁
  contractible_distinguished := hcontr
  distinguished_cocone_triangle f := basicClosure_cocone B hinv hshift hcocone f
  rotate_distinguished_triangle T := ⟨basicClosure_rotate B hinv hshift, fun h =>
    basicClosure_of_iso B (rotCompInvRot.app T) (basicClosure_map B (invRotate C) hinv h)⟩
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b hab :=
    basicClosure_complete B hinv hshift hcomplete T₁ h₁ T₂ h₂ a b hab

end Bost.MeyerNest
