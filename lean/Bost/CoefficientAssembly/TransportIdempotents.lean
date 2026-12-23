module

public import Bost.CoefficientAssembly.TransportCategory
public import Bost.CoefficientAssembly.CrossedProduct
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Idempotents.Karoubi

@[expose] public section

noncomputable section
open scoped Classical
open CategoryTheory CategoryTheory.Idempotents Bost.CoefficientAssembly

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {X Y : Type*} [MulAction G X] [MulAction G Y]
variable {α : IsometricAction 𝕜 G A}

abbrev TransportIdempotents (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] :=
  Core (Karoubi (TransportList α X))

def mapKaroubiPositions (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Karoubi (TransportList α X) ⥤ Karoubi (TransportList α Y) where
  obj p := ⟨(mapPositions f hf).obj p.X, (mapPositions f hf).map p.p, by
    rw [← Functor.map_comp, p.idem]⟩
  map u := ⟨(mapPositions f hf).map u.f, by
    simp only [← Functor.map_comp, u.comm]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def mapIdempotentPositions (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    TransportIdempotents α X ⥤ TransportIdempotents α Y :=
  (mapKaroubiPositions f hf).core

variable [TopologicalSpace X] [TopologicalSpace Y]

def transportIdempotentEquiv : TransportIdempotents α X ≃
    Σ n : ℕ, CoefficientAssembly.CrossedPositioned α X (Fin n) where
  toFun p := ⟨p.of.X.size, ⟨(p.of.X.position, ⟨p.of.p.val, congrArg Subtype.val p.of.idem⟩),
    (mem_crossedEndomorphisms _ _).mpr p.of.p.property⟩⟩
  invFun p := ⟨⟨⟨p.1, p.2.val.1⟩, ⟨p.2.val.2.val, (mem_crossedEndomorphisms _ _).mp p.2.property⟩,
    Subtype.ext p.2.val.2.property⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem transportIdempotentEquiv_natural
    (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) (p : TransportIdempotents α X) :
    (transportIdempotentEquiv ((mapIdempotentPositions f hf).obj p)).2.val =
      (f ∘ (transportIdempotentEquiv p).2.val.1, (transportIdempotentEquiv p).2.val.2) :=
  rfl

omit [TopologicalSpace X] in
@[simp] theorem transport_comp_val {p q r : TransportList α X} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).val = g.val * f.val := rfl

variable {p q : TransportIdempotents α X}

def TransportIsoMatrices (p q : TransportIdempotents α X) :=
  {uv : Matrix (Fin q.of.X.size) (Fin p.of.X.size) (CrossedProduct α) ×
    Matrix (Fin p.of.X.size) (Fin q.of.X.size) (CrossedProduct α) //
      MatchesPositions q.of.X.position p.of.X.position uv.1 ∧
      MatchesPositions p.of.X.position q.of.X.position uv.2 ∧
      q.of.p.val * (uv.1 * p.of.p.val) = uv.1 ∧ p.of.p.val * (uv.2 * q.of.p.val) = uv.2 ∧
      uv.2 * uv.1 = p.of.p.val ∧ uv.1 * uv.2 = q.of.p.val}

def transportIsoEquiv : (p ⟶ q) ≃ TransportIsoMatrices p q where
  toFun u := ⟨(u.iso.hom.f.val, u.iso.inv.f.val), u.iso.hom.f.property, u.iso.inv.f.property,
    by simpa only [transport_comp_val, Matrix.mul_assoc] using congrArg Subtype.val u.iso.hom.comm,
    by simpa only [transport_comp_val, Matrix.mul_assoc] using congrArg Subtype.val u.iso.inv.comm,
    congrArg (fun a => a.f.val) u.iso.hom_inv_id, congrArg (fun a => a.f.val) u.iso.inv_hom_id⟩
  invFun u := ⟨{
    hom := ⟨⟨u.val.1, u.property.1⟩, Subtype.ext (by
      simpa only [transport_comp_val, Matrix.mul_assoc] using u.property.2.2.1)⟩
    inv := ⟨⟨u.val.2, u.property.2.1⟩, Subtype.ext (by
      simpa only [transport_comp_val, Matrix.mul_assoc] using u.property.2.2.2.1)⟩
    hom_inv_id := Karoubi.hom_ext _ _ (Subtype.ext u.property.2.2.2.2.1)
    inv_hom_id := Karoubi.hom_ext _ _ (Subtype.ext u.property.2.2.2.2.2) }⟩
  left_inv u := Core.hom_ext (Karoubi.hom_ext _ _ (Subtype.ext rfl))
  right_inv u := by cases u; rfl

end Bost.CrossedProduct
