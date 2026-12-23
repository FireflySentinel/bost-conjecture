module

public import Bost.CrossedProduct.IdempotentHomotopy

@[expose] public section

noncomputable section
open scoped Classical
open CategoryTheory

namespace Bost.CrossedProduct
variable {𝕜 : Type} [RCLike 𝕜] {G A : Type*} [Group G]
variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
variable {X Y : Type*} [MulAction G X] [MulAction G Y] {α : IsometricAction 𝕜 G A}
variable {ι κ τ : Type}

theorem MatchesPositions.zero (x : ι → X) (y : κ → X) :
    MatchesPositions x y (0 : Matrix ι κ (CrossedProduct α)) :=
  fun _ _ g h => (h (zero_apply g)).elim

theorem MatchesPositions.neg {x : ι → X} {y : κ → X} {p : Matrix ι κ (CrossedProduct α)}
    (hp : MatchesPositions x y p) : MatchesPositions x y (-p) := by
  intro i j g hg
  apply hp i j g
  intro h
  exact hg (by rw [Matrix.neg_apply, neg_apply, h, neg_zero])

theorem MatchesPositions.add {x : ι → X} {y : κ → X} {p q : Matrix ι κ (CrossedProduct α)}
    (hp : MatchesPositions x y p) (hq : MatchesPositions x y q) : MatchesPositions x y (p+q) := by
  intro i j g hg
  by_cases h : p i j g = 0
  · apply hq i j g
    intro h'
    exact hg (by rw [Matrix.add_apply, add_apply, h, h', add_zero])
  · exact hp i j g h

theorem MatchesPositions.one [DecidableEq ι] (x : ι → X) :
    MatchesPositions x x (1 : Matrix ι ι (CrossedProduct α)) := by
  intro i j g hg
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq, one_apply] at hg
    have he : g = 1 := by by_contra hn; exact hg (ite_eq_right hn)
    rw [he, one_smul]
  · exact (hg (by rw [Matrix.one_apply_ne h, zero_apply])).elim

theorem MatchesPositions.mul [Fintype κ] {x : ι → X} {y : κ → X} {z : τ → X}
    {p : Matrix ι κ (CrossedProduct α)} {q : Matrix κ τ (CrossedProduct α)}
    (hp : MatchesPositions x y p) (hq : MatchesPositions y z q) :
    MatchesPositions x z (p*q) := by
  intro i k g hg
  have hs := map_sum (eval (α := α) g) (fun j => p i j * q j k) Finset.univ
  simp only [eval_apply] at hs
  rw [Matrix.mul_apply, hs] at hg
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [mul_apply] at hj
  have hw : ∃ h, p i j h * α h (q j k (h⁻¹ * g)) ≠ 0 := by
    by_contra! hn
    exact hj (by simp [hn])
  obtain ⟨h, hh⟩ := hw
  have he : q j k (h⁻¹ * g) ≠ 0 := by
    intro he
    exact hh (by rw [he, map_zero, mul_zero])
  rw [hp i j h (left_ne_zero_of_mul hh), hq j k _ he, smul_smul, mul_inv_cancel_left]

structure TransportList (α : IsometricAction 𝕜 G A) (X : Type*) [MulAction G X] where
  size : ℕ
  position : Fin size → X

variable (α X)

def transportHom (s t : TransportList α X) :
    AddSubgroup (Matrix (Fin t.size) (Fin s.size) (CrossedProduct α)) where
  carrier := { p | MatchesPositions t.position s.position p }
  zero_mem' := MatchesPositions.zero _ _
  add_mem' := MatchesPositions.add
  neg_mem' := MatchesPositions.neg

instance : Category (TransportList α X) where
  Hom s t := transportHom (α := α) (X := X) s t
  id s := ⟨1, MatchesPositions.one s.position⟩
  comp f g := ⟨g.val * f.val, g.property.mul f.property⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.val)
  comp_id f := Subtype.ext (Matrix.one_mul f.val)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.val g.val f.val).symm

instance : Preadditive (TransportList α X) where
  homGroup s t := inferInstanceAs (AddCommGroup (transportHom (α := α) (X := X) s t))
  add_comp _ _ _ f f' g := by
    apply Subtype.ext
    change g.val * (f.val + f'.val) = g.val * f.val + g.val * f'.val
    exact Matrix.mul_add g.val f.val f'.val
  comp_add _ _ _ f g g' := by
    apply Subtype.ext
    change (g.val + g'.val) * f.val = g.val * f.val + g'.val * f.val
    exact Matrix.add_mul g.val g'.val f.val

variable {α X}

def mapPositions (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    TransportList α X ⥤ TransportList α Y where
  obj s := ⟨s.size, f ∘ s.position⟩
  map p := ⟨p.val, fun i j g hg =>
    (congrArg f (p.property i j g hg)).trans (hf g _)⟩

@[simp] theorem mapPositions_apply (f : X → Y) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {s t : TransportList α X} (p : s ⟶ t) :
    ((mapPositions f hf).map p).val = p.val :=
  rfl

end Bost.CrossedProduct
