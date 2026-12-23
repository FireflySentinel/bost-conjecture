module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Order.Directed

@[expose] public noncomputable section

namespace Bost.Criterion.Gamma

section Glue

variable {I : Type*} [Preorder I] [IsDirectedOrder I] {A : I → Type*} [∀ i, AddGroup (A i)]
  {M T : Type*} [AddGroup M] [AddGroup T]
  (incl : ∀ i, A i →+ M) (val : ∀ i, A i →+ T) (tr : ∀ i j, i ≤ j → A i →+ A j)
  (hincl : ∀ i j (h : i ≤ j) (y : A i), incl j (tr i j h y) = incl i y)
  (hval : ∀ i j (h : i ≤ j) (y : A i), val j (tr i j h y) = val i y)
  (hsurj : ∀ z : M, ∃ i y, incl i y = z)
  (hwd : ∀ i j (y : A i) (y' : A j), incl i y = incl j y' → val i y = val j y')

def glueValue (z : M) : T :=
  val (hsurj z).choose (hsurj z).choose_spec.choose

omit [Preorder I] [IsDirectedOrder I] in
include hwd in
theorem glueValue_incl (i : I) (y : A i) : glueValue incl val hsurj (incl i y) = val i y :=
  hwd _ i _ y (hsurj (incl i y)).choose_spec.choose_spec

include hincl hval hwd in
theorem glueValue_add (z z' : M) :
    glueValue incl val hsurj (z + z') =
      glueValue incl val hsurj z + glueValue incl val hsurj z' := by
  obtain ⟨i, y, rfl⟩ := hsurj z
  obtain ⟨j, y', rfl⟩ := hsurj z'
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  have h : incl i y + incl j y' = incl k (tr i k hi y + tr j k hj y') := by
    rw [map_add, hincl, hincl]
  rw [h, glueValue_incl incl val hsurj hwd, glueValue_incl incl val hsurj hwd,
    glueValue_incl incl val hsurj hwd, map_add, hval, hval]

def glue : M →+ T :=
  AddMonoidHom.mk' (glueValue incl val hsurj) (glueValue_add incl val tr hincl hval hsurj hwd)

theorem glue_incl (i : I) (y : A i) :
    glue incl val tr hincl hval hsurj hwd (incl i y) = val i y :=
  glueValue_incl incl val hsurj hwd i y

theorem glue_unique (f : M →+ T) (hf : ∀ i y, f (incl i y) = val i y) :
    f = glue incl val tr hincl hval hsurj hwd := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨i, y, rfl⟩ := hsurj z
  rw [hf, glue_incl]

end Glue

theorem glue_natural {I : Type*} {A A' : I → Type*} {M M' T T' : Type*}
    {incl : ∀ i, A i → M} {val : ∀ i, A i → T} {incl' : ∀ i, A' i → M'} {val' : ∀ i, A' i → T'}
    {g : M → T} {g' : M' → T'} (hg : ∀ i y, g (incl i y) = val i y)
    (hg' : ∀ i y, g' (incl' i y) = val' i y) (hsurj : ∀ z, ∃ i y, incl i y = z)
    (m : M → M') (t : T → T') (a : ∀ i, A i → A' i)
    (hincl : ∀ i y, incl' i (a i y) = m (incl i y)) (hval : ∀ i y, val' i (a i y) = t (val i y))
    (z : M) : g' (m z) = t (g z) := by
  obtain ⟨i, y, rfl⟩ := hsurj z
  rw [← hincl, hg', hval, hg]

end Bost.Criterion.Gamma
