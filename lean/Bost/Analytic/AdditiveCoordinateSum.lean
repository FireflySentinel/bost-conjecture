module

public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section

noncomputable section
open scoped Classical DirectSum

namespace Bost.Analytic

variable {ι A : Type*} [AddCommGroup A] {C : ι → Type*} [∀ i, AddCommGroup (C i)]
    (p : ∀ i, A →+ C i) (hSupport : ∀ x, ∃ s : Finset ι, ∀ i ∉ s, p i x = 0)

def coordinatesValue (x : A) : ⨁ i, C i :=
  DFinsupp.mk (hSupport x).choose (fun i => p i.val x)

theorem coordinatesValue_apply (x : A) (i : ι) : coordinatesValue p hSupport x i = p i x := by
  let s := (hSupport x).choose
  change (DFinsupp.mk s (fun i => p i.val x)) i = p i x
  by_cases hi : i ∈ s
  · exact DFinsupp.mk_of_mem hi
  · exact (DFinsupp.mk_of_notMem hi).trans ((hSupport x).choose_spec i hi).symm

def finitelySupportedCoordinates : A →+ ⨁ i, C i where
  toFun := coordinatesValue p hSupport
  map_zero' := DFinsupp.ext fun i => (coordinatesValue_apply p hSupport 0 i).trans (map_zero _)
  map_add' x y := DFinsupp.ext fun i => by
    change coordinatesValue p hSupport (x + y) i = coordinatesValue p hSupport x i + coordinatesValue p hSupport y i
    simp only [coordinatesValue_apply, map_add]

@[simp] theorem finitelySupportedCoordinates_apply (x : A) (i : ι) :
    finitelySupportedCoordinates p hSupport x i = p i x := coordinatesValue_apply p hSupport x i

variable (s : ∀ i, C i →+ A)

theorem finitelySupportedCoordinates_comp_toAddMonoid
    (hSelf : ∀ i x, p i (s i x) = x)
    (hOther : ∀ {i k}, k ≠ i → ∀ x, p k (s i x) = 0) :
    (finitelySupportedCoordinates p hSupport).comp (DirectSum.toAddMonoid s) = AddMonoidHom.id _ := by
  apply DirectSum.addHom_ext
  intro i x
  apply DFinsupp.ext
  intro k
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.toAddMonoid_of, finitelySupportedCoordinates_apply]
  by_cases h : k = i
  · subst k
    rw [hSelf, DirectSum.of_eq_same]
  · rw [hOther h, DirectSum.of_eq_of_ne _ _ _ h]

def finitelySupportedCoordinateEquiv
    (hSelf : ∀ i x, p i (s i x) = x)
    (hOther : ∀ {i k}, k ≠ i → ∀ x, p k (s i x) = 0)
    (hZero : ∀ x, (∀ i, p i x = 0) → x = 0) : A ≃+ ⨁ i, C i :=
  AddEquiv.ofBijective (finitelySupportedCoordinates p hSupport) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hZero x fun i => (finitelySupportedCoordinates_apply p hSupport x i).symm.trans <|
      congrArg (fun y : ⨁ i, C i => y i) hx,
    fun y => ⟨DirectSum.toAddMonoid s y, DFunLike.congr_fun
      (finitelySupportedCoordinates_comp_toAddMonoid p hSupport s hSelf hOther) y⟩⟩

end Bost.Analytic
