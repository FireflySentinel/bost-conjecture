import Bost.TopK.Cubes
import Bost.TopK.Map

/-! # The class in K-theory of a loop of idempotents of arbitrary size

A loop of idempotents indexed by ι ⊕ ι is placed in the prescribed matrices of
size Width a after sufficiently many multiplications by the Bott class.
The class does not depend on the number of steps or on the choice of coordinates.
-/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop Cubes
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j : ℤ} {a : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NeZero (BottData.d 𝕜)]

theorem classOf_hom {p q : Family 𝕜 A j a} (h : GenLoop.Homotopic p q) : classOf p = classOf q := by
  unfold classOf
  rw [(element_eq p q).mpr h]

theorem classOf_trans (i : axis 𝕜 j (a+1)) (p q : Family 𝕜 A j a) :
    classOf (transAt i p q) = classOf p + classOf q := by
  unfold classOf
  rw [element_add,_root_.map_add]

/-- Two expansions of one loop in the same matrix size have the same class. -/
theorem classOf_common {p : Cubes A ι (axis 𝕜 j (a+1))} {q r : Family 𝕜 A j a}
    (hq : Expands p q) (hr : Expands p r) : classOf q = classOf r := by
  rw [← classOf_advance q,← classOf_advance r]
  exact classOf_hom (hq.suspend.padded (𝕜:=𝕜) hr.suspend)

def smallClass (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) : K 𝕜 A j :=
  classOf (place (fit h) p)

theorem smallClass_read {p : Cubes A ι (axis 𝕜 j (a+1))} {q : Family 𝕜 A j a}
    (h : Expands p q) (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) :
    smallClass a p hp = classOf q :=
  classOf_common ⟨fit hp,rfl⟩ h

theorem smallClass_expand {p : Cubes A ι (axis 𝕜 j (a+1))} {q : Cubes A κ (axis 𝕜 j (a+1))}
    (h : Expands p q) (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a))
    (hq : Fintype.card κ ≤ Fintype.card (Width 𝕜 a)) :
    smallClass a p hp = smallClass a q hq :=
  smallClass_read (q:=place (fit hq) q) (h.trans ⟨fit hq,rfl⟩) hp

theorem smallClass_step (p : Cubes A ι (axis 𝕜 j (a+1)))
    (hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 a))
    (hq : Fintype.card (Next 𝕜 ι) ≤ Fintype.card (Width 𝕜 (a+1))) :
    smallClass (j:=j) (a+1) (susp p) hq = smallClass a p hp := by
  let q : Family 𝕜 A j a := place (fit hp) p
  have h : Expands p q := ⟨fit hp,rfl⟩
  have h' : Expands (susp (𝕜:=𝕜) p) (advance (j:=j) (a:=a) q) :=
    h.suspend.trans (Expands.right_block _)
  exact (smallClass_read (a:=a+1) h' hq).trans (classOf_advance q)

/-- Evaluation after k multiplications by the Bott class. -/
def delayedClass : ∀ (k a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    Cubes A ι (axis 𝕜 j (a+1)) →
    Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → K 𝕜 A j
  | 0, a, _, _, _, p, h => smallClass a p (by simpa using h)
  | k+1, a, _, _, _, p, h => delayedClass k (a+1) (susp p) (bound_step h)

theorem delayedClass_succ (k a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
    (h' : Fintype.card ι ≤ (k+2) * Fintype.card (Width 𝕜 a)) :
    delayedClass (k+1) a p h' = delayedClass k a p h := by
  induction k generalizing a ι with
  | zero =>
    simp only [delayedClass]
    exact smallClass_step p (by simpa using h) (by simpa using bound_step (k:=0) h')
  | succ k ih =>
    exact ih (a+1) (susp p) (bound_step h) (bound_step h')

theorem delayedClass_le {k l : ℕ} (hkl : k ≤ l) (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a))
    (h' : Fintype.card ι ≤ (l+1) * Fintype.card (Width 𝕜 a)) :
    delayedClass l a p h' = delayedClass k a p h := by
  induction l,hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have h₁ := h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))
    exact (delayedClass_succ l a p h₁ h').trans (ih h₁)

variable [NeZero (BottData.c 𝕜)]

/-- The class of a loop of idempotents indexed by any finite type. -/
def classAt (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1))) : K 𝕜 A j :=
  delayedClass (Fintype.card ι) a p
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))

theorem classAt_eq (k a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a)) :
    classAt a p = delayedClass k a p h := by
  unfold classAt
  rcases le_total k (Fintype.card ι) with h'|h'
  · exact delayedClass_le h' a p _ _
  · exact (delayedClass_le h' a p _ _).symm

theorem classAt_now (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1)))
    (h : Fintype.card ι ≤ Fintype.card (Width 𝕜 a)) :
    classAt a p = classOf (place (fit h) p) := by
  rw [classAt_eq 0 a p (by simpa using h),delayedClass,smallClass]

theorem classAt_susp (a : ℕ) (p : Cubes A ι (axis 𝕜 j (a+1))) :
    classAt (j:=j) (a+1) (susp p) = classAt a p := by
  have h : Fintype.card ι ≤ (Fintype.card ι + 2) * Fintype.card (Width 𝕜 a) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a))
  rw [classAt_eq (Fintype.card ι + 1) a p h,delayedClass]
  exact classAt_eq (Fintype.card ι) (a+1) (susp p) _

/-- Induction on the number of Bott multiplications needed to fit the matrix size. -/
theorem size_induction (j : ℤ) (a : ℕ) (P : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
      Cubes A ι (axis 𝕜 j (a+1)) → Prop)
    (small : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : Cubes A ι (axis 𝕜 j (a+1))),
      Fintype.card ι ≤ Fintype.card (Width 𝕜 a) → P a p)
    (step : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : Cubes A ι (axis 𝕜 j (a+1))),
      P (a+1) (susp p) → P a p) (p : Cubes A ι (axis 𝕜 j (a+1))) : P a p := by
  suffices ∀ (k : ℕ), Fintype.card ι ≤ (k+1) * Fintype.card (Width 𝕜 a) → P a p from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 a)))
  intro k hk
  induction k generalizing a ι with
  | zero => exact small a p (by simpa using hk)
  | succ k ih => exact step a p (ih (a+1) (susp p) (bound_step hk))

theorem classAt_hom (a : ℕ) {p q : Cubes A ι (axis 𝕜 j (a+1))} (h : GenLoop.Homotopic p q) :
    classAt a p = classAt a q := by
  refine size_induction j a (fun a {ι} _ _ p => ∀ q : Cubes A ι (axis 𝕜 j (a+1)),
    GenLoop.Homotopic p q → classAt a p = classAt a q) ?_ ?_ p q h
  · intro a ι _ _ p hp q h
    rw [classAt_now a p hp,classAt_now a q hp]
    exact classOf_hom (place_hom (fit hp) h)
  · intro a ι _ _ p ih q h
    rw [← classAt_susp a p,← classAt_susp a q]
    exact ih (susp q) (susp_hom h)

theorem susp_concat (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : Cubes A ι (axis 𝕜 j (a+1))) :
    susp (𝕜:=𝕜) (transAt i p q) =
      transAt (N:=axis 𝕜 j (a+2)) (Sum.inl i) (susp p) (susp q) := by
  rw [Cubes.susp_trans]
  exact congrArg (fun d : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) =>
    @transAt _ _ _ _ d (Sum.inl i) (susp p) (susp q)) (Subsingleton.elim _ _)

theorem classAt_trans (a : ℕ) (i : axis 𝕜 j (a+1)) (p q : Cubes A ι (axis 𝕜 j (a+1))) :
    classAt a (transAt i p q) = classAt a p + classAt a q := by
  refine size_induction j a (fun a {ι} _ _ p => ∀ (i : axis 𝕜 j (a+1)) (q : Cubes A ι (axis 𝕜 j (a+1))),
    classAt a (transAt i p q) = classAt a p + classAt a q) ?_ ?_ p i q
  · intro a ι _ _ p hp i q
    rw [classAt_now a _ hp,classAt_now a p hp,classAt_now a q hp,Cubes.place_trans,classOf_trans]
  · intro a ι _ _ p ih i q
    rw [← classAt_susp a (transAt i p q),← classAt_susp a p,← classAt_susp a q,susp_concat]
    exact ih (Sum.inl i) (susp q)

theorem classAt_expand (a : ℕ) {p : Cubes A ι (axis 𝕜 j (a+1))} {q : Cubes A κ (axis 𝕜 j (a+1))}
    (h : Expands p q) : classAt a p = classAt a q := by
  refine size_induction j a (fun a {κ} _ _ q => ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cubes A ι (axis 𝕜 j (a+1))), Expands p q → classAt a p = classAt a q) ?_ ?_ q p h
  · intro a κ _ _ q hq ι _ _ p h
    rw [classAt_now a p (h.size.trans hq),classAt_now a q hq]
    exact smallClass_expand h _ _
  · intro a κ _ _ q ih ι _ _ p h
    rw [← classAt_susp a p,← classAt_susp a q]
    exact ih (susp p) h.suspend

theorem classAt_place (a : ℕ) (e : ι ⊕ α ≃ κ) (p : Cubes A ι (axis 𝕜 j (a+1))) :
    classAt a (place e p) = classAt a p := (classAt_expand a ⟨e,rfl⟩).symm

/-- In the prescribed matrix size this is the canonical map to the direct limit. -/
theorem classAt_family (a : ℕ) (p : Family 𝕜 A j a) : classAt a p = classOf p := by
  rw [classAt_now a p le_rfl]
  exact smallClass_read (Expands.refl p) le_rfl

end Bost.TopK
