import Bost.TopK.Sized
import Bost.Period.Shift

/-! # Change of degree on the K-groups by a bijection of coordinate axes

A bijection between the coordinates of a cube in degree j and those of a cube in
degree k is continued by the identity on every later Bott coordinate. Renaming the
coordinates of a loop of idempotents defines a homomorphism between the K-groups.
-/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open ContinuousMap
namespace Bost.TopK
open Matrix Spec Telescope GenLoop Cubes
open Period (changeAxes extend)
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
    {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {j k l : ℤ} {r s t a b : ℕ} {A : Type*} [NormedRing A]

theorem changeAxes_place {N M : Type} (e : N ≃ M) (w : ι ⊕ α ≃ κ) (p : Cubes A ι N) :
    changeAxes e (Cubes.place w p) = Cubes.place w (changeAxes e p) := rfl

theorem changeAxes_trans {N M L : Type} (e : N ≃ M) (f : M ≃ L) (p : Cubes A ι N) :
    changeAxes f (changeAxes e p) = changeAxes (e.trans f) p := rfl

theorem changeAxes_refl {N : Type} (p : Cubes A ι N) : changeAxes (Equiv.refl N) p = p := rfl

theorem extend_trans (e : axis 𝕜 j r ≃ axis 𝕜 k s) (f : axis 𝕜 k s ≃ axis 𝕜 l t) (n : ℕ) :
    (extend e n).trans (extend f n) = extend (e.trans f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend,extend,extend,← ih]
    exact Equiv.sumCongr_trans _ _ _ _

theorem extend_refl (n : ℕ) : extend (Equiv.refl (axis 𝕜 j r)) n = Equiv.refl _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend,ih]
    exact Equiv.sumCongr_refl

variable [NormedAlgebra 𝕜 A]

theorem changeAxes_susp {N M : Type} (e : N ≃ M) (p : Cubes A ι N) :
    changeAxes (Equiv.sumCongr e (Equiv.refl (B 𝕜))) (susp (𝕜:=𝕜) p) = susp (changeAxes e p) := rfl

variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
variable (e : axis 𝕜 j r ≃ axis 𝕜 k s)

/-- The class in degree k of a loop whose coordinates have been renamed. -/
def renamed (a : ℕ) (p : Cubes A ι (axis 𝕜 j (r+a+1))) : K 𝕜 A k :=
  classAt (s+a) (changeAxes (extend e (a+1)) p)

theorem renamed_hom (a : ℕ) {p q : Cubes A ι (axis 𝕜 j (r+a+1))}
    (h : GenLoop.Homotopic p q) : renamed e a p = renamed e a q :=
  classAt_hom (s+a) (Period.preservesHomotopy _ h)

theorem renamed_trans (a : ℕ) (i : axis 𝕜 j (r+a+1)) (p q : Cubes A ι (axis 𝕜 j (r+a+1))) :
    renamed e a (transAt i p q) = renamed e a p + renamed e a q := by
  unfold renamed
  rw [Period.preservesTrans]
  exact classAt_trans (s+a) _ _ _

theorem renamed_place (a : ℕ) (w : ι ⊕ α ≃ κ) (p : Cubes A ι (axis 𝕜 j (r+a+1))) :
    renamed e a (Cubes.place w p) = renamed e a p :=
  classAt_place (s+a) w (changeAxes (extend e (a+1)) p)

theorem renamed_susp (a : ℕ) (p : Cubes A ι (axis 𝕜 j (r+a+1))) :
    renamed e (a+1) (susp p) = renamed e a p :=
  classAt_susp (s+a) (changeAxes (extend e (a+1)) p)

theorem renamed_advance (a : ℕ) (p : Family 𝕜 A j (r+a)) :
    renamed e (a+1) (advance p) = renamed e a p :=
  (classAt_expand (s+a+1) (Expands.right_block (κ:=Next 𝕜 (Width 𝕜 (r+a)))
    (susp (changeAxes (extend e (a+1)) p)))).symm.trans (renamed_susp e a p)

/-- Renaming on the homotopy group at a late stage. -/
def late (a : ℕ) : Stage 𝕜 A j (r+a) →+ K 𝕜 A k :=
  AddMonoidHom.mk' (fun x => Quotient.lift (renamed e a) (fun _ _ h => renamed_hom e a h) x.toMul) (by
    intro x y
    obtain ⟨p,rfl⟩ := represents x
    obtain ⟨q,rfl⟩ := represents y
    let i := Classical.arbitrary (axis 𝕜 j (r+a+1))
    rw [← element_add i p q]
    exact renamed_trans e a i p q)

theorem late_element (a : ℕ) (p : Family 𝕜 A j (r+a)) : late e a (element p) = renamed e a p := rfl

theorem late_step (a : ℕ) (x : Stage 𝕜 A j (r+a)) :
    late e (a+1) (step 𝕜 A j (r+a) x) = late e a x := by
  obtain ⟨p,rfl⟩ := represents x
  exact renamed_advance e a p

theorem late_transition (h : a ≤ b) (x : Stage 𝕜 A j (r+a)) :
    late e b (transition 𝕜 A j (r+a) (r+b) (Nat.add_le_add_left h r) x) = late e a x := by
  induction b,h using Nat.le_induction with
  | base => rw [identity]; rfl
  | succ b h ih =>
    have hs := successor 𝕜 A j (r+a) (r+b) (Nat.add_le_add_left h r)
    exact (congrArg (late e (b+1)) (DFunLike.congr_fun hs x)).trans ((late_step e b _).trans ih)

def stageShift (a : ℕ) : Stage 𝕜 A j a →+ K 𝕜 A k :=
  (late e a).comp (transition 𝕜 A j a (r+a) (Nat.le_add_left a r))

theorem stageShift_transition (a b : ℕ) (h : a ≤ b) (x : Stage 𝕜 A j a) :
    stageShift e b (transition 𝕜 A j a b h x) = stageShift e a x := by
  have h₁ := (directed 𝕜 A j).map_map h (Nat.le_add_left b r) x
  have h₂ := (directed 𝕜 A j).map_map (Nat.le_add_left a r) (Nat.add_le_add_left h r) x
  change late e b (transition 𝕜 A j b (r+b) _ (transition 𝕜 A j a b h x)) =
    late e a (transition 𝕜 A j a (r+a) _ x)
  rw [← late_transition e h]
  exact congrArg (late e b) (h₁.trans h₂.symm)

/-- The homomorphism of K-groups which renames the coordinates of a loop by e. -/
def shift : K 𝕜 A j →+ K 𝕜 A k :=
  AddCommGroup.DirectLimit.lift _ _ _ (stageShift e) (stageShift_transition e)

theorem shift_family (a : ℕ) (p : Family 𝕜 A j (r+a)) :
    shift e (classOf p) = renamed e a p := by
  refine (AddCommGroup.DirectLimit.lift_of _ _ _ _ _).trans ?_
  exact late_transition e (Nat.le_add_left a r) (element p)

theorem shift_late (a : ℕ) (p : Cubes A ι (axis 𝕜 j (r+a+1))) :
    shift e (classAt (r+a) p) = renamed e a p := by
  suffices ∀ (n : ℕ), Fintype.card ι ≤ (n+1) * Fintype.card (Width 𝕜 (r+a)) →
      shift e (classAt (r+a) p) = renamed e a p from
    this _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (width_pos 𝕜 (r+a))))
  intro n h
  induction n generalizing a ι with
  | zero =>
    have hp : Fintype.card ι ≤ Fintype.card (Width 𝕜 (r+a)) := by simpa using h
    rw [classAt_now (r+a) p hp,shift_family]
    exact renamed_place e a (fit hp) p
  | succ n ih =>
    rw [← classAt_susp (r+a) p]
    exact (ih (a+1) (susp p) (bound_step h)).trans (renamed_susp e a p)

/-- The shift of the class of a loop is the class of the same loop in the renamed coordinates. -/
theorem shift_loop (e : axis 𝕜 j (a+1) ≃ axis 𝕜 k (b+1)) (p : Cubes A ι (axis 𝕜 j (a+1))) :
    shift e (classAt a p) = classAt b (changeAxes e p) := by
  rw [← classAt_susp a p]
  exact (shift_late e 0 (susp p)).trans (classAt_susp b (changeAxes e p))

/-- Every class is represented at an arbitrarily late stage. -/
theorem exists_late (r : ℕ) (x : K 𝕜 A j) : ∃ a, ∃ p : Family 𝕜 A j (r+a), x = classOf p := by
  obtain ⟨a,p,rfl⟩ := exists_family x
  obtain ⟨q,hq⟩ := represents (transition 𝕜 A j a (r+a) (Nat.le_add_left a r) (element p))
  refine ⟨a,q,?_⟩
  unfold classOf
  rw [← hq]
  exact (AddCommGroup.DirectLimit.of_f _ _).symm

theorem shift_comp (f : axis 𝕜 k s ≃ axis 𝕜 l t) :
    (shift f).comp (shift e) = shift (A:=A) (e.trans f) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,p,rfl⟩ := exists_late r x
  rw [AddMonoidHom.comp_apply,shift_family,shift_family,renamed,shift_late,renamed,renamed,
    changeAxes_trans,extend_trans]

theorem shift_refl : shift (Equiv.refl (axis 𝕜 j r)) = AddMonoidHom.id (K 𝕜 A j) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,p,rfl⟩ := exists_late r x
  rw [shift_family,renamed,extend_refl,changeAxes_refl,classAt_family]
  rfl

/-- A bijection of the axes induces an isomorphism of K-groups. -/
def shiftEquiv : K 𝕜 A j ≃+ K 𝕜 A k where
  toFun := shift e
  invFun := shift e.symm
  left_inv x := by
    have h := DFunLike.congr_fun (shift_comp (A:=A) e e.symm) x
    rwa [Equiv.self_trans_symm,shift_refl] at h
  right_inv x := by
    have h := DFunLike.congr_fun (shift_comp (A:=A) e.symm e) x
    rwa [Equiv.symm_trans_self,shift_refl] at h
  map_add' := _root_.map_add _

end Bost.TopK
