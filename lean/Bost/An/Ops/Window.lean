import Bost.An.Ops.Terminal

/-! # Long segments have only finitely many terminal columns -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

def Column.ofAbsolute (m : ℕ) (J : Finset ℤ) (h : J ⊆ Finset.Ioo 0 (m : ℤ)) : Column :=
  ⟨J.image (· - (m:ℤ)),by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub_neg.mpr (Finset.mem_Ioo.mp (h hk)).2⟩

@[simp] theorem Column.move_ofAbsolute (m : ℕ) (J : Finset ℤ) (h : J ⊆ Finset.Ioo 0 (m : ℤ)) :
    (Column.ofAbsolute m J h).move m = J := by
  simp [move,ofAbsolute,Finset.image_image,Function.comp_def]

theorem Column.ofAbsolute_move (m : ℕ) (J : Column)
    (h : J.move m ⊆ Finset.Ioo 0 (m : ℤ)) :
    Column.ofAbsolute m (J.move m) h = J := by
  apply Subtype.ext
  change ((J.val.image (· + (m:ℤ))).image (· - (m:ℤ))) = J.val
  rw [Finset.image_image]; simp [Function.comp_def]

def Column.window (m : ℕ) : Finset Column :=
  ((Finset.Ioo 0 (m:ℤ)).powerset.attach).image fun J =>
    ofAbsolute m J.val (Finset.mem_powerset.mp J.property)

theorem Column.mem_window (m : ℕ) (J : Column) :
    J ∈ window m ↔ J.move m ⊆ Finset.Ioo 0 (m:ℤ) := by
  constructor
  · intro h
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp h
    rw [move_ofAbsolute]
    exact Finset.mem_powerset.mp K.property
  intro h
  exact Finset.mem_image.mpr ⟨⟨J.move m,Finset.mem_powerset.mpr h⟩,
    Finset.mem_attach _ _,ofAbsolute_move m J h⟩

namespace space

theorem colRow_zero (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (m : ℕ) (hv : Before v m) (c : H) (J : Column)
    (hm : v 0 + 1 ≤ v m) (hmono : Monotone v) (hJ : J ∉ Column.window m) :
    u.val.val (colRow b hb v m hv c J) = 0 := by
  rw [Column.mem_window] at hJ
  obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp hJ
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have hlt := J.property _ hk
  rw [Finset.mem_Ioo] at hout
  have he := hmono (show k+m ≤ 0 by omega)
  apply (test u.val).recent _ k hk
  simp only [colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,
    zero_add,sub_self]
  linarith

theorem finite_entry_sum (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (m : ℕ) (hv : Before v m) (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (a : Gr ℝ) (hm : v 0 + 1 ≤ v m) (hmono : Monotone v) :
    (∑ J ∈ Column.window m, entry a m I (J.move m) • u.val.val (colRow b hb v m hv c J)) =
      (-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) a *
        centered u b hb v m c) (I ∪ future m)) := by
  rw [← (relative_entry_sum u b hb v m hv c I hI a).tsum_eq]
  symm
  apply tsum_eq_sum
  intro J hJ
  rw [colRow_zero u b hb v m hv c J hm hmono hJ,smul_zero]

theorem colRow_corner (u : relative C p) (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (m : ℕ) (hv : Before v m) (c : H) (J : Column) :
    HasSum (fun g => p (c⁻¹*g) * u.val.val (colRow b hb v m hv g J))
      (u.val.val (colRow b hb v m hv c J)) := by
  refine ((test u.val).corner _).congr_fun fun g => ?_
  rw [← (test u.val).read (colRow b hb v m hv g J)]
  rfl

end space
end Bost.An.Ops
namespace Bost.An.Ops.Column

theorem move_inj (l : ℤ) : Function.Injective (move l) := by
  intro J K h
  have he := congrArg (fun S : Finset ℤ => S.image (· - l)) h
  change (J.val.image (· + l)).image (· - l) = (K.val.image (· + l)).image (· - l) at he
  rw [Finset.image_image,Finset.image_image] at he
  apply Subtype.ext
  simpa [Function.comp_def] using he

theorem image_window (m : ℕ) :
    (window m).image (move m) = (Finset.Ioo 0 (m:ℤ)).powerset := by
  ext I
  rw [Finset.mem_image,Finset.mem_powerset]
  constructor
  · rintro ⟨J,hJ,rfl⟩
    exact (mem_window m J).mp hJ
  intro h
  refine ⟨ofAbsolute m I h,?_,move_ofAbsolute m I h⟩
  rwa [mem_window,move_ofAbsolute]

theorem card_window (m : ℕ) : (window m).card = 2^(m-1) := by
  rw [← Finset.card_image_of_injective _ (move_inj m),image_window,Finset.card_powerset,
    Int.card_Ioo]
  congr 1; omega

theorem sum_window {A : Type*} [AddCommMonoid A] (m : ℕ) (f : Finset ℤ → A) :
    ∑ J ∈ window m, f (move m J) = ∑ J ∈ (Finset.Ioo 0 (m:ℤ)).powerset, f J := by
  rw [← image_window,Finset.sum_image (move_inj _).injOn]

end Bost.An.Ops.Column
