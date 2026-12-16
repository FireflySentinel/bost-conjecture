import Bost.An.Ops.Window
import Bost.An.Rows.Entry

/-! # Diagonal conjugation and the terminal column sum -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}
variable (L : WordLen H) (n ρ ζ : ℝ)

def Row.weight (j : Row H) := Z L n ρ ζ j.v j.x.b j.I

theorem shift_weight (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ)
    (l : ℤ) (hv : Before v l) (c : H) (J : Column) :
    Row.weight L n ρ ζ (space.colRow b hb v l hv c J) = Z L n ρ ζ v b (J.move l) := by
  let j := space.colRow b hb v l hv c J
  have ht (i : ℤ) : j.v i = v (i+l) - v l := by
    simp [j,space.colRow,Row.atZero,Row.atCut]
  have he (i : ℤ) (hi : i ∈ J.val) : ell L j.x.b i = ell L b (i+l) := by
    have hi' := J.property i hi
    change (1 : ℝ) + L.len ((b (min i 0+l))⁻¹ * b (min (i+1) 0+l)) = _
    rw [min_eq_left hi'.le,min_eq_left (by omega : i+1 ≤ 0),add_right_comm i 1 l]
    rfl
  have hn (i : ℤ) : nbr n ρ j.v J.val i = nbr n ρ v (J.move l) (i+l) := by
    rw [nbr,nbr,Column.move,Finset.sum_image (add_left_injective l).injOn]
    simp only [ht,sub_sub_sub_cancel_right]
  change Z L n ρ ζ j.v j.x.b J.val = _
  rw [Z,Z,Column.move,Finset.card_image_of_injective _ (add_left_injective l),
    Wt,Wt,Finset.prod_image (add_left_injective l).injOn]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [he i hi,hn i]; rfl

namespace space

def weightedRow (u : relative C p) (j : Row H) :=
  (Row.weight L n ρ ζ j)⁻¹ • u.val.val j

theorem weighted_action (u : relative C p) (d : Rows.Piece)
    (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ) (m : ℕ) (hv : Before v m)
    (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (hm : v 0 + 1 ≤ v m) (hmono : Monotone v)
    (hn : 0 < n) (hr : 1 ≤ ρ) (hz : 0 < ζ) :
    (∑ J ∈ Column.window m, Rows.coeff d C L n ρ ζ v b m I (J.move m) •
      weightedRow L n ρ ζ u (colRow b hb v m hv c J)) =
      (C.z b 0 m v / Z L n ρ ζ v b I) •
        ((-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) (d.form C b v m) *
          centered u b hb v m c) (I ∪ future m))) := by
  rw [← finite_entry_sum u b hb v m hv c I hI _ hm hmono,Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [weightedRow,shift_weight,smul_smul,smul_smul,Rows.coeff,Rows.weighted,Conn.z]
  congr 1
  have hi := (Z_pos L b hn hr hz (v := v) (I := I)).ne'
  have hj := (Z_pos L b hn hr hz (v := v) (I := J.move m)).ne'
  field_simp

end space
end Bost.An.Ops

namespace Bost.An.Ops
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}

theorem Row.Same.weight (L : WordLen H) (n ρ ζ : ℝ) {j k : Row H} {l : ℤ}
    (h : j.Same k l) (hI : ∀ i ∈ j.I, l < i ∧ i < 0) :
    Row.weight L n ρ ζ j = Row.weight L n ρ ζ k := by
  have he (i : ℤ) (hi : i ∈ j.I) : ell L j.x.b i = ell L k.x.b i := by
    obtain ⟨hil,hi0⟩ := hI i hi
    have hx := congrArg₂ (fun a b : H => a⁻¹*b) (h.letters i hil hi0.le)
      (h.letters (i+1) (by omega) (by omega))
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at hx
    rw [ell,ell,hx]
  have hn (i : ℤ) (hi : i ∈ j.I) :
      nbr n ρ j.v j.I i = nbr n ρ k.v j.I i := by
    have ht (a : ℤ) (ha : a ∈ j.I) := h.times a (hI a ha).1 (hI a ha).2.le
    exact Finset.sum_congr rfl fun a ha => by rw [ht i hi,ht a ha]
  rw [Row.weight,Row.weight,← h.marks,Kernel.Z,Kernel.Z,Wt,Wt]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [he i hi,hn i hi]

theorem space.weighted_congr (L : WordLen H) (n ρ ζ : ℝ) {j k : Row H} {l : ℤ}
    (u : relative C p) (h : j.Same k l) (hI : ∀ i ∈ j.I, l < i ∧ i < 0) :
    weightedRow L n ρ ζ u j = weightedRow L n ρ ζ u k := by
  rw [weightedRow,weightedRow,h.weight L n ρ ζ hI,(test u.val).locality j k l h]

end Bost.An.Ops
