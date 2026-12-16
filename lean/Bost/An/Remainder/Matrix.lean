import Bost.An.Remainder.Entry
import Bost.An.Ops.Matrix

/-! # Sampling the long-time kernels in a chart -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A}
variable (L : WordLen H) (n ρ ζ : ℝ)

namespace space
theorem weighted_tail (u : relative C p) (d : TailTerm)
    (b : ℤ → H) (hb : Tame b) (v : ℤ → ℝ) (m : ℕ) (hv : Before v m)
    (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (hm : v 0 + 1 ≤ v m) (hmono : Monotone v)
    (hn : 0 < n) (hr : 1 ≤ ρ) (hz : 0 < ζ) :
    (∑ J ∈ Column.window m, Rows.tailCoeff d C L n ρ ζ v b m I (J.move m) •
      weightedRow L n ρ ζ u (colRow b hb v m hv c J)) =
      (C.z b 0 m v / Z L n ρ ζ v b I) •
        ((-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) (d.form C b v m 0) *
          centered u b hb v m c) (I ∪ future m))) := by
  rw [← finite_entry_sum u b hb v m hv c I hI _ hm hmono,Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [weightedRow,shift_weight,smul_smul,smul_smul,Rows.tailCoeff,Rows.tailWeighted,Conn.z]
  congr 1
  have hi := (Z_pos L b hn hr hz (v := v) (I := I)).ne'
  have hj := (Z_pos L b hn hr hz (v := v) (I := J.move m)).ne'
  field_simp

end space
end Bost.An.Ops

namespace Bost.An.Rows.Chart
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {C : Conn H} {p : H → A} {m : ℕ}
variable (x : Chart H) (t : Fin x.m → ℝ) (u : Fin m → ℝ)
    (g : Fin (m+1) → H) (J : Finset ℤ) (hJ : J ∈ choices m)

variable (L : WordLen H) (n ρ ζ : ℝ)

theorem tail_apply (ht : Interior t) (hu : Interior u) (hl : 1 ≤ time u m)
    (f : space.relative C p) (d : TailTerm)
    (hn : 0 < n) (hr : 1 ≤ ρ) (hz : 0 < ζ) :
    (∑ K ∈ choices m, tailCoeff d C L n ρ ζ (x.clock t u) (x.path g) m x.mark K • sample u g L n ρ ζ f hu K) =
      let v := x.clock t u
      let b := x.path g
      let a := d.form C b v m 0
      (C.z b 0 m v / Z L n ρ ζ v b x.mark) • ((-1 : ℝ)^(m*x.mark.card) •
        ((Gr.mapHom (algebraMap ℝ A) a * space.centered f b (x.tame_path g) v m
          (endPt g)) (x.mark ∪ future m))) := by
  have hlen : x.clock t u 0 + 1 ≤ x.clock t u m := by
    rw [clock_zero,zero_add,clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    exact hl
  dsimp only
  rw [← space.weighted_tail L n ρ ζ f d _ _ _ _ (x.before ht hu) _ _ x.old hlen
    (x.track ht.1 hu.1 g).mono hn hr hz,choices,← Column.sum_window]
  refine Finset.sum_congr rfl fun K hK => ?_
  have h : K.move m ∈ choices m := mem_choices.mpr ((Column.mem_window m K).mp hK)
  rw [sample,dite_eq_left h,← x.column_apply t u g _ h L n ρ ζ ht hu hl f,column,
    Column.ofAbsolute_move]

end Bost.An.Rows.Chart

open MeasureTheory Filter
open scoped unitInterval
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A}

variable (d τ p)
def tailTerm (P : TailTerm) (x : Chart H) (t : Fin x.m → ℝ) (g : Fin (m+1) → H)
    (u : Fin m → ℝ) (f : d.Tests τ p) :=
  let v := x.clock t u
  let b := x.path g
  let a := P.form (d.conn τ) b v m 0
  ((d.conn τ).z b 0 m v / Z L d.n d.ρ d.ζ v b x.mark) • ((-1 : ℝ)^(m*x.mark.card) •
    ((Gr.mapHom (algebraMap ℝ A) a * space.centered f b (x.tame_path g) v m
      (endPt g)) (x.mark ∪ future m)))

variable {d τ p} {P : TailTerm} {x : Chart H} {t : Fin x.m → ℝ} {u : Fin m → ℝ}

theorem tailTerm_eq (P : TailTerm) (ht : Interior t) (hu : Interior u)
    (g : Fin (m+1) → H) (f : d.Tests τ p) :
    (∑ J : ↥(choices m), d.tailKernel τ P x t g J.val u •
      (product p g * d.value τ p f (target g J) u)) =
      product p g * d.tailTerm τ p P x t g u f := by
  by_cases h : 1 ≤ time u m
  · have he := x.tail_apply t u g L d.n d.ρ d.ζ ht hu h f P
      (zero_lt_one.trans_le d.hn) d.hr d.hz
    unfold tailTerm
    rw [← he,Finset.mul_sum,← Finset.sum_coe_sort (choices m)]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hh : Interior (m := (target g J).m) u := hu
    rw [mul_smul_comm,Chart.sample,dite_eq_left J.property,value_eq f hh]
    rfl
  have hn : len (x.clock t u) 0 m < 2 := by
    rw [len,zero_add,Chart.clock_zero,Chart.clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    linarith
  have hz := P.off (d.conn τ) (x.path g) (x.track ht.1 hu.1 g).mono (Or.inl hn)
  simp [tailTerm,tailKernel,tailCoeff,tailWeighted,entry,hz]

end Bost.An.Rows.Scale
