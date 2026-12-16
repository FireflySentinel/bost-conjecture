import Bost.An.Ops.ChartDiff
import Bost.An.Ops.WordWR

/-! # Evaluation of the multiplication term at the end of a path -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

variable {u : Times m} {ht : Interior t} {w : Fin m → H} {y : Node H}

theorem layer_read (ht : Interior t) (hu : Interior u) (hl : 1 ≤ time u m)
    (hf : (d.data τ p).Matches F f) (g : Letters H m) (K : Profile H) :
    d.layer τ p x t F K g u =
      let b := x.path g
      let v := x.clock t u
      product p g * ((d.conn τ).z b 0 m v • ((-1:ℝ)^(m*x.mark.card) •
        (mapHom (algebraMap ℝ A) (K b v) *
          space.centered f b (x.tame_path g) v m (endPt g)) (x.mark ∪ future m))) := by
  let b := x.path g
  let v := x.clock t u
  have hv := x.before ht hu
  have hm : v 0 + 1 ≤ v m := by
    rw [show v = x.clock t u from rfl,Chart.clock_zero,zero_add,Chart.clock_nonneg _ _ _
      (by omega : 0 ≤ (m:ℤ))]
    exact hl
  let B := fun J => ((d.conn τ).z b 0 m v * entry (K b v) m x.mark J *
    Z L d.n d.ρ d.ζ v b J) • (product p g * Chart.sample u g L d.n d.ρ d.ζ f hu J)
  have he : d.layer τ p x t F K g u = ∑ J ∈ choices m, B J := by
    rw [← Finset.sum_coe_sort (choices m) B]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hh : Interior (m := (target g J).m) u := hu
    rw [show ev (target g J) u F =
      space.weightedRow L d.n d.ρ d.ζ f ((target g J).toRow u hh) from hf ⟨_,_,hh⟩]
    simp only [B,Chart.sample,dite_eq_left J.property]
    rfl
  dsimp only
  rw [he,choices,← Column.sum_window,
    ← space.finite_entry_sum f b (x.tame_path g) v m hv (endPt g) x.mark x.old _ hm
      (x.track ht.1 hu.1 g).mono,Finset.smul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have h : J.move m ∈ choices m := mem_choices.mpr ((Column.mem_window m J).mp hJ)
  unfold B
  rw [Chart.sample,dite_eq_left h,← x.column_apply t u g _ h L d.n d.ρ d.ζ ht hu hl f,
    Chart.column,Column.ofAbsolute_move,space.weightedRow,shift_weight,
    ← mul_smul_comm,smul_smul,smul_smul]
  congr 2
  have hj : Z L d.n d.ρ d.ζ v b (J.move m) ≠ 0 :=
    (Z_pos L b (zero_lt_one.trans_le d.hn) d.hr d.hz).ne'
  unfold b v at *
  field_simp

def wrLayer (d : Scale L a M N ε) (τ : I) (m : ℕ) : Profile H :=
  fun b v => wr (d.conn τ) b v m 0

theorem wr_read (ht : Interior t) (hu : Interior u) (hf : (d.data τ p).Matches F f)
    (g : Letters H m) :
    d.layer τ p x t F (d.wrLayer τ m) g u =
      let b := x.path g
      let v := x.clock t u
      product p g * ((d.conn τ).z b 0 m v • ((-1:ℝ)^(m*x.mark.card) •
        (mapHom (algebraMap ℝ A) (wr (d.conn τ) b v m 0) *
          space.centered f b (x.tame_path g) v m (endPt g)) (x.mark ∪ future m))) := by
  by_cases h : 1 ≤ time u m
  · exact layer_read ht hu h hf g _
  have hn : len (x.clock t u) 0 m < 2 := by
    rw [len,zero_add,Chart.clock_zero,Chart.clock_nonneg _ _ _ (by omega : 0 ≤ (m:ℤ))]
    linarith
  have hz := wr_off (d.conn τ) (x.path g) (x.track ht.1 hu.1 g).mono (Or.inl hn)
  simp [layer,wrLayer,hz,entry]

end Bost.An.Rows.Scale
