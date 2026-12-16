import Bost.An.Ops.Total

/-! # Total integrals of a homogeneous row -/
noncomputable section
open MeasureTheory Filter Topology
open scoped unitInterval ENNReal ContDiff
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ} {i : ℤ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {F : Sections H A} {f : d.Tests τ p}

theorem cd_form (P : Piece) (C : Conn H) (m : ℕ) (b : ℤ → H) (hb : Tame b) :
    GCD ∞ (fun v => P.form C b v m) := by
  cases P with
  | k => exact cd_K C hb m 0
  | w => exact cd_W C hb m 0
  | r => exact cd_R C hb m 0
  | s => exact cd_S C hb m 0

theorem total_piece (hP : P.Long) (ht : Interior t) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (F : Sections H A) (m : ℕ) :
    Total (m:=m) (d.layer τ p x t F (fun b v => P.form (d.conn τ) b v m))
      (d.scaleMark x t • d.act τ p P m x t F) := by
  let f : Letters H m → Times m → A := d.layer τ p x t F (fun b v => P.form (d.conn τ) b v m)
  have h : Total f (∑' g, ∫ u in simplex m, f g u) :=
    Total.of_bound (fun g => (layer_cont (cd_form P _ m) g).integrableOn_compact (compact_simplex m))
      allowance_int (allowance_summable hp) (fun g u hu => layer_bound
        (fun J hJ => d.kernel_le hP ht.1 hJ hu _ τ g))
  have he : (∑' g, ∫ u in simplex m, f g u) = d.scaleMark x t • d.act τ p P m x t F := by
    rw [act,← tsum_const_smul'']
    refine tsum_congr fun g => ?_
    unfold f
    simp_rw [layer_piece]
    rw [integral_smul,integral_finsetSum _ (fun J _ => d.term_integrable τ p P x t F g J)]
  rw [← he]
  exact h

omit [CompleteSpace A] in
theorem pBound (hi : i < 0) (ht : Interior t) (g : Letters H m) (u : Times m)
    (hu : u ∈ simplex m) :
    ‖d.layer τ p x t F (d.pLayer τ m i) g u‖ ≤ d.allowance p (d.scaleMark x t * ‖F‖) g u :=
  layer_bound fun _ hJ => d.part_envelope τ (x.track ht.1 hu g) hu x.old hJ hi _

theorem total_part (hi : i < 0) (ht : Interior t) (hp : Moment L a M (fun i => ‖p i‖ₑ))
    (F : Sections H A) (m : ℕ) :
    Total (m:=m) (d.layer τ p x t F (d.pLayer τ m i))
      (∑' g, ∫ u in simplex m, d.layer τ p x t F (d.pLayer τ m i) g u) :=
  Total.of_bound (fun g => (layer_cont pLayer_cd g).integrableOn_compact (compact_simplex m))
    allowance_int (allowance_summable hp) (pBound hi ht)

end Bost.An.Rows.Scale
