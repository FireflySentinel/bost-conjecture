import Bost.An.Ops.WordSplit

/-! # The remaining relative word as a simplex integral -/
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

def residue (d : Scale L a M N ε) (τ : I) (p : H → A) (x : Chart H) (f : d.Tests τ p)
    (m : ℕ) (y : Node H) :=
  (-1:ℤ)^(m*x.mark.card) • integrand (d.conn τ) 0 m f (wr (d.conn τ) y.b y.v m 0)
    y (x.mark ∪ future m)

theorem residue_sum (hf : (d.data τ p).Matches F f) (h : Run (x.node t ht) y w u) :
    HasSum (fun g : H => {u | Interior u}.indicator
      (d.remainder τ p x t ht F (Fin.snoc w g)) u)
      ((1:A) * Fiber.factor p w * d.residue τ p x f m y) := by
  by_cases hu : Interior u
  swap
  · have hz := wr_off (d.conn τ) y.b y.cuts.strict.monotone (Or.inr (Chart.run_late h hu))
    simp [hu,residue,hz,integrand]
  let K := wr (d.conn τ) y.b y.v m 0
  let z := (d.conn τ).z y.b 0 m y.v
  let r := (-1:ℤ)^(m*x.mark.card)
  have hs := (((y.factor_corner f K _ (run_le h)).const_smul z).const_smul r).mul_left
    (Fiber.factor p w)
  simp only [residue,integrand,zero_add,Gr.smul_apply,one_mul]
  refine hs.congr_fun fun g => ?_
  rw [Set.indicator_of_mem (show u ∈ {u | Interior u} from hu),run_remainder h,wr_read ht hu hf]
  have hz : (d.conn τ).z (x.path (Fin.snoc w g)) 0 m (x.clock t u) = z :=
    congrArg Real.exp ((Chart.run_same h (d.conn τ) g).logZ 0 m le_rfl (by omega) le_rfl).symm
  have hp : product p (Fin.snoc w g) = Fiber.factor p w * p g := by
    rw [product,Chart.letters_snoc]; simp [Fiber.factor]
  dsimp only
  rw [hp,hz,← (Chart.run_same h (d.conn τ) g).wr_eq y.tame (x.tame_path _),
    Gr.mul_congr (fun _ _ => rfl) (fun J hj => (end_center f h hu g J hj).symm)]
  simp only [r,K,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,
    mul_smul_comm,mul_assoc,smul_smul]
  rw [mul_comm z]

end Bost.An.Rows.Scale
