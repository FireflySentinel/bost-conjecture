import Bost.An.Ops.ChartIntegral
import Bost.An.Remainder.Matrix
import Bost.An.Remainder.Dominance

/-! # Boundary operators as nested integrals at every interior point -/
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : TailTerm} {x : Chart H} {t : Fin x.m → ℝ}
  {ht : Interior t} {u : Times m} {w : Fin m → H} {y : Node H}

variable (d τ p P x t)
def tailFlat (f : d.Tests τ p) (g : Letters H m) (u : Times m) : A :=
  {u | Interior u}.indicator (fun v => product p g * d.tailTerm τ p P x t g v f) u

def tailSource (f : d.Tests τ p) (m : ℕ) (y : Node H) :=
  (-1:ℤ)^(m*x.mark.card) • integrand (d.conn τ) 0 m f (P.form (d.conn τ) y.b y.v m 0)
    y (x.mark ∪ future m)
variable {d τ p P x t}

theorem tail_run_sum (P : TailTerm) (f : d.Tests τ p) (h : Run (x.node t ht) y w u) :
    HasSum (fun g : H => d.tailFlat τ p P x t f (Fin.snoc w g) u)
      (d.baseWeight x t * Fiber.factor p w * d.tailSource τ p P x f m y) := by
  by_cases hu : Interior u
  swap
  · have hz := P.off (d.conn τ) y.b y.cuts.strict.monotone (Or.inr (Chart.run_late h hu))
    simp [tailFlat,hu,tailSource,hz,integrand]
  let K := P.form (d.conn τ) y.b y.v m 0
  let z := (d.conn τ).z y.b 0 m y.v
  let r := (-1:ℤ)^(m*x.mark.card)
  have hs := (((y.factor_corner f K _ (run_le h)).const_smul z).const_smul r).mul_left
    (d.baseWeight x t * Fiber.factor p w)
  simp only [tailSource,integrand,zero_add,Gr.smul_apply]
  refine hs.congr_fun fun g => ?_
  rw [tailFlat,Set.indicator_of_mem (show u ∈ {u | Interior u} from hu)]
  have hz : (d.conn τ).z (x.path (Fin.snoc w g)) 0 m (x.clock t u) = z :=
    congrArg Real.exp ((Chart.run_same h (d.conn τ) g).logZ 0 m le_rfl (by omega) le_rfl).symm
  have hp : product p (Fin.snoc w g) = Fiber.factor p w * p g := by
    rw [product,Chart.letters_snoc]; simp [Fiber.factor]
  simp only [tailTerm,hp,hz,Chart.Z_mark,← P.same (d.conn τ) (Chart.run_same h (d.conn τ) g) y.tame (x.tame_path _)]
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => (end_center f h hu g J hj).symm)]
  simp only [baseWeight,r,K,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_assoc,div_eq_mul_inv,mul_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem tail_packed (P : TailTerm) (ht : Interior t) (f : d.Tests τ p) (m : ℕ) :
    Packed p (d.tailSource τ p P x f m) m (x.node t ht) (d.baseWeight x t)
      (d.tailFlat τ p P x t f) := by
  refine packed_of_run ?_ fun y a u hu => tail_run_sum P f hu
  intro g u hu
  have hn : ¬ Interior u := fun e => hu (by simpa [Chart.node,Fiber.strict] using e.2)
  simp [tailFlat,hn]

theorem read_bound_of_major (P : TailTerm) (ht : Interior t) (f : d.Tests τ p)
    {G : Letters H m → Times m → ℝ≥0∞}
    (hm : ∀ g, Measurable (G g)) (hb : ∀ g u, ‖d.tailFlat τ p P x t f g u‖ₑ ≤ G g u) :
    ‖(d.data τ p).read ⟨x,t,ht⟩ (PowerSeries.coeff m (P.series (d.conn τ) p) f)‖ₑ ≤
      ∑' g, ∫⁻ u, G g u := by
  have : Countable H := countable_of_wordLen L
  have h := relativeWord_iff.mp (P.relative (d.conn τ) p m) (x.node t ht)
    (x.node_tail t ht) f x.mark (fun i hi => (x.old i hi).le)
  have hi : (tree p).Iter m (x.node t ht) (d.tailSource τ p P x f m)
      ((x.node t ht).center (PowerSeries.coeff m (P.series (d.conn τ) p) f) x.mark) := by
    unfold tailSource
    simpa only [Chart.node,extra,zero_add,future] using h
  have hh := packed_bound (tail_packed P ht f m) hi hm hb
  rw [Chart.node_value,baseWeight,smul_mul_assoc,one_mul] at hh
  exact hh

end Bost.An.Rows.Scale
