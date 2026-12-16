import Bost.An.Ops.ChartRun

/-! # Summing over all complete paths starting at an interior point -/
noncomputable section
open MeasureTheory
open scoped unitInterval
namespace Bost.An.Rows.Scale
open Ops Ops.Node Ops.Fiber Gr Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {L : WordLen H} {a M ε : ℝ} {N : ℕ} {m : ℕ}
  {d : Scale L a M N ε} {τ : I} {p : H → A} {P : Piece} {x : Chart H} {t : Fin x.m → ℝ}
  {ht : Interior t} {u : Times m} {w : Fin m → H} {y : Node H}

variable (d τ p P x t)
def flat (f : d.Tests τ p) (g : Letters H m) (u : Times m) : A :=
  {u | Interior u}.indicator (fun v => product p g * d.term τ p P x t g v f) u

def source (f : d.Tests τ p) (m : ℕ) (y : Node H) :=
  (-1:ℤ)^(m*x.mark.card) • integrand (d.conn τ) 0 m f (P.form (d.conn τ) y.b y.v m)
    y (x.mark ∪ future m)
variable {d τ p P x t}

theorem run_le (h : Run (x.node t ht) y w u) : ∀ i ∈ x.mark ∪ future m, i ≤ y.l :=
  fun i hi => by
    rw [Chart.run_length h]
    rcases Finset.mem_union.mp hi with he|he
    · have := x.old i he; omega
    exact (Finset.mem_Ioc.mp he).2

theorem end_center (f : d.Tests τ p) (h : Run (x.node t ht) y w u) (hu : Interior u)
    (g : H) (J : Finset ℤ) (hj : J ⊆ x.mark ∪ future m) :
    (y.letter g).center f J =
      space.centered f (x.path (Fin.snoc w g)) (x.tame_path _) (x.clock t u) m
        (endPt (Fin.snoc w g)) J := by
  rw [Chart.run_end h]
  exact center_eq (x:=y.letter g) f m (Chart.run_length (y:=y) h) (x.tame_path _) (x.before ht hu)
    (Chart.run_clock (y:=y) h) (Chart.run_path (y:=y) h g) J
    (fun i hi => (run_le h i (hj hi)).trans (Chart.run_length h).le)

def baseWeight (d : Scale L a M N ε) (x : Chart H) (t : Fin x.m → ℝ) : A :=
  (Z L d.n d.ρ d.ζ (x.v t) x.b x.mark)⁻¹ • (1:A)

theorem run_sum (hP : P.Long) (f : d.Tests τ p) (h : Run (x.node t ht) y w u) :
    HasSum (fun g : H => d.flat τ p P x t f (Fin.snoc w g) u)
      (d.baseWeight x t * Fiber.factor p w * d.source τ p P x f m y) := by
  by_cases hu : Interior u
  swap
  · have hz := P.off hP (d.conn τ) y.b y.cuts.strict.monotone (Or.inr (Chart.run_late h hu))
    simp [flat,hu,source,hz,integrand]
  let K := P.form (d.conn τ) y.b y.v m
  let z := (d.conn τ).z y.b 0 m y.v
  let r := (-1:ℤ)^(m*x.mark.card)
  have hs := (((y.factor_corner f K _ (run_le h)).const_smul z).const_smul r).mul_left
    (d.baseWeight x t * Fiber.factor p w)
  simp only [source,integrand,zero_add,Gr.smul_apply]
  refine hs.congr_fun fun g => ?_
  rw [flat,Set.indicator_of_mem (show u ∈ {u | Interior u} from hu)]
  have hz : (d.conn τ).z (x.path (Fin.snoc w g)) 0 m (x.clock t u) = z :=
    congrArg Real.exp ((Chart.run_same h (d.conn τ) g).logZ 0 m le_rfl (by omega) le_rfl).symm
  have hp : product p (Fin.snoc w g) = Fiber.factor p w * p g := by
    rw [product,Chart.letters_snoc]; simp [Fiber.factor]
  simp only [term,hp,hz,Chart.Z_mark,← Chart.run_form h (d.conn τ) g P]
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => (end_center f h hu g J hj).symm)]
  simp only [baseWeight,r,K,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_assoc,div_eq_mul_inv,mul_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem integrates_eq (hP : P.Long) (ht : Interior t) (f : d.Tests τ p) {b : A}
    (ha : Absolute (m:=m) (d.flat τ p P x t f))
    (hi : (tree p).Iter m (x.node t ht) (d.source τ p P x f m) b) :
    d.action τ p P m x t f = d.baseWeight x t * b := by
  have : Countable H := countable_of_wordLen L
  have h : Packed p (d.source τ p P x f m) m (x.node t ht) (d.baseWeight x t)
      (d.flat τ p P x t f) := by
    refine packed_of_run ?_ fun y a u hu => run_sum hP f hu
    intro g u hu
    have hn : ¬ Interior u := fun e => hu (by simpa [Chart.node,Fiber.strict] using e.2)
    simp [flat,hn]
  rw [← packed_eq h hi ha]
  apply tsum_congr
  intro g
  rw [← integral_indicator (measurable_simplex m)]
  apply integral_congr_ae
  have he := ae_interior m
  rw [ae_restrict_iff' (measurable_simplex m)] at he
  filter_upwards [he] with u hu
  by_cases h : u ∈ simplex m
  · rw [flat,Set.indicator_of_mem h,Set.indicator_of_mem (show u ∈ {u | Interior u} from hu h)]
  rw [flat,Set.indicator_of_notMem h,Set.indicator_of_notMem
    (show u ∉ {u | Interior u} from fun e => h e.1)]

end Bost.An.Rows.Scale
