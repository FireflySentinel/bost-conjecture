import Bost.An.Ops.Samples
import Bost.An.Remainder.Identity

/-! # Summability of products evaluated on a test vector -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops.Sampling

variable {V W A ι : Type*} [AddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {s : Sampling ι V W A} {a b : PowerSeries (AddMonoid.End V)}
  {v : V} {x : W} {r : ℕ → ℝ}

/-- A common bound on the values of one test vector. -/
def BoundedBy (s : Sampling ι V W A) (v : V) (c : ℝ) := ∀ i, ‖s.read i v‖ ≤ c

/-- A summable operator estimate on test vectors with bounded values. -/
structure Controls (s : Sampling ι V W A) (a : PowerSeries (AddMonoid.End V))
    (r : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ r n
  sum : Summable r
  le : ∀ n v c, 0 ≤ c → s.BoundedBy v c → s.BoundedBy (coeff n a v) (r n * c)

def Outputs (s : Sampling ι V W A) (a : PowerSeries (AddMonoid.End V)) (v : V) :=
  ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧ ∀ n, s.BoundedBy (coeff n a v) (b n)

theorem Matches.bound (hv : s.Matches x v) (he : ∀ i x, ‖s.eval i x‖ ≤ ‖x‖) :
    s.BoundedBy v ‖x‖ := by
  intro i
  rw [← hv i]
  exact he i x

theorem Controls.outputs (ha : s.Controls a r) {B : ℝ} (hB : 0 ≤ B) (hv : s.BoundedBy v B) :
    s.Outputs a v :=
  ⟨fun n => r n * B,fun n => mul_nonneg (ha.nn n) hB,ha.sum.mul_right B,fun n => ha.le n v B hB hv⟩

theorem Acts.outputs {T : ℕ → W →L[ℝ] W} (ha : s.Acts a T)
    (ht : Summable fun n => ‖T n‖) (he : ∀ i x, ‖s.eval i x‖ ≤ ‖x‖) (hv : s.Matches x v) :
    s.Outputs a v := by
  refine ⟨fun n => ‖T n‖ * ‖x‖,fun n => by positivity,ht.mul_right _,fun n i => ?_⟩
  exact ((ha n x v hv).bound he i).trans ((T n).le_opNorm x)

variable [CompleteSpace A]
theorem Controls.product (ha : s.Controls a r) (hb : s.Outputs b v) (i : ι) :
    Summable (fun n => s.read i (coeff n (a*b) v)) := by
  obtain ⟨t,hn,hs,ht⟩ := hb
  have hr : Summable fun j => ‖r j‖ :=
    ha.sum.congr (fun j => (Real.norm_of_nonneg (ha.nn j)).symm)
  have hu : Summable fun j => ‖t j‖ :=
    hs.congr (fun j => (Real.norm_of_nonneg (hn j)).symm)
  let e : AddMonoid.End V →+ V := ⟨⟨fun f => f v,rfl⟩,fun _ _ => rfl⟩
  refine Summable.of_norm_bounded (summable_norm_sum_mul_antidiagonal_of_summable_norm hr hu) ?_
  intro n
  change ‖s.read i (e (coeff n (a*b)))‖ ≤ _
  rw [coeff_mul,map_sum,map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun ij _ =>
    ha.le ij.1 _ _ (hn ij.2) (ht ij.2) i)).trans (le_abs_self _))

theorem regular {B : Type*} [Ring B] (c : Calculus B (AddMonoid.End V))
    (hr : s.Controls c.rs r) (hk : s.Controls c.kr r) (hc : s.Controls c.cross r)
    {S : ℕ → W →L[ℝ] W} (hs : s.Acts c.ss S) (hS : Summable fun n => ‖S n‖)
    (he : ∀ i x, ‖s.eval i x‖ ≤ ‖x‖) (hv : s.Matches x v) : s.Regular c x := by
  have h := hv.bound he
  refine ⟨v,hv,fun i => ⟨hc.product (hr.outputs (norm_nonneg _) h) i,?_⟩⟩
  rw [c.sq_alt]
  have hm := (hr.product (hk.outputs (norm_nonneg _) h) i).sub
    (hc.product (hs.outputs hS he hv) i)
  exact hm.congr (fun n => by rw [map_sub,← map_sub]; rfl)

end Bost.An.Ops.Sampling
