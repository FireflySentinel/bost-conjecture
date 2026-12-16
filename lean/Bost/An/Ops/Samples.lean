import Bost.An.Ops.Extension

/-! # Testing the identities on the ranges of the long-time coefficients -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops
variable {V W A ι : Type*} [AddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [NormedAddCommGroup A] [NormedSpace ℝ A]

structure Sampling (ι V W A : Type*) [AddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup A] [NormedSpace ℝ A] where
  read : ι → V →+ A
  eval : ι → W →L[ℝ] A
  sep : ∀ x y, (∀ i, eval i x = eval i y) → x = y

namespace Sampling
variable (s : Sampling ι V W A)

def Matches (x : W) (v : V) := ∀ i, s.eval i x = s.read i v
def Acts (a : PowerSeries (AddMonoid.End V)) (T : ℕ → W →L[ℝ] W) :=
  ∀ n x v, s.Matches x v → s.Matches (T n x) (coeff n a v)

variable {s} {a b : PowerSeries (AddMonoid.End V)} {T U : ℕ → W →L[ℝ] W}

theorem Acts.mul (h : s.Acts a T) (k : s.Acts b U) : s.Acts (a*b) (Extends.conv T U) := by
  intro n x v hv i
  let e : AddMonoid.End V →+ V := ⟨⟨fun f => f v,rfl⟩,fun _ _ => rfl⟩
  change _ = s.read i (e (coeff n (a*b)))
  rw [Extends.conv,sum_apply,map_sum,coeff_mul,map_sum,map_sum]
  exact Finset.sum_congr rfl fun ij _ =>
    h ij.1 _ _ (k ij.2 x v hv) i

variable [CompleteSpace W]
open Extends

theorem Acts.product (h : s.Acts a T) (k : s.Acts b U)
    (ht : Summable fun n => ‖T n‖) (hu : Summable fun n => ‖U n‖)
    {x : W} {v : V} (hv : s.Matches x v) (i : ι) :
    HasSum (fun n => s.read i (coeff n (a*b) v))
      (s.eval i (((∑' j, T j) * ∑' j, U j) x)) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ht hu]
  have hs := (ContinuousLinearMap.apply ℝ W x).hasSum ((norm_conv ht hu).of_norm.hasSum)
  exact ((s.eval i).hasSum hs).congr_fun fun n => ((h.mul k) n x v hv i).symm

variable {B : Type*} [Ring B] (c : Calculus B (AddMonoid.End V))
  {R S : ℕ → W →L[ℝ] W}

def probe (s : Sampling ι V W A) (v : V) (i : ι) : AddMonoid.End V →+ A where
  toFun t := s.read i (t v)
  map_zero' := map_zero (s.read i)
  map_add' _ _ := map_add (s.read i) _ _

def Regular (s : Sampling ι V W A) (x : W) : Prop :=
  ∃ v, s.Matches x v ∧ ∀ i,
    Summable (fun n => s.read i (coeff n c.commError v)) ∧
    Summable (fun n => s.read i (coeff n c.sqError v))

theorem on_sample (hr : s.Acts c.rs R) (hs : s.Acts c.ss S)
    (hR : Summable fun n => ‖R n‖) (hS : Summable fun n => ‖S n‖)
    {x : W} (hx : s.Regular c x) :
    let r := ∑' n, R n
    let t := ∑' n, S n
    (r*t) x = (t*r) x ∧ (t^2) x = (r^2-r^3) x := by
  obtain ⟨v,hv,h⟩ := hx
  have h₃ (i : ι) : HasSum (fun n => s.read i ((coeff n (c.rs^3) : AddMonoid.End V) v))
      (s.eval i (((∑' j, R j)^3) x)) := by
    rw [pow_succ c.rs 2,pow_succ (∑' j, R j) 2,pow_two,pow_two,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hR hR]
    exact (hr.mul hr).product hr (norm_conv hR hR) hR hv i
  constructor
  · apply s.sep
    intro i
    have hz := (c.product_rows (s.probe v i) (h i).1 (h i).2).1
    simp only [map_sub,probe] at hz
    exact sub_eq_zero.mp (((hr.product hs hR hS hv i).sub
      (hs.product hr hS hR hv i)).unique hz)
  · apply s.sep
    intro i
    have hz := (c.product_rows (s.probe v i) (h i).1 (h i).2).2
    simp only [pow_two,map_add,map_sub,probe] at hz
    have he := (((hs.product hs hS hS hv i).sub (hr.product hr hR hR hv i)).add
      (h₃ i)).unique hz
    simp only [sub_apply,pow_two,map_sub]
    rw [← sub_eq_zero,← he]; abel

theorem right (hr : s.Acts c.rs R) (hs : s.Acts c.ss S)
    (hR : Summable fun n => ‖R n‖) (hS : Summable fun n => ‖S n‖)
    (h : ∀ n x, s.Regular c (R n x)) :
    let r := ∑' n, R n
    let t := ∑' n, S n
    (r*t-t*r)*r = 0 ∧ (t^2-r^2+r^3)*r = 0 := by
  have aux (a : W →L[ℝ] W) (ha : ∀ n x, a (R n x) = 0) : a * (∑' n, R n) = 0 := by
    apply (hR.of_norm.hasSum.mul_left a).unique
    refine hasSum_zero.congr_fun fun n => ?_
    exact ContinuousLinearMap.ext (ha n)
  constructor
  · apply aux
    intro n x
    rw [sub_apply, (on_sample c hr hs hR hS (h n x)).1,sub_self]
  · apply aux
    intro n x
    rw [add_apply,sub_apply,(on_sample c hr hs hR hS (h n x)).2,sub_apply]
    abel

end Sampling
end Bost.An.Ops
