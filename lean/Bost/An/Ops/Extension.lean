import Bost.An.Ops.Action

/-! # Extension of the identities to bounded operators

Only the long-time coefficients need bounded extensions. The two error
series are evaluated on test vectors before passing to the completion.
-/

noncomputable section
open PowerSeries
namespace Bost.An.Ops
variable {V W : Type*} [AddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {σ : V →+ W}

def Extends (σ : V →+ W) (a : PowerSeries (AddMonoid.End V)) (T : ℕ → W →L[ℝ] W) : Prop :=
  ∀ n v, T n (σ v) = σ (coeff n a v)

namespace Extends
variable {a b : PowerSeries (AddMonoid.End V)} {T U : ℕ → W →L[ℝ] W}

def conv (T U : ℕ → W →L[ℝ] W) (n : ℕ) :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, T ij.1 * U ij.2

theorem mul (h : Extends σ a T) (k : Extends σ b U) : Extends σ (a*b) (conv T U) := by
  intro n v
  let e : AddMonoid.End V →+ V := ⟨⟨fun f => f v,rfl⟩,fun _ _ => rfl⟩
  change _ = σ (e (coeff n (a*b)))
  rw [conv,sum_apply,coeff_mul,map_sum,map_sum]
  exact Finset.sum_congr rfl fun ij _ => by
    change T ij.1 (U ij.2 (σ v)) = _
    rw [k,h]; rfl

variable [CompleteSpace W]

omit [CompleteSpace W] in
theorem norm_conv (h : Summable fun n => ‖T n‖) (k : Summable fun n => ‖U n‖) :
    Summable fun n => ‖conv T U n‖ :=
  summable_norm_sum_mul_antidiagonal_of_summable_norm h k

theorem product (h : Extends σ a T) (k : Extends σ b U)
    (ht : Summable fun n => ‖T n‖) (hu : Summable fun n => ‖U n‖) (v : V) :
    HasSum (fun n => σ (coeff n (a*b) v)) (((∑' i, T i) * ∑' i, U i) (σ v)) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ht hu]
  have hs := (ContinuousLinearMap.apply ℝ W (σ v)).hasSum ((norm_conv ht hu).of_norm.hasSum)
  exact hs.congr_fun fun n => ((h.mul k) n v).symm

end Extends

namespace Calculus
open Extends
variable {A : Type*} [Ring A] [CompleteSpace W]
variable (c : Calculus A (AddMonoid.End V)) (σ : V →+ W)
def testVector (v : V) : AddMonoid.End V →+ W where
  toFun t := σ (t v)
  map_zero' := map_zero σ
  map_add' _ _ := map_add σ _ _

theorem tested {R S : ℕ → W →L[ℝ] W} (v : V)
    (hr : Extends σ c.rs R) (hs : Extends σ c.ss S)
    (hR : Summable fun n => ‖R n‖) (hS : Summable fun n => ‖S n‖)
    (h₁ : Summable fun n => σ (coeff n c.commError v))
    (h₂ : Summable fun n => σ (coeff n c.sqError v)) :
    let r := ∑' n, R n
    let s := ∑' n, S n
    (r*s) (σ v) = (s*r) (σ v) ∧ (s^2) (σ v) = (r^2-r^3) (σ v) := by
  dsimp only
  have h₃ (v : V) : HasSum (fun n => σ ((coeff n (c.rs^3) : AddMonoid.End V) v))
      (((∑' i, R i)^3) (σ v)) := by
    rw [pow_succ c.rs 2,pow_succ (∑' i, R i) 2,pow_two,pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hR hR]
    exact (hr.mul hr).product hr (norm_conv hR hR) hR v
  constructor
  · have h := (c.product_rows (testVector σ v) h₁ h₂).1
    simp only [map_sub,testVector] at h
    exact sub_eq_zero.mp (((hr.product hs hR hS v).sub (hs.product hr hS hR v)).unique h)
  · have h := (c.product_rows (testVector σ v) h₁ h₂).2
    simp only [pow_two,map_add,map_sub,testVector] at h
    have hz := (((hs.product hs hS hS v).sub (hr.product hr hR hR v)).add (h₃ v)).unique h
    simp only [sub_apply,pow_two]
    rw [← sub_eq_zero,← hz]; abel

theorem extension {R S : ℕ → W →L[ℝ] W} (hd : DenseRange σ)
    (hr : Extends σ c.rs R) (hs : Extends σ c.ss S)
    (hR : Summable fun n => ‖R n‖) (hS : Summable fun n => ‖S n‖)
    (h₁ : ∀ v, Summable fun n => σ (coeff n c.commError v))
    (h₂ : ∀ v, Summable fun n => σ (coeff n c.sqError v)) :
    let r := ∑' n, R n
    let s := ∑' n, S n
    r*s = s*r ∧ s^2 = r^2-r^3 := by
  constructor
  · apply DFunLike.coe_injective
    refine hd.equalizer (by fun_prop) (by fun_prop) ?_
    exact funext fun v => (c.tested σ v hr hs hR hS (h₁ v) (h₂ v)).1
  · apply DFunLike.coe_injective
    refine hd.equalizer (by fun_prop) (by fun_prop) ?_
    exact funext fun v => (c.tested σ v hr hs hR hS (h₁ v) (h₂ v)).2

theorem right_extension {R S : ℕ → W →L[ℝ] W}
    (hd : ∀ n x, ∃ v, σ v = R n x)
    (hr : Extends σ c.rs R) (hs : Extends σ c.ss S)
    (hR : Summable fun n => ‖R n‖) (hS : Summable fun n => ‖S n‖)
    (h₁ : ∀ v, Summable fun n => σ (coeff n c.commError v))
    (h₂ : ∀ v, Summable fun n => σ (coeff n c.sqError v)) :
    let r := ∑' n, R n
    let s := ∑' n, S n
    r*s*r = s*r*r ∧ s^2*r = (r^2-r^3)*r := by
  have aux (a b : W →L[ℝ] W) (h : ∀ v, a (σ v) = b (σ v)) :
      a * (∑' n, R n) = b * (∑' n, R n) := by
    apply (hR.of_norm.hasSum.mul_left a).unique
    refine (hR.of_norm.hasSum.mul_left b).congr_fun fun n => ?_
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v,hv⟩ := hd n x
    change a (R n x) = b (R n x)
    rw [← hv,h]
  exact ⟨aux _ _ (fun v => (c.tested σ v hr hs hR hS (h₁ v) (h₂ v)).1),
    aux _ _ (fun v => (c.tested σ v hr hs hR hS (h₁ v) (h₂ v)).2)⟩

end Calculus
end Bost.An.Ops
