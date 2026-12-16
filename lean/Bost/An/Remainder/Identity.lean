import Bost.An.Ops.Products

/-! # The two boundary terms without a free derivative -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops

namespace Clock
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V] (t : Clock U V)

theorem cut_even (a : AddMonoid.End U) :
    t.applyTo t.ext a * t.D - t.D * t.applyTo t.ext a =
      -(t.applyTo t.ext (t.d * a - a * t.d)) - t.applyTo t.slope a := by
  ext v
  change t.eval (a (t.ext (t.D v))) - t.D (t.eval (a (t.ext v))) =
    -(t.eval (t.d (a (t.ext v)) - a (t.d (t.ext v)))) - t.eval (a (t.slope v))
  simp only [t.chain,t.diff,map_sub,map_add]
  abel

end Clock
namespace Calculus
variable {A B : Type*} [Ring A] [Ring B] (c : Calculus A B)

def cross := c.ks*c.qs - c.qs*c.ks
def kr := c.ks*c.rs

theorem cross_mul : c.qs*c.cross + c.cross*c.qs = c.rs*c.ks - c.ks*c.rs := by
  have he : (1-X)*c.ks = c.ks*(1-X) := by rw [sub_mul,mul_sub,one_mul,mul_one,X_mul]
  have hz : ((1-X)*c.ks)*c.ks = c.ks*((1-X)*c.ks) := by
    rw [he,mul_assoc,he]
  rw [cross,c.formal]
  rw [add_mul,mul_add,hz]
  noncomm_ring

theorem sq_alt : c.sqError = c.rs*c.kr - c.cross*c.ss := by
  change c.qs*(c.cross*c.rs) + c.ks*(c.rs*c.rs) = _
  rw [kr,ss,← mul_assoc,show c.qs*c.cross =
    c.rs*c.ks - c.ks*c.rs - c.cross*c.qs from eq_sub_of_add_eq c.cross_mul]
  noncomm_ring

theorem absolute_bianchi :
    C c.d * Univ.K c.e c.y c.h - Univ.K c.e c.y c.h * C c.d =
    Univ.K c.e c.y c.h * Univ.W c.e c.y c.h - Univ.W c.e c.y c.h * Univ.K c.e c.y c.h := by
  let Q := C c.d + Univ.W c.e c.y c.h
  let K := Univ.K c.e c.y c.h
  have hh : Q*Q = 1 + (1-X)*K := by
    have he := Univ.curvature c.d c.e c.y c.h c.curvature c.segment
    have hd : C c.d * C c.d = C c.h + 1 := by rw [← map_mul,c.curvature,map_add,map_one]
    rw [sub_mul,one_mul]
    unfold Q K
    rw [← he,add_mul,mul_add,mul_add,hd]
    abel
  have hc : (1-X)*Q = Q*(1-X) := by rw [sub_mul,mul_sub,one_mul,mul_one,X_mul]
  have hz : (1-X)*(Q*K-K*Q) = 0 := by
    rw [mul_sub,← mul_assoc,← mul_assoc (1-X) K,hc,mul_assoc Q (1-X),
      show (1-X)*K = Q*Q-1 by rw [hh,add_sub_cancel_left]]
    noncomm_ring
  have he : Q*K-K*Q = 0 := by
    apply PowerSeries.ext; intro n
    rw [← telescope,hz,map_zero]
    simp
  unfold Q K at he
  rw [add_mul,mul_add] at he
  exact sub_eq_zero.mp (by convert he using 1; abel)

theorem coeff_prod_range {R : Type*} [Ring R] (f g : R⟦X⟧) (n : ℕ) :
    coeff n (f*g) = ∑ i ∈ Finset.range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

theorem bianchi_coeff (n : ℕ) :
    let W := Univ.W c.e c.y c.h
    let k := Univ.k c.e c.y c.h
    c.d*k n - k n*c.d =
      ∑ i ∈ Finset.range (n+1), (k i * coeff (n-i) W - coeff i W * k (n-i)) := by
  have hh := congrArg (coeff n) c.absolute_bianchi
  rw [map_sub,coeff_C_mul,coeff_mul_C,map_sub,coeff_prod_range,coeff_prod_range,← Finset.sum_sub_distrib] at hh
  simpa only [Univ.coeff_K] using hh

theorem coeff_cross (n : ℕ) :
    coeff n c.cross = c.κ n * c.D - c.D * c.κ n +
      ∑ i ∈ Finset.range (n+1), (c.κ i * c.w (n-i) - c.w i * c.κ (n-i)) := by
  rw [cross,qs,mul_add,add_mul,map_sub,map_add,map_add,coeff_mul_C,coeff_C_mul,ks,
    coeff_mk,coeff_prod_range,coeff_prod_range,Finset.sum_sub_distrib]
  simp only [coeff_mk]; abel

end Calculus
end Bost.An.Ops
