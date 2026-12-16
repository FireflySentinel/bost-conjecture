import Bost.An.Ops.Series

/-! The product identities tested on individual rows, without an operator norm. -/
noncomputable section
open PowerSeries
namespace Bost.An.Ops.Calculus
open Univ
variable {A B V : Type*} [Ring A] [Ring B] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] (c : Calculus A B)

omit [T2Space V] in
theorem row_sum (φ : B →+ V) (w : B) (hk : Summable fun n => φ (c.κ n))
    (hd : HasSum (fun n => φ (c.D * c.w n + c.w n * c.D)) (φ (c.D * w + w * c.D)))
    (hs : HasSum (fun n => φ (c.sq n)) (φ (w * w))) :
    HasSum (fun n => φ (c.r n)) (φ (1 - (c.D + w) * (c.D + w))) := by
  have ht : HasSum (fun n => φ (c.cut (coeff n (X * K c.e c.y c.h))))
      (∑' n, φ (c.κ n)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [κ] using! hk.hasSum
  have h₀ := hasSum_ite_eq (0 : ℕ) (φ (c.D * c.D - 1))
  have hr := (((hk.hasSum.sub ht).sub h₀).sub hd).sub hs
  convert hr using 1
  · funext n
    rw [c.r_eq, map_sub, map_sub, map_sub, map_sub]
    split_ifs <;> simp
  · simp only [map_sub, map_add, add_mul, mul_add]
    abel

theorem row_identities {ι : Type*} (φ : ι → B →+ V) (sep : ∀ x y, (∀ i, φ i x = φ i y) → x = y)
    (w r : B) (hk : ∀ i, Summable fun n => φ i (c.κ n))
    (hd : ∀ i, HasSum (fun n => φ i (c.D * c.w n + c.w n * c.D)) (φ i (c.D * w + w * c.D)))
    (hs : ∀ i, HasSum (fun n => φ i (c.sq n)) (φ i (w * w)))
    (hr : ∀ i, HasSum (fun n => φ i (c.r n)) (φ i r)) :
    let s := c.D * r + w * r
    r * s = s * r ∧ s^2 = r^2 - r^3 := by
  have h : r = 1 - (c.D + w) * (c.D + w) :=
    sep _ _ fun i => (hr i).unique (c.row_sum _ w (hk i) (hd i) (hs i))
  dsimp only
  rw [← add_mul, h]
  generalize c.D + w = q
  constructor <;> noncomm_ring

end Bost.An.Ops.Calculus
