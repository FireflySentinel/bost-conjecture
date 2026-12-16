import Bost.An.Ops.Samples

/-! # The product identities on the twice-smoothed range -/
noncomputable section
namespace Bost.An.Ops.Sampling
variable {V W A ι : Type*} [AddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [NormedAddCommGroup A] [NormedSpace ℝ A] {s : Sampling ι V W A}
  {B : Type*} [Ring B] (c : Calculus B (AddMonoid.End V))
  {R S : ℕ → W →L[ℝ] W}

theorem rightSquare (hr : s.Acts c.rs R) (hs : s.Acts c.ss S)
    (hR : Summable fun n => ‖R n‖) (hS : Summable fun n => ‖S n‖)
    (h : ∀ m n x, s.Regular c (R m (R n x))) :
    let r := ∑' n, R n
    let t := ∑' n, S n
    (r*t-t*r)*r^2 = 0 ∧ (t^2-r^2+r^3)*r^2 = 0 := by
  have aux (a : W →L[ℝ] W) (ha : ∀ n x, a (R n x) = 0) : a * (∑' n, R n) = 0 := by
    apply (hR.of_norm.hasSum.mul_left a).unique
    refine hasSum_zero.congr_fun fun n => ?_
    exact ContinuousLinearMap.ext (ha n)
  have two (a : W →L[ℝ] W) (ha : ∀ m n x, a (R m (R n x)) = 0) :
      a * (∑' n, R n)^2 = 0 := by
    rw [pow_two,← mul_assoc]
    refine aux _ fun n x => ?_
    have he : a * (∑' m, R m) * R n = 0 := by
      apply ((hR.of_norm.hasSum.mul_left a).mul_right (R n)).unique
      refine hasSum_zero.congr_fun fun m => ?_
      exact ContinuousLinearMap.ext (ha m n)
    exact DFunLike.congr_fun he x
  constructor
  · apply two
    intro m n x
    rw [sub_apply,(on_sample c hr hs hR hS (h m n x)).1,sub_self]
  · apply two
    intro m n x
    rw [add_apply,sub_apply,(on_sample c hr hs hR hS (h m n x)).2,sub_apply]
    abel

end Bost.An.Ops.Sampling
