module

public import Bost.Amenable.HigsonKasparovDeformationFourier

@[expose] public noncomputable section

open scoped BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

def clipScalar (r : ℝ) (z : ℂ) : ℂ := (r/(max r ‖z‖)) • z

theorem continuous_clipScalar (r : ℝ) (hr : 0 < r) : Continuous (clipScalar r) :=
  (continuous_const.div (continuous_const.max continuous_norm) (fun z => (hr.trans_le (le_max_left _ ‖z‖)).ne')).smul continuous_id

theorem norm_clipScalar_le (r : ℝ) (hr : 0 < r) (z : ℂ) : ‖clipScalar r z‖ ≤ r := by
  have hp : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  rw [clipScalar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.le hp.le),div_mul_eq_mul_div]
  exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)

theorem clipScalar_eq (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ ≤ r) : clipScalar r z = z := by
  rw [clipScalar,max_eq_left hz,div_self hr.ne',one_smul]

variable {E : Type*} [NormedAddCommGroup E]

def clipFunction (r : ℝ) (hr : 0 < r) (f : E →ᵇ ℂ) (c : ℂ) : E →ᵇ ℂ :=
  boundedOf (fun x => clipScalar r (f x-c)) ((continuous_clipScalar r hr).comp (f.continuous.sub continuous_const))
    r (fun _ => norm_clipScalar_le r hr _)

theorem clipFunction_apply (r : ℝ) (hr : 0 < r) (f : E →ᵇ ℂ) (c : ℂ) (x : E) :
    clipFunction r hr f c x = clipScalar r (f x-c) := rfl

theorem norm_clipFunction_le (r : ℝ) (hr : 0 < r) (f : E →ᵇ ℂ) (c : ℂ) :
    ‖clipFunction r hr f c‖ ≤ r :=
  (BoundedContinuousFunction.norm_le hr.le).mpr (fun _ => norm_clipScalar_le r hr _)

end Bost.Amenable.HigsonKasparov.Deformation
