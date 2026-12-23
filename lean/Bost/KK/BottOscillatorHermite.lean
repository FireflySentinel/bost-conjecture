module
public import Bost.Amenable.HermiteLadder
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory ContinuousLinearMap
namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]
abbrev EuclideanL2 := Lp 𝕜 2 (volume : Measure (EuclideanSpace ℝ (Fin 8)))
def frontScalar : 𝕜 →L[ℝ] ℂ := RCLike.map 𝕜 ℂ
def backScalar : ℂ →L[ℝ] 𝕜 := RCLike.map ℂ 𝕜

theorem frontScalar_mul (a b : 𝕜) : frontScalar 𝕜 (a*b) = frontScalar 𝕜 a*frontScalar 𝕜 b := by
  obtain h | h := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · simp [frontScalar,RCLike.map_apply,RCLike.im_eq_zero h,RCLike.mul_re]
  · exact (RCLike.complexRingEquiv h).map_mul a b

theorem frontScalar_star (a : 𝕜) : frontScalar 𝕜 (star a) = star (frontScalar 𝕜 a) := by
  simp [frontScalar,RCLike.map_apply,RCLike.star_def]

theorem frontScalar_ofReal (a : ℝ) : frontScalar 𝕜 (a:𝕜) = (a:ℂ) := by
  simp [frontScalar,RCLike.map_apply]

theorem backScalar_frontScalar (a : 𝕜) : backScalar 𝕜 (frontScalar 𝕜 a) = a := by
  simp [frontScalar,backScalar,RCLike.map_apply]

theorem frontScalar_injective : Function.Injective (frontScalar 𝕜) := fun a b h => by
  simpa only [backScalar_frontScalar] using congrArg (backScalar 𝕜) h

def front : EuclideanL2 𝕜 →L[ℝ] EuclideanL2 ℂ := (frontScalar 𝕜).compLpL 2 volume
def back : EuclideanL2 ℂ →L[ℝ] EuclideanL2 𝕜 := (backScalar 𝕜).compLpL 2 volume

theorem front_ae (x : EuclideanL2 𝕜) : ⇑(front 𝕜 x) =ᵐ[volume] fun t => frontScalar 𝕜 (x t) := coeFn_compLpL _ _
theorem back_ae (x : EuclideanL2 ℂ) : ⇑(back 𝕜 x) =ᵐ[volume] fun t => backScalar 𝕜 (x t) := coeFn_compLpL _ _

theorem back_front (x : EuclideanL2 𝕜) : back 𝕜 (front 𝕜 x) = x := by
  apply Lp.ext
  filter_upwards [back_ae 𝕜 (front 𝕜 x),front_ae 𝕜 x] with t h h'
  rw [h,h',backScalar_frontScalar]

theorem front_injective : Function.Injective (front 𝕜) := fun x y h => by
  simpa only [back_front] using congrArg (back 𝕜) h

theorem front_inner (x y : EuclideanL2 𝕜) : ⟪front 𝕜 x,front 𝕜 y⟫_ℂ = frontScalar 𝕜 ⟪x,y⟫_𝕜 := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← (frontScalar 𝕜).integral_comp_comm (MeasureTheory.L2.integrable_inner x y)]
  apply integral_congr_ae
  filter_upwards [front_ae 𝕜 x,front_ae 𝕜 y] with t h₁ h₂
  simp only [h₁,h₂,RCLike.inner_apply,frontScalar_mul]
  change frontScalar 𝕜 (y t) * star (frontScalar 𝕜 (x t)) = frontScalar 𝕜 (y t) * frontScalar 𝕜 (star (x t))
  rw [frontScalar_star]

theorem memLp_hermite (α : Fin 8 → ℕ) : MemLp (fun x : EuclideanSpace ℝ (Fin 8) => (hermD α x:𝕜)) 2 := by
  refine (memLp_hermD α).congr_norm (RCLike.continuous_ofReal.comp (continuous_hermD α)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Complex.norm_real,RCLike.norm_ofReal,Real.norm_eq_abs]

def hermiteLp (α : Fin 8 → ℕ) : EuclideanL2 𝕜 := (memLp_hermite 𝕜 α).toLp _

theorem front_hermiteLp (α : Fin 8 → ℕ) : front 𝕜 (hermiteLp 𝕜 α) = hermDLp α := by
  apply Lp.ext
  filter_upwards [front_ae 𝕜 (hermiteLp 𝕜 α),(memLp_hermite 𝕜 α).coeFn_toLp,(memLp_hermD α).coeFn_toLp] with t h h₁ h₂
  rw [h,hermiteLp,h₁,frontScalar_ofReal,hermDLp,h₂]

theorem orthonormal_hermiteLp : Orthonormal 𝕜 (hermiteLp 𝕜) := by
  rw [orthonormal_iff_ite]
  intro a b
  apply frontScalar_injective 𝕜
  rw [← front_inner,front_hermiteLp,front_hermiteLp,(orthonormal_iff_ite.mp orthonormal_hermDLp) a b]
  split_ifs <;> simp [frontScalar,RCLike.map_apply]

theorem eq_zero_of_inner_hermiteLp (x : EuclideanL2 𝕜) (hx : ∀ α, ⟪hermiteLp 𝕜 α,x⟫_𝕜 = 0) : x=0 := by
  apply front_injective 𝕜
  rw [map_zero]
  apply eq_zero_of_forall_inner_hermDLp
  intro α
  rw [← front_hermiteLp 𝕜,front_inner,hx,map_zero]

def hermiteBasis : HilbertBasis (Fin 8 → ℕ) 𝕜 (EuclideanL2 𝕜) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermiteLp 𝕜) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine eq_zero_of_inner_hermiteLp 𝕜 x fun α => ?_
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨α,rfl⟩))

theorem hermiteBasis_apply (α : Fin 8 → ℕ) : hermiteBasis 𝕜 α = hermiteLp 𝕜 α := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) α

end Bost.KK.BottOscillator
