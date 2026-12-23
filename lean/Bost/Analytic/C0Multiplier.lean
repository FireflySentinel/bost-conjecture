module

public import Bost.KK.Homomorphism
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Filter Topology ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Analytic

variable {X B : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra B]

def leftMultiplySection (f : X →ᵇ B) (u : C₀(X,B)) : C₀(X,B) :=
  ⟨⟨fun x => f x * u x, f.continuous.mul u.continuous⟩, by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h : 0 < ‖f‖+1 := by positivity
    filter_upwards [(Metric.tendsto_nhds.mp u.zero_at_infty') (ε/(‖f‖+1)) (div_pos hε h)] with x hx
    rw [dist_zero_right] at hx ⊢
    calc ‖f x * u x‖ ≤ (‖f‖+1)*‖u x‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right ((f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ h).mp hx⟩

@[simp] theorem leftMultiplySection_apply (f : X →ᵇ B) (u : C₀(X,B)) (x : X) :
    leftMultiplySection f u x = f x * u x := rfl

theorem leftMultiplySection_norm_le (f : X →ᵇ B) (u : C₀(X,B)) :
    ‖leftMultiplySection f u‖ ≤ ‖f‖ * ‖u‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg u))).mpr fun x =>
    (norm_mul_le (f x) (u x)).trans (mul_le_mul (f.norm_coe_le_norm x) (u.toBCF.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg _))

def sectionLeftCLM (f : X →ᵇ B) : C₀(X,B) →L[ℂ] C₀(X,B) :=
  ({ toFun := leftMultiplySection f
     map_add' := fun u v => ZeroAtInftyContinuousMap.ext fun x => mul_add (f x) (u x) (v x)
     map_smul' := fun r u => ZeroAtInftyContinuousMap.ext fun x => mul_smul_comm r (f x) (u x)
    } : C₀(X,B) →ₗ[ℂ] C₀(X,B)).mkContinuous ‖f‖ (leftMultiplySection_norm_le f)

@[simp] theorem sectionLeftCLM_apply (f : X →ᵇ B) (u : C₀(X,B)) (x : X) :
    sectionLeftCLM f u x = f x * u x := rfl

theorem sectionLeftCLM_norm_le (f : X →ᵇ B) : ‖sectionLeftCLM f‖ ≤ ‖f‖ :=
  (sectionLeftCLM f).opNorm_le_bound (norm_nonneg _) (leftMultiplySection_norm_le f)

theorem sectionLeftCLM_adjoint (f : X →ᵇ B) :
    (selfHilbertModule (𝕜 := ℂ) (B := C₀(X,B))).IsAdjoint (sectionLeftCLM f) (sectionLeftCLM (star f)) := by
  intro u v
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change star (f x * u x) * v x = star (u x) * (star (f x) * v x)
  rw [star_mul,mul_assoc]

end Bost.Analytic
