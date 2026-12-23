module

public import Bost.Amenable.HigsonKasparovSpinor
public import Bost.Amenable.HigsonKasparovSections
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

open Filter Topology
open scoped ZeroAtInfty

variable {m : ℕ}

abbrev Stage (m : ℕ) := C₀(StageSpace m,SpinOps m)

theorem norm_le_bottRadius (x : StageSpace m) : ‖x‖ ≤ bottRadius x := by
  rw [norm_prod_le_iff,norm_prod_le_iff]
  refine ⟨?_,?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (bottRadius_nonneg x),bottRadius_sq,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) (bottRadius_nonneg x),bottRadius_sq]
    nlinarith [sq_nonneg x.1,sq_nonneg ‖x.2.2‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) (bottRadius_nonneg x),bottRadius_sq]
    nlinarith [sq_nonneg x.1,sq_nonneg ‖x.2.1‖]

theorem tendsto_bottRadius (m : ℕ) : Tendsto (bottRadius (m:=m)) (cocompact (StageSpace m)) atTop :=
  tendsto_atTop_mono norm_le_bottRadius tendsto_norm_cocompact_atTop

theorem tendsto_bottRadius_cocompact (m : ℕ) :
    Tendsto (bottRadius (m:=m)) (cocompact (StageSpace m)) (cocompact ℝ) :=
  (tendsto_bottRadius m).mono_right atTop_le_cocompact

theorem tendsto_neg_bottRadius_cocompact (m : ℕ) :
    Tendsto (fun x : StageSpace m => -bottRadius x) (cocompact (StageSpace m)) (cocompact ℝ) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop (0:ℝ)
  simpa only [Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (bottRadius_nonneg _)] using tendsto_bottRadius m

theorem bottScalarCommute (x : StageSpace m) (z : ℂ) :
    Commute (bottOp x) (StarAlgHom.ofId ℂ (SpinOps m) z) :=
  (Algebra.commutes z (bottOp x)).symm

def bottSpectralEval (x : StageSpace m) : (ℂ × ℂ) →⋆ₐ[ℂ] SpinOps m :=
  spectralPair (StarAlgHom.ofId ℂ (SpinOps m)) (bottRadius x) (bottOp x) (isSelfAdjoint_bottOp x)
    (bottOp_sq x) (bottScalarCommute x)

theorem bottSpectralEval_apply (x : StageSpace m) (a b : ℂ) :
    bottSpectralEval x (a,b) =
      if bottRadius x = 0 then algebraMap ℂ (SpinOps m) b
      else positiveSpectralPart (bottRadius x) (bottOp x) * algebraMap ℂ (SpinOps m) a +
        (1-positiveSpectralPart (bottRadius x) (bottOp x)) * algebraMap ℂ (SpinOps m) b :=
  spectralPair_apply (StarAlgHom.ofId ℂ (SpinOps m)) (bottRadius x) (bottOp x) (isSelfAdjoint_bottOp x)
    (bottOp_sq x) (bottScalarCommute x) a b

def bottFunction (f : C₀(ℝ,ℂ)) : Stage m where
  toFun x := bottSpectralEval x (f (bottRadius x), f (-bottRadius x))
  continuous_toFun := by
    apply continuous_spectralPair (StarAlgHom.ofId ℂ (SpinOps m))
      (bottRadius (m:=m)) (bottOp (m:=m)) isSelfAdjoint_bottOp bottOp_sq
      bottScalarCommute
      (fun x => f (bottRadius x)) (fun x => f (-bottRadius x))
      (continuous_bottRadius m) (continuous_bottOp m)
      (map_continuous f |>.comp (continuous_bottRadius m))
      (map_continuous f |>.comp (continuous_bottRadius m).neg)
    intro x hx
    rw [hx,neg_zero]
  zero_at_infty' := by
    apply squeeze_zero_norm (fun x => spectralPair_norm_le (StarAlgHom.ofId ℂ (SpinOps m))
      (bottRadius x) (bottOp x) (isSelfAdjoint_bottOp x) (bottOp_sq x)
      (bottScalarCommute x) (f (bottRadius x)) (f (-bottRadius x)))
    have hp : Tendsto (fun x : StageSpace m => f (bottRadius x)) (cocompact (StageSpace m)) (𝓝 0) :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp (tendsto_bottRadius_cocompact m)
    have hn : Tendsto (fun x : StageSpace m => f (-bottRadius x)) (cocompact (StageSpace m)) (𝓝 0) :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty f).comp (tendsto_neg_bottRadius_cocompact m)
    simpa only [norm_zero,max_self] using hp.norm.max hn.norm

theorem bottFunction_apply (f : C₀(ℝ,ℂ)) (x : StageSpace m) :
    bottFunction f x = bottSpectralEval x (f (bottRadius x), f (-bottRadius x)) := rfl

def finiteBottMap (m : ℕ) :=
  fieldHom (bottFunction (m:=m)) bottSpectralEval bottRadius (fun x => -bottRadius x) bottFunction_apply

end Bost.Amenable.HigsonKasparov
