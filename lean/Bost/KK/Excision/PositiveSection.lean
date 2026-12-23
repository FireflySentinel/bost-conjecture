module

public import Bost.KK.SuspensionSections
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public noncomputable section

open scoped ComplexOrder ZeroAtInfty

namespace Bost.KK.Excision

local notation "F" => (ℂ →L[ℂ] ℂ)

theorem operator_eq_smul (T : F) : T = T 1 • 1 :=
  ContinuousLinearMap.ext_ring (by rw [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one])

theorem star_smul_one (c : ℂ) : star (c • (1 : F)) = star c • 1 := by
  rw [star_smul, star_one]

variable {Y : Type*} [TopologicalSpace Y]

def scalarIn (f : C₀(Y, ℂ)) : C₀(Y, F) :=
  Bost.KK.Suspension.constField (ContinuousLinearMap.toSpanSingleton ℂ (1 : F)) f

def scalarOut : C₀(Y, F) →L[ℂ] C₀(Y, ℂ) :=
  Bost.KK.Suspension.constField (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))

theorem scalarIn_apply (f : C₀(Y, ℂ)) (y : Y) : scalarIn f y = f y • (1 : F) := rfl

theorem scalarOut_apply (f : C₀(Y, F)) (y : Y) : scalarOut f y = f y 1 := rfl

theorem scalarOut_scalarIn (f : C₀(Y, ℂ)) : scalarOut (scalarIn f) = f :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [scalarOut_apply, scalarIn_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]

theorem scalarIn_scalarOut (f : C₀(Y, F)) : scalarIn (scalarOut f) = f :=
  ZeroAtInftyContinuousMap.ext fun y => (operator_eq_smul (f y)).symm

theorem norm_scalarIn_le (f : C₀(Y, ℂ)) : ‖scalarIn f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun y => ?_
  change ‖f y • (1 : F)‖ ≤ ‖f‖
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (BoundedContinuousFunction.norm_coe_le_norm f.toBCF y)

theorem norm_scalarOut_le (f : C₀(Y, F)) : ‖scalarOut f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun y => ?_
  change ‖f y 1‖ ≤ ‖f‖
  refine ((f y).le_opNorm 1).trans ?_
  rw [norm_one, mul_one]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF y

theorem exists_eq_star_mul_self (f : C₀(Y, ℂ)) (hf : ∀ y, 0 ≤ f y) :
    ∃ g : C₀(Y, ℂ), f = star g * g := by
  let s : C₀(Y, ℂ) :=
    ⟨⟨fun y => ((Real.sqrt (f y).re : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (Complex.continuous_re.comp f.continuous))⟩, by
      have h := ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        Complex.continuous_re)).tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty f)
      rw [show (Complex.ofReal ∘ Real.sqrt ∘ Complex.re) 0 = 0 by
        rw [Function.comp_apply, Function.comp_apply, Complex.zero_re, Real.sqrt_zero,
          Complex.ofReal_zero]] at h
      exact h⟩
  refine ⟨s, ZeroAtInftyContinuousMap.ext fun y => ?_⟩
  have h2 := Complex.nonneg_iff.mp (hf y)
  change f y = starRingEnd ℂ (((Real.sqrt (f y).re : ℝ)) : ℂ) * ((Real.sqrt (f y).re : ℝ) : ℂ)
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h2.1]
  exact Complex.ext rfl h2.2.symm

theorem scalarIn_square (f : C₀(Y, ℂ)) (hf : ∀ y, 0 ≤ f y) :
    ∃ g : C₀(Y, F), scalarIn f = star g * g := by
  obtain ⟨s, hs⟩ := exists_eq_star_mul_self f hf
  refine ⟨scalarIn s, ZeroAtInftyContinuousMap.ext fun y => ?_⟩
  change f y • (1 : F) = star (s y • (1 : F)) * (s y • 1)
  rw [star_smul_one, smul_mul_smul_comm, one_mul]
  exact congrArg (· • (1 : F)) (DFunLike.congr_fun hs y)

theorem scalarOut_square (H : C₀(Y, F)) (y : Y) : 0 ≤ scalarOut (star H * H) y := by
  have h : scalarOut (star H * H) y = star (H y 1) * H y 1 := by
    change (star (H y) * H y) 1 = star (H y 1) * H y 1
    rw [operator_eq_smul (H y), star_smul_one, smul_mul_smul_comm, one_mul, smul_apply,
      one_apply_eq_self, smul_apply, one_apply_eq_self, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one]
  rw [h]
  exact star_mul_self_nonneg _

end Bost.KK.Excision
