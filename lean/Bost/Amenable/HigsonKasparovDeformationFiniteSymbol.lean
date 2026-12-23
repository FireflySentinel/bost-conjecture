module

public import Bost.Amenable.HigsonKasparovDeformationFourierSymbol
public import Bost.Amenable.HigsonKasparovDeformationUniformCommute

@[expose] public noncomputable section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]
  (f : I → E →ᵇ ℂ) (k : I → E → ℂ) (hk : ∀ i, Continuous (k i)) (hki : ∀ i, Integrable (k i))

def finiteSymbol (x p : E) : ℂ := ∑ i, f i x * 𝓕 (k i) p

def finiteQuantization (a : ℝ) : L2 E →L[ℂ] L2 E :=
  ∑ i, mulOp (f i) * convolutionOp (k i) (hk i) (hki i) a

def frozenSymbol (x : E) (a : ℝ) : E →ᵇ ℂ :=
  ∑ i, f i x • convolutionSymbol (k i) (hk i) (hki i) a

theorem frozenSymbol_apply (x p : E) (a : ℝ) :
    frozenSymbol f k hk hki x a p = finiteSymbol f k x (a • p) := by
  simp only [frozenSymbol,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,convolutionSymbol_apply,convolutionSymbol_fourier,finiteSymbol]

def frozenQuantization (x : E) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  ∑ i, f i x • convolutionOp (k i) (hk i) (hki i) a

theorem frozenQuantization_eq_multiplier (x : E) (a : ℝ) :
    frozenQuantization f k hk hki x a = multiplier (frozenSymbol f k hk hki x a) := by
  change _ = multiplierHom (frozenSymbol f k hk hki x a)
  rw [frozenSymbol,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [convolutionOp_eq_multiplier]
  exact (multiplier_smul (f i x) _).symm

theorem norm_frozenQuantization (C : ℝ) (hC : 0 ≤ C) (h : ∀ x p, ‖finiteSymbol f k x p‖ ≤ C)
    (x : E) (a : ℝ) : ‖frozenQuantization f k hk hki x a‖ ≤ C := by
  rw [frozenQuantization_eq_multiplier]
  refine (multiplier_norm _).trans ((BoundedContinuousFunction.norm_le hC).mpr fun p => ?_)
  rw [frozenSymbol_apply]
  exact h x _

theorem mulOp_commute (f g : E →ᵇ ℂ) : Commute (mulOp f) (mulOp g) := by
  change mulOp f*mulOp g=mulOp g*mulOp f
  rw [← mulOp_mul,← mulOp_mul,mul_comm]

theorem finiteQuantization_commutator (P : E →ᵇ ℂ) (hP : UniformContinuous P) :
    Tendsto (fun a : ℝ => finiteQuantization f k hk hki a * mulOp P -
      mulOp P * finiteQuantization f k hk hki a) (𝓝 0) (𝓝 0) := by
  have h (i : I) := convolution_commutator_tendsto (k i) (hk i) (hki i) P hP
  have h' (i : I) : Tendsto (fun a : ℝ => mulOp (f i) *
      (convolutionOp (k i) (hk i) (hki i) a * mulOp P -
        mulOp P * convolutionOp (k i) (hk i) (hki i) a)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (h i).const_mul (mulOp (f i))
  have he (a : ℝ) : finiteQuantization f k hk hki a * mulOp P - mulOp P * finiteQuantization f k hk hki a =
      ∑ i, mulOp (f i) * (convolutionOp (k i) (hk i) (hki i) a * mulOp P -
        mulOp P * convolutionOp (k i) (hk i) (hki i) a) := by
    rw [finiteQuantization,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_sub,← mul_assoc,(mulOp_commute P (f i)).eq]
  simp_rw [he]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h' i)

end Bost.Amenable.HigsonKasparov.Deformation
