module

public import Bost.Amenable.HigsonKasparovDeformationFiniteSymbol
public import Bost.Amenable.HigsonKasparovDeformationModulation
public import Bost.Amenable.HigsonKasparovDeformationMulNorm

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]
  (f : I → E →ᵇ ℂ) (k : I → E → ℂ) (hk : ∀ i, Continuous (k i)) (hki : ∀ i, Integrable (k i))

def positionSymbol (p : E) : E →ᵇ ℂ :=
  ∑ i, (𝓕 (k i) p) • f i

theorem positionSymbol_apply (p x : E) : positionSymbol f k p x=finiteSymbol f k x p := by
  simp only [positionSymbol,finiteSymbol,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

def twistedFiniteQuantization (p : E) (a : ℝ) : L2 E →L[ℂ] L2 E :=
  finiteQuantization f (fun i => twistKernel (k i) p)
    (fun i => continuous_twistKernel (k i) (hk i) p) (fun i => integrable_twistKernel (k i) (hk i) (hki i) p) a

theorem finiteQuantization_modulation (p : E) (a : ℝ) (ha : a ≠ 0) (u : L2 E) :
    finiteQuantization f k hk hki a (modulate (a⁻¹ • p) u) =
      modulate (a⁻¹ • p) (twistedFiniteQuantization f k hk hki p a u) := by
  rw [finiteQuantization,twistedFiniteQuantization,finiteQuantization,sum_apply,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,convolution_modulation _ _ _ p a ha u]
  let v := convolutionOp (twistKernel (k i) p) (continuous_twistKernel (k i) (hk i) p)
    (integrable_twistKernel (k i) (hk i) (hki i) p) a u
  change mulOp (f i) (mulOp (shiftSymbol (a⁻¹ • p)) v) =
    mulOp (shiftSymbol (a⁻¹ • p)) (mulOp (f i) v)
  exact congrArg (fun T : L2 E →L[ℂ] L2 E => T v) (mulOp_commute (f i) (shiftSymbol (a⁻¹ • p))).eq

theorem twistedFiniteQuantization_strong (p : E) (u : L2 E) :
    Tendsto (fun a : ℝ => twistedFiniteQuantization f k hk hki p a u) (𝓝 0)
      (𝓝 (mulOp (positionSymbol f k p) u)) := by
  have h (i : I) := convolution_modulation_strong (k i) (hk i) (hki i) p u
  have h' (i : I) := ((mulOp (f i)).continuous.tendsto _).comp (h i)
  have he (a : ℝ) : twistedFiniteQuantization f k hk hki p a u =
      ∑ i, mulOp (f i) (convolutionOp (twistKernel (k i) p) (continuous_twistKernel (k i) (hk i) p)
        (integrable_twistKernel (k i) (hk i) (hki i) p) a u) := by
    rw [twistedFiniteQuantization,finiteQuantization,sum_apply]
    rfl
  have ht : (∑ i, mulOp (f i) (𝓕 (k i) p • u))=mulOp (positionSymbol f k p) u := by
    rw [positionSymbol]
    change _ = mulOpCLM (∑ i, (𝓕 (k i) p) • f i) u
    rw [map_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change mulOp (f i) (𝓕 (k i) p • u)=mulOp (𝓕 (k i) p • f i) u
    rw [map_smul,mulOp_smul,smul_apply]
  simp_rw [he,← ht]
  exact tendsto_finsetSum Finset.univ (fun i _ => h' i)

theorem finiteQuantization_lower (x p : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[{0}ᶜ] 0, ‖finiteSymbol f k x p‖-ε ≤ ‖finiteQuantization f k hk hki a‖ := by
  by_cases ht : ‖finiteSymbol f k x p‖ ≤ ε
  · exact Eventually.of_forall fun _ => (sub_nonpos.mpr ht).trans (norm_nonneg _)
  · let F := mulOp (positionSymbol f k p)
    let c := ‖finiteSymbol f k x p‖-ε/2
    have hc : 0 ≤ c := by dsimp [c]; linarith
    have hnorm : c < ‖F‖ := by
      have H := mulOp_norm_ge_apply (positionSymbol f k p) x
      rw [positionSymbol_apply] at H
      exact (show c < ‖finiteSymbol f k x p‖ from by dsimp [c]; linarith).trans_le H
    have he : ∃ u : L2 E, ‖u‖=1 ∧ c<‖F u‖ := by
      by_contra! hn
      exact (not_le_of_gt hnorm) (ContinuousLinearMap.opNorm_le_of_unit_norm hc hn)
    obtain ⟨u,hu,hu'⟩ := he
    have hlim : Tendsto (fun a => ‖twistedFiniteQuantization f k hk hki p a u‖)
        (𝓝[{0}ᶜ] 0) (𝓝 ‖F u‖) :=
      ((twistedFiniteQuantization_strong f k hk hki p u).norm).mono_left nhdsWithin_le_nhds
    have hnear := hlim.eventually (lt_mem_nhds hu')
    filter_upwards [hnear,self_mem_nhdsWithin] with a ha haz
    have hane : a ≠ 0 := haz
    have hmod := finiteQuantization_modulation f k hk hki p a hane u
    have hbound := (finiteQuantization f k hk hki a).le_opNorm (modulate (a⁻¹ • p) u)
    rw [hmod,modulate_norm,modulate_norm,hu,mul_one] at hbound
    exact (show ‖finiteSymbol f k x p‖-ε<c from by dsimp [c]; linarith).le.trans (ha.le.trans hbound)

end Bost.Amenable.HigsonKasparov.Deformation
