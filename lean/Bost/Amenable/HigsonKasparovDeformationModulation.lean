module

public import Bost.Amenable.HigsonKasparovDeformationFourierSymbol

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def modulate (p : E) : L2 E →L[ℂ] L2 E := mulOp (shiftSymbol p)

theorem modulate_norm (p : E) (u : L2 E) : ‖modulate p u‖=‖u‖ := by
  have hn : ∀ᵐ x ∂(volume : Measure E), ‖modulate p u x‖=‖u x‖ := by
    filter_upwards [mulOp_ae (shiftSymbol p) u] with x h
    change ‖mulOp (shiftSymbol p) u x‖=‖u x‖
    rw [h,shiftSymbol_apply,norm_mul,shiftCharacter_norm,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun x h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun x h => h.ge))

theorem shift_modulate (a p : E) (u : L2 E) :
    shiftOp a (modulate p u) = modulate p (shiftCharacter p a • shiftOp a u) := by
  have h₀ : ∀ᵐ x ∂(volume : Measure E), modulate p u x=shiftSymbol p x*u x := mulOp_ae _ _
  have h₁ := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h₀
  apply Lp.ext
  filter_upwards [shiftOp_ae a (modulate p u),h₁,shiftOp_ae a u,
    mulOp_ae (shiftSymbol p) (shiftCharacter p a • shiftOp a u),
    Lp.coeFn_smul (shiftCharacter p a) (shiftOp a u)] with x h₂ h₃ h₄ h₅ h₆
  change shiftOp a (modulate p u) x = mulOp (shiftSymbol p) (shiftCharacter p a • shiftOp a u) x
  rw [h₂,h₃,h₅,h₆,Pi.smul_apply,h₄,shiftSymbol_apply,shiftSymbol_apply,shiftCharacter_add,smul_eq_mul,mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shiftCharacter_scaled (a : ℝ) (ha : a ≠ 0) (p v : E) :
    shiftCharacter (a⁻¹ • p) (-a • v) = shiftCharacter (-v) p := by
  rw [shiftCharacter,shiftCharacter,inner_smul_left,inner_smul_right,inner_neg_right,real_inner_comm p v]
  simp only [RCLike.conj_to_real]
  have he : (-a)*(a⁻¹*⟪p,v⟫_ℝ) = -⟪p,v⟫_ℝ := by
    rw [← mul_assoc,neg_mul,mul_inv_cancel₀ ha,neg_one_mul]
  rw [he]

variable (k : E → ℂ) (hk : Continuous k) (hki : Integrable k)

def twistKernel (p v : E) : ℂ := k v*shiftCharacter (-v) p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hk in
theorem continuous_twistKernel (p : E) : Continuous (twistKernel k p) :=
  hk.mul (continuous_shiftCharacter_uncurry.comp (continuous_id.neg.prodMk continuous_const))

include hk hki in
theorem integrable_twistKernel (p : E) : Integrable (twistKernel k p) := by
  apply hki.mono
  · exact (continuous_twistKernel k hk p).aestronglyMeasurable
  · exact .of_forall fun v => by
      change ‖k v*shiftCharacter (-v) p‖ ≤ ‖k v‖
      rw [norm_mul,shiftCharacter_norm,mul_one]

theorem integral_twistKernel (p : E) : ∫ v, twistKernel k p v = 𝓕 k p := by
  have h := convolutionSymbol_fourier k 1 p
  simpa only [convolutionSymbolValue,neg_one_smul,one_smul,twistKernel] using h

theorem convolution_modulation (p : E) (a : ℝ) (ha : a ≠ 0) (u : L2 E) :
    convolutionOp k hk hki a (modulate (a⁻¹ • p) u) =
      modulate (a⁻¹ • p) (convolutionOp (twistKernel k p) (continuous_twistKernel k hk p)
        (integrable_twistKernel k hk hki p) a u) := by
  rw [convolutionOp_apply,convolutionOp_apply,← (modulate (a⁻¹ • p)).integral_comp_comm
    (integrable_convolutionIntegrand (twistKernel k p) (continuous_twistKernel k hk p)
      (integrable_twistKernel k hk hki p) a u)]
  apply integral_congr_ae
  exact .of_forall fun v => by
    change k v • shiftOp (-a • v) (modulate (a⁻¹ • p) u) =
      modulate (a⁻¹ • p) (twistKernel k p v • shiftOp (-a • v) u)
    rw [shift_modulate,shiftCharacter_scaled a ha,← map_smul,smul_smul,twistKernel]

theorem shiftOp_zero (u : L2 E) : shiftOp 0 u=u := by
  apply Lp.ext
  filter_upwards [shiftOp_ae 0 u] with x h
  simpa only [add_zero] using h

include hk hki in
theorem continuous_convolutionValue (u : L2 E) : Continuous (fun a : ℝ => convolutionValue k a u) := by
  apply continuous_of_dominated (bound:=fun v => ‖k v‖*‖u‖)
  · intro a
    exact (integrable_convolutionIntegrand k hk hki a u).aestronglyMeasurable
  · intro a
    exact .of_forall fun v => by
      change ‖k v • shiftOp (-a • v) u‖ ≤ _
      rw [norm_smul,show ‖shiftOp (-a • v) u‖=‖u‖ from (shift (-a • v)).norm_map u]
  · exact hki.norm.mul_const _
  · exact .of_forall fun v => by
      change Continuous (fun a : ℝ => k v • shiftOp (-a • v) u)
      have hs : Continuous (fun a : ℝ => -a • v) := continuous_id.neg.smul continuous_const
      exact (continuous_const : Continuous fun _ : ℝ => k v).smul ((continuous_shiftOp u).comp hs)

theorem convolutionValue_zero (u : L2 E) :
    convolutionValue k 0 u=(∫ v, k v) • u := by
  rw [convolutionValue]
  have he (v : E) : convolutionIntegrand k 0 u v = k v • u := by
    rw [convolutionIntegrand,neg_zero,zero_smul,shiftOp_zero]
  simp only [he,integral_smul_const]

theorem convolution_modulation_strong (p : E) (u : L2 E) :
    Tendsto (fun a : ℝ => convolutionOp (twistKernel k p) (continuous_twistKernel k hk p)
      (integrable_twistKernel k hk hki p) a u) (𝓝 0) (𝓝 (𝓕 k p • u)) := by
  have h := (continuous_convolutionValue (twistKernel k p) (continuous_twistKernel k hk p)
    (integrable_twistKernel k hk hki p) u).tendsto 0
  rw [convolutionValue_zero,integral_twistKernel] at h
  exact h

end Bost.Amenable.HigsonKasparov.Deformation
