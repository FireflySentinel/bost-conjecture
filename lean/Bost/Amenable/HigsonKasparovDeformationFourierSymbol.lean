module

public import Bost.Amenable.HigsonKasparovDeformationConvolution
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal InnerProductSpace BoundedContinuousFunction FourierTransform

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (k : E → ℂ) (hk : Continuous k) (hki : Integrable k) (a : ℝ)

def convolutionSymbolValue (x : E) : ℂ := ∫ v, k v*shiftCharacter (-a • v) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_shiftCharacter_uncurry : Continuous (fun z : E × E => shiftCharacter z.1 z.2) := by
  unfold shiftCharacter
  fun_prop

include hk hki in
theorem continuous_convolutionSymbolValue : Continuous (convolutionSymbolValue k a) := by
  apply continuous_of_dominated (bound:=fun v => ‖k v‖)
  · intro x
    exact (hk.mul (continuous_shiftCharacter_uncurry.comp ((continuous_const.smul continuous_id).prodMk continuous_const))).aestronglyMeasurable
  · intro x
    exact .of_forall fun v => by rw [norm_mul,shiftCharacter_norm,mul_one]
  · exact hki.norm
  · exact .of_forall fun v => continuous_const.mul (continuous_shiftCharacter (-a • v))

theorem norm_convolutionSymbolValue (x : E) : ‖convolutionSymbolValue k a x‖ ≤ ∫ v, ‖k v‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  exact .of_forall fun v => by
    change ‖k v*shiftCharacter (-a • v) x‖ = ‖k v‖
    rw [norm_mul,shiftCharacter_norm,mul_one]

def convolutionSymbol : E →ᵇ ℂ := boundedOf (convolutionSymbolValue k a)
  (continuous_convolutionSymbolValue k hk hki a) _ (norm_convolutionSymbolValue k a)

theorem convolutionSymbol_apply (x : E) :
    convolutionSymbol k hk hki a x = convolutionSymbolValue k a x := rfl

theorem convolutionSymbol_fourier (x : E) : convolutionSymbolValue k a x = 𝓕 k (a • x) := by
  rw [convolutionSymbolValue,Real.fourier_eq']
  apply integral_congr_ae
  exact .of_forall fun v => by
    change k v*shiftCharacter (-a • v) x =
      Complex.exp ((↑(-2*Real.pi*⟪v,a • x⟫_ℝ):ℂ)*Complex.I) • k v
    rw [shiftCharacter,inner_smul_right,inner_smul_right,real_inner_comm x v,smul_eq_mul]
    have he : 2*Real.pi*(-a*⟪x,v⟫_ℝ) = -2*Real.pi*(a*⟪x,v⟫_ℝ) := by ring
    rw [he,mul_comm]

theorem convolution_fourier_integral (u : L2 E) :
    fourierEquiv (convolutionOp k hk hki a u) =
      ∫ v, k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u) := by
  rw [convolutionOp_apply]
  have h := fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (integrable_convolutionIntegrand k hk hki a u)
  change (∫ v, fourierEquiv (convolutionIntegrand k a u v)) =
    fourierEquiv (∫ v, convolutionIntegrand k a u v) at h
  rw [← h]
  apply integral_congr_ae
  exact .of_forall fun v => by
    change fourierEquiv (k v • shiftOp (-a • v) u) =
      k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u)
    rw [map_smul,← multiplier_shiftSymbol,multiplier,transfer_repr]

include hk hki in
theorem integrable_fourier_symbolIntegrand (u : L2 E) :
    Integrable (fun v => k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u)) := by
  have hi := fourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    (integrable_convolutionIntegrand k hk hki a u)
  have he (v : E) :
      fourierEquiv (convolutionIntegrand k a u v) = k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u) := by
    rw [convolutionIntegrand,map_smul,← multiplier_shiftSymbol,multiplier,transfer_repr]
  exact hi.congr (.of_forall he)

include hki in
theorem integrable_symbolPairing (u w : L2 E) :
    Integrable (fun z : E × E => (k z.1*shiftCharacter (-a • z.1) z.2)*(star (w z.2)*u z.2))
      ((volume : Measure E).prod volume) := by
  have hi : Integrable (fun x => star (w x)*u x) (volume : Measure E) := by
    have h := L2.integrable_inner (𝕜:=ℂ) w u
    exact h.congr (.of_forall fun x => by
      change ⟪w x,u x⟫_ℂ = star (w x)*u x
      rw [RCLike.inner_apply]
      change u x*star (w x) = star (w x)*u x
      rw [mul_comm])
  have hbase := hki.mul_prod hi
  have hp : Continuous (fun z : E × E => shiftCharacter (-a • z.1) z.2) :=
    continuous_shiftCharacter_uncurry.comp ((continuous_const.smul continuous_fst).prodMk continuous_snd)
  apply hbase.mono
  · have h := hbase.aestronglyMeasurable.mul hp.aestronglyMeasurable
    exact h.congr (.of_forall fun z => by
      change (k z.1*(star (w z.2)*u z.2))*shiftCharacter (-a • z.1) z.2 = _
      ring)
  · exact .of_forall fun z => by
      change ‖(k z.1*shiftCharacter (-a • z.1) z.2)*(star (w z.2)*u z.2)‖ ≤ ‖k z.1*(star (w z.2)*u z.2)‖
      rw [norm_mul,norm_mul (k z.1),shiftCharacter_norm,mul_one,norm_mul (k z.1)]

include hk hki in
theorem convolution_pairing_integral (u w : L2 E) :
    ⟪w, (∫ v, k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u))⟫_ℂ =
      ∫ v, ∫ x, (k v*shiftCharacter (-a • v) x)*(star (w x)*(fourierEquiv u) x) := by
  change (innerSL ℂ w) (∫ v, k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u)) = _
  rw [← (innerSL ℂ w).integral_comp_comm (integrable_fourier_symbolIntegrand k hk hki a u)]
  apply integral_congr_ae
  exact .of_forall fun v => by
    change (innerSL ℂ w) (k v • mulOp (shiftSymbol (-a • v)) (fourierEquiv u)) =
      ∫ x, (k v*shiftCharacter (-a • v) x)*(star (w x)*(fourierEquiv u) x)
    rw [innerSL_apply_apply,inner_smul_right,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [mulOp_ae (shiftSymbol (-a • v)) (fourierEquiv u)] with x h
    rw [RCLike.inner_apply,h,shiftSymbol_apply]
    change k v*(shiftCharacter (-a • v) x*(fourierEquiv u) x*star (w x)) = _
    ring

theorem multiplier_pairing_integral (u w : L2 E) :
    ⟪w,mulOp (convolutionSymbol k hk hki a) u⟫_ℂ =
      ∫ x, ∫ v, (k v*shiftCharacter (-a • v) x)*(star (w x)*u x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae (convolutionSymbol k hk hki a) u] with x h
  rw [RCLike.inner_apply,h,convolutionSymbol_apply,convolutionSymbolValue,integral_mul_const]
  change ((∫ v, k v*shiftCharacter (-a • v) x)*u x)*star (w x) = _
  ring

theorem convolutionOp_eq_multiplier :
    convolutionOp k hk hki a = multiplier (convolutionSymbol k hk hki a) := by
  apply ContinuousLinearMap.ext
  intro u
  apply fourierEquiv.injective
  rw [convolution_fourier_integral,multiplier,transfer_repr]
  apply ext_inner_left ℂ
  intro w
  rw [convolution_pairing_integral k hk hki a,multiplier_pairing_integral k hk hki a]
  exact integral_integral_swap (integrable_symbolPairing k hki a (fourierEquiv u) w)

end Bost.Amenable.HigsonKasparov.Deformation
