module

public import Bost.Amenable.HigsonKasparovDeformationTranslation
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem shift_mul_commutator_bound (f : E →ᵇ ℂ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (a : E) (u : L2 E) :
    ‖shiftOp a (mulOp f u)-mulOp f (shiftOp a u)‖ ≤ (L*‖a‖)*‖u‖ := by
  have hc := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (mulOp_ae f u)
  have h : ‖shiftOp a (mulOp f u)-mulOp f (shiftOp a u)‖ ≤ (L*‖a‖)*‖shiftOp a u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [shiftOp_ae a (mulOp f u),shiftOp_ae a u,mulOp_ae f (shiftOp a u),
      Lp.coeFn_sub (shiftOp a (mulOp f u)) (mulOp f (shiftOp a u)),hc] with x h₁ h₂ h₃ h₄ h₅
    rw [h₄,Pi.sub_apply,h₁,h₃,h₅,h₂,← sub_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hn := hf.dist_le_mul (x+a) x
    rwa [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hn
  exact h.trans_eq (congrArg (fun r : ℝ => (L*‖a‖)*r) ((shift a).norm_map u))

variable (k : E → ℂ) (hk : Continuous k) (hki : Integrable k) (a : ℝ)

def convolutionIntegrand (u : L2 E) (v : E) : L2 E := k v • shiftOp (-a • v) u

include hk hki in
theorem integrable_convolutionIntegrand (u : L2 E) : Integrable (convolutionIntegrand k a u) := by
  apply (hki.norm.mul_const ‖u‖).mono
  · exact (hk.smul ((continuous_shiftOp u).comp (continuous_const.smul continuous_id))).aestronglyMeasurable
  · exact .of_forall fun v => by
      change ‖k v • shiftOp (-a • v) u‖ ≤ ‖‖k v‖*‖u‖‖
      rw [norm_smul,show ‖shiftOp (-a • v) u‖=‖u‖ from (shift (-a • v)).norm_map u,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

def convolutionValue (u : L2 E) : L2 E := ∫ v, convolutionIntegrand k a u v

def convolutionLinear : L2 E →ₗ[ℂ] L2 E where
  toFun := convolutionValue k a
  map_add' u w := by
    change (∫ v, convolutionIntegrand k a (u+w) v) =
      (∫ v, convolutionIntegrand k a u v)+(∫ v, convolutionIntegrand k a w v)
    have he (v : E) : convolutionIntegrand k a (u+w) v =
      convolutionIntegrand k a u v+convolutionIntegrand k a w v := by
      unfold convolutionIntegrand
      rw [map_add,smul_add]
    simp only [he,integral_add (integrable_convolutionIntegrand k hk hki a u)
      (integrable_convolutionIntegrand k hk hki a w)]
  map_smul' c u := by
    change (∫ v, convolutionIntegrand k a (c • u) v) = c • (∫ v, convolutionIntegrand k a u v)
    have he (v : E) : convolutionIntegrand k a (c • u) v = c • convolutionIntegrand k a u v := by
      unfold convolutionIntegrand
      rw [map_smul,smul_comm (k v) c]
    simp only [he,integral_smul]

theorem norm_convolutionValue (u : L2 E) : ‖convolutionValue k a u‖ ≤ (∫ v, ‖k v‖)*‖u‖ := by
  unfold convolutionValue
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have h (v : E) : ‖convolutionIntegrand k a u v‖ = ‖k v‖*‖u‖ := by
    rw [convolutionIntegrand,norm_smul]
    exact congrArg (fun r : ℝ => ‖k v‖*r) ((shift (-a • v)).norm_map u)
  simp only [h,integral_mul_const]

def convolutionOp : L2 E →L[ℂ] L2 E :=
  (convolutionLinear k hk hki a).mkContinuous (∫ v, ‖k v‖) (norm_convolutionValue k a)

theorem convolutionOp_apply (u : L2 E) :
    convolutionOp k hk hki a u = ∫ v, convolutionIntegrand k a u v := rfl

theorem norm_convolutionOp : ‖convolutionOp k hk hki a‖ ≤ ∫ v, ‖k v‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

theorem convolution_commutator_bound (f : E →ᵇ ℂ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (hMoment : Integrable (fun v => ‖k v‖*‖v‖)) :
    ‖convolutionOp k hk hki a * mulOp f-mulOp f * convolutionOp k hk hki a‖ ≤
      (L*|a|)*(∫ v, ‖k v‖*‖v‖) := by
  let C : ℝ := (L*|a|)*(∫ v, ‖k v‖*‖v‖)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg L.coe_nonneg (abs_nonneg _)) (integral_nonneg fun v => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hi := integrable_convolutionIntegrand k hk hki a (mulOp f u)
  have hj := (mulOp f).integrable_comp (integrable_convolutionIntegrand k hk hki a u)
  rw [sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,convolutionOp_apply,convolutionOp_apply,
    ← (mulOp f).integral_comp_comm (integrable_convolutionIntegrand k hk hki a u),← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hD : Integrable (fun v => ((L:ℝ)*|a| *‖u‖)*(‖k v‖*‖v‖)) := hMoment.const_mul _
  refine (integral_mono_ae (hi.sub hj).norm hD (.of_forall fun v => ?_)).trans_eq ?_
  · change ‖convolutionIntegrand k a (mulOp f u) v-mulOp f (convolutionIntegrand k a u v)‖ ≤ _
    rw [convolutionIntegrand,convolutionIntegrand,map_smul,← smul_sub,norm_smul]
    refine (mul_le_mul_of_nonneg_left (shift_mul_commutator_bound f L hf (-a • v) u) (norm_nonneg _)).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    ring
  · rw [integral_const_mul]
    dsimp [C]
    ring

end Bost.Amenable.HigsonKasparov.Deformation
