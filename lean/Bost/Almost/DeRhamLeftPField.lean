module

public import Bost.Almost.DeRhamLeftJContinuity
public import Bost.Almost.DeRhamDualCore

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

def thetaLeftPScalar (a : ℝ) (ω : testFormSubmodule (V := V)) : ℂ :=
  ∫ x, Lam.bil V (C.frmT ω.val x) (thetaRaw a (C.frmT (constForm 1)) x) ∂C.vol

private theorem continuous_thetaScalar_pairing_aux {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (μ : Measure V) [IsLocallyFiniteMeasure μ] (a : Z → ℝ) (ha : Continuous a)
    (f g : V → Lam V) (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g) :
    Continuous (fun z => ∫ x, Lam.bil V (f x) (thetaRaw (a z) g x) ∂μ) := by
  let h (u : ℝ × V) := Lam.bil V (f u.2) (thetaRaw u.1 g u.2)
  have hθ : Continuous (fun u : ℝ × V => ((Real.exp (-(u.1 * rhoP u.2)) : ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_fst.mul (th_continuous_rhoP.comp continuous_snd)).neg))
  have hh : Continuous h := (Lam.continuous_bil V).comp ((hf.comp continuous_snd).prodMk (hθ.smul (hg.comp continuous_snd)))
  let K := tsupport f
  have hK : IsCompact K := hc
  obtain ⟨M,hM⟩ := ((isCompact_range ha).prod hK).exists_bound_of_continuousOn hh.continuousOn
  have hμ : μ K < ∞ := hK.measure_lt_top
  have hC : ContinuousOn (fun z : ℝ => ∫ x, Lam.bil V (f x) (thetaRaw z g x) ∂μ) (Set.range a) := by
    apply continuousOn_of_dominated (bound := K.indicator (fun _ => |M|))
    · intro z _
      exact (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro z hz
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact (hM (z,x) ⟨hz,hx⟩).trans (le_abs_self _)
      · rw [indicator_of_notMem hx]
        have hf0 : f x = 0 := by
          by_contra hne
          exact hx (subset_tsupport _ hne)
        change ‖Lam.bil V (f x) (thetaRaw z g x)‖ ≤ 0
        rw [hf0,Lam.bil_comm]
        change ‖Lam.bilLinear (thetaRaw z g x) 0‖ ≤ 0
        rw [map_zero,norm_zero]
    · exact (integrable_indicator_iff hK.isClosed.measurableSet).2 (integrableOn_const hμ.ne)
    · apply Eventually.of_forall
      intro x
      exact (hh.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact hC.comp_continuous ha (fun z => mem_range_self z)

theorem continuous_thetaLeftPScalar {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (a : Z → ℝ) (ha : Continuous a) (ω : testFormSubmodule (V := V)) :
    Continuous (fun z => C.thetaLeftPScalar (a z) ω) :=
  continuous_thetaScalar_pairing_aux C.vol a ha (C.frmT ω.val) (C.frmT (constForm 1))
    (C.pt_isTest_continuous ω.val ω.property) (C.pt_isTest_hasCompactSupport ω.val ω.property)
    (C.pt_continuous_frmT _ (fun k => (GraphCutoff.smooth_constForm 1 k).continuous))

variable {t a : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem deRhamThetaOne_raw (h : C.regionA t a p) :
    ((C.deRhamThetaOne a h : C.Amb) : V → Lam V) =ᵐ[C.vol] thetaRaw a (C.frmT (constForm 1)) := by
  rw [deRhamThetaOne,C.thetaFormOp_amb]
  apply (C.th_coe_thetaAmb a C.oneAmb).trans
  have hg : Continuous (C.frmT (constForm (1:ℂ))) := C.pt_continuous_frmT _ (fun k => (GraphCutoff.smooth_constForm 1 k).continuous)
  filter_upwards [C.pt_coe_ambOf hg.aestronglyMeasurable] with x hx
  unfold thetaRaw
  exact congrArg (_ • ·) hx

theorem thetaLeftPScalar_eq (h : C.regionA t a p) (ω : testFormSubmodule (V := V)) :
    C.formBilinear (s := t) (p := p) (q := q) (C.testFormAmbientEmb (-t) q ω) (C.deRhamThetaOne a h) =
      C.thetaLeftPScalar a ω := by
  rw [C.formBilinear_apply,C.testFormAmbientEmb_apply]
  apply integral_congr_ae
  filter_upwards [C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable,C.deRhamThetaOne_raw h] with x h₁ h₂
  exact congrArg₂ (Lam.bil V) h₁ h₂

end Bost.Lafforgue.Chart
