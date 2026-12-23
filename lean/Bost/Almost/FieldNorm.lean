module

public import Bost.Lafforgue.Poincare.Action
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

def testMoment (f : V → Lam V) (a : ℝ × Ioi (0 : ℝ)) :=
  ∫ x, ‖wt a.1 x • f x‖ ^ a.2.val ∂C.vol

theorem continuous_testMoment {f : V → Lam V} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (C.testMoment f) := by
  let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  let F (a : ℝ × Ioi (0 : ℝ)) (x : V) : ℝ := ‖wt a.1 x • f x‖ ^ a.2.val
  have hF : Continuous (Function.uncurry F) := by
    apply Continuous.rpow
    · change Continuous fun z : (ℝ × Ioi (0 : ℝ)) × V => ‖wt z.1.1 z.2 • f z.2‖
      unfold wt
      fun_prop
    · exact continuous_subtype_val.comp (continuous_fst.snd)
    · exact fun z => Or.inr z.1.2.property
  have hs : ∀ a x, x ∉ tsupport f → F a x = 0 := fun a x hx => by
    unfold F
    have hfx : f x = 0 := by
      by_contra h
      exact hx (subset_tsupport f h)
    rw [hfx, smul_zero, norm_zero, Real.zero_rpow (ne_of_gt a.2.property)]
  have he (a : ℝ × Ioi (0 : ℝ)) : C.testMoment f a = ∫ x in tsupport f, F a x ∂C.vol :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hs a)).symm
  exact (continuous_parametric_integral_of_continuous hF hc).congr (fun a => (he a).symm)

theorem testMoment_nonneg (f : V → Lam V) (a : ℝ × Ioi (0 : ℝ)) : 0 ≤ C.testMoment f a :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

def testWeightedNorm (f : V → Lam V) (a : ℝ × Ioi (0 : ℝ)) : ℝ :=
  (eLpNorm (fun x => wt a.1 x • f x) (ENNReal.ofReal a.2.val) C.vol).toReal

theorem testWeightedNorm_eq {f : V → Lam V} (hf : Continuous f) (a : ℝ × Ioi (0 : ℝ)) :
    C.testWeightedNorm f a = C.testMoment f a ^ a.2.val⁻¹ := by
  unfold testWeightedNorm
  rw [MeasureTheory.toReal_eLpNorm]
  have H := lpNorm_eq_integral_norm_rpow_toReal (f := fun x => wt a.1 x • f x)
    (μ := C.vol)
    (p := ENNReal.ofReal a.2.val) (ENNReal.ofReal_ne_zero_iff.2 a.2.property)
    ENNReal.ofReal_ne_top ((pt_continuous_wt a.1).smul hf).aestronglyMeasurable
  exact H.trans (by rw [ENNReal.toReal_ofReal a.2.property.le]; rfl)

theorem continuous_testWeightedNorm {f : V → Lam V} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (C.testWeightedNorm f) := by
  have h : Continuous fun a : ℝ × Ioi (0 : ℝ) => C.testMoment f a ^ a.2.val⁻¹ :=
    (C.continuous_testMoment hf hc).rpow
      ((continuous_subtype_val.comp continuous_snd).inv₀ (fun a => ne_of_gt a.2.property))
      (fun a => Or.inr (inv_pos.mpr a.2.property))
  exact h.congr (fun a => (C.testWeightedNorm_eq hf a).symm)

theorem continuous_paired_test_norm (ω η : TForm V) (hω : ω.IsTest) (hη : η.IsTest) :
    Continuous fun a : ℝ × Ioi (0 : ℝ) =>
      max (C.testWeightedNorm (C.frmT ω) a) (C.testWeightedNorm (C.frmT η) a) :=
  (C.continuous_testWeightedNorm (C.pt_isTest_continuous ω hω)
    (C.pt_isTest_hasCompactSupport ω hω)).max
    (C.continuous_testWeightedNorm (C.pt_isTest_continuous η hη)
    (C.pt_isTest_hasCompactSupport η hη))

end Bost.Lafforgue.Chart
