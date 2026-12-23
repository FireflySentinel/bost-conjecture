module

public import Bost.Almost.ThetaDerivative

@[expose] public section

noncomputable section
open ContinuousLinearMap MeasureTheory Set Topology
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def thetaFormOp (a : ℝ) (h : s = t-a) : C.wLp t p →L[ℂ] C.wLp s p :=
  (C.th_thetaL a p h).mkContinuous (Real.exp |a|) (fun f => C.th_norm_theta_le a h f _ rfl)

theorem thetaFormOp_amb (a : ℝ) (h : s = t-a) (f : C.wLp t p) : (C.thetaFormOp a h f : C.Amb) = C.thetaAmb a f := rfl

theorem thetaFormOp_inverse (a : ℝ) (h : s = t-a) (f : C.wLp t p) :
    C.thetaFormOp (-a) (by linarith : t = s- -a) (C.thetaFormOp a h f) = f := by
  apply Subtype.ext
  rw [C.thetaFormOp_amb,C.thetaFormOp_amb,C.thetaAmb_neg]

theorem thetaFormOp_raw (a : ℝ) (h : s = t-a) (f : C.wLp t p) {u : V → Lam V} (hu : AEStronglyMeasurable u C.vol)
    (hf : (f : C.Amb) = C.ambOf u) :
    (C.thetaFormOp a h f : C.Amb) = C.ambOf (thetaRaw a u) := by
  rw [C.thetaFormOp_amb,hf]
  unfold thetaAmb
  apply C.pt_ambOf_congr
  · exact C.th_aesm_thetaRaw a (C.ambOf u).aestronglyMeasurable
  · filter_upwards [C.pt_coe_ambOf hu] with x hx
    change ((Real.exp (-(a * rhoP x)):ℝ):ℂ) • C.ambOf u x = _
    rw [hx]
    rfl

end Bost.Lafforgue.Chart
