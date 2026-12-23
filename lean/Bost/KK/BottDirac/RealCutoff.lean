module

public import Bost.KK.BottDirac.RealForm
public import Bost.KK.BottDirac.ResolventCutoff

@[expose] public section
noncomputable section
open scoped Topology
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type*) [RCLike 𝕜]

def realRFamily (j : Fin 8) (t : ℝ) : EucL2 𝕜 →L[𝕜] EucL2 𝕜 := rCoord 𝕜 (lam t) (lam_pos t) j

theorem continuous_realRFamily (j : Fin 8) : Continuous (realRFamily 𝕜 j) := by
  apply (restrictScalarsIsometry 𝕜 (EucL2 𝕜) (EucL2 𝕜) ℝ ℝ).isometry.isEmbedding.continuous_iff.2
  change Continuous (fun t => (back 𝕜).comp (((rFamily j t).restrictScalars ℝ).comp (front 𝕜)))
  have h : Continuous (fun t => (rFamily j t).restrictScalars ℝ) := (restrictScalarsIsometry ℂ H H ℝ ℝ).continuous.comp (continuous_rFamily j)
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

theorem realRFamily_value (j : Fin 8) (t : ℝ) (x : EucL2 𝕜) : realRFamily 𝕜 j t x = back 𝕜 (rFamily j t (front 𝕜 x)) := rfl

theorem cutoff_real_eq (j : Fin 8) (b : ℝ) (x : EucL2 𝕜) :
    BottResolvent.cutoff (realRFamily 𝕜 j) b x = back 𝕜 (BottResolvent.cutoff (rFamily j) b (front 𝕜 x)) := by
  rw [BottResolvent.cutoff_apply _ (continuous_realRFamily 𝕜 j),BottResolvent.cutoff_apply _ (continuous_rFamily j)]
  have hN : NormedSpace.restrictScalars ℝ 𝕜 (EucL2 𝕜) = (inferInstanceAs (NormedSpace ℝ (EucL2 𝕜))) := NormedSpace.restrictScalars_eq ℝ 𝕜
  have hC : NormedSpace.restrictScalars ℝ ℂ H = (inferInstanceAs (NormedSpace ℝ H)) := NormedSpace.restrictScalars_eq ℝ ℂ
  change ((2/Real.pi : ℝ):𝕜) • @intervalIntegral (EucL2 𝕜) _ (NormedSpace.restrictScalars ℝ 𝕜 _) (fun t => realRFamily 𝕜 j t x) 0 b volume = back 𝕜 (((2/Real.pi : ℝ):ℂ) • @intervalIntegral H _ (NormedSpace.restrictScalars ℝ ℂ _) (fun t => rFamily j t (front 𝕜 x)) 0 b volume)
  rw [hN,hC]
  have h1 : ((2/Real.pi:ℝ):𝕜) • (∫ t in 0..b, realRFamily 𝕜 j t x) = (2/Real.pi:ℝ) • (∫ t in 0..b, realRFamily 𝕜 j t x) := (RCLike.real_smul_eq_coe_smul _ _).symm
  have h2 : ((2/Real.pi:ℝ):ℂ) • (∫ t in 0..b, rFamily j t (front 𝕜 x)) = (2/Real.pi:ℝ) • (∫ t in 0..b, rFamily j t (front 𝕜 x)) := (RCLike.real_smul_eq_coe_smul _ _).symm
  rw [h1,h2,map_smul]
  congr 1
  simpa only [realRFamily_value] using (back 𝕜).intervalIntegral_comp_comm (((continuous_rFamily j).clm_apply continuous_const).intervalIntegrable (μ := volume) 0 b)

theorem cutoff_strong_real (j : Fin 8) (x : EucL2 𝕜) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (realRFamily 𝕜 j) b x) atTop (𝓝 (coord 𝕜 j x)) := by
  simpa [cutoff_real_eq,coord,realLift,Function.comp_def] using ((back 𝕜).continuous.tendsto _).comp (cutoff_strong_complex j (front 𝕜 x))

end Bost.KK.BottDirac
