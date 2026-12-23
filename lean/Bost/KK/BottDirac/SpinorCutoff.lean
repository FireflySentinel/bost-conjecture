module

public import Bost.KK.BottDirac.RealCutoff
public import Bost.KK.BottDirac.Spinor

@[expose] public section
noncomputable section
open scoped Topology InnerProductSpace
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottClifford

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

theorem spin_norm_le_sum (x : HS 𝕜) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Spin => EucL2 𝕜) x
  have h2 : ‖x‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := h.le.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _) two_ne_zero).mp h2

theorem tensorMat_norm (A : Bost.KK.BottClifford.Mat 𝕜) (T : Op 𝕜) : ‖tensorMat 𝕜 A T‖ ≤ (∑ i, ∑ j, ‖A i j‖)*‖T‖ := by
  apply opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  intro x
  calc
    ‖tensorMat 𝕜 A T x‖ ≤ ∑ i, ‖tensorMat 𝕜 A T x i‖ := spin_norm_le_sum 𝕜 _
    _ ≤ ∑ i, ∑ j, ‖A i j‖*(‖T‖*‖x‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [tensorMat_apply]
      apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by simp_rw [← Finset.sum_mul]; ring

def tensorMatCLM (A : Bost.KK.BottClifford.Mat 𝕜) : Op 𝕜 →L[𝕜] SOp 𝕜 :=
  (show Op 𝕜 →ₗ[𝕜] SOp 𝕜 from
    { toFun := tensorMat 𝕜 A
      map_add' T S := by ext1 x; apply PiLp.ext; intro i; simp [tensorMat_apply,smul_add,Finset.sum_add_distrib]
      map_smul' a T := by ext1 x; apply PiLp.ext; intro i; simp [tensorMat_apply,smul_smul,Finset.smul_sum,mul_comm] }).mkContinuous _ (tensorMat_norm 𝕜 A)

def spinRFamily (t : ℝ) : SOp 𝕜 := R 𝕜 (lam t) (lam_pos t)

theorem continuous_spinRFamily : Continuous (spinRFamily 𝕜) := by
  change Continuous (fun t => ∑ j, tensorMatCLM 𝕜 (D 𝕜 j) (realRFamily 𝕜 j t))
  exact continuous_finsetSum _ fun j _ => (tensorMatCLM 𝕜 _).continuous.comp (continuous_realRFamily 𝕜 j)

theorem spinRFamily_norm (t : ℝ) : ‖spinRFamily 𝕜 t‖ ≤ (∑ j, ∑ i, ∑ k, ‖D 𝕜 j i k‖)*(lam t)⁻¹ := by
  unfold spinRFamily R
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply (tensorMat_norm 𝕜 _ _).trans
  exact mul_le_mul_of_nonneg_left ((realLift_norm 𝕜 _ _).trans (by simpa [one_div] using rOp_norm (lam t) (lam_pos t) j)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem cutoff_spin_eq (b : ℝ) : BottResolvent.cutoff (spinRFamily 𝕜) b =
    ∑ j, tensorMat 𝕜 (D 𝕜 j) (BottResolvent.cutoff (realRFamily 𝕜 j) b) := by
  unfold BottResolvent.cutoff
  have hS : NormedSpace.restrictScalars ℝ 𝕜 (SOp 𝕜) = (inferInstanceAs (NormedSpace ℝ (SOp 𝕜))) := NormedSpace.restrictScalars_eq ℝ 𝕜
  have hO : NormedSpace.restrictScalars ℝ 𝕜 (Op 𝕜) = (inferInstanceAs (NormedSpace ℝ (Op 𝕜))) := NormedSpace.restrictScalars_eq ℝ 𝕜
  change ((2/Real.pi : ℝ):𝕜) • @intervalIntegral (SOp 𝕜) _ (NormedSpace.restrictScalars ℝ 𝕜 _) (spinRFamily 𝕜) 0 b volume = ∑ j,tensorMat 𝕜 (D 𝕜 j) (((2/Real.pi : ℝ):𝕜) • @intervalIntegral (Op 𝕜) _ (NormedSpace.restrictScalars ℝ 𝕜 _) (realRFamily 𝕜 j) 0 b volume)
  rw [hS,hO]
  change ((2/Real.pi : ℝ):𝕜) • (∫ t in 0..b, ∑ j, tensorMatCLM 𝕜 (D 𝕜 j) (realRFamily 𝕜 j t)) = _
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun j t => tensorMatCLM 𝕜 (D 𝕜 j) (realRFamily 𝕜 j t)) (μ := volume) (fun j _ => ((tensorMatCLM 𝕜 _).continuous.comp (continuous_realRFamily 𝕜 j)).intervalIntegrable 0 b),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = tensorMatCLM 𝕜 (D 𝕜 j) _
  rw [map_smul,← (tensorMatCLM 𝕜 _).intervalIntegral_comp_comm ((continuous_realRFamily 𝕜 j).intervalIntegrable (μ:=volume) 0 b)]

theorem cutoff_spin_apply (b : ℝ) (x : HS 𝕜) (i : Spin) :
    BottResolvent.cutoff (spinRFamily 𝕜) b x i = ∑ j, ∑ k, D 𝕜 j i k • BottResolvent.cutoff (realRFamily 𝕜 j) b (x k) := by
  rw [cutoff_spin_eq,sum_apply]
  change (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) i) (∑ j, tensorMat 𝕜 (D 𝕜 j) (BottResolvent.cutoff (realRFamily 𝕜 j) b) x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact tensorMat_apply _ _ _ _ _

theorem F_apply (x : HS 𝕜) (i : Spin) : F 𝕜 x i = ∑ j, ∑ k, D 𝕜 j i k • coord 𝕜 j (x k) := by
  unfold F
  rw [sum_apply]
  change (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) i) (∑ j, Fterm 𝕜 j x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact tensorMat_apply _ _ _ _ _

theorem cutoff_strong_spin (x : HS 𝕜) : Tendsto (fun b : ℝ => BottResolvent.cutoff (spinRFamily 𝕜) b x) atTop (𝓝 (F 𝕜 x)) := by
  have h : Tendsto (fun b : ℝ => fun i : Spin => BottResolvent.cutoff (spinRFamily 𝕜) b x i) atTop (𝓝 (fun i : Spin => F 𝕜 x i)) := by
    apply tendsto_pi_nhds.2
    intro i
    simp_rw [cutoff_spin_apply,F_apply]
    apply tendsto_finsetSum
    intro j _
    apply tendsto_finsetSum
    intro k _
    exact tendsto_const_nhds.smul (cutoff_strong_real 𝕜 j (x k))
  exact ((PiLp.continuous_toLp 2 (fun _ : Spin => EucL2 𝕜)).tendsto _).comp h

end Bost.KK.BottDirac
