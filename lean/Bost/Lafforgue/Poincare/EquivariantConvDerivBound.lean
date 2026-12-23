module

public import Bost.Lafforgue.Poincare.EquivariantConvDerivative

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem smoothConv_d_ball_bound {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (φ : ContDiffBump (0:V)) (R : ℝ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : C.wLp s p) x, ‖x‖ ≤ R →
      ‖(smoothConv φ (C.unfrm (f : C.Amb))).d k x‖ ≤ D*‖f‖ := by
  cases k with
  | zero =>
    exact ⟨0,le_rfl,fun f x hx => by simp [TForm.d]⟩
  | succ k =>
    obtain ⟨A,hA,hAb⟩ := normalizedBump_conv_fderiv_bound (E := Alt V k) φ
    obtain ⟨B,hB,hBb⟩ := C.unfrm_integral_norm_bound hz k (R+φ.rOut)
    refine ⟨((k:ℝ)+1)*A*B,by positivity,fun f x hx => ?_⟩
    let u := C.unfrm (f : C.Amb) k
    have hf := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2
    have hu := C.locallyIntegrable_unfrm hf k
    have h := hAb u x R hu hx
    change ‖ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (smoothConv φ (C.unfrm (f : C.Amb)) k) x)‖ ≤ _
    calc _ ≤ ((k:ℝ)+1) * ‖fderiv ℝ (smoothConv φ (C.unfrm (f : C.Amb)) k) x‖ := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
      _ ≤ ((k:ℝ)+1)*(A*∫ y in Metric.closedBall (0:V) (R+φ.rOut), ‖C.unfrm (f : C.Amb) k y‖ ∂volume) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ ((k:ℝ)+1)*(A*(B*‖f‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBb f) hA) (by positivity)
      _ = _ := by ring

theorem frmT_smoothConv_d_ball_bound {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (φ : ContDiffBump (0:V)) (R : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : C.wLp s p) x, ‖x‖ ≤ R →
      ‖C.frmT (smoothConv φ (C.unfrm (f : C.Amb))).d x‖ ≤ D*‖f‖ := by
  choose A hA hAb using C.smoothConv_d_ball_bound hz φ R
  choose B hB hBb using fun k : ℕ => exists_toFib_bound (V := V) k
  refine ⟨∑ k : Fin (Module.finrank ℝ V+1), B k * A k,
    Finset.sum_nonneg fun k _ => mul_nonneg (hB k) (hA k),fun f x hx => ?_⟩
  calc _ ≤ ∑ k : Fin (Module.finrank ℝ V+1), ‖C.frm ((smoothConv φ (C.unfrm (f : C.Amb))).d k) x‖ :=
    sch_norm_piLp_le_sum _
    _ ≤ ∑ k : Fin (Module.finrank ℝ V+1), (B k*A k)*‖f‖ := by
      apply Finset.sum_le_sum
      intro k _
      let u := (smoothConv φ (C.unfrm (f : C.Amb))).d k x
      let L := ((C.frame x).symm : V →L[ℝ] V)
      change ‖toFib V k (u.compContinuousLinearMap L)‖ ≤ _
      calc _ ≤ B k * ‖u.compContinuousLinearMap L‖ := hBb k _
        _ ≤ B k*(‖u‖*‖L‖^(k:ℕ)) := by
          apply mul_le_mul_of_nonneg_left _ (hB k)
          simpa only [Fintype.card_fin] using ContinuousAlternatingMap.norm_compContinuousLinearMap_le u L
        _ ≤ B k*(‖u‖*1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (C.norm_frame_symm_le x)) (norm_nonneg _)) (hB k)
        _ ≤ (B k*A k)*‖f‖ := by rw [mul_one,mul_assoc]; exact mul_le_mul_of_nonneg_left (hAb k f x hx) (hB k)
    _ = _ := by rw [Finset.sum_mul]

end Chart

end Bost.Lafforgue
