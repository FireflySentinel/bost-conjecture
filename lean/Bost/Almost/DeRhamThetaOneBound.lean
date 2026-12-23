module

public import Bost.Almost.DeRhamRightJGraph
public import Bost.Almost.DeRhamWeightedSection

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

theorem oneAmb_weightedNorm_continuousAt (b : ℝ × Ioi (0:ℝ))
    (hb : C.region b.1 (ENNReal.ofReal b.2.val)) :
    ContinuousAt (C.testWeightedNorm (C.oneAmb : V → Lam V)) b := by
  apply C.continuousAt_testWeightedNorm_open C.oneAmb.aestronglyMeasurable (C.isOpen_thetaRawMomentRegion 0)
  · exact C.Jraw_test_moment_region 0 b (by simpa only [add_zero] using hb)
  · intro w hw _
    have h := C.thetaRawMomentRegion_region hw
    rw [add_zero] at h
    exact C.oneAmb_mem h

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t a p : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p)
    (hp1 : ∀ z, 1 < p z) [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

include ht ha hp hp1 in
theorem uniform_deRhamThetaOne_norm : ∃ M : ℝ, 0 ≤ M ∧
    ∀ z, ‖C.deRhamThetaOne (a z) (hz z)‖ ≤ M := by
  let b (z : Z) : ℝ × Ioi (0:ℝ) := (t z+a z,⟨p z,zero_lt_one.trans (hp1 z)⟩)
  have hb : Continuous b := (ht.add ha).prodMk (hp.subtype_mk _)
  let N (z : Z) := C.testWeightedNorm (C.oneAmb : V → Lam V) (b z)
  have hN : Continuous N := continuous_iff_continuousAt.mpr fun z =>
    (C.oneAmb_weightedNorm_continuousAt (b z) (hz z).2.2).comp (hb.continuousAt)
  have hC : Continuous (fun z => Real.exp |a z| *N z) := (Real.continuous_exp.comp ha.abs).mul hN
  obtain ⟨M,hM⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨|M|,abs_nonneg _,fun z => ?_⟩
  have h := C.th_norm_theta_le (p := ENNReal.ofReal (p z)) (a z) (by ring : t z=t z+a z-a z)
    (C.oneW (hz z).2.2) (C.deRhamThetaOne (a z) (hz z)) rfl
  have hnorm : ‖(C.oneW (hz z).2.2 : C.wLp (t z+a z) (ENNReal.ofReal (p z)))‖ = N z := by
    rw [C.norm_wLp]
    rfl
  rw [hnorm] at h
  have hle : Real.exp |a z| * N z ≤ ‖Real.exp |a z| * N z‖ := by
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  exact h.trans (hle.trans ((hM z (mem_univ z)).trans (le_abs_self _)))

end Bost.Lafforgue.Chart
