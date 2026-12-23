module

public import Bost.Lafforgue.Poincare.EquivariantGraphRegularizerSequence
public import Bost.Lafforgue.Poincare.EquivariantThetaGraph

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem Ehat_vertical_zero {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (v : ℂ × C.wLp s p) (hv : (0,v) ∈ C.Ehat s p) : v = 0 := by
  obtain ⟨P,W,φ,A,B,hP,hW,hφ,hφ1,hco,hG,hlim⟩ := C.exists_cutConv_regularizer_sequence hz
  have hstrong := C.hatLiftScalar_sequence_strong P hlim v
  have he (n : ℕ) : C.hatLiftScalar (P n) v = 0 := by
    obtain ⟨L,hL,hL'⟩ := C.cutConv_graph_regularizer_hasDeriv hz (R := (n:ℝ)+1) (by positivity)
      (φ n) (P n) (W n) (hco n) (hG n)
    exact (hL' (0,v) hv).trans (map_zero _)
  exact tendsto_nhds_unique hstrong (by simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ × C.wLp s p)) atTop (𝓝 0)))

theorem EhatA_vertical_zero {s α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA s α p)
    (v : ℂ × C.wLp s p) (hv : (0,v) ∈ C.EhatA s α p) : v = 0 := by
  have h := C.thetaInGraph (0,v) hv
  rw [map_zero] at h
  have he := C.Ehat_vertical_zero hz.2.2 _ h
  calc v = C.thetaOutOp s α p (C.thetaInOp s α p v) := (C.thetaOutIn s α p v).symm
    _ = 0 := by rw [he,map_zero]

end Bost.Lafforgue.Chart
