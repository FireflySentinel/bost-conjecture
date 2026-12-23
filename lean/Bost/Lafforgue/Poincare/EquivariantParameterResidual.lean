module

public import Bost.Lafforgue.Poincare.EquivariantParameterWeight
public import Bost.Lafforgue.Poincare.EquivariantWeightedResidual
public import Bost.Lafforgue.Poincare.EquivariantContinuity
public import Bost.Almost.GraphAction

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem continuous_hatAct_eval {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : ℂ × C.wLp s p) : Continuous (fun g => C.hatAct s p g x) := by
  exact continuous_const.prodMk (C.continuous_chartAct s p hp x.2)

theorem hatResidualOp_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g₀ : Q) :
    ContinuousAt (C.hatResidualOp hz) g₀ := by
  let q : ℝ≥0∞ := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
  have hqt : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hz.1).ne
  let ℓ := (ContinuousLinearMap.fst ℂ ℂ (C.wLp s p)).comp (C.Jop s p)
  obtain ⟨y,hy⟩ := C.exists_hatDualRep (q := q) hz.1 hz.2.1 ℓ
  have hpair (g : Q) (x : ℂ × C.wLp s p) :
      (C.hatResidualOp hz g x).1 = C.hatPair (C.hatAct (-s) q g y) x-C.hatPair y x := by
    change ℓ (C.hatAct s p g⁻¹ x)-ℓ x = _
    rw [hy,hy,C.hatAct_pair]
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hact := (C.continuous_hatAct_eval hqt y).continuousAt (x := g₀)
  filter_upwards [Metric.tendsto_nhds.1 hact (ε/4) (by positivity),
    Metric.tendsto_nhds.1 (C.JresidualOp_continuousAt hz g₀) (ε/2) (half_pos hε)] with g hgA hgJ
  rw [dist_eq_norm] at hgA hgJ ⊢
  refine (opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt (half_lt_self hε)
  change max ‖(C.hatResidualOp hz g x).1-(C.hatResidualOp hz g₀ x).1‖
    ‖(C.hatResidualOp hz g x).2-(C.hatResidualOp hz g₀ x).2‖ ≤ _
  rw [hpair,hpair,C.hatResidual_snd,C.hatResidual_snd,sub_sub_sub_cancel_right,← C.hatPair_sub_left]
  apply max_le
  · refine (C.norm_hatPair_le _ _).trans ?_
    calc _ ≤ 2*(ε/4)*‖x‖ := by gcongr
      _ = _ := by ring
  · exact ((C.JresidualOp hz g-C.JresidualOp hz g₀).le_opNorm x.2).trans
      (mul_le_mul hgJ.le (le_max_right _ _) (norm_nonneg _) (half_pos hε).le)

theorem hatConjugateJ_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g₀ : Q) :
    ContinuousAt (C.hatConjugateJ hz) g₀ := by
  have he (g : Q) : C.hatConjugateJ hz g = C.hatResidualOp hz g+C.Jop s p := by
    unfold hatConjugateJ hatResidualOp
    rw [sub_add_cancel]
  exact ((C.hatResidualOp_continuousAt hz g₀).add continuousAt_const).congr (.of_forall fun g => (he g).symm)

theorem weightedResidual_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (z₀ : ℝ × Q) :
    ContinuousAt (fun z : ℝ × Q => C.weightedResidualOp hz z.1 z.2) z₀ := by
  have hM := C.hatWeightOp_continuousAt (s := s) (p := p) z₀
  have hMi : ContinuousAt (fun z : ℝ × Q => C.hatWeightOp (s := s) (p := p) (-z.1) z.2) z₀ :=
    (C.hatWeightOp_continuousAt (s := s) (p := p) (-z₀.1,z₀.2)).comp (f := fun z : ℝ × Q => (-z.1,z.2)) (x := z₀) (continuous_fst.neg.prodMk continuous_snd).continuousAt
  have hJ := (C.hatConjugateJ_continuousAt hz z₀.2).comp continuousAt_snd
  exact (hMi.clm_comp (hJ.clm_comp hM)).sub continuousAt_const

theorem weightedResidualDefect_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (z₀ : ℝ × Q) :
    ContinuousAt (fun z : ℝ × Q => C.weightedResidualDefect hz z.1 z.2) z₀ := by
  have hM := C.hatWeightOp_continuousAt (s := s) (p := p) z₀
  have hMi : ContinuousAt (fun z : ℝ × Q => C.hatWeightOp (s := s) (p := p) (-z.1) z.2) z₀ :=
    (C.hatWeightOp_continuousAt (s := s) (p := p) (-z₀.1,z₀.2)).comp (f := fun z : ℝ × Q => (-z.1,z.2)) (x := z₀) (continuous_fst.neg.prodMk continuous_snd).continuousAt
  have hD := C.hatWeightDefect_continuousAt hz z₀
  have hDi : ContinuousAt (fun z : ℝ × Q => C.hatWeightDefect hz (-z.1) z.2) z₀ :=
    (C.hatWeightDefect_continuousAt hz (-z₀.1,z₀.2)).comp (f := fun z : ℝ × Q => (-z.1,z.2)) (x := z₀) (continuous_fst.neg.prodMk continuous_snd).continuousAt
  have hJ := (C.hatConjugateJ_continuousAt hz z₀.2).comp continuousAt_snd
  exact (hDi.clm_comp (hJ.clm_comp hM)).sub (hMi.clm_comp (hJ.clm_comp hD))

end Chart

end Bost.Lafforgue
