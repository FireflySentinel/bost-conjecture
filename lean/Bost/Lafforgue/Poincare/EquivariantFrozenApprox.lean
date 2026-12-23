module

public import Bost.Lafforgue.Poincare.EquivariantFrozenRank
public import Bost.Lafforgue.Poincare.EquivariantLocalBound

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem AnticommutatorOn.sandwich_general {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Submodule ℂ (X × X)} {F G M N A B : X →L[ℂ] X} (hF : AnticommutatorOn D F G)
    (hM : CommutatorOn D M A) (hN : CommutatorOn D N B) :
    AnticommutatorOn D (M.comp (F.comp N)) (M.comp (G.comp N)+A.comp (F.comp N)-M.comp (F.comp B)) := by
  intro x hx
  have h := hM _ (hF _ (hN x hx))
  change (M (F (N x.1)),M (G (N x.1)-F (N x.2+B x.1))+A (F (N x.1))) ∈ D at h
  rw [map_add,map_sub,map_add] at h
  have he : (M (F (N x.1)),M (G (N x.1))-(M (F (N x.2))+M (F (B x.1)))+A (F (N x.1))) =
      ((M.comp (F.comp N)) x.1,(M.comp (G.comp N)+A.comp (F.comp N)-M.comp (F.comp B)) x.1-(M.comp (F.comp N)) x.2) := by
    apply Prod.ext
    · rfl
    simp only [comp_apply,add_apply,sub_apply]
    abel
  exact he ▸ h

theorem regularized_rank_graph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Submodule ℂ (X × X)} (P L U T : X →L[ℂ] X) (hL : ∀ x,(P x,L x) ∈ D)
    (hU : ∀ x ∈ D,P x.2 = U x.1) :
    AnticommutatorOn D (P.comp (T.comp P)) (L.comp (T.comp P)+P.comp (T.comp U)) := by
  intro x hx
  have he : (L.comp (T.comp P)+P.comp (T.comp U)) x.1-(P.comp (T.comp P)) x.2 = L (T (P x.1)) := by
    simp only [comp_apply,add_apply,hU x hx,add_sub_cancel_right]
  rw [he]
  exact hL _

theorem tendsto_comp_ops {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {l : Filter Z}
    {A B : Z → X →L[ℂ] X} {a b : X →L[ℂ] X}
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) : Tendsto (fun z => (A z).comp (B z)) l (𝓝 (a.comp b)) :=
  ((ContinuousLinearMap.compL ℂ X X X).continuous₂.tendsto (a,b)).comp (hA.prodMk_nhds hB)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def frozenRankOp {R : ℝ} (hR : 0 < R) (β : ℝ) (F : C.CompatibleOperator) : C.CompatibleOperator :=
  (C.thetaMaskOp hR β).comp (F.comp (C.thetaMaskOp hR (-β)))

noncomputable def frozenRankDefect {R : ℝ} (hR : 0 < R) (β : ℝ) (F G : C.CompatibleOperator) : C.CompatibleOperator :=
  (((C.thetaMaskOp hR β).comp (G.comp (C.thetaMaskOp hR (-β)))).add
    ((C.thetaMaskDefect hR β).comp (F.comp (C.thetaMaskOp hR (-β))))).sub
      ((C.thetaMaskOp hR β).comp (F.comp (C.thetaMaskDefect hR (-β))))

theorem frozenRank_graph {R : ℝ} (hR : 0 < R) (β : ℝ) (F G : C.CompatibleOperator) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (hF : AnticommutatorOn (C.Ehat s p) (F.op s p hz) (G.op s p hz)) :
    AnticommutatorOn (C.Ehat s p) ((C.frozenRankOp hR β F).op s p hz) ((C.frozenRankDefect hR β F G).op s p hz) :=
  hF.sandwich_general (C.thetaMask_graph hR β hz) (C.thetaMask_graph hR (-β) hz)

theorem frozenRankOp_continuousAt_zero {R : ℝ} (hR : 0 < R) (F : C.CompatibleOperator) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    Tendsto (fun β => (C.frozenRankOp hR β F).op s p hz) (𝓝 0) (𝓝 (F.op s p hz)) := by
  have hM := C.thetaMaskOp_tendsto_id hR hz
  have hN := hM.comp (by simpa using (continuous_neg.tendsto (0:ℝ)))
  have hF : Tendsto (fun _ : ℝ => F.op s p hz) (𝓝 0) (𝓝 (F.op s p hz)) := tendsto_const_nhds
  have he := tendsto_comp_ops hM (tendsto_comp_ops hF hN)
  simpa only [frozenRankOp,CompatibleOperator.comp,Function.comp_apply,id_comp,comp_id] using he

theorem frozenRankDefect_continuousAt_zero {R : ℝ} (hR : 0 < R) (F G : C.CompatibleOperator) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    Tendsto (fun β => (C.frozenRankDefect hR β F G).op s p hz) (𝓝 0) (𝓝 (G.op s p hz)) := by
  have hM := C.thetaMaskOp_tendsto_id hR hz
  have hN := hM.comp (by simpa using (continuous_neg.tendsto (0:ℝ)))
  have hA := C.thetaMaskDefect_tendsto_zero hR hz
  have hB := hA.comp (by simpa using (continuous_neg.tendsto (0:ℝ)))
  have hF : Tendsto (fun _ : ℝ => F.op s p hz) (𝓝 0) (𝓝 (F.op s p hz)) := tendsto_const_nhds
  have hG : Tendsto (fun _ : ℝ => G.op s p hz) (𝓝 0) (𝓝 (G.op s p hz)) := tendsto_const_nhds
  have he := ((tendsto_comp_ops hM (tendsto_comp_ops hG hN)).add (tendsto_comp_ops hA (tendsto_comp_ops hF hN))).sub
    (tendsto_comp_ops hM (tendsto_comp_ops hF hB))
  simpa only [frozenRankDefect,CompatibleOperator.comp,CompatibleOperator.add,CompatibleOperator.sub,Function.comp_apply,id_comp,comp_id,zero_comp,comp_zero,add_zero,sub_zero] using he

theorem frozenRankOp_zero {R : ℝ} (hR : 0 < R) (F : C.CompatibleOperator) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (C.frozenRankOp hR 0 F).op s p hz = F.op s p hz := by
  change ((C.thetaMaskOp hR 0).op s p hz).comp ((F.op s p hz).comp ((C.thetaMaskOp hR (-0)).op s p hz)) = _
  rw [neg_zero,C.thetaMaskOp_zero,comp_id,id_comp]

theorem frozenRankDefect_zero {R : ℝ} (hR : 0 < R) (F G : C.CompatibleOperator) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (C.frozenRankDefect hR 0 F G).op s p hz = G.op s p hz := by
  change ((C.thetaMaskOp hR 0).op s p hz).comp ((G.op s p hz).comp ((C.thetaMaskOp hR (-0)).op s p hz)) +
    ((C.thetaMaskDefect hR 0).op s p hz).comp ((F.op s p hz).comp ((C.thetaMaskOp hR (-0)).op s p hz))-
    ((C.thetaMaskOp hR 0).op s p hz).comp ((F.op s p hz).comp ((C.thetaMaskDefect hR (-0)).op s p hz)) = _
  simp only [neg_zero,C.thetaMaskOp_zero,C.thetaMaskDefect_zero,comp_id,id_comp,zero_comp,comp_zero,add_zero,sub_zero]

theorem frozenResidual_normAt_continuousAt {R : ℝ} (hR : 0 < R) (F : C.CompatibleOperator) {o : ℝ × ℝ} (ho : C.interpRegion o) (z : ℝ × Q) :
    ContinuousAt (fun w => ((C.compatibleWeightedResidual w.1 w.2).sub (C.frozenRankOp hR (z.1-w.1) F)).normAt C o) z := by
  let p := interpExponent o.2
  let : Fact (1 ≤ p) := ⟨(interpExponent_one_lt ho.1.1 ho.1.2).le⟩
  let hz := C.interpRegion_region ho
  have h : ∀ w : ℝ × Q, ((C.compatibleWeightedResidual w.1 w.2).sub (C.frozenRankOp hR (z.1-w.1) F)).normAt C o =
      ‖C.weightedResidualOp hz w.1 w.2-(C.frozenRankOp hR (z.1-w.1) F).op o.1 p hz‖ := by
    intro w
    exact ((C.compatibleWeightedResidual _ _).sub (C.frozenRankOp hR _ F)).normAt_eq C ho
  simp only [h]
  have hc : Tendsto (fun w : ℝ × Q => z.1-w.1) (𝓝 z) (𝓝 0) := by
    have h : Continuous (fun w : ℝ × Q => z.1-w.1) := continuous_const.sub continuous_fst
    simpa only [sub_self] using h.tendsto z
  have hF := (C.frozenRankOp_continuousAt_zero hR F hz).comp hc
  have hS := C.weightedResidual_continuousAt hz z
  simpa only [ContinuousAt,Function.comp_apply,sub_self,C.frozenRankOp_zero,p] using (hS.tendsto.sub hF).norm

theorem frozenDefect_normAt_continuousAt {R : ℝ} (hR : 0 < R) (F G : C.CompatibleOperator) {o : ℝ × ℝ} (ho : C.interpRegion o) (z : ℝ × Q) :
    ContinuousAt (fun w => ((C.compatibleWeightedDefect w.1 w.2).sub (C.frozenRankDefect hR (z.1-w.1) F G)).normAt C o) z := by
  let p := interpExponent o.2
  let : Fact (1 ≤ p) := ⟨(interpExponent_one_lt ho.1.1 ho.1.2).le⟩
  let hz := C.interpRegion_region ho
  have h : ∀ w : ℝ × Q, ((C.compatibleWeightedDefect w.1 w.2).sub (C.frozenRankDefect hR (z.1-w.1) F G)).normAt C o =
      ‖C.weightedResidualDefect hz w.1 w.2-(C.frozenRankDefect hR (z.1-w.1) F G).op o.1 p hz‖ := by
    intro w
    exact ((C.compatibleWeightedDefect _ _).sub (C.frozenRankDefect hR _ F G)).normAt_eq C ho
  simp only [h]
  have hc : Tendsto (fun w : ℝ × Q => z.1-w.1) (𝓝 z) (𝓝 0) := by
    have h : Continuous (fun w : ℝ × Q => z.1-w.1) := continuous_const.sub continuous_fst
    simpa only [sub_self] using h.tendsto z
  have hF := (C.frozenRankDefect_continuousAt_zero hR F G hz).comp hc
  have hS := C.weightedResidualDefect_continuousAt hz z
  simpa only [ContinuousAt,Function.comp_apply,sub_self,C.frozenRankDefect_zero,p] using (hS.tendsto.sub hF).norm

end Chart

end Bost.Lafforgue
