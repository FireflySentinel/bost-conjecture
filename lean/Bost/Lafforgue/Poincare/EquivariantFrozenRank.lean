module

public import Bost.Lafforgue.Poincare.EquivariantThetaMask
public import Bost.Lafforgue.Poincare.EquivariantFixedParameter
public import Bost.Lafforgue.Poincare.EquivariantCommonRank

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

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaTest_add (α β : ℝ) (a : ℂ × (V → Lam V)) : thetaTest α (thetaTest β a) = thetaTest (α+β) a := by
  apply Prod.ext
  · rfl
  funext x
  change (Real.exp (-(α*rhoP x)):ℂ) • ((Real.exp (-(β*rhoP x)):ℂ) • a.2 x) = (Real.exp (-((α+β)*rhoP x)):ℂ) • a.2 x
  rw [smul_smul,← Complex.ofReal_mul,← Real.exp_add,show -(α*rhoP x)+ -(β*rhoP x) = -((α+β)*rhoP x) by ring]

omit [MeasurableSpace V] [BorelSpace V] in
theorem testFunctions_common_support {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2)
    (hb : ∀ i,C.IsTestF (b i).2) : ∃ R : ℝ, 0 < R ∧ ∀ i x, R < ‖x‖ → (a i).2 x = 0 ∧ (b i).2 x = 0 := by
  let K := (⋃ i,tsupport (a i).2) ∪ (⋃ i,tsupport (b i).2)
  have hK : IsCompact K := (isCompact_iUnion fun i => ((C.isTestF_iff_contDiff_hasCompactSupport _).1 (ha i)).2.isCompact).union
    (isCompact_iUnion fun i => ((C.isTestF_iff_contDiff_hasCompactSupport _).1 (hb i)).2.isCompact)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:V)
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),fun i x hx => ⟨?_ ,?_⟩⟩
  · apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx.not_ge ((mem_closedBall_zero_iff.1 (hR (Or.inl (mem_iUnion.2 ⟨i,h⟩)))).trans (le_max_right _ _))
  · apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx.not_ge ((mem_closedBall_zero_iff.1 (hR (Or.inr (mem_iUnion.2 ⟨i,h⟩)))).trans (le_max_right _ _))

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_smul_eq {R : ℝ} (hR : 0 < R) (β : ℝ) (a : V → Lam V) (ha : ∀ x, R < ‖x‖ → a x = 0) :
    (fun x => (thetaMask R β x:ℂ) • a x) = thetaRaw β a := by
  funext x
  by_cases hx : ‖x‖ ≤ R
  · simp [thetaMask,thetaRaw,GraphCutoff.cut_eq_one hR hx]
  · simp [thetaRaw,ha x (lt_of_not_ge hx)]

theorem thetaMask_test {R : ℝ} (hR : 0 < R) (β : ℝ) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) (hR' : ∀ x, R < ‖x‖ → a.2 x = 0) :
    (C.thetaMaskOp hR β).op s p hz (C.hatTest s p a ha) = C.hatTest s p (thetaTest β a) (C.thetaTest_isTest β ha) := by
  apply C.hatEmbed_injective s p
  rw [(C.thetaMaskOp hR β).embed,C.hatTest_embed,C.hatTest_embed]
  apply Prod.ext
  · rfl
  change C.multiplierAmb (thetaMask R β) (C.ambOf a.2) = C.ambOf (thetaRaw β a.2)
  unfold multiplierAmb
  apply C.pt_ambOf_congr
  · exact (Complex.continuous_ofReal.comp (thetaMask_smooth R β).continuous).aestronglyMeasurable.smul (C.ambOf a.2).aestronglyMeasurable
  · filter_upwards [C.pt_coe_ambOf (C.testF_aesm ha)] with x hx
    rw [hx,congrFun (thetaMask_smul_eq hR β a.2 hR') x]

theorem thetaMask_pair {R : ℝ} (hR : 0 < R) (β : ℝ) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.region s p) (b : ℂ × (V → Lam V)) (hb : C.IsTestF b.2) (hR' : ∀ x, R < ‖x‖ → b.2 x = 0) (x : ℂ × C.wLp s p) :
    C.hatPair (C.hatTest (-s) q b hb) ((C.thetaMaskOp hR β).op s p hz x) = C.hatPair (C.hatTest (-s) q (thetaTest β b) (C.thetaTest_isTest β hb)) x := by
  rw [C.hatTest_pair,C.hatTest_pair]
  have hm : (((C.thetaMaskOp hR β).op s p hz x).2 : C.Amb) = C.multiplierAmb (thetaMask R β) x.2 :=
    congrArg Prod.snd ((C.thetaMaskOp hR β).embed s p hz x)
  change b.1*x.1+C.pairing b.2 (((C.thetaMaskOp hR β).op s p hz x).2 : C.Amb) = b.1*x.1+C.pairing (thetaRaw β b.2) x.2
  rw [hm]
  congr 1
  unfold pairing multiplierAmb
  apply integral_congr_ae
  have hme : AEStronglyMeasurable (fun v => (thetaMask R β v:ℂ) • (x.2 : C.Amb) v) C.vol :=
    ((Complex.continuous_ofReal.comp (thetaMask_smooth R β).continuous).aestronglyMeasurable.smul (x.2 : C.Amb).aestronglyMeasurable)
  filter_upwards [C.pt_coe_ambOf hme] with v hv
  rw [hv,← congrFun (thetaMask_smul_eq hR β b.2 hR') v,Lam.bil_smul_left,Lam.bil_smul_right]

theorem thetaMask_rank_embed {R : ℝ} (hR : 0 < R) (β : ℝ) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2)
    (hRa : ∀ i x, R < ‖x‖ → (a i).2 x = 0) (hRb : ∀ i x, R < ‖x‖ → (b i).2 x = 0)
    (F : C.CompatibleOperator) (hF : ∀ x : ℂ × C.wLp s p, C.hatEmbed s p (F.op s p hz x) = C.finRankOp a b (C.hatEmbed s p x)) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (((C.thetaMaskOp hR β).comp (F.comp (C.thetaMaskOp hR (-β)))).op s p hz x) =
      C.finRankOp (fun i => thetaTest β (a i)) (fun i => thetaTest (-β) (b i)) (C.hatEmbed s p x) := by
  let q := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
  let M := (C.thetaMaskOp hR β).op s p hz
  let U := (C.thetaMaskOp hR (-β)).op s p hz
  have hE (y : ℂ × C.wLp s p) : F.op s p hz y = C.hatTestRankOp (q := q) a b ha hb y :=
    (C.hatEmbed_injective s p) ((hF y).trans (C.hatTestRankOp_embed (q := q) a b ha hb y).symm)
  have hsum : M (F.op s p hz (U x)) = C.hatTestRankOp (q := q) (fun i => thetaTest β (a i)) (fun i => thetaTest (-β) (b i))
      (fun i => C.thetaTest_isTest β (ha i)) (fun i => C.thetaTest_isTest (-β) (hb i)) x := by
    rw [hE,C.hatTestRankOp_apply,C.hatTestRankOp_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,C.thetaMask_test hR β hz _ _ (hRa i),C.thetaMask_pair hR (-β) hz _ _ (hRb i)]
  change C.hatEmbed s p (M (F.op s p hz (U x))) = _
  rw [hsum,C.hatTestRankOp_embed]

end Chart

end Bost.Lafforgue
