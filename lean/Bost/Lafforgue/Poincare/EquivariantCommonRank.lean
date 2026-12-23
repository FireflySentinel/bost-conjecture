module

public import Bost.Lafforgue.Poincare.EquivariantCommonApprox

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

noncomputable def smoothRankOutput (R : ℝ) (φ : ContDiffBump (0:V)) (a : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  (a.1,C.cutConvRaw (GraphCutoff.cut R) φ a.2)

noncomputable def smoothRankInput (R : ℝ) (φ : ContDiffBump (0:V)) (b : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  (b.1,C.cutConvDualRaw (GraphCutoff.cut R) φ b.2)

theorem smoothRankOutput_test {R : ℝ} (hR : 0 < R) (φ : ContDiffBump (0:V)) (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) :
    C.IsTestF (C.smoothRankOutput R φ a).2 :=
  C.cutConvRaw_isTest (GraphCutoff.contDiff_cut R) (GraphCutoff.hasCompactSupport_cut hR.ne') φ
    ((C.isTestF_iff_contDiff_hasCompactSupport _).1 ha).1.continuous.locallyIntegrable

theorem smoothRankInput_test {R : ℝ} (hR : 0 < R) (φ : ContDiffBump (0:V)) (b : ℂ × (V → Lam V)) (hb : C.IsTestF b.2) :
    C.IsTestF (C.smoothRankInput R φ b).2 := by
  apply (C.isTestF_iff_contDiff_hasCompactSupport _).2
  exact ⟨C.cutConvDualRaw_smooth (GraphCutoff.contDiff_cut R).continuous φ ((C.isTestF_iff_contDiff_hasCompactSupport _).1 hb).1.continuous,
    C.cutConvDualRaw_compactSupport (fun x hx => GraphCutoff.cut_eq_zero hR hx.le) φ b.2⟩

theorem CommonRegularizer.hatP_test {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hz : C.region s p}
    {R φ A B} (r : C.CommonRegularizer R φ s p hz A B) (hR : 0 < R) (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) :
    r.hatP (C.hatTest s p a ha) = C.hatTest s p (C.smoothRankOutput R φ a) (C.smoothRankOutput_test hR φ a ha) := by
  apply C.hatEmbed_injective s p
  rw [r.hatP_raw,C.hatTest_embed,C.hatTest_embed]
  apply Prod.ext
  · rfl
  · change C.cutConvAmb R φ (C.ambOf a.2) = C.ambOf (C.cutConvRaw (GraphCutoff.cut R) φ a.2)
    unfold cutConvAmb cutConvRaw
    rw [C.chartConvRaw_congr φ (C.pt_coe_ambOf (C.testF_aesm ha))]

theorem CommonRegularizer.hatP_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {hz : C.region s p} {R φ A B} (r : C.CommonRegularizer R φ s p hz A B) (hR : 0 < R)
    (b : ℂ × (V → Lam V)) (hb : C.IsTestF b.2) (x : ℂ × C.wLp s p) :
    C.hatPair (C.hatTest (-s) q b hb) (r.hatP x) =
      C.hatPair (C.hatTest (-s) q (C.smoothRankInput R φ b) (C.smoothRankInput_test hR φ b hb)) x := by
  obtain ⟨y,hy,hy₁,hy₂,hyT⟩ := C.cutConvTranspose_test (q := q) hz.1 hz.2.1 (GraphCutoff.contDiff_cut R).continuous
    (fun x hx => GraphCutoff.cut_eq_zero hR hx.le) φ r.P r.P_ae (C.hatTest (-s) q b hb) hb rfl
  have he : y = C.hatTest (-s) q (C.smoothRankInput R φ b) (C.smoothRankInput_test hR φ b hb) := Prod.ext hy₁ (Subtype.ext hy₂)
  rw [← he,hy,C.hatTranspose_pair]
  rfl

theorem compatibleReg_rank_embed {R φ A B} (hR : 0 < R)
    (r : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p), C.CommonRegularizer R φ s p hz A B)
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p) :
    let P := C.compatibleRegP r
    let T := C.compatibleRank a b ha hb
    C.hatEmbed s p ((P.comp (T.comp P)).op s p hz x) =
      C.finRankOp (fun i => C.smoothRankOutput R φ (a i)) (fun i => C.smoothRankInput R φ (b i)) (C.hatEmbed s p x) := by
  let q := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
  let P := (r s p hz).hatP
  let a' := fun i => C.smoothRankOutput R φ (a i)
  let b' := fun i => C.smoothRankInput R φ (b i)
  let ha' := fun i => C.smoothRankOutput_test hR φ (a i) (ha i)
  let hb' := fun i => C.smoothRankInput_test hR φ (b i) (hb i)
  have he : P (C.hatTestRankOp (q := q) a b ha hb (P x)) = C.hatTestRankOp (q := q) a' b' ha' hb' x := by
    rw [C.hatTestRankOp_apply,C.hatTestRankOp_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,CommonRegularizer.hatP_test C (r s p hz) hR,CommonRegularizer.hatP_pair C (r s p hz) hR]
  change C.hatEmbed s p (P (C.hatTestRankOp (q := q) a b ha hb (P x))) = _
  rw [he,C.hatTestRankOp_embed]

end Chart

end Bost.Lafforgue
