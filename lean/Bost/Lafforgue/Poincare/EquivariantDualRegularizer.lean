module

public import Bost.Lafforgue.Poincare.EquivariantDualConvLimit
public import Bost.Lafforgue.Poincare.EquivariantRegularizerSequence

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

theorem cutConvTranspose_test {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞)
    {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb))
    (y : ℂ × C.wLp (-s) q) {b : V → Lam V} (hb : C.IsTestF b) (hy : (y.2 : C.Amb) = C.ambOf b) :
    ∃ y' : ℂ × C.wLp (-s) q, y' = C.hatTranspose (q := q) hp1 hpt (C.hatLiftScalar P) y ∧
      y'.1 = y.1 ∧ (y'.2 : C.Amb) = C.ambOf (C.cutConvDualRaw m φ b) ∧ C.IsTestF (C.cutConvDualRaw m φ b) := by
  have hb' := (C.isTestF_iff_contDiff_hasCompactSupport b).1 hb
  let u := C.cutConvDualRaw m φ b
  have huS := C.cutConvDualRaw_smooth hm φ hb'.1.continuous
  have huC := C.cutConvDualRaw_compactSupport hm0 φ b
  have huT := (C.isTestF_iff_contDiff_hasCompactSupport u).2 ⟨huS,huC⟩
  have huM : C.ambOf u ∈ C.wLp (-s) q := by
    obtain ⟨ω,hω,he⟩ := huT
    rw [he]
    exact C.pt_test_mem ω hω (-s) q
  let y' : ℂ × C.wLp (-s) q := (y.1,⟨C.ambOf u,huM⟩)
  refine ⟨y',?_ ,rfl,rfl,huT⟩
  apply C.hatPair_unique hp1 hpt
  intro x
  rw [C.hatTranspose_pair]
  have hby : ((y.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] b := hy ▸ C.pt_coe_ambOf hb'.1.continuous.aestronglyMeasurable
  have huy : ((y'.2 : C.Amb) : V → Lam V) =ᵐ[C.vol] u := C.pt_coe_ambOf huS.continuous.aestronglyMeasurable
  change y.1*x.1 + (∫ v, Lam.bil V ((y'.2 : C.Amb) v) ((x.2 : C.Amb) v) ∂C.vol) =
    y.1*x.1 + (∫ v, Lam.bil V ((y.2 : C.Amb) v) ((P x.2 : C.Amb) v) ∂C.vol)
  congr 1
  rw [integral_congr_ae (huy.mono fun v hv => congrArg (fun w : Lam V => Lam.bil V w ((x.2 : C.Amb) v)) hv)]
  have he : (fun v => Lam.bil V ((y.2 : C.Amb) v) ((P x.2 : C.Amb) v)) =ᵐ[C.vol]
      fun v => Lam.bil V (b v) (C.cutConvRaw m φ (x.2 : C.Amb) v) := by
    filter_upwards [hby,hP x.2] with v h1 h2
    rw [h1,h2]
  rw [integral_congr_ae he]
  exact (C.cutConv_pairing_dual hm hm0 φ hb'.1.continuous (C.locallyIntegrable_of_memLp_wt Fact.out hpt x.2.2)).symm

theorem cutConvTranspose_sequence_strong {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    (P : ℕ → C.wLp s p →L[ℂ] C.wLp s p) (φ : ℕ → ContDiffBump (0:V))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (hφ1 : ∀ n, (φ n).rOut ≤ 1)
    {M : ℝ} (hM : ∀ n, ‖C.hatLiftScalar (P n)‖ ≤ M)
    (hP : ∀ n f, ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb)) :
    ∀ (y : ℂ × C.wLp (-s) q), Tendsto (fun n => C.hatTranspose (q := q) hp1 hpt (C.hatLiftScalar (P n)) y) atTop (𝓝 y) := by
  let D : Set (C.wLp (-s) q) := {v | ∃ ω : TForm V, ω.IsTest ∧ (v : C.Amb) = C.ambOf (C.frmT ω)}
  have hd : Dense ((Set.univ : Set ℂ) ×ˢ D) := dense_univ.prod (C.dense_test (s := -s) (p := q) hqt)
  refine strong_approximation_of_dense (M := 2*M) hd (fun n => C.hatTranspose (q := q) hp1 hpt (C.hatLiftScalar (P n)))
    (.of_forall fun n => ?_) ?_
  · exact (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans (mul_le_mul_of_nonneg_left (hM n) (by norm_num))
  · intro y hy
    obtain ⟨ω,hω,hyw⟩ := hy.2
    let b := C.frmT ω
    have hb : C.IsTestF b := ⟨ω,hω,rfl⟩
    have hc := C.pt_isTest_continuous ω hω
    have hbc := C.pt_isTest_hasCompactSupport ω hω
    have hLim := C.cutConvDualRaw_test_tendsto (s := -s) (p := q) (ne_of_gt (zero_lt_one.trans_le Fact.out)) hqt hφ hφ1 hc hbc
    have he (n : ℕ) : ‖C.hatTranspose (q := q) hp1 hpt (C.hatLiftScalar (P n)) y-y‖ =
        (eLpNorm (fun x => wt (-s) x • (C.cutConvDualRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) b x-b x)) q C.vol).toReal := by
      obtain ⟨y',hy',hy1,hy2,hyt⟩ := C.cutConvTranspose_test hp1 hpt (GraphCutoff.contDiff_cut _).continuous
        (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (P n) (hP n) y hb hyw
      rw [← hy']
      change max ‖y'.1-y.1‖ ‖y'.2-y.2‖ = _
      rw [hy1,sub_self,norm_zero,max_eq_right (norm_nonneg _),C.norm_wLp,Submodule.coe_sub,hy2,hyw]
      congr 1
      apply eLpNorm_congr_ae
      have hu := C.pt_coe_ambOf ((C.isTestF_iff_contDiff_hasCompactSupport _).1 hyt).1.continuous.aestronglyMeasurable
      have hv := C.pt_coe_ambOf hc.aestronglyMeasurable
      filter_upwards [hu,hv,AEEqFun.coeFn_sub (C.ambOf (C.cutConvDualRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) b)) (C.ambOf b)] with x hx hy hsub
      rw [hsub,Pi.sub_apply,hx,hy]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLim).congr fun n => (he n).symm

theorem cutConvDualMap_sequence_strong {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞)
    (P : ℕ → C.wLp s p →L[ℂ] C.wLp s p) (φ : ℕ → ContDiffBump (0:V))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (hφ1 : ∀ n, (φ n).rOut ≤ 1)
    {M : ℝ} (hM : ∀ n, ‖C.hatLiftScalar (P n)‖ ≤ M)
    (hP : ∀ n f, ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb)) :
    ∀ ℓ, Tendsto (fun n => compactDualMap (C.hatLiftScalar (P n)) ℓ) atTop (𝓝 ℓ) := by
  intro ℓ
  obtain ⟨y,hy⟩ := C.exists_hatDualRep (q := q) hp1 hpt ℓ
  have hT := C.cutConvTranspose_sequence_strong hp1 hpt hqt P φ hφ hφ1 hM hP y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h (n : ℕ) : ‖compactDualMap (C.hatLiftScalar (P n)) ℓ-ℓ‖ ≤
      2*‖C.hatTranspose (q := q) hp1 hpt (C.hatLiftScalar (P n)) y-y‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro x
    let T := C.hatLiftScalar (P n)
    have he : (compactDualMap T ℓ-ℓ) x = C.hatPair (C.hatTranspose hp1 hpt T y-y) x := by
      rw [sub_apply,compactDualMap_apply,hy (T x),hy x,C.hatPair_sub_left,C.hatTranspose_pair]
    rw [he]
    exact C.norm_hatPair_le _ _
  apply squeeze_zero (fun _ => norm_nonneg _) h
  simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.1 hT).const_mul 2)

end Chart

end Bost.Lafforgue
