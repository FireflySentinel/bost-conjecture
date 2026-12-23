module

public import Bost.LocallyCompact.HaarRowContinuity
public import Bost.LocallyCompact.HaarMarkedRowSeries
public import Bost.LocallyCompact.HaarWindowVariation

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal NNReal Topology

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops

variable {𝕜 A G Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

variable {p : (BanachUnitization 𝕜 (HaarCrossedProduct α μ))} {m : ℕ} {L : ℝ}

def layerMeasure (μ : Measure G) (m : ℕ) (L : ℝ) : Measure (WordLayerDomain G m) :=
  (wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m L)

def layerValue (p : B) (k : WordLayerDomain G m → ℝ) (z : WordLayerDomain G m) :
    BanachUnitization 𝕜 A :=
  k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1

private theorem integrable_atom {k : WordLayerDomain G m → ℝ}
    (hk : Integrable (layerValue α p k) (layerMeasure μ m L)) :
    Integrable (fun t => k ((fun _ => HaarLabel.star),t) • (scalarQuotient 𝕜 p)^(m+1))
      (durationMeasure m L) := by
  let ξ := wordMeasure (HaarLabel.measure μ) (m+1)
  let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
  let a := fun z => scalarQuotient 𝕜 (layerValue α p k z)
  have ha : Integrable a (ξ.prod (durationMeasure m L)) :=
    ((scalarQuotient 𝕜 (I := A)).toContinuousLinearMap.restrictScalars ℝ).integrable_comp hk
  have ht := ae_restrict_of_ae (s := {u₀}) ha.prod_right_ae
  rw [Measure.restrict_singleton,show ξ {u₀} = 1 from wordMeasure_star μ (m+1),one_smul,ae_dirac_eq] at ht
  have he (t : Fin m → NNReal) : a (u₀,t) = k (u₀,t) • (scalarQuotient 𝕜 p)^(m+1) := by
    change scalarQuotient 𝕜 (layerValue α p k (u₀,t)) = _
    rw [layerValue,show wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) u₀ =
      scalarSection 𝕜 ((scalarQuotient 𝕜 p)^(m+1)) from taggedWord_allStar α p _]
    rfl
  simpa only [Filter.eventually_pure,he] using ht

omit [T2Space G] in
theorem RepresentsWordLayer.changeColumn {k : WordLayerDomain G m → ℝ} {read read' : WordLayerDomain G m → Y}
    {Q : VectorMeasure Y B} (h : RepresentsWordLayer α p m L k read Q)
    (hr : Measurable read) (hr' : Measurable read') (he : ∀ z, k z ≠ 0 → read z = read' z) :
    RepresentsWordLayer α p m L k read' Q := by
  classical
  intro E hE
  have hatom : Measurable (fun t : Fin m → NNReal => ((fun _ : Fin (m+1) => (HaarLabel.star : HaarLabel G)),t)) :=
    measurable_const.prodMk measurable_id
  refine ⟨(h E hE).1.trans ?_,fun P hP => ((h E hE).2 P hP).trans ?_⟩
  · rw [← MeasureTheory.integral_indicator
        (show MeasurableSet ((fun t : Fin m → NNReal => read ((fun _ => HaarLabel.star),t)) ⁻¹' E) from
          (hr.comp hatom) hE),
      ← MeasureTheory.integral_indicator
        (show MeasurableSet ((fun t : Fin m → NNReal => read' ((fun _ => HaarLabel.star),t)) ⁻¹' E) from
          (hr'.comp hatom) hE)]
    apply MeasureTheory.integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : k ((fun _ => HaarLabel.star),t) = 0
    · simp only [indicator_apply,ht,zero_smul,ite_self]
    · have eq := he ((fun _ => HaarLabel.star),t) ht
      simp only [indicator_apply,mem_preimage,eq]
  · have hp : MeasurableSet ((fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P) :=
      (measurable_taggedEndpoint (m+1)).comp measurable_fst hP
    rw [← MeasureTheory.integral_indicator ((hr hE).inter hp),
      ← MeasureTheory.integral_indicator ((hr' hE).inter hp)]
    apply MeasureTheory.integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : k z = 0
    · have hz' : (ofLp (layerValue α p k z)).snd = 0 := by rw [layerValue,hz,zero_smul]; rfl
      change (read ⁻¹' E ∩ _).indicator (fun z => (ofLp (layerValue α p k z)).snd) z =
        (read' ⁻¹' E ∩ _).indicator (fun z => (ofLp (layerValue α p k z)).snd) z
      rw [indicator_apply,indicator_apply]
      split_ifs <;> first | rfl | exact hz' | exact hz'.symm
    · have he' : (read z ∈ E) ↔ (read' z ∈ E) := by rw [he z hz]
      simp only [indicator_apply,mem_inter_iff,mem_preimage,he']

theorem variation_sub_wordLayer_le {k q : WordLayerDomain G m → ℝ}
    (hk : Integrable (layerValue α p k) (layerMeasure μ m L))
    (hq : Integrable (layerValue α p q) (layerMeasure μ m L))
    {read : WordLayerDomain G m → Y} (hr : Measurable read)
    {K Q : VectorMeasure Y B} (hK : RepresentsWordLayer α p m L k read K)
    (hQ : RepresentsWordLayer α p m L q read Q) :
    (K-Q).variation univ ≤ ENNReal.ofReal (∫ z, ‖layerValue α p k z-layerValue α p q z‖ ∂layerMeasure μ m L) := by
  let d := fun z => k z-q z
  have hdiff (z : WordLayerDomain G m) : layerValue α p d z = layerValue α p k z-layerValue α p q z := by
    simp only [layerValue,d,sub_smul]
  have hd : Integrable (layerValue α p d) (layerMeasure μ m L) := by
    rw [show layerValue α p d = fun z => layerValue α p k z-layerValue α p q z from funext hdiff]
    exact hk.sub hq
  obtain ⟨D,hD,hD'⟩ := exists_taggedWordRow α (durationMeasure m L) p (m+1) d hd read hr
  have he : K-Q = D := by
    ext E hE
    apply unitizedHaar_ext_of_setIntegral α μ
    · rw [_root_.sub_apply,map_sub,(hK E hE).1,(hQ E hE).1,(hD' E hE).1,
        ← integral_sub (integrable_atom α hk).integrableOn (integrable_atom α hq).integrableOn]
      simp only [d,sub_smul]
    · intro V hV
      let U := HaarLabel.ofGroup '' V
      have hU : MeasurableSet U := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
      have hUV : HaarLabel.ofGroup ⁻¹' U = V := preimage_image_eq V Sum.inr_injective
      have hKh := (hK E hE).2 U hU
      have hQh := (hQ E hE).2 U hU
      have hDh := (hD' E hE).2 U hU
      simp only [hUV] at hKh hQh hDh
      change haarEndpointIntegral α μ V (K E) = _ at hKh
      change haarEndpointIntegral α μ V (Q E) = _ at hQh
      change haarEndpointIntegral α μ V (D E) = _ at hDh
      change haarEndpointIntegral α μ V ((K-Q) E) = haarEndpointIntegral α μ V (D E)
      let snd := (idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ
      have h₁ := (snd.integrable_comp hk).integrableOn (s := read ⁻¹' E ∩
        (fun z => taggedEndpoint (m+1) z.1) ⁻¹' U)
      have h₂ := (snd.integrable_comp hq).integrableOn (s := read ⁻¹' E ∩
        (fun z => taggedEndpoint (m+1) z.1) ⁻¹' U)
      rw [_root_.sub_apply,map_sub,hKh,hQh,hDh]
      refine (integral_sub h₁ h₂).symm.trans ?_
      apply MeasureTheory.integral_congr_ae
      exact ae_of_all _ fun z => (map_sub snd _ _).symm.trans (congrArg snd (hdiff z)).symm
  rw [he]
  exact hD.trans (le_of_eq (congrArg ENNReal.ofReal
    (MeasureTheory.integral_congr_ae (ae_of_all _ fun z => congrArg norm (hdiff z)))))

theorem tendsto_variation_sub_wordLayer {S : Type*} {l : Filter S} [l.IsCountablyGenerated]
    (k : S → WordLayerDomain G m → ℝ) (q : WordLayerDomain G m → ℝ)
    (hk : ∀ x, Integrable (layerValue α p (k x)) (layerMeasure μ m L))
    (hq : Integrable (layerValue α p q) (layerMeasure μ m L))
    {read : WordLayerDomain G m → Y} (hr : Measurable read)
    (K : S → VectorMeasure Y B) (Q : VectorMeasure Y B)
    (hK : ∀ x, RepresentsWordLayer α p m L (k x) read (K x))
    (hQ : RepresentsWordLayer α p m L q read Q)
    (D : WordLayerDomain G m → ℝ) (hD : Integrable D (layerMeasure μ m L))
    (hb : ∀ᶠ x in l, ∀ᵐ z ∂layerMeasure μ m L,
      ‖layerValue α p (k x) z-layerValue α p q z‖ ≤ D z)
    (hc : ∀ᵐ z ∂layerMeasure μ m L, Tendsto (fun x => k x z) l (𝓝 (q z))) :
    Tendsto (fun x => (K x-Q).variation univ) l (𝓝 0) := by
  let f := fun x z => ‖layerValue α p (k x) z-layerValue α p q z‖
  have hlim : Tendsto (fun x => ∫ z, f x z ∂layerMeasure μ m L) l (𝓝 0) := by
    have hm : ∀ᶠ x in l, AEStronglyMeasurable (f x) (layerMeasure μ m L) :=
      Eventually.of_forall fun x => ((hk x).sub hq).norm.aestronglyMeasurable
    have hbc : ∀ᶠ x in l, ∀ᵐ z ∂layerMeasure μ m L, ‖f x z‖ ≤ D z := by
      filter_upwards [hb] with x hx
      exact hx.mono fun z hz => by simpa only [f,norm_norm] using hz
    have ht : ∀ᵐ z ∂layerMeasure μ m L, Tendsto (fun x => f x z) l (𝓝 0) := by
      filter_upwards [hc] with z hz
      simpa only [f,layerValue,sub_self,norm_zero] using
        ((hz.smul_const (wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)).sub_const
          (layerValue α p q z)).norm
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := f) (f := fun _ => (0:ℝ)) D hm hbc hD ht
  have hlim' : Tendsto (fun x => ENNReal.ofReal (∫ z, f x z ∂layerMeasure μ m L)) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => bot_le)
    (fun x => variation_sub_wordLayer_le α (hk x) hq hr (hK x) hQ)

end Bost.LocallyCompact.HaarWords

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops

variable {𝕜 A : Type*} {G X : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MulAction G X] [PseudoMetricSpace X]
  [ContinuousSMul G X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

omit [T2Space G] in
theorem RepresentsWordLayer.markedResidual_fixedColumn {m l : ℕ} {p : B}
    (k : ResidualKind) (C : Conn G) (o : X) (x : History G) (v : ℤ → ℝ)
    (I : Finset ℤ) (J : WordMark m) (initial : Fin (l+1) → X) (old : Fin l → ℝ) (hOld : ∀ i, old i ≤ 0)
    (a : WordLayerDomain G m → ℝ) {Q : VectorMeasure (MarkedWindow X) B}
    (h : RepresentsWordLayer α p m 9 (fun z => a z*residualWordCoefficient k C x v I J.val z.1 z.2)
      (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) Q) :
    RepresentsWordLayer α p m 9 (fun z => a z*residualWordCoefficient k C x v I J.val z.1 z.2)
      (fun z => markedNormalizedWindow (l := 0) o (fun _ => o) (fun _ => 0) (fun _ => 0) J.val z.1 z.2) Q := by
  refine RepresentsWordLayer.changeColumn α h (measurable_markedNormalizedWindow ..)
    (measurable_markedNormalizedWindow ..) ?_
  intro z hz
  have hT : 2 ≤ (∑ i, (z.2 i:ℝ)) := by
    by_contra! ht
    have he := residualWordForm_zero_of_length k C x v z.1 z.2 (Or.inl ht)
    have he₀ : residualWordCoefficient k C x v I J.val z.1 z.2 = 0 := by
      simp [residualWordCoefficient,he,Bost.An.Kernel.entry]
    exact hz (by rw [he₀,mul_zero])
  have hJ : ∀ i ∈ J.val, 0 < i := fun i hi =>
    (Finset.mem_Ioo.mp (Finset.mem_powerset.mp J.property hi)).1
  exact markedNormalizedWindow_eq_of_long o initial (fun _ => o) old (fun _ => 0) v (fun _ => 0)
    J.val hJ z.1 z.2 hOld (fun i => Fin.elim0 i) ((by norm_num : (1:ℝ) ≤ 2).trans hT)

end Bost.LocallyCompact.HaarWords
