module

public import Bost.Index.Layer
public import Bost.Bounds.Matrix

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
  Bost.Analytic
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.Bounds

variable {𝕜 A : Type*} {G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

local instance rowLayerRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

def matrixEntry (i j : κ) : Matrix κ κ B →L[𝕜] B :=
  LinearMap.mkContinuous
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun M => by rw [one_mul]; exact norm_entry_le M i j)

variable {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [IsIsometricSMul G X] in
theorem measurable_displacement (o : X) : Measurable (displacement (G := G) o) :=
  (continuous_const.dist (continuous_id.smul (continuous_const (y := o)))).measurable

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [IsIsometricSMul G X] in
theorem measurable_lengthOf (o : X) (m : ℕ) :
    Measurable fun z : WordLayerDomain G m => totalLength (displacement o) (m+1) z.1 :=
  (Finset.measurable_sum _ fun i _ => (measurable_displacement o).comp
    (HaarLabel.measurable_groupValue.comp (measurable_pi_apply i))).comp measurable_fst

omit [IsIsometricSMul G X] [T2Space G] in
theorem integrable_baseWord (o : X) (p : Matrix κ κ B) {b : ℝ}
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ) :
    RowIntegrable (fun z : WordLayerDomain G m => Real.exp (b*totalLength (displacement o) (m+1) z.1) •
      wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1)
      ((wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact (integrable_zero _ _ _).congr (ae_of_all _ fun _ => Matrix.ext fun i => isEmptyElim i)
  · exact (integrable_weighted_word (matrixAction α) (taggedMatrix α p) (HaarLabel.measure μ)
      (stronglyMeasurable_taggedMatrix α p) (displacement o) (measurable_displacement o) b
      (taggedMatrix_moment α p (measurable_displacement o) (displacement_one o) b hp).1 (m+1)).comp_fst _

def baseLayer (o : X) (p : Matrix κ κ B) (b : ℝ)
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ) :
    RowMeasure (WordLayerDomain G m) (Matrix κ κ B) :=
  (exists_matrixWordRow α (durationMeasure m 9) p (m+1)
    (fun z => Real.exp (b*totalLength (displacement o) (m+1) z.1))
    (integrable_baseWord α o p hp m) id measurable_id).choose

omit [IsIsometricSMul G X] in
theorem baseLayer_spec (o : X) (p : Matrix κ κ B) (b : ℝ)
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ) :
    (baseLayer α o p b hp m).variation univ ≤ ENNReal.ofReal ((Fintype.card κ:ℝ)*
        ∫ z, ‖Real.exp (b*totalLength (displacement o) (m+1) z.1) •
          wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1‖
          ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9)) ∧
      RepresentsMatrixLayer α p m 9 (fun z => Real.exp (b*totalLength (displacement o) (m+1) z.1))
        id (baseLayer α o p b hp m) :=
  (exists_matrixWordRow α (durationMeasure m 9) p (m+1)
    (fun z => Real.exp (b*totalLength (displacement o) (m+1) z.1))
    (integrable_baseWord α o p hp m) id measurable_id).choose_spec

omit [IsIsometricSMul G X] in
theorem isFiniteMeasure_baseLayer (o : X) (p : Matrix κ κ B) (b : ℝ)
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ) :
    IsFiniteMeasure (baseLayer α o p b hp m).variation :=
  ⟨(baseLayer_spec α o p b hp m).1.trans_lt ENNReal.ofReal_lt_top⟩

omit [IsIsometricSMul G X] in
theorem represents_layer {Y : Type*} [MeasurableSpace Y] (o : X) (p : Matrix κ κ B) (b : ℝ)
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ) (m : ℕ)
    {k : WordLayerDomain G m → ℝ} (hk : Measurable k) {K : ℝ} (hK : ∀ z, |k z| ≤ K)
    {read : WordLayerDomain G m → Y} (hread : Measurable read) :
    RepresentsMatrixLayer α p m 9
      (fun z => k z * Real.exp (b*totalLength (displacement o) (m+1) z.1)) read
      (((baseLayer α o p b hp m).withDensity k (lsmul ℝ ℝ)).map read) := by
  have := isFiniteMeasure_baseLayer α o p b hp m
  obtain ⟨-, hrep⟩ := baseLayer_spec α o p b hp m
  set Λ := baseLayer α o p b hp m
  set ξ := (wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9)
  set e := fun z : WordLayerDomain G m => Real.exp (b*totalLength (displacement o) (m+1) z.1)
  have he : Measurable e := Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_lengthOf o m))
  have hint : Λ.Integrable k :=
    Integrable.of_bound hk.aestronglyMeasurable K (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hK z)
  intro C hC i j
  set g := (read ⁻¹' C).indicator k with hg
  have hgm : Measurable g := hk.indicator (hread hC)
  have hgK : ∀ z, ‖g z‖ ≤ K := fun z => by
    rw [hg]
    by_cases hz : z ∈ read ⁻¹' C
    · rw [indicator_of_mem hz, Real.norm_eq_abs]; exact hK z
    · rw [indicator_of_notMem hz, norm_zero]; exact (abs_nonneg _).trans (hK z)
  have hval : ((Λ.withDensity k (lsmul ℝ ℝ)).map read) C = ∫ᵛ z, g z ∂[lsmul ℝ ℝ; Λ] := by
    rw [map_apply _ hread hC, VectorMeasure.withDensity_apply hint,
      VectorMeasure.integral_indicator (hread hC)]
  have hW : RowIntegrable (fun z : WordLayerDomain G m => e z •
      wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1) ξ := integrable_baseWord α o p hp m
  rw [hval]
  constructor
  · let atom := fun t : Fin m → NNReal => ((fun _ => HaarLabel.star : Fin (m+1) → HaarLabel G), t)
    have hatom : Measurable atom := measurable_const.prodMk measurable_id
    let c : 𝕜 := (scalarMatrix α p ^ (m+1)) i j
    let F : WordLayerDomain G m → 𝕜 := fun z => e z • c
    have hF : AEStronglyMeasurable F ((durationMeasure m 9).map atom) :=
      (he.stronglyMeasurable.smul_const c).aestronglyMeasurable
    let L : Matrix κ κ B →L[ℝ] 𝕜 :=
      (((scalarQuotient 𝕜 (I := HaarCrossedProduct α μ)).toContinuousLinearMap.comp
        (matrixEntry α i j)).restrictScalars ℝ)
    have hΛ : ∀ C', MeasurableSet C' → L (Λ C') = ∫ z in C', F z ∂(durationMeasure m 9).map atom := by
      intro C' hC'
      rw [setIntegral_map hC' hF hatom.aemeasurable]
      exact (hrep C' hC' i j).1
    have hFa : ∀ t, F (atom t) = c := fun t => by
      simp [F, e, atom, totalLength, HaarLabel.groupValue_star]
    have hfin : IsFiniteMeasure (((durationMeasure m 9).map atom).withDensity fun z => ‖F z‖ₑ) := by
      refine isFiniteMeasure_withDensity_iff.mpr ?_
      rw [lintegral_map ((he.stronglyMeasurable.smul_const c).measurable.enorm) hatom]
      have h1 : ∀ t, ‖F (atom t)‖ₑ = ‖c‖ₑ := fun t => by rw [hFa t]
      refine ne_top_of_le_ne_top (b := ∫⁻ _, ‖c‖ₑ ∂durationMeasure m 9) ?_
        (lintegral_mono fun t => (h1 t).le)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top enorm_ne_top (measure_ne_top _ _)
    have hgi : Integrable g (Λ.variation + ((durationMeasure m 9).map atom).withDensity fun z => ‖F z‖ₑ) :=
      Integrable.of_bound hgm.aestronglyMeasurable K (Eventually.of_forall hgK)
    have key := apply_integral_eq Λ L hF hΛ hgi
    refine key.trans ?_
    rw [integral_map (f := fun x => g x • F x) hatom.aemeasurable
      ((hgm.stronglyMeasurable.aestronglyMeasurable.smul hF)),
      ← MeasureTheory.integral_indicator (show MeasurableSet
        ((fun t => read ((fun _ => HaarLabel.star), t)) ⁻¹' C) from (hread.comp hatom) hC)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ (fun t => read ((fun _ => HaarLabel.star), t)) ⁻¹' C
    · simp only [g, F, indicator_of_mem ht, indicator_of_mem (show atom t ∈ read ⁻¹' C from ht), smul_smul]
      rfl
    · simp only [g, F, indicator_of_notMem ht, indicator_of_notMem (show atom t ∉ read ⁻¹' C from ht),
        zero_smul]
  · intro P hP
    set E := (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P with hEdef
    have hE : MeasurableSet E := ((measurable_taggedEndpoint (m+1)).comp measurable_fst) hP
    let F : WordLayerDomain G m → A := fun z =>
      (ofLp ((e z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1) i j)).snd
    have hc : Continuous fun M : Matrix κ κ A₁ => M i j := (continuous_apply j).comp (continuous_apply i)
    have hWij : Integrable (fun z : WordLayerDomain G m =>
        (e z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1) i j) ξ :=
      Integrable.mono' (Integrable.norm hW) (hc.comp_aestronglyMeasurable hW.1)
        (ae_of_all _ fun z => norm_entry_le _ i j)
    have hFi : Integrable F ξ :=
      ((idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ).integrable_comp hWij
    let ν := ξ.restrict E
    let L : Matrix κ κ B →L[ℝ] A :=
      ((haarEndpointIntegral α μ (HaarLabel.ofGroup ⁻¹' P)).comp (matrixEntry α i j)).restrictScalars ℝ
    have hΛ : ∀ C', MeasurableSet C' → L (Λ C') = ∫ z in C', F z ∂ν := by
      intro C' hC'
      rw [Measure.restrict_restrict hC']
      exact (hrep C' hC' i j).2 P hP
    have hFm : AEStronglyMeasurable F ν := hFi.1.restrict
    have hfin : IsFiniteMeasure (ν.withDensity fun z => ‖F z‖ₑ) :=
      isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp hFi.restrict.hasFiniteIntegral).ne
    have hgi : Integrable g (Λ.variation + ν.withDensity fun z => ‖F z‖ₑ) :=
      Integrable.of_bound hgm.aestronglyMeasurable K (Eventually.of_forall hgK)
    have key := apply_integral_eq Λ L hFm hΛ hgi
    refine key.trans ?_
    rw [inter_comm, ← MeasureTheory.setIntegral_indicator (hread hC)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ read ⁻¹' C
    · simp only [g, F, indicator_of_mem hz, mul_smul, Matrix.smul_apply, WithLp.ofLp_smul]
      rw [Unitization.toProd_smul, Prod.smul_snd]
      rfl
    · simp only [g, F, indicator_of_notMem hz, zero_smul]

omit [IsIsometricSMul G X] in
theorem baseLayer_scaled_mass_le (o : X) (p : Matrix κ κ B) (b : ℝ)
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {M n c U : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hMoment : ‖scalarMatrix α p‖+(∫ g, Real.exp (b*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M)
    (m : ℕ) :
    let V := U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m
    ENNReal.ofReal V*(baseLayer α o p b hp m).variation univ ≤
      ENNReal.ofReal (((Fintype.card κ:ℝ)*U)*M*rowRate (Real.exp 1*(c*9*M)) n m) := by
  dsimp only
  let V := U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m
  have hV : 0 ≤ V := by dsimp [V]; positivity
  rcases isEmpty_or_nonempty κ with hκ|hκ
  · have hcard : Fintype.card κ = 0 := Fintype.card_eq_zero
    have hm := (baseLayer_spec α o p b hp m).1
    rw [hcard] at hm ⊢
    simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hm ⊢
    rw [hm, mul_zero]
  have hweight := taggedMatrix_moment α p (measurable_displacement o) (displacement_one o) b hp
  let e : WordLayerDomain G m → ℝ := fun z => Real.exp (b*totalLength (displacement o) (m+1) z.1)
  have he : Measurable e := Real.measurable_exp.comp ((measurable_lengthOf o m).const_mul b)
  have hb := timedWord_rate (durationMeasure m 9) (matrixAction α) (HaarLabel.measure μ)
    (stronglyMeasurable_taggedMatrix α p) (displacement o) (measurable_displacement o) b hweight.1
    hM hn hc hU (by norm_num : (0:ℝ) ≤ 9) (hweight.2.trans_le hMoment) m
    (durationMeasure_mass_le m (by norm_num : (0:ℝ) ≤ 9)) (fun z => V*e z)
    (he.const_mul V).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [abs_of_nonneg (mul_nonneg hV (Real.exp_pos _).le)])
  have hm := (baseLayer_spec α o p b hp m).1
  refine (mul_le_mul_right hm (ENNReal.ofReal V)).trans ?_
  rw [← ENNReal.ofReal_mul hV]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_le_mul_of_nonneg_left hb.2 (show (0:ℝ) ≤ Fintype.card κ by positivity)
  have heq : (∫ z, ‖(V*e z) • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1‖
      ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9)) =
      V*(∫ z, ‖e z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1‖
      ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9)) := by
    rw [← integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    rw [mul_smul, norm_smul, Real.norm_of_nonneg hV]
  rw [heq] at h
  calc V*((Fintype.card κ:ℝ)*(∫ z, ‖e z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1‖
        ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9))) =
      (Fintype.card κ:ℝ)*(V*(∫ z, ‖e z • wordCoeff (matrixAction α) (taggedMatrix α p) (m+1) z.1‖
        ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9))) := by ring
    _ ≤ (Fintype.card κ:ℝ)*((U*M)*rowRate (Real.exp 1*(c*9*M)) n m) := h
    _ = _ := by ring

omit [T2Space G] in
theorem representsMatrixLayer_eq_of_ae {Y : Type*} [MeasurableSpace Y]
    {p : Matrix κ κ B} {m : ℕ} {k k' : WordLayerDomain G m → ℝ}
    {read read' : WordLayerDomain G m → Y} (hread : Measurable read) (hread' : Measurable read')
    {Q Q' : RowMeasure Y (Matrix κ κ B)}
    (hQ : RepresentsMatrixLayer α p m 9 k read Q) (hQ' : RepresentsMatrixLayer α p m 9 k' read' Q')
    (h : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
      k z = k' z ∧ (k z ≠ 0 → read z = read' z))
    (ha : ∀ᵐ t ∂durationMeasure m 9, let z : WordLayerDomain G m := (fun _ => HaarLabel.star,t)
      k z = k' z ∧ (k z ≠ 0 → read z = read' z)) : Q = Q' := by
  ext C hC i j
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [(hQ C hC i j).1, (hQ' C hC i j).1]
    let atom : (Fin m → NNReal) → WordLayerDomain G m := fun t => (fun _ => HaarLabel.star,t)
    have hm : Measurable atom := measurable_const.prodMk measurable_id
    have hF : MeasurableSet ((fun t => read (atom t)) ⁻¹' C) := hread.comp hm hC
    have hF' : MeasurableSet ((fun t => read' (atom t)) ⁻¹' C) := hread'.comp hm hC
    change (∫ t in (fun t => read (atom t)) ⁻¹' C, k (atom t) • (scalarMatrix α p ^ (m+1)) i j ∂durationMeasure m 9) =
      ∫ t in (fun t => read' (atom t)) ⁻¹' C, k' (atom t) • (scalarMatrix α p ^ (m+1)) i j ∂durationMeasure m 9
    rw [← MeasureTheory.integral_indicator hF, ← MeasureTheory.integral_indicator hF']
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ha] with t ht
    change k (atom t) = k' (atom t) ∧ (k (atom t) ≠ 0 → read (atom t) = read' (atom t)) at ht
    by_cases hz : k (atom t) = 0
    · have hz' := ht.1.symm.trans hz
      by_cases hmem : t ∈ (fun t => read (atom t)) ⁻¹' C <;>
        by_cases hmem' : t ∈ (fun t => read' (atom t)) ⁻¹' C <;>
        simp [Set.indicator, hmem, hmem', hz, hz']
    · have he := ht.2 hz
      by_cases hmem : t ∈ (fun t => read (atom t)) ⁻¹' C
      · have hmem' : t ∈ (fun t => read' (atom t)) ⁻¹' C := by
          change read' (atom t) ∈ C
          rw [← he]
          exact hmem
        rw [indicator_of_mem hmem, indicator_of_mem hmem', ht.1]
      · have hmem' : t ∉ (fun t => read' (atom t)) ⁻¹' C := by
          change read' (atom t) ∉ C
          rw [← he]
          exact hmem
        rw [indicator_of_notMem hmem, indicator_of_notMem hmem']
  · intro E hE
    let P := HaarLabel.ofGroup '' E
    have hP : MeasurableSet P := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hE
    have he : HaarLabel.ofGroup ⁻¹' P = E := preimage_image_eq E Sum.inr_injective
    rw [← he, (hQ C hC i j).2 P hP, (hQ' C hC i j).2 P hP]
    have hp : MeasurableSet ((fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P) :=
      ((measurable_taggedEndpoint _).comp measurable_fst) hP
    rw [← MeasureTheory.integral_indicator ((hread hC).inter hp),
      ← MeasureTheory.integral_indicator ((hread' hC).inter hp)]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h] with z hz
    by_cases hk : k z = 0
    · have hk' := hz.1.symm.trans hk
      by_cases hc : z ∈ read ⁻¹' C ∩ (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P <;>
        by_cases hc' : z ∈ read' ⁻¹' C ∩ (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P <;>
        simp [Set.indicator, hc, hc', hk, hk']
    · have hr := hz.2 hk
      by_cases hc : z ∈ read ⁻¹' C ∩ (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P
      · have hc' : z ∈ read' ⁻¹' C ∩ (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P :=
          ⟨by change read' z ∈ C; rw [← hr]; exact hc.1, hc.2⟩
        rw [indicator_of_mem hc, indicator_of_mem hc', hz.1]
      · have hc' : z ∉ read' ⁻¹' C ∩ (fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1) ⁻¹' P :=
          fun h' => hc ⟨by change read z ∈ C; rw [hr]; exact h'.1, h'.2⟩
        rw [indicator_of_notMem hc, indicator_of_notMem hc']

end Bost.Index
