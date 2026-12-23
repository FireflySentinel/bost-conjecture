module

public import Bost.Index.KernelComparison

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.LocallyCompact Bost.LocallyCompact.HaarCrossedProduct Bost.LocallyCompact.HaarWords Bost.Bounds
  Bost.Analytic Bost.LocallyCompact.VectorKernelSampling Bost.Finite

variable {G : Type*} {A : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {d : ℕ}

local notation "B" => BanachUnitization ℂ (HaarCrossedProduct α μ)
local notation "D" => Matrix (Fin d) (Fin d) B
local instance cutsRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ _

omit [T2Space G] in
theorem endpointIntegral_sub_restrict {F V : Set G} (hF : MeasurableSet F) (a : B) :
    haarEndpointIntegral α μ V (a-restrictUnitized hF a) = haarEndpointIntegral α μ (V \ F) a := by
  rw [map_sub]
  change (∫ g in V, (ofLp a).snd g ∂μ) - ∫ g in V, (ofLp (restrictUnitized hF a)).snd g ∂μ = _
  rw [snd_restrictUnitized, MeasureTheory.integral_congr_ae
    (ae_restrict_of_ae (s := V) (coe_restrictSupport hF (ofLp a).snd)),
    ← integral_sub ((HaarCrossedProduct.integrable (ofLp a).snd).integrableOn)
      (((HaarCrossedProduct.integrable (ofLp a).snd).indicator hF).integrableOn)]
  change (∫ g in V, (ofLp a).snd g - F.indicator (fun k => (ofLp a).snd k) g ∂μ) =
    ∫ g in V \ F, (ofLp a).snd g ∂μ
  rw [show (fun g => (ofLp a).snd g - F.indicator (fun k => (ofLp a).snd k) g) =
      Fᶜ.indicator (fun k => (ofLp a).snd k) from funext fun g => by
    by_cases hg : g ∈ F <;> simp [hg]]
  rw [MeasureTheory.integral_indicator hF.compl, Measure.restrict_restrict hF.compl, inter_comm]
  rfl

open scoped Classical in
omit [T2Space G] in
theorem represented_discard_apply {Y : Type*} [MeasurableSpace Y] {p : D} {m : ℕ}
    {f fD : WordLayerDomain G m → ℝ} {read : WordLayerDomain G m → Y} (hr : Measurable read)
    {P Q : RowMeasure Y D} (hP : RepresentsMatrixLayer α p m 9 f read P)
    (hQ : RepresentsMatrixLayer α p m 9 fD read Q) {C : Set Y} (hC : MeasurableSet C)
    {F : Set G} (hF : MeasurableSet F)
    (hmask : ∀ z, read z ∈ C → fD z = if groupEndpoint (m+1) z.1 ∈ F then 0 else f z) :
    P C-blockCut hF (P C) = Q C := by
  ext i j
  change P C i j - restrictUnitized hF (P C i j) = Q C i j
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [map_sub, scalarQuotient_restrictUnitized, (hQ C hC i j).1, (hP C hC i j).1]
    let atom : (Fin m → NNReal) → WordLayerDomain G m := fun t => (fun _ => HaarLabel.star,t)
    have hm : Measurable atom := measurable_const.prodMk measurable_id
    have hpre : MeasurableSet ((fun t => read (atom t)) ⁻¹' C) := hr.comp hm hC
    have he (t : Fin m → NNReal) : groupEndpoint (m+1) (atom t).1 = 1 := by
      change HaarLabel.groupValue (taggedEndpoint (m+1) (fun _ => HaarLabel.star)) = 1
      rw [(taggedEndpoint_eq_star_iff (fun _ : Fin (m+1) => (HaarLabel.star : HaarLabel G))).mpr rfl]
      rfl
    by_cases hf : (1:G) ∈ F
    · rw [ite_eq_left hf, sub_self, eq_comm]
      refine (setIntegral_congr_fun hpre fun t ht => ?_).trans (integral_zero _ _)
      change fD (atom t) • _ = (0:ℂ)
      rw [hmask (atom t) ht, he, ite_eq_left hf, zero_smul]
    · rw [ite_eq_right hf, sub_zero]
      apply setIntegral_congr_fun hpre
      intro t ht
      change f (atom t) • _ = fD (atom t) • _
      rw [hmask (atom t) ht, he, ite_eq_right hf]
  · intro V hV
    let E := HaarLabel.ofGroup '' V
    let E' := HaarLabel.ofGroup '' (V \ F)
    have hE : MeasurableSet E := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
    have hE' : MeasurableSet E' := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr (hV.diff hF)
    have hv : HaarLabel.ofGroup ⁻¹' E = V := preimage_image_eq _ Sum.inr_injective
    have hv' : HaarLabel.ofGroup ⁻¹' E' = V \ F := preimage_image_eq _ Sum.inr_injective
    change haarEndpointIntegral α μ V (P C i j-restrictUnitized hF (P C i j)) =
      haarEndpointIntegral α μ V (Q C i j)
    rw [endpointIntegral_sub_restrict]
    change (∫ g in V \ F, (ofLp (P C i j)).snd g ∂μ) = ∫ g in V, (ofLp (Q C i j)).snd g ∂μ
    rw [← hv', ← hv, (hQ C hC i j).2 E hE, (hP C hC i j).2 E' hE']
    let π := fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1
    have hπ : Measurable π := (measurable_taggedEndpoint _).comp measurable_fst
    rw [← MeasureTheory.integral_indicator ((hr hC).inter (hπ hE')),
      ← MeasureTheory.integral_indicator ((hr hC).inter (hπ hE))]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    have hEsub : E' ⊆ E := Set.image_mono Set.sdiff_subset
    by_cases h : z ∈ read ⁻¹' C ∩ π ⁻¹' E
    · have hc : read z ∈ C := h.1
      obtain ⟨g,hg,heg⟩ := h.2
      have he : groupEndpoint (m+1) z.1 = g := by
        change HaarLabel.groupValue (π z) = g
        rw [← heg]
        rfl
      by_cases hf : g ∈ F
      · have hz : z ∉ read ⁻¹' C ∩ π ⁻¹' E' := by
          rintro ⟨_,k,hk,hke⟩
          have hkg : k = g := Sum.inr_injective (hke.trans heg.symm)
          exact hk.2 (hkg ▸ hf)
        rw [indicator_of_mem h,indicator_of_notMem hz,hmask z hc,he,ite_eq_left hf,zero_smul]
        rfl
      · have hz : z ∈ read ⁻¹' C ∩ π ⁻¹' E' := ⟨h.1,g,⟨hg,hf⟩,heg⟩
        rw [indicator_of_mem h,indicator_of_mem hz,hmask z hc,he,ite_eq_right hf]
    · have hz : z ∉ read ⁻¹' C ∩ π ⁻¹' E' := fun h' => h ⟨h'.1,hEsub h'.2⟩
      rw [indicator_of_notMem h,indicator_of_notMem hz]

def discardEntryCLM {F : Set G} (hF : MeasurableSet F) : B →L[ℂ] B := by
  classical
  let L : B →ₗ[ℂ] B := {
    toFun := fun a => a-restrictUnitized hF a
    map_add' := fun a b => by
      apply unitizedHaar_ext_of_setIntegral α μ
      · rw [_root_.map_add, map_sub, scalarQuotient_restrictUnitized, _root_.map_add,
          map_sub, map_sub, scalarQuotient_restrictUnitized, scalarQuotient_restrictUnitized]
        split_ifs <;> simp
      · intro V hV
        change haarEndpointIntegral α μ V ((a+b)-restrictUnitized hF (a+b)) =
          haarEndpointIntegral α μ V ((a-restrictUnitized hF a)+(b-restrictUnitized hF b))
        rw [_root_.map_add, endpointIntegral_sub_restrict, endpointIntegral_sub_restrict,
          endpointIntegral_sub_restrict, _root_.map_add]
    map_smul' := fun c a => by
      apply unitizedHaar_ext_of_setIntegral α μ
      · rw [map_sub, scalarQuotient_restrictUnitized, _root_.map_smul, _root_.map_smul, map_sub,
          scalarQuotient_restrictUnitized]
        split_ifs <;> simp
      · intro V hV
        change haarEndpointIntegral α μ V ((c • a)-restrictUnitized hF (c • a)) =
          haarEndpointIntegral α μ V (c • (a-restrictUnitized hF a))
        rw [_root_.map_smul, endpointIntegral_sub_restrict, endpointIntegral_sub_restrict, _root_.map_smul] }
  refine L.mkContinuous 1 fun a => ?_
  change ‖a-restrictUnitized hF a‖ ≤ 1*‖a‖
  rw [one_mul,norm_sub_restrictUnitized,unitization_norm_def]
  apply add_le_add
  · change (if (1:G) ∈ F then 0 else ‖(ofLp a).fst‖) ≤ ‖(ofLp a).fst‖
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · rw [HaarCrossedProduct.norm_eq]
    exact setIntegral_le_integral (HaarCrossedProduct.integrable (ofLp a).snd).norm (ae_of_all _ fun _ => norm_nonneg _)

omit [T2Space G] in
theorem discardEntryCLM_apply {F : Set G} (hF : MeasurableSet F) (a : B) :
    discardEntryCLM α hF a = a-restrictUnitized hF a := rfl

def discardMatrixCLM {F : Set G} (hF : MeasurableSet F) : D →L[ℂ] D := by
  classical
  let L : D →ₗ[ℂ] D := {
    toFun := fun a i j => discardEntryCLM α hF (a i j)
    map_add' := fun a b => Matrix.ext fun i j => _root_.map_add (discardEntryCLM α hF) _ _
    map_smul' := fun c a => Matrix.ext fun i j => _root_.map_smul (discardEntryCLM α hF) _ _ }
  refine L.mkContinuous 1 fun a => ?_
  rw [one_mul]
  apply Ell1.matrix_norm_le (norm_nonneg _)
  intro i
  refine (Finset.sum_le_sum fun j _ => ?_).trans (row_sum_le_norm a i)
  change ‖discardEntryCLM α hF (a i j)‖ ≤ ‖a i j‖
  rw [discardEntryCLM_apply,norm_sub_restrictUnitized,unitization_norm_def]
  apply add_le_add
  · change (if (1:G) ∈ F then 0 else ‖(ofLp (a i j)).fst‖) ≤ ‖(ofLp (a i j)).fst‖
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · rw [HaarCrossedProduct.norm_eq]
    exact setIntegral_le_integral (HaarCrossedProduct.integrable (ofLp (a i j)).snd).norm (ae_of_all _ fun _ => norm_nonneg _)

section Rows

open Bost.An Bost.An.Ops Bost.An.Kernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  {o : X} {ι : Type*} [Fintype ι]

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem maskedRows_discard {p : D} {b : ℝ}
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) (C : Conn G) (_ : C.RespectsCosetLabels o) (kind : ResidualKind)
    (n ζ κ : ℝ) {M : ℝ≥0}
    (hA : Admissible o (baseLayer α o p b hb) (rowCoefficient σ C kind n ζ κ b) M)
    (K : ℕ → ℝ) (hK : ∀ m J (y : RowIndex o) z, |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K m)
    (E : ι → Set (RowIndex o)) (F : ι → Set G) (hE : ∀ j, MeasurableSet (E j)) (hF : ∀ j, MeasurableSet (F j))
    (hd : Pairwise (Disjoint on E)) (y : RowIndex o) (j : ι) :
    let H := fun m J => discardedDomain m J E F
    let hD := hA.mask H (fun m J => measurableSet_discardedDomain m J E F hE hF)
    hA.rows.rows y (E j)-blockCut (hF j) (hA.rows.rows y (E j)) = hD.rows.rows y (E j) := by
  classical
  let H := fun m J => discardedDomain m J E F
  let hD := hA.mask H (fun m J => measurableSet_discardedDomain m J E F hE hF)
  let Λ := baseLayer α o p b hb
  let k := rowCoefficient (o := o) σ C kind n ζ κ b
  let kD := maskCoefficient k H
  let read (m : ℕ) (J : WordMark m) := readRow (G := G) o m J.val
  let L := discardMatrixCLM (d := d) (μ := μ) α (hF j)
  change hA.rows.rows y (E j)-blockCut (hF j) (hA.rows.rows y (E j)) = hD.rows.rows y (E j)
  have hsub (m : ℕ) (J : WordMark m) :
      L (layer (Λ m) (k m J) (fun p => read m J p.2) y (E j)) =
        layer (Λ m) (kD m J) (fun p => read m J p.2) y (E j) := by
    let k₁ := fun z : WordLayerDomain G m => k m J (y,z)
    let k₂ := fun z : WordLayerDomain G m => kD m J (y,z)
    have h₁ : Measurable k₁ := (hA.measurable m J).comp measurable_prodMk_left
    have h₂ : Measurable k₂ := (hD.measurable m J).comp measurable_prodMk_left
    have hK₂ (z : WordLayerDomain G m) : |k₂ z| ≤ K m := by
      by_cases hz : z ∈ H m J
      · simpa [k₂,kD,maskCoefficient,hz,k] using hK m J y z
      · simp [k₂,kD,maskCoefficient,hz]
        exact (abs_nonneg _).trans (hK m J y z)
    have hread := measurable_readRow (G := G) o m J.val
    have hP := represents_layer α o p b hb m h₁ (hK m J y) hread
    have hQ := represents_layer α o p b hb m h₂ hK₂ hread
    rw [show L (layer (Λ m) (k m J) (fun p => read m J p.2) y (E j)) =
      layer (Λ m) (k m J) (fun p => read m J p.2) y (E j) -
        blockCut (hF j) (layer (Λ m) (k m J) (fun p => read m J p.2) y (E j)) by rfl]
    apply represented_discard_apply α hread hP hQ (hE j) (hF j)
    intro z hz
    by_cases hl : z ∈ LongSet m
    · have he : z ∈ H m J ↔ groupEndpoint (m+1) z.1 ∉ F j := by
        constructor
        · intro h
          obtain ⟨i,hi⟩ := mem_iUnion.mp h.2
          have e : i = j := by
            by_contra hn
            exact Set.disjoint_left.mp (hd hn) hi.1 hz
          subst i
          exact hi.2
        · intro h
          exact ⟨hl,mem_iUnion.mpr ⟨j,hz,h⟩⟩
      by_cases hf : groupEndpoint (m+1) z.1 ∈ F j
      · have hn : z ∉ H m J := fun h => he.mp h hf
        simp [k₂,kD,maskCoefficient,hn,hf]
      · simp [k₂,kD,maskCoefficient,he.mpr hf,hf,k₁]
    · have he : z ∉ H m J := fun h => hl h.1
      have hzero : k₁ z = 0 := by
        simp [k₁,k,rowCoefficient,hl]
      simp [k₂,kD,maskCoefficient,he,hzero]
  have hs : Summable (fun m => termRow o Λ k m y (E j)) := by
    refine Summable.of_norm_bounded (hA.summable y) fun m => ?_
    exact norm_apply_le_of_variation (termMass_nonneg o Λ k m y) (hA.variation_termRow_le m y) (E j)
  change L (hA.rows.rows y (E j)) = hD.rows.rows y (E j)
  rw [hA.rows_apply,hD.rows_apply]
  have he : Summable (fun m => ∑ J : WordMark m,
      layer (Λ m) (k m J) (fun p => read m J p.2) y (E j)) := by
    simpa only [termRow, FunLike.coe_sum, Finset.sum_apply, read] using hs
  change L (∑' m, ∑ J : WordMark m, layer (Λ m) (k m J) (fun p => read m J p.2) y (E j)) =
    ∑' m, ∑ J : WordMark m, layer (Λ m) (kD m J) (fun p => read m J p.2) y (E j)
  rw [L.map_tsum he]
  refine tsum_congr fun m => ?_
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun J _ => hsub m J

theorem sum_norm_measure_le {Y V ι : Type*} [MeasurableSpace Y] [NormedAddCommGroup V] [Fintype ι]
    (Q : VectorMeasure Y V) (E : ι → Set Y) (hE : ∀ j, MeasurableSet (E j)) (hd : Pairwise (Disjoint on E))
    {c : ℝ} (hc : 0 ≤ c) (hV : Q.variation univ ≤ ENNReal.ofReal c) : ∑ j, ‖Q (E j)‖ ≤ c := by
  have hsum : ∑ j, ‖Q (E j)‖ₑ ≤ ENNReal.ofReal c := by
    calc _ ≤ ∑ j, Q.variation (E j) := Finset.sum_le_sum fun j _ => enorm_measure_le_variation Q (E j)
      _ = Q.variation (⋃ j, E j) := by rw [measure_iUnion hd hE, tsum_fintype]
      _ ≤ _ := (measure_mono (subset_univ _)).trans hV
  have hsum' : ENNReal.ofReal (∑ j, ‖Q (E j)‖) ≤ ENNReal.ofReal c := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
    simpa only [ofReal_norm] using hsum
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hsum'

omit [IsIsometricSMul G X] in
theorem maskedRows_discard_bound {p : D} {b : ℝ}
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o) (kind : ResidualKind)
    (n ζ κ : ℝ) {M : ℝ≥0}
    (hA : Admissible o (baseLayer α o p b hb) (rowCoefficient σ C kind n ζ κ b) M)
    (K : ℕ → ℝ) (hK : ∀ m J (y : RowIndex o) z, |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K m)
    (E : ι → Set (RowIndex o)) (F : ι → Set G) (hE : ∀ j, MeasurableSet (E j)) (hF : ∀ j, MeasurableSet (F j))
    (hd : Pairwise (Disjoint on E)) (y : RowIndex o) {c : ℝ} (hc : 0 ≤ c)
    (P : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X) D) (Q : RowMeasure (MarkedWindow X) D)
    (hP : ∀ m J, RepresentsMatrixLayer α p m 9 ((discardedDomain m J E F).indicator (markedCoefficient σ C kind n ζ κ m J y))
      (markedRead y J) (P m J)) (hQ : ∀ E, Q E = ∑' m, (∑ J, P m J) E)
    (hT : Q.variation univ ≤ ENNReal.ofReal c) :
    ∑ j, ‖hA.rows.rows y (E j)-blockCut (hF j) (hA.rows.rows y (E j))‖ ≤ c := by
  classical
  let H := fun m J => discardedDomain m J E F
  have hH : ∀ m J, MeasurableSet (H m J) := fun m J => measurableSet_discardedDomain m J E F hE hF
  let hD := hA.mask H hH
  let QD := hD.rows.rows y
  have hmap := rows_eq_marked_masked α p hb σ C hC kind n ζ κ H hH hD y K
    (fun m J z => hK m J y z) Q P hP hQ
  have hemb := measurableEmbedding_rowEmbed o
  have heq := hemb.variation_map (μ := QD)
  have he := congrArg (fun ν : Measure (MarkedWindow X) => ν univ) heq
  change (QD.map rowEmbed).variation univ = (Measure.map rowEmbed QD.variation) univ at he
  rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ] at he
  have hV : QD.variation univ ≤ ENNReal.ofReal c := by
    rw [← he, show QD.map rowEmbed = Q from hmap]
    exact hT
  have hcut (j : ι) : hA.rows.rows y (E j)-blockCut (hF j) (hA.rows.rows y (E j)) = QD (E j) :=
    maskedRows_discard α hb σ C hC kind n ζ κ hA K hK E F hE hF hd y j
  calc _ = ∑ j, ‖QD (E j)‖ := Finset.sum_congr rfl fun j _ => congrArg norm (hcut j)
    _ ≤ _ := sum_norm_measure_le QD E hE hd hc hV

end Rows

end Bost.Index
