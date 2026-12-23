module

public import Bost.LocallyCompact.CosetKernelEntry
public import Bost.LocallyCompact.VectorKernelSeries
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped NNReal ENNReal Classical

namespace Bost.LocallyCompact

variable {𝕜 G A X Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MulAction G X] [TopologicalSpace X]
  [ContinuousSMul G X] [Countable X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

variable {m l : ℕ}

local instance : NormedAlgebra ℝ (BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :=
  NormedAlgebra.restrictScalars ℝ 𝕜 _

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private theorem setIntegral_prod_smul_const {M T : Type*} [MeasurableSpace M] [MeasurableSpace T]
    (ν : Measure M) [SFinite ν] (τ : Measure T) [SFinite τ]
    (χ : T → ℝ) (f : M → A) {B : Set M} {D : Set T}
    (hf : Integrable (fun z : M × T => χ z.2 • f z.1) (ν.prod τ)) :
    (∫ z in B ×ˢ D, χ z.2 • f z.1 ∂ν.prod τ) =
      (∫ t in D, χ t ∂τ) • ∫ u in B, f u ∂ν := by
  rw [← Measure.prod_restrict]
  have h : Integrable (fun z : M × T => χ z.2 • f z.1)
      ((ν.restrict B).prod (τ.restrict D)) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn
  rw [integral_prod _ h]
  simp_rw [integral_smul_const, MeasureTheory.integral_smul]

def wordBlockRow (τ : Measure (Fin m → NNReal)) (χ : (Fin m → NNReal) → ℝ)
    (readColumn : (Fin m → NNReal) → Y)
    (P : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :
    VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :=
  (τ.withDensityᵥ (fun t => χ t • P)).map readColumn

omit [T2Space G] in
theorem wordBlockRow_apply (τ : Measure (Fin m → NNReal)) (χ : (Fin m → NNReal) → ℝ)
    (hχ : Integrable χ τ) {readColumn : (Fin m → NNReal) → Y} (hread : Measurable readColumn)
    (P : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) {D : Set Y} (hD : MeasurableSet D) :
    wordBlockRow α μ τ χ readColumn P D = (∫ t in readColumn ⁻¹' D, χ t ∂τ) • P := by
  rw [wordBlockRow,VectorMeasure.map_apply _ hread hD,
    withDensityᵥ_apply (hχ.smul_const P) (hread hD),integral_smul_const]

omit [T2Space G] in
theorem variation_wordBlockRow_le (τ : Measure (Fin m → NNReal)) (χ : (Fin m → NNReal) → ℝ)
    (hχ : Integrable χ τ) {readColumn : (Fin m → NNReal) → Y} (hread : Measurable readColumn)
    (P : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :
    (wordBlockRow α μ τ χ readColumn P).variation univ ≤
      ENNReal.ofReal ((∫ t, |χ t| ∂τ)*‖P‖) := by
  let d := fun t => ENNReal.ofReal (|χ t| * ‖P‖)
  let ν := (τ.withDensity d).map readColumn
  have hν : ν univ = ENNReal.ofReal ((∫ t, |χ t| ∂τ)*‖P‖) := by
    rw [Measure.map_apply hread MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
      restrict_univ, ← ofReal_integral_eq_lintegral_ofReal]
    · exact congrArg ENNReal.ofReal (integral_mul_const _ _)
    · exact hχ.abs.mul_const _
    · exact ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  rw [← hν]
  apply variation_apply_le_of_forall_enorm_le MeasurableSet.univ
  intro E hE _
  rw [wordBlockRow_apply α μ τ χ hχ hread P hE,← ofReal_norm,Measure.map_apply hread hE,
    withDensity_apply _ (hread hE),← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [norm_smul,Real.norm_eq_abs,integral_mul_const]
    exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (norm_nonneg _)
  · exact (hχ.abs.mul_const _).integrableOn
  · exact ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem exists_cosetRowSeries (degree : ℕ → ℕ)
    (τ : ∀ k, Measure (Fin (degree k) → NNReal))
    (χ : ∀ k, (Fin (degree k) → NNReal) → ℝ) (hχ : ∀ k, Integrable (χ k) (τ k))
    (readColumn : ∀ k, (Fin (degree k) → NNReal) → Y) (hread : ∀ k, Measurable (readColumn k))
    (P : ℕ → BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (hs : Summable fun k => (∫ t, |χ k t| ∂τ k)*‖P k‖) :
    ∃ Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)),
      Q.variation univ ≤ ENNReal.ofReal (∑' k, (∫ t, |χ k t| ∂τ k)*‖P k‖) ∧
      ∀ E : Set Y, MeasurableSet E →
        Q E = ∑' k, (∫ t in readColumn k ⁻¹' E, χ k t ∂τ k) • P k := by
  let K := fun k => wordBlockRow α μ (τ k) (χ k) (readColumn k) (P k)
  let C := fun k => (∫ t, |χ k t| ∂τ k)*‖P k‖
  have hC (k : ℕ) : 0 ≤ C k := mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (norm_nonneg _)
  have hK (k : ℕ) : (K k).variation univ ≤ ENNReal.ofReal (C k) :=
    variation_wordBlockRow_le α μ (τ k) (χ k) (hχ k) (hread k) (P k)
  refine ⟨VectorKernelSampling.rowSeries K C hC hK hs,
    VectorKernelSampling.variation_rowSeries_le K C hC hK hs,fun E hE => ?_⟩
  rw [VectorKernelSampling.rowSeries_apply]
  exact tsum_congr fun k => wordBlockRow_apply α μ (τ k) (χ k) (hχ k) (hread k) (P k) hE

theorem exists_cosetWordBlockCoefficient (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l)
    (b : 𝕜) (f : (Fin (m+1) → HaarLabel G) → A)
    (hf : Integrable f (HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)))
    (hf₀ : f (fun _ => HaarLabel.star) = 0) :
    let B := labelBlock o initial k
    let ν := HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      ‖P‖ ≤ ‖B.indicator (fun _ => b) (fun _ => HaarLabel.star)‖ + ∫ u in B, ‖f u‖ ∂ν ∧
      ∀ (τ : Measure (Fin m → NNReal)) [SFinite τ] (χ : (Fin m → NNReal) → ℝ), Integrable χ τ →
        ∀ {readColumn : (Fin m → NNReal) → Y}, Measurable readColumn →
        Integrable (fun z => χ z.2 • f z.1) (ν.prod τ) →
      ∀ D : Set Y, MeasurableSet D →
        let Q := wordBlockRow α μ τ χ readColumn P D
        scalarQuotient 𝕜 Q =
          ∫ t in (fun t => ((fun _ => HaarLabel.star),t)) ⁻¹' (cosetColumnCell (G := G) o initial k readColumn D),
            χ t • b ∂τ ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp Q).snd g ∂μ) =
            ∫ z in cosetColumnCell (G := G) o initial k readColumn D ∩
              (fun z => HaarWords.taggedEndpoint (m+1) z.1) ⁻¹' E, χ z.2 • f z.1 ∂ν.prod τ := by
  dsimp only
  let B := labelBlock (G := G) o initial k
  let ν := HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)
  have hB := measurableSet_labelBlock (G := G) o initial k
  obtain ⟨P,hP,hn,he⟩ := HaarWords.exists_unitized_word_on α μ (m+1) b f hf hf₀ hB
  refine ⟨P,hn,?_⟩
  intro τ _ χ hχ readColumn hread hjoint D hD
  let C := readColumn ⁻¹' D
  let r := ∫ t in C, χ t ∂τ
  rw [wordBlockRow_apply α μ τ χ hχ hread P hD]
  constructor
  · change scalarQuotient 𝕜 ((algebraMap ℝ 𝕜 r) • P) = _
    rw [_root_.map_smul,algebraMap_smul,hP]
    by_cases h : (fun _ : Fin (m+1) => (HaarLabel.star : HaarLabel G)) ∈ B
    · have hc : (fun t => ((fun _ : Fin (m+1) => (HaarLabel.star : HaarLabel G)),t)) ⁻¹'
        cosetColumnCell (G := G) o initial k readColumn D = C := by
        ext t
        simp [cosetColumnCell,B,C,h]
      rw [hc, integral_smul_const, Set.indicator_of_mem h]
    · have hc : (fun t => ((fun _ : Fin (m+1) => (HaarLabel.star : HaarLabel G)),t)) ⁻¹'
        cosetColumnCell (G := G) o initial k readColumn D = ∅ := by
        ext t
        simp [cosetColumnCell,B,h]
      rw [hc, MeasureTheory.setIntegral_empty, Set.indicator_of_notMem h, smul_zero]
  · intro E hE
    let V := HaarWords.taggedEndpoint (m+1) ⁻¹' E
    have hc : cosetColumnCell (G := G) o initial k readColumn D ∩
        (fun z => HaarWords.taggedEndpoint (m+1) z.1) ⁻¹' E = (B ∩ V) ×ˢ C := by
      ext z
      simp [cosetColumnCell,B,V,C,and_assoc,and_left_comm,and_comm]
    rw [hc, setIntegral_prod_smul_const ν τ χ f hjoint, ← he E hE]
    change (∫ g in HaarLabel.ofGroup ⁻¹' E, ((algebraMap ℝ 𝕜 r) • (ofLp P).snd :
      HaarCrossedProduct α μ) g ∂μ) = _
    have hsmul := HaarCrossedProduct.coe_smul (algebraMap ℝ 𝕜 r) (ofLp P).snd
    rw [integral_congr_ae (ae_restrict_of_ae hsmul)]
    simp only [Pi.smul_apply,algebraMap_smul,MeasureTheory.integral_smul,r]

theorem exists_cosetWordBlockRow (o : X) (initial : Fin (l+1) → X) (k : LabelKey X m l)
    (τ : Measure (Fin m → NNReal)) [SFinite τ] (χ : (Fin m → NNReal) → ℝ) (hχ : Integrable χ τ)
    {readColumn : (Fin m → NNReal) → Y} (hread : Measurable readColumn)
    (b : 𝕜) (f : (Fin (m+1) → HaarLabel G) → A)
    (hf : Integrable f (HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)))
    (hf₀ : f (fun _ => HaarLabel.star) = 0)
    (hjoint : Integrable (fun z => χ z.2 • f z.1)
      ((HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)).prod τ)) :
    let B := labelBlock o initial k
    let ν := HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      ‖P‖ ≤ ‖B.indicator (fun _ => b) (fun _ => HaarLabel.star)‖ + ∫ u in B, ‖f u‖ ∂ν ∧
      ∀ D : Set Y, MeasurableSet D →
        let Q := wordBlockRow α μ τ χ readColumn P D
        scalarQuotient 𝕜 Q =
          ∫ t in (fun t => ((fun _ => HaarLabel.star),t)) ⁻¹' (cosetColumnCell (G := G) o initial k readColumn D),
            χ t • b ∂τ ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp Q).snd g ∂μ) =
            ∫ z in cosetColumnCell (G := G) o initial k readColumn D ∩
              (fun z => HaarWords.taggedEndpoint (m+1) z.1) ⁻¹' E, χ z.2 • f z.1 ∂ν.prod τ := by
  obtain ⟨P,hn,hP⟩ := exists_cosetWordBlockCoefficient (Y := Y) α μ o initial k b f hf hf₀
  exact ⟨P,hn,hP τ χ hχ hread hjoint⟩

omit [T2Space G] in
theorem summable_norm_cosetWordBlockCoefficient (o : X) (initial : Fin (l+1) → X) (b : 𝕜)
    (f : (Fin (m+1) → HaarLabel G) → A)
    (hf : Integrable f (HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)))
    (P : LabelKey X m l → BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (hP : ∀ k, ‖P k‖ ≤ ‖(labelBlock (G := G) o initial k).indicator (fun _ => b) (fun _ => HaarLabel.star)‖ +
      ∫ u in labelBlock o initial k, ‖f u‖ ∂HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)) :
    (Summable fun k => ‖P k‖) ∧ (∑' k, ‖P k‖) ≤ ‖b‖+∫ u, ‖f u‖ ∂HaarWords.wordMeasure (HaarLabel.measure μ) (m+1) := by
  let ν := HaarWords.wordMeasure (HaarLabel.measure μ) (m+1)
  let atom : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
  let a := labelKey o initial atom
  have hscalar : HasSum (fun k : LabelKey X m l => ‖(labelBlock o initial k).indicator (fun _ => b) atom‖) ‖b‖ := by
    refine (hasSum_ite_eq a ‖b‖).congr_fun fun k => ?_
    by_cases h : a = k
    · subst k
      simp [labelBlock,a]
    · have hn : atom ∉ labelBlock o initial k := fun hk => h (Set.mem_singleton_iff.mp hk)
      rw [ite_eq_right (Ne.symm h),indicator_of_notMem hn,norm_zero]
  have hHaar : HasSum (fun k : LabelKey X m l => ∫ u in labelBlock o initial k, ‖f u‖ ∂ν) (∫ u, ‖f u‖ ∂ν) := by
    have hu := hasSum_integral_iUnion (fun k => measurableSet_labelBlock (G := G) o initial k)
      (pairwiseDisjoint_labelBlock (G := G) o initial) hf.norm.integrableOn
    simpa only [iUnion_labelBlock,MeasureTheory.setIntegral_univ] using hu
  have h := hscalar.add hHaar
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (P k)) hP h.summable
  exact ⟨hs,(hs.tsum_le_tsum hP h.summable).trans_eq h.tsum_eq⟩

end Bost.LocallyCompact
