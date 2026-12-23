module

public import Bost.LocallyCompact.HaarFlatResidual
public import Bost.LocallyCompact.HaarTaggedWordRows
public import Bost.LocallyCompact.HaarTaggedMerge

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An.Kernel

variable {𝕜 G A Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "ν" => HaarLabel.measure μ
local notation "ξ" => wordMeasure (HaarLabel.measure μ) 2

omit [T2Space G] in
private theorem wordCoeff_two (p : B) (u : Fin 2 → HaarLabel G) :
    wordCoeff (unitizationAction α) (taggedCoefficient α p) 2 u =
      taggedPairCoefficient α p p (MeasurableEquiv.finTwoArrow u) := by
  simp only [wordCoeff,List.ofFn_succ,List.ofFn_zero,coefficient,map_one,mul_one]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem taggedEndpoint_two (u : Fin 2 → HaarLabel G) :
    taggedEndpoint 2 u = HaarLabel.mul (u 0) (u 1) := by
  simp only [taggedEndpoint,List.ofFn_succ,List.ofFn_zero,endpoint,HaarLabel.mul_star]
  rfl

private theorem integrable_wordCoeff_two (p : B) :
    Integrable (wordCoeff (unitizationAction α) (taggedCoefficient α p) 2) ξ := by
  have h := (measurePreserving_finTwoArrow ν).integrable_comp_of_integrable (integrable_taggedPairCoefficient α p p)
  simpa only [Function.comp_def,← wordCoeff_two α p] using h

private theorem integral_flatResidual_word_set (p : B) (hp : p*p = p) {E : Set (HaarLabel G)}
    (hE : MeasurableSet E) :
    (∫ z in (fun z : (Fin 2 → HaarLabel G) × (Fin 1 → NNReal) => taggedEndpoint 2 z.1) ⁻¹' E,
      (-deriv cut (z.2 0:ℝ)) • wordCoeff (unitizationAction α) (taggedCoefficient α p) 2 z.1
      ∂(Measure.prod ξ (durationMeasure 1 9))) = ∫ g in E, taggedCoefficient α p g ∂ν := by
  let F := wordCoeff (unitizationAction α) (taggedCoefficient α p) 2
  let k := fun t : Fin 1 → NNReal => -deriv cut (t 0:ℝ)
  have hset : (fun z : (Fin 2 → HaarLabel G) × (Fin 1 → NNReal) => taggedEndpoint 2 z.1) ⁻¹' E =
      (taggedEndpoint 2 ⁻¹' E) ×ˢ univ := by ext z; simp
  rw [hset]
  change (∫ z in (taggedEndpoint 2 ⁻¹' E) ×ˢ univ, k z.2 • F z.1 ∂(Measure.prod ξ (durationMeasure 1 9))) = _
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  calc
    _ = (∫ z : (Fin 1 → NNReal) × (Fin 2 → HaarLabel G), k z.1 • F z.2
        ∂((durationMeasure 1 9).prod (Measure.restrict ξ (taggedEndpoint 2 ⁻¹' E)))) :=
      integral_prod_swap (fun z : (Fin 1 → NNReal) × (Fin 2 → HaarLabel G) => k z.1 • F z.2)
    _ = _ := ?_
  rw [integral_prod_smul,show (∫ t, k t ∂durationMeasure 1 9) = 1 from integral_flatResidual_duration,one_smul]
  let β := fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2
  have hP : taggedEndpoint 2 ⁻¹' E = MeasurableEquiv.finTwoArrow ⁻¹' (β ⁻¹' E) := by
    ext u
    change taggedEndpoint 2 u ∈ E ↔ HaarLabel.mul (u 0) (u 1) ∈ E
    rw [taggedEndpoint_two]
  change (∫ u in taggedEndpoint 2 ⁻¹' E, wordCoeff (unitizationAction α) (taggedCoefficient α p) 2 u ∂ξ) = _
  simp_rw [wordCoeff_two α p,hP]
  rw [(measurePreserving_finTwoArrow ν).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (taggedPairCoefficient α p p) (β ⁻¹' E)]
  rw [← integral_taggedPair_set α p p hE,hp]

theorem exists_flatResidualRow (p : B) (hp : p*p = p)
    (read : (Fin 2 → HaarLabel G) × (Fin 1 → NNReal) → Y) (hread : Measurable read) :
    ∃ Q : VectorMeasure Y B, Q univ = p ∧
      ∀ C : Set Y, MeasurableSet C →
        scalarQuotient 𝕜 (Q C) =
          ∫ t in (fun t => read ((fun _ => HaarLabel.star),t)) ⁻¹' C,
            (-deriv cut (t 0:ℝ)) • scalarQuotient 𝕜 p ∂durationMeasure 1 9 ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp (Q C)).snd g ∂μ) =
            ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint 2 z.1) ⁻¹' E,
              (-deriv cut (z.2 0:ℝ)) • (ofLp (wordCoeff (unitizationAction α) (taggedCoefficient α p) 2 z.1)).snd
                ∂(Measure.prod ξ (durationMeasure 1 9)) := by
  let K := fun z : (Fin 2 → HaarLabel G) × (Fin 1 → NNReal) =>
    (-deriv cut (z.2 0:ℝ)) • wordCoeff (unitizationAction α) (taggedCoefficient α p) 2 z.1
  have hI : Integrable K (Measure.prod ξ (durationMeasure 1 9)) :=
    (integrable_flatResidual_duration.smul_prod (integrable_wordCoeff_two α p)).swap
  obtain ⟨Q,_,hQ⟩ := exists_taggedWordRow α (durationMeasure 1 9) p 2 (fun z => -deriv cut (z.2 0:ℝ)) hI read hread
  have hs : (scalarQuotient 𝕜 p)^2 = scalarQuotient 𝕜 p := by rw [pow_two,← map_mul,hp]
  have q (C : Set Y) (hC : MeasurableSet C) := hQ C hC
  simp only [hs] at q
  refine ⟨Q,?_,fun C hC => ⟨(q C hC).1,fun E hE => (q C hC).2 E hE⟩⟩
  apply unitizedHaar_ext_of_setIntegral α
  · simpa only [preimage_univ,setIntegral_univ,integral_smul_const,integral_flatResidual_duration,one_smul]
      using (q univ MeasurableSet.univ).1
  · intro V hV
    let E : Set (HaarLabel G) := HaarLabel.ofGroup '' V
    have hE : MeasurableSet E := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
    have hpV : HaarLabel.ofGroup ⁻¹' E = V :=
      HaarLabel.measurableEmbedding_ofGroup.injective.preimage_image V
    let L := (idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ
    have hpred : MeasurableSet ((fun z : (Fin 2 → HaarLabel G) × (Fin 1 → NNReal) => taggedEndpoint 2 z.1) ⁻¹' E) :=
      ((measurable_taggedEndpoint 2).comp measurable_fst) hE
    have hR := congrArg L (integral_flatResidual_word_set α p hp hE)
    rw [← L.integral_comp_comm (hI.integrableOn),
      ← L.integral_comp_comm ((integrable_taggedCoefficient α p).integrableOn)] at hR
    have hz : (∫ g in E, L (taggedCoefficient α p g) ∂ν) = ∫ g in V, (ofLp p).snd g ∂μ := by
      have hE' : E.indicator (fun g => L (taggedCoefficient α p g)) HaarLabel.star = 0 := by
        rw [indicator_of_notMem (by rintro ⟨g,_,hg⟩; cases hg)]
      rw [← integral_indicator hE]
      rw [HaarLabel.integral_split (((L.integrable_comp (integrable_taggedCoefficient α p))).indicator hE)
        ((L.continuous.comp_stronglyMeasurable (stronglyMeasurable_taggedCoefficient α p)).indicator hE),hE',zero_add]
      rw [← integral_indicator hV]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      have hmem : HaarLabel.ofGroup g ∈ E ↔ g ∈ V := by exact Set.ext_iff.mp hpV g
      by_cases hg : g ∈ V
      · simp only [indicator_of_mem hg,indicator_of_mem (hmem.mpr hg),taggedCoefficient_ofGroup]; rfl
      · simp only [indicator_of_notMem hg,indicator_of_notMem (fun h => hg (hmem.mp h))]
    have hrow := (q univ MeasurableSet.univ).2 E hE
    simp only [preimage_univ,univ_inter,hpV] at hrow
    exact hrow.trans (hR.trans hz)

end Bost.LocallyCompact.HaarWords
