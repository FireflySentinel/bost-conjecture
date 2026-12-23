module

public import Bost.LocallyCompact.HaarJointRows
public import Bost.LocallyCompact.HaarTerminalCutoff

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal

namespace Bost.LocallyCompact.HaarWords

open HaarCrossedProduct

variable {𝕜 G A T ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  [MeasurableSpace T] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

theorem exists_jointFiniteColumnCut (τ : Measure T) [SFinite τ] (n : ℕ)
    (a : T → 𝕜) (f : (Fin n → HaarLabel G) × T → A) (ha : Integrable a τ)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0)
    (read : (Fin n → HaarLabel G) × T → ι) (hread : Measurable read)
    (E : ι → Set G) (hE : ∀ j, MeasurableSet (E j)) :
    let ν := (wordMeasure (HaarLabel.measure μ) n).prod τ
    let atom := fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)
    let U := {z | HaarLabel.groupValue (taggedEndpoint n z.1) ∈ E (read z)}
    ∃ Q Qcut : VectorMeasure ι B,
      (∀ j, Qcut {j} = restrictUnitized (hE j) (Q {j})) ∧
      ∑ j, ‖Q {j}-Qcut {j}‖ₑ ≤
        (∫⁻ t in atom ⁻¹' Uᶜ, ‖a t‖ₑ ∂τ)+(∫⁻ z in Uᶜ, ‖f z‖ₑ ∂ν) := by
  classical
  let ν := (wordMeasure (HaarLabel.measure μ) n).prod τ
  let atom := fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)
  let endpoint := fun z : (Fin n → HaarLabel G) × T => HaarLabel.groupValue (taggedEndpoint n z.1)
  let U := {z | endpoint z ∈ E (read z)}
  have hatom : Measurable atom := measurable_const.prodMk measurable_id
  have hend : Measurable endpoint := HaarLabel.measurable_groupValue.comp ((measurable_taggedEndpoint _).comp measurable_fst)
  have hU : MeasurableSet U := by
    have he : U = ⋃ j, read ⁻¹' {j} ∩ endpoint ⁻¹' E j := by
      ext z
      simp only [U,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
      exact ⟨fun hz => ⟨read z,rfl,hz⟩,fun ⟨j,hj,hz⟩ => by rwa [hj]⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => (hread (measurableSet_singleton j)).inter (hend (hE j))
  obtain ⟨Q,Qcut,hQ,hV⟩ := exists_jointColumnCut α μ τ n a f ha hf hf₀ read hread hU
  refine ⟨Q,Qcut,?_,?_⟩
  · intro j
    have hJ : MeasurableSet ({j} : Set ι) := measurableSet_singleton j
    obtain ⟨hq,hqcut,hideal⟩ := hQ {j} hJ
    have he (t : T) : endpoint (atom t) = 1 := by
      change HaarLabel.groupValue (taggedEndpoint n (fun _ => HaarLabel.star)) = 1
      rw [(taggedEndpoint_eq_star_iff (fun _ : Fin n => (HaarLabel.star : HaarLabel G))).mpr rfl]
      rfl
    apply unitizedHaar_ext_of_setIntegral α μ
    · rw [HaarCrossedProduct.scalarQuotient_restrictUnitized,hqcut,hq]
      have hh : atom ⁻¹' (U ∩ read ⁻¹' {j}) =
          if (1:G) ∈ E j then (read ∘ atom) ⁻¹' {j} else ∅ := by
        ext t
        by_cases hj : read (atom t) = j <;> simp [U,hj,he]
      rw [hh]
      by_cases h : (1:G) ∈ E j <;> simp [h,atom]
    · intro V hV
      let S := HaarLabel.ofGroup '' V
      let S' := HaarLabel.ofGroup '' (V ∩ E j)
      have hs : MeasurableSet S := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
      have hs' : MeasurableSet S' := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr (hV.inter (hE j))
      have hv : HaarLabel.ofGroup ⁻¹' S = V := preimage_image_eq V Sum.inr_injective
      have hv' : HaarLabel.ofGroup ⁻¹' S' = V ∩ E j := preimage_image_eq _ Sum.inr_injective
      have hx : U ∩ (read ⁻¹' {j} ∩ (fun z => taggedEndpoint n z.1) ⁻¹' S) =
          read ⁻¹' {j} ∩ (fun z => taggedEndpoint n z.1) ⁻¹' S' := by
        ext z
        rcases hh : taggedEndpoint n z.1 with star|k
        · simp [S,S',HaarLabel.ofGroup,hh]
        · simp only [U,endpoint,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_singleton_iff,hh]
          by_cases hj : read z = j <;> simp [hj,S,S',HaarLabel.ofGroup,HaarLabel.groupValue,and_comm]
      have h1 := (hideal S hs).2
      have h2 := (hideal S' hs').1
      rw [hv,hx] at h1
      rw [hv'] at h2
      change (∫ g in V, (ofLp (Qcut {j})).snd g ∂μ) = _
      change (∫ g in V ∩ E j, (ofLp (Q {j})).snd g ∂μ) = _ at h2
      rw [HaarCrossedProduct.snd_restrictUnitized]
      have hr := ae_restrict_of_ae (s := V) (coe_restrictSupport (hE j) (ofLp (Q {j})).snd)
      rw [MeasureTheory.integral_congr_ae hr,MeasureTheory.integral_indicator (hE j),
        Measure.restrict_restrict (hE j),inter_comm]
      exact h1.trans h2.symm
  · have hsing : (⋃ j ∈ (Finset.univ : Finset ι), ({j} : Set ι)) = univ := by
      exact eq_univ_of_forall fun j => mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,mem_singleton _⟩
    calc
      _ ≤ ∑ j, (Q-Qcut).variation ({j} : Set ι) := Finset.sum_le_sum fun j _ => by
        rw [← _root_.sub_apply]
        exact enorm_measure_le_variation _ _
      _ = (Q-Qcut).variation univ := by
        rw [← hsing, measure_biUnion_finset (fun i _ j _ hij => disjoint_singleton.mpr hij)
          (fun j _ => measurableSet_singleton j)]
      _ ≤ _ := by
        have h := hV univ
        rw [Measure.add_apply,Measure.map_apply (hread.comp hatom) MeasurableSet.univ,
          Measure.map_apply hread MeasurableSet.univ,preimage_univ,preimage_univ,
          MeasureTheory.withDensity_apply _ MeasurableSet.univ,MeasureTheory.withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ,Measure.restrict_univ] at h
        change _ ≤ (∫⁻ t, ‖(atom ⁻¹' Uᶜ).indicator a t‖ₑ ∂τ)+(∫⁻ z, ‖Uᶜ.indicator f z‖ₑ ∂ν) at h
        simp only [enorm_indicator_eq_indicator_enorm,
          lintegral_indicator (hatom hU.compl),lintegral_indicator hU.compl] at h
        exact h

end Bost.LocallyCompact.HaarWords
