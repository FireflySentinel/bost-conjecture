module

public import Bost.LocallyCompact.HaarUnitizedWords
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A T Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace T] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def haarEndpointIntegral (E : Set G) : B →L[𝕜] A := by
  let L : B →ₗ[𝕜] A :=
    { toFun := fun P => ∫ g in E, (ofLp P).snd g ∂μ
      map_add' := fun P Q => by
        change (∫ g in E, ((ofLp P).snd+(ofLp Q).snd : HaarCrossedProduct α μ) g ∂μ) = _
        rw [integral_congr_ae (ae_restrict_of_ae (HaarCrossedProduct.coe_add (ofLp P).snd (ofLp Q).snd))]
        exact integral_add (HaarCrossedProduct.integrable (ofLp P).snd).integrableOn
          (HaarCrossedProduct.integrable (ofLp Q).snd).integrableOn
      map_smul' := fun c P => by
        change (∫ g in E, (c • (ofLp P).snd : HaarCrossedProduct α μ) g ∂μ) = _
        rw [integral_congr_ae (ae_restrict_of_ae (HaarCrossedProduct.coe_smul c (ofLp P).snd))]
        exact integral_smul c ((ofLp P).snd : G → A) }
  refine L.mkContinuous 1 fun P => ?_
  change ‖∫ g in E, (ofLp P).snd g ∂μ‖ ≤ 1*‖P‖
  rw [one_mul,unitization_norm_def,HaarCrossedProduct.norm_eq (ofLp P).snd]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (setIntegral_le_integral (HaarCrossedProduct.integrable (ofLp P).snd).norm
    (ae_of_all _ fun _ => norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem exists_jointColumnRow (τ : Measure T) [SFinite τ] (n : ℕ) (a : T → 𝕜)
    (f : (Fin n → HaarLabel G) × T → A) (ha : Integrable a τ)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0)
    (read : (Fin n → HaarLabel G) × T → Y) (hr : Measurable read) :
    let ν := (wordMeasure (HaarLabel.measure μ) n).prod τ
    let atom := fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)
    let ρ := (τ.withDensity (fun t => ‖a t‖ₑ)).map (read ∘ atom) +
      (ν.withDensity (fun z => ‖f z‖ₑ)).map read
    ∃ Q : VectorMeasure Y B, Q.variation ≤ ρ ∧
      ∀ C : Set Y, MeasurableSet C →
        scalarQuotient 𝕜 (Q C) = ∫ t in (read ∘ atom) ⁻¹' C, a t ∂τ ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp (Q C)).snd h ∂μ) =
            ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint n z.1) ⁻¹' E, f z ∂ν := by
  classical
  dsimp only
  let ν := (wordMeasure (HaarLabel.measure μ) n).prod τ
  let atom := fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)
  let ρ := (τ.withDensity (fun t => ‖a t‖ₑ)).map (read ∘ atom) + (ν.withDensity (fun z => ‖f z‖ₑ)).map read
  have hm : Measurable (read ∘ atom) := hr.comp (measurable_const.prodMk measurable_id)
  let : IsFiniteMeasure (τ.withDensity (fun t => ‖a t‖ₑ)) :=
    isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp ha.hasFiniteIntegral).ne
  let : IsFiniteMeasure (ν.withDensity (fun z => ‖f z‖ₑ)) :=
    isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp hf.hasFiniteIntegral).ne
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure
    ((τ.withDensity (fun t => ‖a t‖ₑ)).map (read ∘ atom) + (ν.withDensity (fun z => ‖f z‖ₑ)).map read))
  have hP (C : Set Y) (hC : MeasurableSet C) :=
    exists_unitized_timed_word_on α μ τ n a f hf hf₀ (hr hC)
  let P := fun C : Set Y => if hC : MeasurableSet C then (hP C hC).choose else 0
  have hp (C : Set Y) (hC : MeasurableSet C) :
      scalarQuotient 𝕜 (P C) = ∫ t in (read ∘ atom) ⁻¹' C, a t ∂τ ∧
      ‖P C‖ ≤ ‖∫ t in (read ∘ atom) ⁻¹' C, a t ∂τ‖ + ∫ z in read ⁻¹' C, ‖f z‖ ∂ν ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
        haarEndpointIntegral α μ (HaarLabel.ofGroup ⁻¹' E) (P C) =
          ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint n z.1) ⁻¹' E, f z ∂ν := by
    rw [show P C = (hP C hC).choose by exact dite_eq_left hC]
    exact (hP C hC).choose_spec
  have hb (C : Set Y) (hC : MeasurableSet C) : ‖P C‖ₑ ≤ ρ C := by
    have h := (hp C hC).2.1.trans (add_le_add
      (norm_integral_le_integral_norm (μ := τ.restrict ((read ∘ atom) ⁻¹' C)) a) le_rfl)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    simp only [ρ,Measure.add_apply,Measure.map_apply hm hC,Measure.map_apply hr hC,
      withDensity_apply _ (hm hC),withDensity_apply _ (hr hC)]
    rw [ENNReal.ofReal_add (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_enorm ha.integrableOn,ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn]
  let Q : VectorMeasure Y B :=
    { measureOf' := P
      empty' := by
        have h := hb ∅ MeasurableSet.empty
        rwa [measure_empty,nonpos_iff_eq_zero,enorm_eq_zero] at h
      not_measurable' {C} hC := dite_eq_right hC
      m_iUnion' := by
        intro C hC hdisj
        have hN : Summable (fun i => ρ.real (C i)) := summable_measure_toReal hC hdisj
        have hsum : Summable (fun i => P (C i)) :=
          hN.of_norm_bounded fun i => by
            rw [← ENNReal.toReal_ofReal (norm_nonneg _),ofReal_norm]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (hb _ (hC i))
        have hu : (∑' i, P (C i)) = P (⋃ i, C i) := by
          apply unitizedHaar_ext_of_setIntegral α μ
          · have h₁ : HasSum (fun i => scalarQuotient 𝕜 (P (C i))) (scalarQuotient 𝕜 (∑' i, P (C i))) :=
              (scalarQuotient 𝕜 (I := HaarCrossedProduct α μ)).toContinuousLinearMap.hasSum hsum.hasSum
            have h₂ := hasSum_integral_iUnion (fun i => hm (hC i))
              (fun i j hij => (hdisj hij).preimage _) ha.integrableOn
            rw [← preimage_iUnion] at h₂
            rw [(hp _ (MeasurableSet.iUnion hC)).1]
            exact h₁.unique (h₂.congr_fun (fun i => (hp _ (hC i)).1))
          · intro V hV
            let E := HaarLabel.ofGroup '' V
            have hE : MeasurableSet E := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
            have hEV : HaarLabel.ofGroup ⁻¹' E = V := preimage_image_eq V Sum.inr_injective
            let S := (fun z : (Fin n → HaarLabel G) × T => taggedEndpoint n z.1) ⁻¹' E
            have hS : MeasurableSet S := measurable_fst (measurable_taggedEndpoint n hE)
            have hpre (i : ℕ) := (hp _ (hC i)).2.2 E hE
            have hbig := (hp _ (MeasurableSet.iUnion hC)).2.2 E hE
            simp only [hEV] at hpre hbig
            have h₁ := (haarEndpointIntegral α μ V).hasSum hsum.hasSum
            have h₂ := hasSum_integral_iUnion (fun i => (hr (hC i)).inter hS)
              (fun i j hij => ((hdisj hij).preimage read).mono inter_subset_left inter_subset_left)
              hf.integrableOn
            rw [← iUnion_inter,← preimage_iUnion] at h₂
            change haarEndpointIntegral α μ V (∑' i, P (C i)) = haarEndpointIntegral α μ V (P (⋃ i, C i))
            rw [hbig]
            exact h₁.unique (h₂.congr_fun (fun i => hpre i))
        exact hu ▸ hsum.hasSum }
  refine ⟨Q,?_,fun C hC => ⟨(hp C hC).1,(hp C hC).2.2⟩⟩
  exact Q.variation_le_of_forall_enorm_le hb

theorem exists_jointColumnCut (τ : Measure T) [SFinite τ] (n : ℕ) (a : T → 𝕜)
    (f : (Fin n → HaarLabel G) × T → A) (ha : Integrable a τ)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0)
    (read : (Fin n → HaarLabel G) × T → Y) (hr : Measurable read)
    {U : Set ((Fin n → HaarLabel G) × T)} (hU : MeasurableSet U) :
    let ν := (wordMeasure (HaarLabel.measure μ) n).prod τ
    let atom := fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)
    ∃ Q Qcut : VectorMeasure Y B,
      (∀ C : Set Y, MeasurableSet C →
        scalarQuotient 𝕜 (Q C) = ∫ t in (read ∘ atom) ⁻¹' C, a t ∂τ ∧
        scalarQuotient 𝕜 (Qcut C) = ∫ t in atom ⁻¹' (U ∩ read ⁻¹' C), a t ∂τ ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          haarEndpointIntegral α μ (HaarLabel.ofGroup ⁻¹' E) (Q C) =
            (∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint n z.1) ⁻¹' E, f z ∂ν) ∧
          haarEndpointIntegral α μ (HaarLabel.ofGroup ⁻¹' E) (Qcut C) =
            ∫ z in U ∩ (read ⁻¹' C ∩ (fun z => taggedEndpoint n z.1) ⁻¹' E), f z ∂ν) ∧
      (Q-Qcut).variation ≤ (τ.withDensity (fun t => ‖(atom ⁻¹' Uᶜ).indicator a t‖ₑ)).map (read ∘ atom) +
        (ν.withDensity (fun z => ‖Uᶜ.indicator f z‖ₑ)).map read := by
  classical
  dsimp only
  let atom := fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)
  have hatom : Measurable atom := measurable_const.prodMk measurable_id
  let a₁ := (atom ⁻¹' U).indicator a
  let a₂ := (atom ⁻¹' Uᶜ).indicator a
  let f₁ := U.indicator f
  let f₂ := Uᶜ.indicator f
  have ha₁ := ha.indicator (hatom hU)
  have ha₂ := ha.indicator (hatom hU.compl)
  have hf₁ := hf.indicator hU
  have hf₂ := hf.indicator hU.compl
  have hz₁ (t : T) : f₁ (atom t) = 0 := by by_cases ht : atom t ∈ U <;> simp [f₁,ht,hf₀ t,atom]
  have hz₂ (t : T) : f₂ (atom t) = 0 := by by_cases ht : atom t ∈ Uᶜ <;> simp [f₂,ht,hf₀ t,atom]
  obtain ⟨Q,_,hQ⟩ := exists_jointColumnRow α μ τ n a f ha hf hf₀ read hr
  obtain ⟨Q₁,_,hQ₁⟩ := exists_jointColumnRow α μ τ n a₁ f₁ ha₁ hf₁ hz₁ read hr
  obtain ⟨Q₂,hbound,hQ₂⟩ := exists_jointColumnRow α μ τ n a₂ f₂ ha₂ hf₂ hz₂ read hr
  have he : Q = Q₁+Q₂ := by
    ext C hC
    apply unitizedHaar_ext_of_setIntegral α μ
    · rw [_root_.add_apply,_root_.map_add,(hQ C hC).1,(hQ₁ C hC).1,(hQ₂ C hC).1,
        ← MeasureTheory.integral_add ha₁.integrableOn ha₂.integrableOn]
      apply MeasureTheory.integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : atom t ∈ U <;> simp [ht]
    · intro V hV
      let E := HaarLabel.ofGroup '' V
      have hE : MeasurableSet E := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
      have hEV : HaarLabel.ofGroup ⁻¹' E = V := preimage_image_eq V Sum.inr_injective
      have h₀ := (hQ C hC).2 E hE
      have h₁ := (hQ₁ C hC).2 E hE
      have h₂ := (hQ₂ C hC).2 E hE
      simp only [hEV] at h₀ h₁ h₂
      change haarEndpointIntegral α μ V (Q C) = _ at h₀
      change haarEndpointIntegral α μ V (Q₁ C) = _ at h₁
      change haarEndpointIntegral α μ V (Q₂ C) = _ at h₂
      change haarEndpointIntegral α μ V (Q C) = haarEndpointIntegral α μ V ((Q₁+Q₂) C)
      rw [_root_.add_apply,_root_.map_add,h₀,h₁,h₂,← MeasureTheory.integral_add hf₁.integrableOn hf₂.integrableOn]
      apply MeasureTheory.integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ U <;> simp [hz]
  refine ⟨Q,Q₁,fun C hC => ⟨(hQ C hC).1,?_,fun E hE => ⟨(hQ C hC).2 E hE,?_⟩⟩,?_⟩
  · rw [(hQ₁ C hC).1,show a₁ = (atom ⁻¹' U).indicator a from rfl,
      MeasureTheory.integral_indicator (hatom hU),Measure.restrict_restrict (hatom hU),preimage_inter]
    rfl
  · change (∫ g in HaarLabel.ofGroup ⁻¹' E, (ofLp (Q₁ C)).snd g ∂μ) = _
    rw [(hQ₁ C hC).2 E hE,show f₁ = U.indicator f from rfl,MeasureTheory.integral_indicator hU,
      Measure.restrict_restrict hU]
  · rw [he,add_sub_cancel_left]
    exact hbound

end Bost.LocallyCompact.HaarWords
