module

public import Bost.LocallyCompact.HaarEndpointWords
public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.Analytic.Unitization
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

theorem exists_unitized_word (n : ℕ) (a : 𝕜) (f : (Fin n → HaarLabel G) → A)
    (hf : Integrable f (wordMeasure (HaarLabel.measure μ) n))
    (hf₀ : f (fun _ => HaarLabel.star) = 0) :
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      scalarQuotient 𝕜 P = a ∧
      ‖P‖ ≤ ‖a‖ + ∫ u, ‖f u‖ ∂wordMeasure (HaarLabel.measure μ) n ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp P).snd h ∂μ) =
          ∫ u in taggedEndpoint n ⁻¹' E, f u ∂wordMeasure (HaarLabel.measure μ) n := by
  obtain ⟨b,q,hq,hbound,h⟩ := exists_word_endpointDensity μ n f hf
  have hb : b = 0 := (word_endpointDensity_atom μ n f b q h).trans hf₀
  let x := HaarCrossedProduct.ofIntegrable (α := α) q hq
  let P : BanachUnitization 𝕜 (HaarCrossedProduct α μ) := toLp 1 (⟨a,x⟩ : Unitization 𝕜 _)
  have hq' : x =ᵐ[μ] q := HaarCrossedProduct.coe_ofIntegrable q hq
  refine ⟨P,rfl,?_,fun E hE => ?_⟩
  · rw [hb, norm_zero, zero_add] at hbound
    rw [unitization_norm_def]
    change ‖a‖ + ‖x‖ ≤ _
    rw [HaarCrossedProduct.norm_eq x, integral_congr_ae (hq'.mono fun _ hh => congrArg norm hh)]
    exact add_le_add le_rfl hbound
  · change (∫ g in HaarLabel.ofGroup ⁻¹' E, x g ∂μ) = _
    rw [integral_congr_ae (hq'.filter_mono (ae_mono Measure.restrict_le_self)), h E hE, hb]
    simp

theorem exists_unitized_word_on (n : ℕ) (a : 𝕜) (f : (Fin n → HaarLabel G) → A)
    (hf : Integrable f (wordMeasure (HaarLabel.measure μ) n))
    (hf₀ : f (fun _ => HaarLabel.star) = 0) {B : Set (Fin n → HaarLabel G)} (hB : MeasurableSet B) :
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      scalarQuotient 𝕜 P = B.indicator (fun _ => a) (fun _ => HaarLabel.star) ∧
      ‖P‖ ≤ ‖B.indicator (fun _ => a) (fun _ => HaarLabel.star)‖ +
        ∫ u in B, ‖f u‖ ∂wordMeasure (HaarLabel.measure μ) n ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp P).snd h ∂μ) =
          ∫ u in B ∩ taggedEndpoint n ⁻¹' E, f u ∂wordMeasure (HaarLabel.measure μ) n := by
  have H : B.indicator f (fun _ => HaarLabel.star) = 0 := by
    by_cases hb : (fun _ : Fin n => (HaarLabel.star : HaarLabel G)) ∈ B <;> simp [hb, hf₀]
  obtain ⟨P,hP,hn,he⟩ := exists_unitized_word α μ n (B.indicator (fun _ => a) (fun _ => HaarLabel.star))
    (B.indicator f) (hf.indicator hB) H
  refine ⟨P,hP,?_,fun E hE => ?_⟩
  · have hnorm : (fun u => ‖B.indicator f u‖) = B.indicator (fun u => ‖f u‖) := by
      funext u
      by_cases hu : u ∈ B <;> simp [hu]
    rwa [hnorm, integral_indicator hB] at hn
  · rw [he E hE, integral_indicator hB, Measure.restrict_restrict hB, Set.inter_comm]

theorem exists_unitized_timed_word {T : Type*} [MeasurableSpace T] (τ : Measure T) [SFinite τ]
    (n : ℕ) (a : 𝕜) (f : (Fin n → HaarLabel G) × T → A)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0) :
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      scalarQuotient 𝕜 P = a ∧
      ‖P‖ ≤ ‖a‖ + ∫ z, ‖f z‖ ∂(wordMeasure (HaarLabel.measure μ) n).prod τ ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp P).snd h ∂μ) =
          ∫ z in (fun z => taggedEndpoint n z.1) ⁻¹' E, f z ∂(wordMeasure (HaarLabel.measure μ) n).prod τ := by
  let ν := wordMeasure (HaarLabel.measure μ) n
  let F := fun u => ∫ t, f (u,t) ∂τ
  have hF : Integrable F ν := hf.integral_prod_left
  have hz : F (fun _ => HaarLabel.star) = 0 := by simp [F, hf₀]
  obtain ⟨P,hP,hn,he⟩ := exists_unitized_word α μ n a F hF hz
  refine ⟨P,hP,?_,fun E hE => ?_⟩
  · refine hn.trans ?_
    apply add_le_add le_rfl
    rw [integral_prod _ hf.norm]
    exact integral_mono hF.norm hf.norm.integral_prod_left (fun u => norm_integral_le_integral_norm _)
  · let S := taggedEndpoint (G := G) n ⁻¹' E
    have hS : MeasurableSet S := measurable_taggedEndpoint n hE
    let K := (Prod.fst ⁻¹' S).indicator f
    have hK : Integrable K (ν.prod τ) := hf.indicator (measurable_fst hS)
    rw [he E hE]
    change (∫ u in S, F u ∂ν) = ∫ z in Prod.fst ⁻¹' S, f z ∂ν.prod τ
    rw [← integral_indicator hS, ← integral_indicator (measurable_fst hS)]
    change (∫ u, S.indicator F u ∂ν) = ∫ z, K z ∂ν.prod τ
    rw [integral_prod _ hK]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    by_cases hu : u ∈ S <;> simp [Set.indicator, F, K, hu]

theorem exists_unitized_timed_word_on {T : Type*} [MeasurableSpace T] (τ : Measure T) [SFinite τ]
    (n : ℕ) (a : T → 𝕜) (f : (Fin n → HaarLabel G) × T → A)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0)
    {B : Set ((Fin n → HaarLabel G) × T)} (hB : MeasurableSet B) :
    let b := ∫ t in (fun t => ((fun _ => HaarLabel.star),t)) ⁻¹' B, a t ∂τ
    ∃ P : BanachUnitization 𝕜 (HaarCrossedProduct α μ),
      scalarQuotient 𝕜 P = b ∧
      ‖P‖ ≤ ‖b‖ + ∫ z in B, ‖f z‖ ∂(wordMeasure (HaarLabel.measure μ) n).prod τ ∧
      ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp P).snd h ∂μ) =
          ∫ z in B ∩ (fun z => taggedEndpoint n z.1) ⁻¹' E, f z ∂(wordMeasure (HaarLabel.measure μ) n).prod τ := by
  dsimp only
  let T₀ := (fun t : T => ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t)) ⁻¹' B
  have hz (t : T) : B.indicator f ((fun _ => HaarLabel.star),t) = 0 := by
    by_cases ht : ((fun _ : Fin n => (HaarLabel.star : HaarLabel G)),t) ∈ B <;> simp [ht, hf₀ t]
  obtain ⟨P,hP,hn,he⟩ := exists_unitized_timed_word α μ τ n (∫ t in T₀, a t ∂τ)
    (B.indicator f) (hf.indicator hB) hz
  refine ⟨P,hP,?_,fun E hE => ?_⟩
  · have hnorm : (fun u => ‖B.indicator f u‖) = B.indicator (fun u => ‖f u‖) := by
      funext u
      by_cases hu : u ∈ B <;> simp [hu]
    rwa [hnorm, integral_indicator hB] at hn
  · rw [he E hE, integral_indicator hB, Measure.restrict_restrict hB, Set.inter_comm]

omit [T2Space G] in
theorem unitizedHaar_ext_of_setIntegral (P Q : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (ha : scalarQuotient 𝕜 P = scalarQuotient 𝕜 Q)
    (h : ∀ V : Set G, MeasurableSet V →
      (∫ v in V, (ofLp P).snd v ∂μ) = ∫ v in V, (ofLp Q).snd v ∂μ) : P = Q := by
  apply ofLp_injective 1
  apply Unitization.ext ha
  exact HaarCrossedProduct.ext (Integrable.ae_eq_of_forall_setIntegral_eq (ofLp P).snd (ofLp Q).snd
    (HaarCrossedProduct.integrable (ofLp P).snd) (HaarCrossedProduct.integrable (ofLp Q).snd)
    (fun V hV _ => h V hV))

theorem timed_word_norm_sub {T : Type*} [MeasurableSpace T] (τ : Measure T) [SFinite τ]
    (n : ℕ) (a b : 𝕜) (f k : (Fin n → HaarLabel G) × T → A)
    (hf : Integrable f ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hk : Integrable k ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (hf₀ : ∀ t, f ((fun _ => HaarLabel.star),t) = 0)
    (hk₀ : ∀ t, k ((fun _ => HaarLabel.star),t) = 0)
    (P Q : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (hP : scalarQuotient 𝕜 P = a) (hQ : scalarQuotient 𝕜 Q = b)
    (hPf : ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp P).snd h ∂μ) =
          ∫ z in (fun z => taggedEndpoint n z.1) ⁻¹' E, f z ∂(wordMeasure (HaarLabel.measure μ) n).prod τ)
    (hQk : ∀ E : Set (HaarLabel G), MeasurableSet E →
        (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp Q).snd h ∂μ) =
          ∫ z in (fun z => taggedEndpoint n z.1) ⁻¹' E, k z ∂(wordMeasure (HaarLabel.measure μ) n).prod τ) :
    ‖P-Q‖ ≤ ‖a-b‖ + ∫ z, ‖f z-k z‖ ∂(wordMeasure (HaarLabel.measure μ) n).prod τ := by
  obtain ⟨D,hD,hn,hDf⟩ := exists_unitized_timed_word α μ τ n (a-b) (f-k) (hf.sub hk)
    (fun t => by simp [hf₀ t, hk₀ t])
  have h : P-Q = D := by
    apply unitizedHaar_ext_of_setIntegral α μ
    · rw [map_sub, hP, hQ, hD]
    · intro V hV
      let E := HaarLabel.ofGroup '' V
      have hE : MeasurableSet E := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
      have hEV : HaarLabel.ofGroup ⁻¹' E = V := Set.preimage_image_eq V Sum.inr_injective
      have hp := hPf E hE
      have hq := hQk E hE
      have hd := hDf E hE
      rw [hEV] at hp hq hd
      rw [hd]
      simp only [Pi.sub_apply]
      rw [integral_sub hf.integrableOn hk.integrableOn, ← hp, ← hq, ← integral_sub
        (HaarCrossedProduct.integrable (ofLp P).snd).integrableOn
        (HaarCrossedProduct.integrable (ofLp Q).snd).integrableOn]
      apply integral_congr_ae
      change ((ofLp P).snd - (ofLp Q).snd : HaarCrossedProduct α μ) =ᵐ[μ.restrict V] _
      exact (Lp.coeFn_sub (show Lp A 1 μ from (ofLp P).snd) (show Lp A 1 μ from (ofLp Q).snd)).filter_mono
        (ae_mono Measure.restrict_le_self)
  rw [h]
  exact hn

end Bost.LocallyCompact.HaarWords
