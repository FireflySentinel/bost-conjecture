module

public import Bost.LocallyCompact.HaarTaggedWordRows

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal NNReal Classical

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G}
  [SigmaFinite μ] [IsMulLeftInvariant μ] [MeasurableSpace Y]

theorem exists_taggedDegreeLengthTail (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0)
    {a b R M n c B T₀ : ℝ} (hab : b ≤ a)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B) (hT : 0 ≤ T₀)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (m : ℕ) (k : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → ℝ) (hk : Measurable k)
    (hbound : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T₀),
      |k z| ≤ B*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength ell (m+1) z.1))
    (read : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → Y) (hread : Measurable read) :
    let E := {z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) | R ≤ totalLength ell (m+1) z.1}
    let χ := E.indicator k
    let ξ := wordMeasure (HaarLabel.measure μ) (m+1)
    let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
    let K := fun z => χ z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
    ∃ Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)),
      Q.variation univ ≤ ENNReal.ofReal (Real.exp ((b-a)*R)*(B*M)*rowRate (Real.exp 1*(c*T₀*M)) n m) ∧
      ∀ C : Set Y, MeasurableSet C →
        scalarQuotient 𝕜 (Q C) =
          ∫ t in (fun t => read (u₀,t)) ⁻¹' C, χ (u₀,t) • (scalarQuotient 𝕜 p)^(m+1) ∂durationMeasure m T₀ ∧
        ∀ S : Set (HaarLabel G), MeasurableSet S →
          (∫ g in HaarLabel.ofGroup ⁻¹' S, (ofLp (Q C)).snd g ∂μ) =
            ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' S,
              (ofLp (K z)).snd ∂ξ.prod (durationMeasure m T₀) := by
  dsimp only
  let LEN := fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => totalLength ell (m+1) z.1
  let E := {z | R ≤ LEN z}
  let χ := E.indicator k
  have hLEN : Measurable (totalLength ell (m+1)) := Finset.measurable_sum _
    (fun i _ => hell.comp (HaarLabel.measurable_groupValue.comp (measurable_pi_apply i)))
  have hE : MeasurableSet E := measurableSet_le measurable_const (hLEN.comp measurable_fst)
  have hχ : Measurable χ := hk.indicator hE
  have h' : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T₀),
      |χ z| ≤ (Real.exp ((b-a)*R)*B)*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*LEN z) := by
    filter_upwards [hbound] with z hz
    change |E.indicator k z| ≤ _
    by_cases h : z ∈ E
    · rw [indicator_of_mem h]
      refine hz.trans ?_
      have hR : R ≤ LEN z := h
      have he : Real.exp (b*LEN z) ≤ Real.exp ((b-a)*R)*Real.exp (a*LEN z) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonpos_left hR (sub_nonpos.mpr hab)]
      exact (mul_le_mul_of_nonneg_left he (by positivity :
        0 ≤ B*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m)).trans_eq (by ring)
    · rw [indicator_of_notMem h,abs_zero]
      positivity
  obtain ⟨Q,hQ,hQ'⟩ := exists_taggedDegreeRow α p hell hell₀ a hp hM hn hc
    (mul_nonneg (Real.exp_nonneg _) hB) hT hM' m χ hχ.aestronglyMeasurable h' read hread
  exact ⟨Q,hQ.trans_eq (by congr 1; ring),hQ'⟩

end Bost.LocallyCompact.HaarWords
