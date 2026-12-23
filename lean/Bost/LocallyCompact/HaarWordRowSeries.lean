module

public import Bost.LocallyCompact.HaarWordLengthTail
public import Bost.LocallyCompact.HaarControlledRows

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal NNReal

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G}
  [SigmaFinite μ] [IsMulLeftInvariant μ] [MeasurableSpace Y]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
abbrev WordLayerDomain (G : Type*) (m : ℕ) := (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)

local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

def RepresentsWordLayer (p : B) (m : ℕ) (T : ℝ) (k : WordLayerDomain G m → ℝ) (read : WordLayerDomain G m → Y)
    (Q : VectorMeasure Y B) : Prop :=
  let ξ := wordMeasure (HaarLabel.measure μ) (m+1)
  let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
  ∀ E : Set Y, MeasurableSet E →
    scalarQuotient 𝕜 (Q E) =
      ∫ t in (fun t => read (u₀,t)) ⁻¹' E, k (u₀,t) • (scalarQuotient 𝕜 p)^(m+1) ∂durationMeasure m T ∧
    ∀ P : Set (HaarLabel G), MeasurableSet P →
      (∫ g in HaarLabel.ofGroup ⁻¹' P, (ofLp (Q E)).snd g ∂μ) =
        ∫ z in read ⁻¹' E ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' P,
          (ofLp (k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)).snd
          ∂ξ.prod (durationMeasure m T)

theorem exists_taggedWordRowSeries (p : B) {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0)
    (hell' : ∀ g, 0 ≤ ell g) {a b M n c U T : ℝ} (hab : b ≤ a)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (hrate : 2*(Real.exp 1*(c*T*M)) ≤ 1/2)
    (k : (m : ℕ) → WordLayerDomain G m → ℝ) (hk : ∀ m, Measurable (k m))
    (hbound : ∀ m, ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T),
      |k m z| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength ell (m+1) z.1))
    (read : (m : ℕ) → WordLayerDomain G m → Y) (hread : ∀ m, Measurable (read m)) (N : ℕ) (hN : n ≤ N) (R : ℝ) :
    let d := Real.exp 1*(c*T*M)
    let high := fun m : ℕ => {z : WordLayerDomain G m | R ≤ totalLength ell (m+1) z.1}
    ∃ (K KL : ℕ → VectorMeasure Y B) (Q QN QL : VectorMeasure Y B),
      (∀ m, RepresentsWordLayer α p m T (k m) (read m) (K m)) ∧
      (∀ m, RepresentsWordLayer α p m T ((high m).indicator (k m)) (read m) (KL m)) ∧
      Q.variation univ ≤ ENNReal.ofReal ((U*M)*(Real.exp (2*d*n)+2)) ∧
      (∀ E, QN.variation E ≤ ENNReal.ofReal ((U*M)*(2*(1/2:ℝ)^N))) ∧
      QL.variation univ ≤ ENNReal.ofReal ((Real.exp ((b-a)*R)*(U*M))*(Real.exp (2*d*n)+2)) ∧
      ∀ E, Q E = ∑' m, K m E ∧ QN E = ∑' m, K (N+m) E ∧ QL E = ∑' m, KL m E := by
  dsimp only
  let d := Real.exp 1*(c*T*M)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hKg (m : ℕ) : ∃ Q : VectorMeasure Y B,
      Q.variation univ ≤ ENNReal.ofReal ((U*M)*rowRate d n m) ∧
      RepresentsWordLayer α p m T (k m) (read m) Q := by
    have hbound' : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T),
        |k m z| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) z.1) := by
      filter_upwards [hbound m] with z hz
      have hlen : 0 ≤ totalLength ell (m+1) z.1 := Finset.sum_nonneg (fun _ _ => hell' _)
      exact hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hlen))
        (by positivity))
    exact exists_taggedDegreeRow α p hell hell₀ a hp hM hn hc hU hT hM' m (k m)
      (hk m).aestronglyMeasurable hbound' (read m) (hread m)
  have hLg (m : ℕ) : ∃ Q : VectorMeasure Y B,
      Q.variation univ ≤ ENNReal.ofReal ((Real.exp ((b-a)*R)*(U*M))*rowRate d n m) ∧
      RepresentsWordLayer α p m T ({z : WordLayerDomain G m | R ≤ totalLength ell (m+1) z.1}.indicator (k m)) (read m) Q :=
    exists_taggedDegreeLengthTail α p hell hell₀ hab hp hM hn hc hU hT hM' m (k m) (hk m)
      (hbound m) (read m) (hread m)
  choose K hK hK' using hKg
  choose KL hKL hKL' using hLg
  obtain ⟨Q,hQ,eQ⟩ := VectorKernelSampling.exists_degreeControlledRow K hd hrate hn (mul_nonneg hU hM) hK
  obtain ⟨QN,hQN,eQN⟩ := VectorKernelSampling.exists_degreeControlledTail K hd hrate hn (mul_nonneg hU hM) hK N hN
  obtain ⟨QL,hQL,eQL⟩ := VectorKernelSampling.exists_degreeControlledRow KL hd hrate hn
    (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hU hM)) hKL
  exact ⟨K,KL,Q,QN,QL,hK',hKL',hQ,hQN,hQL,fun E => ⟨eQ E,eQN E,eQL E⟩⟩

end Bost.LocallyCompact.HaarWords
