module

public import Bost.LocallyCompact.HaarTaggedWordInput
public import Bost.LocallyCompact.HaarJointRows

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal Classical

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A T Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ] [MeasurableSpace T] [MeasurableSpace Y]

def idealCoordinateCLM : BanachUnitization 𝕜 A →L[𝕜] A :=
  LinearMap.mkContinuous
    { toFun := fun a => (ofLp a).snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun a => by
      change ‖(ofLp a).snd‖ ≤ 1*‖a‖
      rw [one_mul,unitization_norm_def]
      exact le_add_of_nonneg_left (norm_nonneg _))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
theorem wordMeasure_star (μ : Measure G) [SigmaFinite μ] (n : ℕ) :
    wordMeasure (HaarLabel.measure μ) n {fun _ => HaarLabel.star} = 1 := by
  rw [show ({fun _ => HaarLabel.star} : Set (Fin n → HaarLabel G)) =
      Set.univ.pi (fun _ => {HaarLabel.star}) from by
      ext u
      simp only [mem_singleton_iff,Set.mem_univ_pi]
      exact ⟨fun h i => congrFun h i,fun h => funext h⟩]
  rw [wordMeasure,Measure.pi_pi]
  simp

omit [T2Space G] in
theorem taggedWord_allStar (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) (n : ℕ) :
    wordCoeff (unitizationAction α) (taggedCoefficient α p) n (fun _ => HaarLabel.star) =
      scalarSection 𝕜 ((scalarQuotient 𝕜 p)^n) := by
  induction n with
  | zero => simp [wordCoeff,coefficient]
  | succ n ih =>
    change coefficient (unitizationAction α) (taggedCoefficient α p) (List.ofFn (fun _ : Fin (n+1) => HaarLabel.star)) = _
    rw [List.ofFn_succ,coefficient]
    change taggedCoefficient α p HaarLabel.star *
      unitizationAction α 1 (wordCoeff (unitizationAction α) (taggedCoefficient α p) n (fun _ => HaarLabel.star)) = _
    rw [ih,unitizationAction_section,taggedCoefficient_star,← map_mul,pow_succ']

omit [T2Space G] in
theorem taggedWord_scalar_zero (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    {n : ℕ} {u : Fin n → HaarLabel G} (hu : u ≠ fun _ => HaarLabel.star) :
    scalarQuotient 𝕜 (wordCoeff (unitizationAction α) (taggedCoefficient α p) n u) = 0 := by
  rw [wordCoeff,taggedWord_scalar α]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  exact ⟨u i,List.mem_ofFn.mpr ⟨i,rfl⟩,ite_eq_right hi⟩

theorem exists_taggedWordRow (τ : Measure T) [SFinite τ] (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    (n : ℕ) (k : (Fin n → HaarLabel G) × T → ℝ)
    (hI : Integrable (fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) n z.1)
      ((wordMeasure (HaarLabel.measure μ) n).prod τ))
    (read : (Fin n → HaarLabel G) × T → Y) (hread : Measurable read) :
    let ξ := wordMeasure (HaarLabel.measure μ) n
    let u₀ : Fin n → HaarLabel G := fun _ => HaarLabel.star
    let K := fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) n z.1
    ∃ Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)),
      Q.variation univ ≤ ENNReal.ofReal (∫ z, ‖K z‖ ∂ξ.prod τ) ∧
      ∀ C : Set Y, MeasurableSet C →
        scalarQuotient 𝕜 (Q C) = ∫ t in (fun t => read (u₀,t)) ⁻¹' C, k (u₀,t) • (scalarQuotient 𝕜 p)^n ∂τ ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp (Q C)).snd h ∂μ) =
            ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint n z.1) ⁻¹' E, (ofLp (K z)).snd ∂ξ.prod τ := by
  dsimp only
  let ξ := wordMeasure (HaarLabel.measure μ) n
  let u₀ : Fin n → HaarLabel G := fun _ => HaarLabel.star
  let K := fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) n z.1
  let a := fun t : T => scalarQuotient 𝕜 (K (u₀,t))
  let f := fun z => (ofLp (K z)).snd
  have hs : Integrable (fun z => scalarQuotient 𝕜 (K z)) (ξ.prod τ) :=
    ((scalarQuotient 𝕜 (I := A)).toContinuousLinearMap.restrictScalars ℝ).integrable_comp hI
  have hf : Integrable f (ξ.prod τ) :=
    ((idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ).integrable_comp hI
  have hξ : ξ {u₀} = 1 := wordMeasure_star μ n
  have ha : Integrable a τ := by
    have hv := ae_restrict_of_ae (s := {u₀}) hs.prod_right_ae
    rw [Measure.restrict_singleton,hξ,one_smul,ae_dirac_eq] at hv
    exact hv
  have hK₀ (t : T) : K (u₀,t) = k (u₀,t) • scalarSection 𝕜 ((scalarQuotient 𝕜 p)^n) := by
    simp only [K,u₀,taggedWord_allStar]
  have ha' (t : T) : a t = k (u₀,t) • (scalarQuotient 𝕜 p)^n := by
    change scalarQuotient 𝕜 (K (u₀,t)) = _
    rw [hK₀]
    rfl
  have hf₀ (t : T) : f (u₀,t) = 0 := by
    change (ofLp (K (u₀,t))).snd = 0
    rw [hK₀]
    exact smul_zero _
  have hzero (u : Fin n → HaarLabel G) (hu : u ≠ u₀) (t : T) : scalarQuotient 𝕜 (K (u,t)) = 0 := by
    change k (u,t) • scalarQuotient 𝕜 (wordCoeff (unitizationAction α) (taggedCoefficient α p) n u) = 0
    rw [taggedWord_scalar_zero α p hu,smul_zero]
  have hscalar : (∫ z, ‖scalarQuotient 𝕜 (K z)‖ ∂ξ.prod τ) = ∫ t, ‖a t‖ ∂τ := by
    rw [integral_prod _ hs.norm]
    have heq (u : Fin n → HaarLabel G) :
        (∫ t, ‖scalarQuotient 𝕜 (K (u,t))‖ ∂τ) = ({u₀} : Set (Fin n → HaarLabel G)).indicator
          (fun _ => ∫ t, ‖a t‖ ∂τ) u := by
      by_cases hu : u = u₀
      · subst u; rw [indicator_of_mem (mem_singleton u₀)]
      · have hmem : u ∉ ({u₀} : Set (Fin n → HaarLabel G)) := hu
        simp only [hzero u hu,norm_zero,MeasureTheory.integral_zero,indicator_of_notMem hmem]
    simp_rw [heq]
    rw [MeasureTheory.integral_indicator (measurableSet_singleton u₀),MeasureTheory.setIntegral_const,Measure.real,hξ,
      ENNReal.toReal_one,one_smul]
  have hnorm : (∫ z, ‖K z‖ ∂ξ.prod τ) = (∫ t, ‖a t‖ ∂τ) + ∫ z, ‖f z‖ ∂ξ.prod τ := by
    have he (z : (Fin n → HaarLabel G) × T) : ‖K z‖ = ‖scalarQuotient 𝕜 (K z)‖+‖f z‖ :=
      unitization_norm_def _
    have hh := integral_add hs.norm hf.norm
    rw [integral_congr_ae (ae_of_all _ he),hh,hscalar]
  obtain ⟨Q,hQ,hr⟩ := exists_jointColumnRow α μ τ n a f ha hf hf₀ read hread
  refine ⟨Q,(hQ Set.univ).trans_eq ?_,?_⟩
  · have hma : Measurable (fun t => read (u₀,t)) := hread.comp (measurable_const.prodMk measurable_id)
    change (((τ.withDensity (fun t => ‖a t‖ₑ)).map (fun t => read (u₀,t))) +
      ((ξ.prod τ).withDensity (fun z => ‖f z‖ₑ)).map read) univ =
      ENNReal.ofReal (∫ z, ‖K z‖ ∂ξ.prod τ)
    simp only [Measure.add_apply,Measure.map_apply hma MeasurableSet.univ,Measure.map_apply hread MeasurableSet.univ,
      preimage_univ,MeasureTheory.withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← ofReal_integral_norm_eq_lintegral_enorm ha,← ofReal_integral_norm_eq_lintegral_enorm hf,
      ← ENNReal.ofReal_add (integral_nonneg (fun _ => norm_nonneg _)) (integral_nonneg (fun _ => norm_nonneg _)),
      ← hnorm]
  · intro C hC
    have h := hr C hC
    exact ⟨h.1.trans (integral_congr_ae (ae_of_all _ ha')),h.2⟩

theorem exists_taggedDegreeRow (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0) (a : ℝ)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    {M n c B T₀ : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B) (hT : 0 ≤ T₀)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (m : ℕ) (k : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → ℝ)
    (hk : AEStronglyMeasurable k ((wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T₀)))
    (hbound : ∀ᵐ u ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m T₀),
      |k u| ≤ B*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) u.1))
    (read : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → Y) (hread : Measurable read) :
    let ξ := wordMeasure (HaarLabel.measure μ) (m+1)
    let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
    let K := fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
    ∃ Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ)),
      Q.variation univ ≤ ENNReal.ofReal ((B*M)*rowRate (Real.exp 1*(c*T₀*M)) n m) ∧
      ∀ C : Set Y, MeasurableSet C →
        scalarQuotient 𝕜 (Q C) =
          ∫ t in (fun t => read (u₀,t)) ⁻¹' C, k (u₀,t) • (scalarQuotient 𝕜 p)^(m+1) ∂durationMeasure m T₀ ∧
        ∀ E : Set (HaarLabel G), MeasurableSet E →
          (∫ h in HaarLabel.ofGroup ⁻¹' E, (ofLp (Q C)).snd h ∂μ) =
            ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' E,
              (ofLp (K z)).snd ∂ξ.prod (durationMeasure m T₀) := by
  dsimp only
  obtain ⟨hm,hm'⟩ := taggedCoefficient_moment α p hell hell₀ a hp
  have hM'' := hm'.trans_le hM'
  have h := timedWord_rate (durationMeasure m T₀) (unitizationAction α) (HaarLabel.measure μ)
    (stronglyMeasurable_taggedCoefficient α p) ell hell a hm hM hn hc hB hT hM'' m
    (durationMeasure_mass_le m hT) k hk hbound
  obtain ⟨Q,hQ,hE⟩ := exists_taggedWordRow α (durationMeasure m T₀) p (m+1) k h.1 read hread
  exact ⟨Q, hQ.trans (ENNReal.ofReal_le_ofReal h.2),hE⟩

end Bost.LocallyCompact.HaarWords
