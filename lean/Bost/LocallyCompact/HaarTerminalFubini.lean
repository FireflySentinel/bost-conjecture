module

public import Bost.LocallyCompact.HaarTerminalMeasure
public import Bost.LocallyCompact.HaarWordComposition

@[expose] public section

noncomputable section
open MeasureTheory Bost.Analytic
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]
  (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))

local notation "ν" => HaarLabel.measure μ

theorem wordOperator_terminal_integral (m : ℕ) (T : ℝ)
    (F : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → V) (hF : StronglyMeasurable F)
    {ell : G → ℝ} (hell : Measurable ell) {b M : ℝ}
    (hmoment : Integrable (fun a => Real.exp (b*ell (HaarLabel.groupValue a))*‖taggedCoefficient α p a‖) ν)
    (hM : ∀ z, ‖F z‖ ≤ M * Real.exp (b*totalLength ell (m+1) z.1)) :
    let ξ := (wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m T))
    let H (z : (Fin m → HaarLabel G) × (Fin m → ℝ)) := wordOperator α P p m z.1
      (∫ a, P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) (F (Fin.snoc z.1 a,durationMap z.2)) ∂ν)
    Integrable H ξ ∧ (∫ z, H z ∂ξ) =
      ∫ z, wordOperator α P p (m+1) z.1 (F z) ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  intro ξ H
  let R := (Fin m → HaarLabel G) × (Fin m → ℝ)
  let f : ((Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) → V :=
    fun z => wordOperator α P p (m+1) z.1 (F z)
  let S (z : R × HaarLabel G) := (Fin.snoc z.1.1 z.2,durationMap z.1.2)
  let k (z : R) (a : HaarLabel G) := P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) (F (S (z,a)))
  have hf : StronglyMeasurable f := stronglyMeasurable_wordOperator_apply α P p measurable_fst hF
  have hfi : Integrable f ((wordMeasure ν (m+1)).prod (durationMeasure m T)) :=
    integrable_wordOperator_apply_of_exponentialGrowth α P p (durationMeasure m T) (m+1) F hF hell hmoment hM
  have hs : MeasurePreserving S (ξ.prod ν) ((wordMeasure ν (m+1)).prod (durationMeasure m T)) :=
    ⟨measurable_terminalWord m,map_terminalWord ν m T⟩
  have hi : Integrable (f ∘ S) (ξ.prod ν) := hs.integrable_comp_of_integrable hfi
  have hframe (a : HaarLabel G) (v : V) :
      wordOperator α P p 1 (fun _ => a) v =
        P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) v := by
    simp [wordOperator,groupEndpoint,wordCoeff,List.ofFn_succ,List.ofFn_zero,endpoint,
      HaarLabel.groupValue_mul,coefficient]
  have hk (z : R) : Integrable (k z) ν := by
    have hmap : Measurable (fun a => S (z,a)) := (measurable_terminalWord m).comp (measurable_const.prodMk measurable_id)
    have hu : Measurable (fun a : HaarLabel G => fun _ : Fin 1 => a) := measurable_pi_iff.mpr (fun _ => measurable_id)
    have hmeas := stronglyMeasurable_wordOperator_apply α P p hu (hF.comp_measurable hmap)
    simp_rw [hframe] at hmeas
    refine (hmoment.mul_const (M*Real.exp (b*totalLength ell m z.1))).mono' hmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun a => ((P.homogeneous _ _).le_opNorm _).trans ?_
    refine (mul_le_mul (P.homogeneous_bound _ _) (hM (S (z,a))) (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
    change ‖taggedCoefficient α p a‖*(M*Real.exp (b*totalLength ell (m+1) (Fin.snoc z.1 a))) = _
    rw [totalLength_snoc,mul_add,Real.exp_add]
    ring
  have he (z : R) : H z = ∫ a, (f ∘ S) (z,a) ∂ν := by
    change wordOperator α P p m z.1 (∫ a, k z a ∂ν) = _
    rw [← (wordOperator α P p m z.1).integral_comp_comm (hk z)]
    exact integral_congr_ae (ae_of_all _ fun a => wordOperator_snoc_apply α P p m z.1 a (F (S (z,a))))
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ fun z => (he z).symm),?_⟩
  change (∫ z, H z ∂ξ) = ∫ z, f z ∂_
  rw [← integral_terminalWord ν m T f hf]
  change _ = ∫ z, (f ∘ S) z ∂ξ.prod ν
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ he)

theorem integral_wordOperator_terminal_sum {ι : Type*} (J : Finset ι) (m : ℕ) (T : ℝ)
    (F : ι → (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → V)
    (hF : ∀ i ∈ J, StronglyMeasurable (F i))
    {ell : G → ℝ} (hell : Measurable ell) {b : ℝ}
    (hmoment : Integrable (fun a => Real.exp (b*ell (HaarLabel.groupValue a))*‖taggedCoefficient α p a‖) ν)
    (hM : ∀ i ∈ J, ∃ M : ℝ, ∀ z, ‖F i z‖ ≤ M * Real.exp (b*totalLength ell (m+1) z.1)) :
    let ξ := (wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m T))
    let H (z : (Fin m → HaarLabel G) × (Fin m → ℝ)) := wordOperator α P p m z.1
      (∑ i ∈ J, ∫ a, P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a)
        (F i (Fin.snoc z.1 a,durationMap z.2)) ∂ν)
    Integrable H ξ ∧ (∫ z, H z ∂ξ) =
      ∑ i ∈ J, ∫ z, wordOperator α P p (m+1) z.1 (F i z) ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  intro ξ H
  let Q (i : ι) (z : (Fin m → HaarLabel G) × (Fin m → ℝ)) := wordOperator α P p m z.1
    (∫ a, P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) (F i (Fin.snoc z.1 a,durationMap z.2)) ∂ν)
  have he (i : ι) (hi : i ∈ J) :=
    wordOperator_terminal_integral α P p m T (F i) (hF i hi) hell hmoment (hM i hi).choose_spec
  have hH : H = fun z => ∑ i ∈ J, Q i z := by
    funext z
    simp [H,Q,map_sum]
  rw [hH]
  refine ⟨integrable_finsetSum J (fun i hi => (he i hi).1),?_⟩
  rw [integral_finsetSum J (f := Q) (fun i hi => (he i hi).1)]
  exact Finset.sum_congr rfl fun i hi => (he i hi).2

end Bost.LocallyCompact.HaarWords
