module

public import Bost.LocallyCompact.HaarWordRowSeries
public import Bost.LocallyCompact.HaarPathVectorIntegral
public import Bost.LocallyCompact.VectorKernelFubini

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open Filter
open scoped Topology MeasureTheory.VectorMeasure

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A Y : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "ν" => HaarLabel.measure μ
local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {p : (BanachUnitization 𝕜 (HaarCrossedProduct α μ))} {m : ℕ} {T : ℝ} {k : WordLayerDomain G m → ℝ}
  {read : WordLayerDomain G m → Y} {Q : VectorMeasure Y (BanachUnitization 𝕜 (HaarCrossedProduct α μ))}

theorem RepresentsWordLayer.endpointIntegral (h : RepresentsWordLayer α p m T k read Q)
    (hr : Measurable read)
    (hk : Integrable (fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
      ((wordMeasure ν (m+1)).prod (durationMeasure m T)))
    {C : Set Y} (hC : MeasurableSet C) {E : Set (HaarLabel G)} (hE : MeasurableSet E) :
    (∫ g in E, taggedCoefficient α (Q C) g ∂ν) =
      ∫ z in read ⁻¹' C ∩ (fun z => taggedEndpoint (m+1) z.1) ⁻¹' E,
        k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  classical
  let ξ := wordMeasure ν (m+1)
  let τ := durationMeasure m T
  let u₀ : Fin (m+1) → HaarLabel G := fun _ => HaarLabel.star
  let K := fun z : WordLayerDomain G m => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
  let F := taggedCoefficient α (Q C)
  let e := fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1
  let D := read ⁻¹' C ∩ e ⁻¹' E
  let s := ((scalarQuotient 𝕜 (I := A)).toContinuousLinearMap.restrictScalars ℝ)
  let i := (idealCoordinateCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ
  have hD : MeasurableSet D := (hr hC).inter (((measurable_taggedEndpoint _).comp measurable_fst) hE)
  have hF : Integrable F ν := integrable_taggedCoefficient α (Q C)
  have hFs : StronglyMeasurable F := stronglyMeasurable_taggedCoefficient α (Q C)
  have hS₀ : HaarLabel.star = taggedEndpoint (m+1) u₀ := by
    symm
    exact (taggedEndpoint_eq_star_iff u₀).mpr rfl
  change (∫ g in E, F g ∂ν) = ∫ z in D, K z ∂ξ.prod τ
  apply WithLp.ofLp_injective 1
  apply Unitization.ext
  · change s (∫ g in E, F g ∂ν) = s (∫ z in D, K z ∂ξ.prod τ)
    rw [← s.integral_comp_comm hF.integrableOn,← s.integral_comp_comm hk.integrableOn]
    have hl (g : G) : (E.indicator (fun a => s (F a))) (HaarLabel.ofGroup g) = 0 := by
      by_cases hg : HaarLabel.ofGroup g ∈ E
      · rw [indicator_of_mem hg]; rfl
      · exact indicator_of_notMem hg _
    rw [← integral_indicator hE,HaarLabel.integral_split
      ((s.integrable_comp hF).indicator hE) ((s.continuous.comp_stronglyMeasurable hFs).indicator hE)]
    simp only [hl,integral_zero,add_zero]
    rw [← integral_indicator hD,integral_prod _ ((s.integrable_comp (show Integrable K (ξ.prod τ) from hk)).indicator hD)]
    have hfiber (u : Fin (m+1) → HaarLabel G) :
        (∫ t, D.indicator (fun a => s (K a)) (u,t) ∂τ) =
          ({u₀} : Set (Fin (m+1) → HaarLabel G)).indicator
            (fun _ => ∫ t, D.indicator (fun a => s (K a)) (u₀,t) ∂τ) u := by
      by_cases hu : u = u₀
      · subst u; rw [indicator_of_mem (mem_singleton u₀)]
      · have hzero (t : Fin m → NNReal) : (fun a => s (K a)) (u,t) = 0 := by
          change k (u,t) • scalarQuotient 𝕜 (wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) u) = 0
          rw [taggedWord_scalar_zero α p hu,smul_zero]
        simp only [indicator_apply,hzero,ite_self,integral_zero,mem_singleton_iff,hu,ite_false]
    rw [integral_congr_ae (ae_of_all _ hfiber)]
    rw [integral_indicator (measurableSet_singleton u₀),setIntegral_const,Measure.real,wordMeasure_star,
      ENNReal.toReal_one,one_smul]
    by_cases hstar : HaarLabel.star ∈ E
    · rw [indicator_of_mem hstar]
      change scalarQuotient 𝕜 (Q C) = _
      rw [(h C hC).1,← integral_indicator (show MeasurableSet
        ((fun t : Fin m → NNReal => read (fun _ : Fin (m+1) => (HaarLabel.star : HaarLabel G),t)) ⁻¹' C)
        from (hr.comp (measurable_const.prodMk measurable_id)) hC)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have he : (u₀,t) ∈ D ↔ read (u₀,t) ∈ C := by
        simp only [D,mem_inter_iff,mem_preimage,e,← hS₀,and_true,hstar]
      change indicator _ _ t = D.indicator (fun a => s (K a)) (u₀,t)
      rw [indicator_apply,indicator_apply]
      refine if_congr he.symm ?_ rfl
      change k (u₀,t) • _ = scalarQuotient 𝕜 (K (u₀,t))
      rw [show K (u₀,t) = k (u₀,t) • scalarSection 𝕜 ((scalarQuotient 𝕜 p)^(m+1)) from by
        simp only [K,u₀,taggedWord_allStar]]
      rfl
    · rw [indicator_of_notMem hstar]
      have he (t : Fin m → NNReal) : (u₀,t) ∉ D := fun ht => hstar (by
        have htag : e (u₀,t) ∈ E := ht.2
        simpa only [e,← hS₀] using htag)
      simp only [indicator_of_notMem (he _),MeasureTheory.integral_zero]
  · change i (∫ g in E, F g ∂ν) = i (∫ z in D, K z ∂ξ.prod τ)
    rw [← i.integral_comp_comm hF.integrableOn,← i.integral_comp_comm hk.integrableOn,← integral_indicator hE,
      HaarLabel.integral_split ((i.integrable_comp hF).indicator hE)
        ((i.continuous.comp_stronglyMeasurable hFs).indicator hE)]
    have hz : E.indicator (fun a => i (F a)) HaarLabel.star = 0 := by
      simp only [indicator_apply]
      split <;> rfl
    rw [hz,zero_add]
    have he (g : G) : (E.indicator (fun a => i (F a))) (HaarLabel.ofGroup g) =
        (HaarLabel.ofGroup ⁻¹' E).indicator (fun g => (ofLp (Q C)).snd g) g := by
      simp only [indicator_apply,mem_preimage]
      rfl
    simp_rw [he]
    rw [integral_indicator (HaarLabel.measurableEmbedding_ofGroup.measurable hE)]
    exact (h C hC).2 E hE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

theorem RepresentsWordLayer.integrated_apply (h : RepresentsWordLayer α p m T k read Q)
    (hr : Measurable read)
    (hk : Integrable (fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
      ((wordMeasure ν (m+1)).prod (durationMeasure m T)))
    (hP : P.representation (1 : A₁) = 1) {C : Set Y} (hC : MeasurableSet C) (x : V) :
    integratedTagged α P (Q C) x =
      ∫ z in read ⁻¹' C,
        taggedVectorTest α P (fun _ => x) (taggedEndpoint (m+1) z.1)
          (k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  rw [integratedTagged_apply_integral α P hP]
  let e : WordLayerDomain G m → HaarLabel G := fun z => taggedEndpoint (m+1) z.1
  let L : HaarLabel G → A₁ →L[ℝ] V := taggedVectorTest α P (fun _ => x)
  have hread : Measurable e := (measurable_taggedEndpoint _).comp measurable_fst
  refine integral_endpointOperator_eq_of_continuous_apply measurable_id hread
    (integrable_taggedCoefficient α (Q C)) (hk.integrableOn (s := read ⁻¹' C)) ?_ L
    (continuous_taggedVectorTest_apply α P continuous_const) (norm_taggedVectorTest_le α P _)
    HaarLabel.stronglyMeasurable_id
  intro E hE
  rw [Measure.restrict_restrict (hread hE),Set.inter_comm]
  exact RepresentsWordLayer.endpointIntegral α h hr hk hC hE

def integratedTaggedAction : V →L[ℝ] B →L[ℝ] V :=
  let L : B →L[𝕜] (V →L[𝕜] V) :=
    ((integratedTagged α (μ := μ) P).toLinearMap).mkContinuous 1
      (fun p => (norm_integratedTagged_le α P p).trans_eq (one_mul _).symm)
  (((ContinuousLinearMap.restrictScalarsIsometry 𝕜 V V ℝ ℝ).toContinuousLinearMap).comp
    (L.restrictScalars ℝ)).flip

omit [T2Space G] in
theorem integratedTaggedAction_apply (x : V) (b : B) :
    integratedTaggedAction α P x b = integratedTagged α P b x := rfl

omit [T2Space G] in
theorem norm_integratedTaggedAction_le : ‖integratedTaggedAction α (μ := μ) P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro b
  rw [integratedTaggedAction_apply,mul_comm ‖v‖ ‖b‖]
  exact ((integratedTagged α P b).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_integratedTagged_le α P b) (norm_nonneg _))

omit [T2Space G] in
theorem integratedTaggedAction_mul (a b : B) (v : V) :
    integratedTaggedAction α P v (a*b) = integratedTaggedAction α P (integratedTaggedAction α P v b) a := by
  simp only [integratedTaggedAction_apply,map_mul,mul_apply_eq_comp]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] [α.StronglyContinuous] [NormedSpace ℝ V]
    [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
private theorem continuous_wordAction :
    Continuous (fun z : HaarLabel G × A₁ × V => P.homogeneous (HaarLabel.groupValue z.1) z.2.1 z.2.2) :=
  ((taggedRepresentationLinear α P).continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
    (P.continuous_group.comp ((HaarLabel.continuous_groupValue.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)))

theorem RepresentsWordLayer.integral_action (h : RepresentsWordLayer α p m T k read Q)
    [IsFiniteMeasure Q.variation] (hr : Measurable read)
    (hk : Integrable (fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
      ((wordMeasure ν (m+1)).prod (durationMeasure m T)))
    (hP : P.representation (1 : A₁) = 1) (f : Y → V) (hf : StronglyMeasurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) :
    (∫ᵛ y, f y ∂[integratedTaggedAction α P; Q]) =
      ∫ z, taggedVectorTest α P (fun _ => f (read z)) (taggedEndpoint (m+1) z.1)
        (k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  classical
  let σ := (wordMeasure ν (m+1)).prod (durationMeasure m T)
  let K := fun z : WordLayerDomain G m => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
  let e := fun z : WordLayerDomain G m => taggedEndpoint (m+1) z.1
  let U := fun (z : WordLayerDomain G m) (v : V) => P.homogeneous (HaarLabel.groupValue (e z)) (K z) v
  let L := integratedTaggedAction α (μ := μ) P
  have he : StronglyMeasurable e :=
    HaarLabel.stronglyMeasurable_id.comp_measurable ((measurable_taggedEndpoint _).comp measurable_fst)
  have hmeas {w : Y → V} (hw : StronglyMeasurable w) : AEStronglyMeasurable (fun z => U z (w (read z))) σ :=
    (continuous_wordAction α P).comp_aestronglyMeasurable
      (he.aestronglyMeasurable.prodMk (hk.aestronglyMeasurable.prodMk
        (hw.comp_measurable hr).aestronglyMeasurable))
  have hn (z : WordLayerDomain G m) (x : V) : ‖U z x‖ ≤ ‖K z‖*‖x‖ :=
    ((P.homogeneous (HaarLabel.groupValue (e z)) (K z)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (P.homogeneous_bound _ _) (norm_nonneg _))
  let F := hf.approxBounded M
  have hleft : Tendsto (fun n => ∫ᵛ y, F n y ∂[L; Q]) atTop (𝓝 (∫ᵛ y, f y ∂[L; Q])) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (F n).stronglyMeasurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hf.norm_approxBounded_le hM n))
      (ae_of_all _ fun y => hf.tendsto_approxBounded_of_norm_le (hb y))
  have hright : Tendsto (fun n => ∫ z, U z (F n (read z)) ∂σ) atTop (𝓝 (∫ z, U z (f (read z)) ∂σ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun z => ‖K z‖*M)
      (fun n => hmeas (F n).stronglyMeasurable) (hk.norm.mul_const _)
      (fun n => ae_of_all _ fun z => (hn _ _).trans
        (mul_le_mul_of_nonneg_left (hf.norm_approxBounded_le hM n _) (norm_nonneg _)))
      (ae_of_all _ fun z => (P.homogeneous (HaarLabel.groupValue (e z)) (K z)).continuous.continuousAt.tendsto.comp
        (hf.tendsto_approxBounded_of_norm_le (hb (read z))))
  have hs (n : ℕ) : (∫ᵛ y, F n y ∂[L; Q]) = ∫ z, U z (F n (read z)) ∂σ := by
    let E := fun a : V => (F n) ⁻¹' {a}
    have hE (a : V) : MeasurableSet (read ⁻¹' E a) := hr ((F n).measurableSet_fiber a)
    have hsum (z : WordLayerDomain G m) : U z (F n (read z)) =
        ∑ a ∈ (F n).range, (read ⁻¹' E a).indicator (fun z => U z a) z := by
      rw [Finset.sum_eq_single (F n (read z))]
      · simp [E]
      · intro a _ ha
        exact indicator_of_notMem (fun hz => ha (Eq.symm hz)) _
      · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
    rw [VectorMeasure.integral_eq_setToFun]
    rw [setToFun_simpleFunc _ _ (SimpleFunc.integrable_of_isFiniteMeasure _)]
    change (∑ a ∈ (F n).range, integratedTagged α P (Q (E a)) a) = _
    simp_rw [hsum]
    rw [MeasureTheory.integral_finsetSum _]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_indicator (hE a)]
      exact RepresentsWordLayer.integrated_apply α P h hr hk hP ((F n).measurableSet_fiber a) a
    · intro a ha
      apply Integrable.indicator _ (hE a)
      exact (hk.norm.mul_const ‖a‖).mono' (hmeas (stronglyMeasurable_const (b := a)))
        (ae_of_all _ fun z => hn z a)
  have hlim : Tendsto (fun n => ∫ᵛ y, F n y ∂[L; Q]) atTop (𝓝 (∫ z, U z (f (read z)) ∂σ)) := by
    simpa only [hs] using hright
  exact tendsto_nhds_unique hleft hlim

theorem RepresentsWordLayer.integral_action_unweight (h : RepresentsWordLayer α p m T k read Q)
    [IsFiniteMeasure Q.variation] (hr : Measurable read)
    (hk : Integrable (fun z => k z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
      ((wordMeasure ν (m+1)).prod (durationMeasure m T)))
    (hP : P.representation (1 : A₁) = 1) (f : Y → V) (hf : StronglyMeasurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    (Z : Y → ℝ) (hZ : StronglyMeasurable Z) (hZ₀ : ∀ y, 1 ≤ Z y) (Z₀ : ℝ)
    (q : WordLayerDomain G m → ℝ) (hq : ∀ z, k z = (Z (read z)/Z₀)*q z) :
    (∫ᵛ y, (Z y)⁻¹ • f y ∂[integratedTaggedAction α P; Q]) =
      Z₀⁻¹ • ∫ z, taggedVectorTest α P (fun _ => f (read z)) (taggedEndpoint (m+1) z.1)
        (q z • wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1)
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  let g := fun y => (Z y)⁻¹ • f y
  have hg : StronglyMeasurable g := hZ.inv₀.smul hf
  have hZpos (y : Y) : 0 < Z y := zero_lt_one.trans_le (hZ₀ y)
  have hgB (y : Y) : ‖g y‖ ≤ M := by
    change ‖(Z y)⁻¹ • f y‖ ≤ M
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hZpos y).le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hZ₀ y))).trans (hb y)
  change (∫ᵛ y, g y ∂[integratedTaggedAction α P; Q]) = _
  rw [RepresentsWordLayer.integral_action α P h hr hk hP g hg hM hgB,← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let c := wordCoeff (unitizationAction α) (taggedCoefficient α p) (m+1) z.1
  let e := taggedEndpoint (m+1) z.1
  let a := Z (read z)
  have ha : a ≠ 0 := (hZpos (read z)).ne'
  change taggedVectorTest α P (fun _ => a⁻¹ • f (read z)) e (k z • c) =
    Z₀⁻¹ • taggedVectorTest α P (fun _ => f (read z)) e (q z • c)
  rw [hq,show Z (read z) = a from rfl,mul_smul,map_smul,taggedVectorTest_apply,taggedVectorTest_apply]
  rw [show P.homogeneous (HaarLabel.groupValue e) (q z • c) (a⁻¹ • f (read z)) =
      a⁻¹ • P.homogeneous (HaarLabel.groupValue e) (q z • c) (f (read z)) from
      ((P.homogeneous (HaarLabel.groupValue e) (q z • c)).restrictScalars ℝ).map_smul _ _,smul_smul]
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ha,one_mul]

end Bost.LocallyCompact.HaarWords
