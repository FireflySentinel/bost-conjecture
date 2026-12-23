module

public import Bost.LocallyCompact.HaarTaggedMultiplication

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology

namespace Bost.LocallyCompact

variable {X Y Z D F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem integral_endpointSimple {μ : Measure X} {read : X → Z} (hm : Measurable read)
    {k : X → D} (hk : Integrable k μ) (A : SimpleFunc Z (D →L[ℝ] F)) :
    (∫ t, A (read t) (k t) ∂μ) = ∑ a ∈ A.range, a (∫ t in read ⁻¹' (A ⁻¹' {a}), k t ∂μ) := by
  classical
  have heq (t : X) : A (read t) (k t) = ∑ a ∈ A.range,
      (read ⁻¹' (A ⁻¹' {a})).indicator (fun t => a (k t)) t := by
    rw [Finset.sum_eq_single (A (read t))]
    · have hh : t ∈ read ⁻¹' (A ⁻¹' {A (read t)}) := rfl
      rw [indicator_of_mem hh]
    · intro a ha ha'
      have hh : t ∉ read ⁻¹' (A ⁻¹' {a}) := fun hh => ha' (Eq.symm hh)
      exact indicator_of_notMem hh _
    · exact fun hn => False.elim (hn (SimpleFunc.mem_range_self _ _))
  simp_rw [heq]
  rw [integral_finsetSum _ (fun a _ => (a.integrable_comp hk).indicator (hm (A.measurableSet_fiber a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator (hm (A.measurableSet_fiber a))]
  exact a.integral_comp_comm hk.integrableOn

omit [CompleteSpace D] [CompleteSpace F] in
private theorem tendsto_integral_endpointApprox {μ : Measure X} {read : X → Z} (hm : Measurable read)
    {k : X → D} (hk : Integrable k μ) (L : Z → D →L[ℝ] F) (hL : StronglyMeasurable L)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, ‖L z‖ ≤ M) :
    Tendsto (fun n => ∫ t, hL.approxBounded M n (read t) (k t) ∂μ) atTop
      (𝓝 (∫ t, L (read t) (k t) ∂μ)) := by
  let A := hL.approxBounded M
  let ev := fun z : (D →L[ℝ] F) × D => z.1 z.2
  have hEv : Continuous ev := by unfold ev; fun_prop
  refine tendsto_integral_of_dominated_convergence (fun t => M*‖k t‖) (fun n => ?_)
    (hk.norm.const_mul M) (fun n => ae_of_all _ fun t =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hL.norm_approxBounded_le hM n (read t)) (norm_nonneg _))) ?_
  · exact hEv.comp_aestronglyMeasurable (((A n).stronglyMeasurable.comp_measurable hm).aestronglyMeasurable.prodMk
      hk.aestronglyMeasurable)
  · exact ae_of_all _ fun t => (ContinuousLinearMap.apply ℝ F (k t)).continuous.continuousAt.tendsto.comp
      (hL.tendsto_approxBounded_of_norm_le (hb (read t)))

theorem integral_endpointOperator_eq {μ : Measure X} {ν : Measure Y}
    {read : X → Z} (he : Measurable read) {read' : Y → Z} (he' : Measurable read')
    {f : X → D} (hf : Integrable f μ) {g : Y → D} (hg : Integrable g ν)
    (h : ∀ E : Set Z, MeasurableSet E →
      (∫ x in read ⁻¹' E, f x ∂μ) = ∫ y in read' ⁻¹' E, g y ∂ν)
    (L : Z → D →L[ℝ] F) (hL : StronglyMeasurable L) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖L z‖ ≤ M) :
    (∫ x, L (read x) (f x) ∂μ) = ∫ y, L (read' y) (g y) ∂ν := by
  classical
  let A := hL.approxBounded M
  have hin (n : ℕ) : (∫ x, A n (read x) (f x) ∂μ) = ∫ y, A n (read' y) (g y) ∂ν := by
    rw [integral_endpointSimple he hf,integral_endpointSimple he' hg]
    exact Finset.sum_congr rfl (fun a _ => congrArg a (h _ ((A n).measurableSet_fiber a)))
  exact tendsto_nhds_unique (tendsto_integral_endpointApprox he hf L hL hM hb)
    (by simpa only [A,hin] using tendsto_integral_endpointApprox he' hg L hL hM hb)

omit [CompleteSpace D] [CompleteSpace F] in
private theorem tendsto_integral_endpointStrongApprox [TopologicalSpace Z]
    {μ : Measure X} {read : X → Z} (hm : Measurable read) {k : X → D} (hk : Integrable k μ)
    (L : Z → D →L[ℝ] F) (heval : ∀ a, Continuous (fun z => L z a)) {M : ℝ} (hb : ∀ z, ‖L z‖ ≤ M)
    (hId : StronglyMeasurable (id : Z → Z)) :
    Tendsto (fun n => ∫ t, ((hId.approx n).map L) (read t) (k t) ∂μ) atTop
      (𝓝 (∫ t, L (read t) (k t) ∂μ)) := by
  let A := fun n => (hId.approx n).map L
  let ev := fun z : (D →L[ℝ] F) × D => z.1 z.2
  have hev : Continuous ev := by unfold ev; fun_prop
  refine tendsto_integral_of_dominated_convergence (fun t => M*‖k t‖) (fun n => ?_)
    (hk.norm.const_mul M) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · exact hev.comp_aestronglyMeasurable (((A n).stronglyMeasurable.comp_measurable hm).aestronglyMeasurable.prodMk
      hk.aestronglyMeasurable)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  · exact (heval (k t)).continuousAt.tendsto.comp (hId.tendsto_approx (read t))

theorem integral_endpointOperator_eq_of_continuous_apply [TopologicalSpace Z]
    {μ : Measure X} {ν : Measure Y} {read : X → Z} (he : Measurable read)
    {read' : Y → Z} (he' : Measurable read') {f : X → D} (hf : Integrable f μ) {g : Y → D} (hg : Integrable g ν)
    (h : ∀ E : Set Z, MeasurableSet E →
      (∫ x in read ⁻¹' E, f x ∂μ) = ∫ y in read' ⁻¹' E, g y ∂ν)
    (L : Z → D →L[ℝ] F) (heval : ∀ a, Continuous (fun z => L z a))
    {M : ℝ} (hb : ∀ z, ‖L z‖ ≤ M) (hId : StronglyMeasurable (id : Z → Z)) :
    (∫ x, L (read x) (f x) ∂μ) = ∫ y, L (read' y) (g y) ∂ν := by
  classical
  let A := fun n => (hId.approx n).map L
  have hin (n : ℕ) : (∫ x, A n (read x) (f x) ∂μ) = ∫ y, A n (read' y) (g y) ∂ν := by
    rw [integral_endpointSimple he hf,integral_endpointSimple he' hg]
    exact Finset.sum_congr rfl (fun a _ => congrArg a (h _ ((A n).measurableSet_fiber a)))
  exact tendsto_nhds_unique (tendsto_integral_endpointStrongApprox he hf L heval hb hId)
    (by simpa only [A,hin] using tendsto_integral_endpointStrongApprox he' hg L heval hb hId)

section HaarMerge

open Bost.Analytic WithLp

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  (μ : Measure G) [SigmaFinite μ] [Measure.IsMulLeftInvariant μ]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem integral_twistedConvolution_endpointOperator {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ)
    (L : G → A →L[ℝ] V) (hL : StronglyMeasurable L) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ g, ‖L g‖ ≤ M) :
    (∫ g, L g (twistedConvolution α μ f k g) ∂μ) =
      ∫ z : G × G, L (z.1*z.2) (productKernel α f k z) ∂(μ.prod μ) := by
  refine integral_endpointOperator_eq (read := id) measurable_id
    (read' := fun z : G × G => z.1*z.2) (measurable_fst.mul measurable_snd)
    (integrable_twistedConvolution α μ hf hk) (integrable_productKernel α μ hf hk) ?_ L hL hM hb
  intro E hE
  have hpre : MeasurableSet ((fun z : G × G => z.1*z.2) ⁻¹' E) :=
    (measurable_fst.mul measurable_snd) hE
  rw [← integral_indicator hpre]
  exact setIntegral_twistedConvolution_endpoint μ α hf hk hE

theorem integral_taggedIdempotent_merge {p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)}
    (hp : p*p = p) (L : G → A →L[ℝ] V) (hL : StronglyMeasurable L) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ g, ‖L g‖ ≤ M) :
    let f := (ofLp p).snd
    let c := scalarQuotient 𝕜 p
    c*c = c ∧
    (∫ g, L g (f g) ∂μ) =
      (∫ g, L g (c • f g) ∂μ) + (∫ g, L g (c • f g) ∂μ) +
      ∫ z : G × G, L (z.1*z.2) (productKernel α f f z) ∂(μ.prod μ) := by
  dsimp only
  let f := (ofLp p).snd
  let c := scalarQuotient 𝕜 p
  have hc : c*c = c := (map_mul (scalarQuotient 𝕜) p p).symm.trans (congrArg (scalarQuotient 𝕜) hp)
  refine ⟨hc,?_⟩
  have he : (fun g => f g) =ᵐ[μ] fun g => c • f g + c • f g + twistedConvolution α μ f f g := by
    have h : f = c • f+c • f+f*f := congrArg (fun a : BanachUnitization 𝕜 (HaarCrossedProduct α μ) => (ofLp a).snd) hp.symm
    have heq : ∀ g : G, f g = (c • f+c • f+f*f : HaarCrossedProduct α μ) g :=
      fun g => congrArg (fun a : HaarCrossedProduct α μ => a g) h
    filter_upwards [HaarCrossedProduct.coe_add (c • f+c • f) (f*f),
      HaarCrossedProduct.coe_add (c • f) (c • f),HaarCrossedProduct.coe_mul f f,
      HaarCrossedProduct.coe_smul c f] with g h₁ h₂ h₃ h₄
    exact (heq g).trans (by simpa only [Pi.add_apply,Pi.smul_apply,h₂,h₃,h₄] using h₁)
  let U := fun z : (A →L[ℝ] V) × A => z.1 z.2
  have hU : Continuous U := by unfold U; fun_prop
  have hI {a : G → A} (ha : Integrable a μ) : Integrable (fun x => L x (a x)) μ :=
    (ha.norm.const_mul M).mono' (hU.comp_aestronglyMeasurable
      (hL.aestronglyMeasurable.prodMk ha.aestronglyMeasurable))
      (ae_of_all _ fun x => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  have hf := HaarCrossedProduct.integrable f
  have hs := hI (hf.smul c)
  have ht := hI (integrable_twistedConvolution α μ hf hf)
  let u := fun g : G => L g (c • f g)
  let z := fun g : G => L g (twistedConvolution α μ f f g)
  change (∫ g, L g (f g) ∂μ) = (∫ g, u g ∂μ)+(∫ g, u g ∂μ)+_
  have he' : (fun g => L g (f g)) =ᵐ[μ] (u+u)+z := by
    filter_upwards [he] with g hg
    change L g (f g) = (u g+u g)+z g
    rw [hg,map_add,map_add]
  have hu : Integrable u μ := hs
  have hz : Integrable z μ := ht
  have hgroup : (∫ g, z g ∂μ) = ∫ g : G × G, L (g.1*g.2) (productKernel α f f g) ∂(μ.prod μ) :=
    integral_twistedConvolution_endpointOperator α μ hf hf L hL hM hb
  calc
    _ = ∫ g, (u+u+z) g ∂μ := integral_congr_ae he'
    _ = (∫ g, (u+u) g ∂μ)+(∫ g, z g ∂μ) := integral_add (hu.add hu) hz
    _ = ((∫ g, u g ∂μ)+(∫ g, u g ∂μ))+(∫ g, z g ∂μ) :=
      congrArg (·+(∫ g, z g ∂μ)) (integral_add hu hu)
    _ = _ := congrArg ((∫ g, u g ∂μ)+(∫ g, u g ∂μ)+·) hgroup

end HaarMerge

end Bost.LocallyCompact
