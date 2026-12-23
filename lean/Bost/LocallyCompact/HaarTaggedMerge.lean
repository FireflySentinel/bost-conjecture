module

public import Bost.LocallyCompact.HaarTaggedWordInput
public import Bost.LocallyCompact.HaarEndpointTests
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Uniformity

namespace Bost.LocallyCompact

namespace HaarLabel

variable {G : Type*} [MeasurableSpace G]

private theorem measurableSet_star : MeasurableSet ({star} : Set (HaarLabel G)) := by
  apply measurableSet_sum_iff.mpr
  have h₁ : (Sum.inl : Unit → HaarLabel G) ⁻¹' {star} = univ := by ext u; cases u; simp [star]
  have h₂ : (Sum.inr : G → HaarLabel G) ⁻¹' {star} = ∅ := by ext g; simp [star]
  rw [h₁,h₂]
  exact ⟨MeasurableSet.univ,MeasurableSet.empty⟩

theorem measurable_mul [Monoid G] [MeasurableMul₂ G] :
    Measurable (fun z : HaarLabel G × HaarLabel G => mul z.1 z.2) := by
  classical
  let S := {p : HaarLabel G × HaarLabel G | p.1 = star ∧ p.2 = star}
  have hS : MeasurableSet S := measurableSet_star.prod measurableSet_star
  have he (z : HaarLabel G × HaarLabel G) : mul z.1 z.2 =
      S.piecewise (fun _ => star) (fun p => ofGroup (groupValue p.1*groupValue p.2)) z := by
    rcases z with ⟨g,h⟩
    cases g <;> cases h <;> simp [S,star,mul,groupValue,ofGroup,Set.piecewise]
  simp_rw [he]
  exact measurable_const.piecewise hS (measurableEmbedding_ofGroup.measurable.comp
    ((measurable_groupValue.comp measurable_fst).mul (measurable_groupValue.comp measurable_snd)))

theorem integral_prod_split {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (μ : Measure G) [SigmaFinite μ] {f : HaarLabel G × HaarLabel G → A}
    (hf : Integrable f ((measure μ).prod (measure μ))) (hm : StronglyMeasurable f) :
    (∫ z, f z ∂(measure μ).prod (measure μ)) =
      (f (star,star)+∫ h, f (star,ofGroup h) ∂μ)+
        ((∫ g, f (ofGroup g,star) ∂μ)+∫ z, f (ofGroup z.1,ofGroup z.2) ∂μ.prod μ) := by
  let a := Measure.dirac (star : HaarLabel G)
  let b := μ.map ofGroup
  let : SigmaFinite b := measurableEmbedding_ofGroup.sigmaFinite_map
  have hμ : measure μ = a+b := rfl
  simp only [hμ,Measure.add_prod,Measure.prod_add] at hf ⊢
  obtain ⟨⟨haa,hab⟩,⟨hba,hbb⟩⟩ := by simpa only [integrable_add_measure] using hf
  rw [integral_add_measure (haa.add_measure hab) (hba.add_measure hbb),
    integral_add_measure haa hab,integral_add_measure hba hbb]
  have he := measurableEmbedding_ofGroup (G := G)
  have hleft : Measurable (fun h : G => ((star : HaarLabel G),ofGroup h)) := measurable_const.prodMk he.measurable
  have hright : Measurable (fun g : G => (ofGroup g,(star : HaarLabel G))) := he.measurable.prodMk measurable_const
  have hpair := (he.prodMap he).measurable
  have ha' : a.prod a = Measure.dirac (star,star) := Measure.dirac_prod_dirac
  have hb' : a.prod b = μ.map (fun h => (star,ofGroup h)) := by
    change (Measure.dirac (star : HaarLabel G)).prod (μ.map ofGroup) = _
    rw [Measure.dirac_prod,Measure.map_map measurable_prodMk_left he.measurable]
    rfl
  have hc' : b.prod a = μ.map (fun g => (ofGroup g,star)) := by
    change (μ.map ofGroup).prod (Measure.dirac (star : HaarLabel G)) = _
    rw [Measure.prod_dirac,Measure.map_map measurable_prodMk_right he.measurable]
    rfl
  have hd' : b.prod b = (μ.prod μ).map (Prod.map ofGroup ofGroup) :=
    Measure.map_prod_map μ μ he.measurable he.measurable
  rw [ha',hb',hc',hd',integral_dirac' _ _ hm,integral_map_of_stronglyMeasurable hleft hm,
    integral_map_of_stronglyMeasurable hright hm,integral_map_of_stronglyMeasurable hpair hm]
  abel

theorem stronglyMeasurable_id [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [BorelSpace G] : StronglyMeasurable (id : HaarLabel G → HaarLabel G) := by
  classical
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let : (𝓤 G).IsCountablyGenerated := by rw [uniformity_eq_comap_nhds_one']; infer_instance
  let : TopologicalSpace.PseudoMetrizableSpace G := UniformSpace.pseudoMetrizableSpace
  let retract : HaarLabel G → G := Sum.elim (fun _ => 1) id
  have hr : Measurable retract := measurable_const.sumElim measurable_id
  have hi : StronglyMeasurable (fun z => Sum.inr (retract z) : HaarLabel G → HaarLabel G) :=
    continuous_inr.comp_stronglyMeasurable (_root_.stronglyMeasurable_id.comp_measurable hr)
  let E : Set (HaarLabel G) := {HaarLabel.star}
  let c : HaarLabel G → HaarLabel G := fun _ => HaarLabel.star
  let e : HaarLabel G → HaarLabel G := fun z => Sum.inr (retract z)
  have hh : StronglyMeasurable (E.piecewise c e) :=
    StronglyMeasurable.piecewise measurableSet_star stronglyMeasurable_const hi
  have he : E.piecewise c e = id := by
    funext z
    rcases z with (u|g)
    · cases u
      rw [Set.piecewise_eq_of_mem E c e (show Sum.inl () ∈ E from rfl)]
      rfl
    · rw [Set.piecewise_eq_of_notMem E c e (show Sum.inr g ∉ E by simp [E,HaarLabel.star])]
      rfl
  rwa [← he]

end HaarLabel

namespace HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def taggedPairCoefficient (a b : B) (z : HaarLabel G × HaarLabel G) : A₁ :=
  taggedCoefficient α a z.1 * unitizationAction α (HaarLabel.groupValue z.1) (taggedCoefficient α b z.2)

theorem stronglyMeasurable_taggedPairCoefficient (a b : B) : StronglyMeasurable (taggedPairCoefficient α a b) := by
  refine ((stronglyMeasurable_taggedCoefficient α a).comp_measurable measurable_fst).mul ?_
  exact (unitizationAction α).continuous_uncurry.comp_stronglyMeasurable
    ((HaarLabel.continuous_groupValue.comp continuous_fst).stronglyMeasurable.prodMk
      ((stronglyMeasurable_taggedCoefficient α b).comp_measurable measurable_snd))

theorem integrable_taggedCoefficient (a : B) : Integrable (taggedCoefficient α a) (HaarLabel.measure μ) := by
  rw [← integrable_norm_iff (stronglyMeasurable_taggedCoefficient α a).aestronglyMeasurable]
  simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul] using
    (taggedCoefficient_moment α a (ell := fun _ => 0) measurable_const rfl 0 (by
      simpa only [zero_mul,Real.exp_zero,one_mul] using (ofLp a).snd.integrable.norm)).1

theorem integrable_taggedPairCoefficient (a b : B) :
    Integrable (taggedPairCoefficient α a b) ((HaarLabel.measure μ).prod (HaarLabel.measure μ)) := by
  have hi := (integrable_taggedCoefficient α a).norm.mul_prod (integrable_taggedCoefficient α b).norm
  exact hi.mono' (stronglyMeasurable_taggedPairCoefficient α a b).aestronglyMeasurable
    (ae_of_all _ fun z => (norm_mul_le _ _).trans_eq (by
      rw [(unitizationAction α).norm_apply]))

private def includeIdealCLM : A →L[𝕜] A₁ :=
  LinearMap.mkContinuous
    { toFun := includeIdeal 𝕜
      map_add' := map_add (includeIdeal 𝕜)
      map_smul' := map_smul (includeIdeal 𝕜) } 1
    (fun a => by change ‖includeIdeal 𝕜 a‖ ≤ 1*‖a‖; rw [one_mul,includeIdeal_norm])

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[simp] private theorem includeIdealCLM_apply (a : A) : includeIdealCLM (𝕜 := 𝕜) a = includeIdeal 𝕜 a := rfl

@[simp] private theorem taggedPairCoefficient_star_star (a b : B) :
    taggedPairCoefficient α a b (HaarLabel.star,HaarLabel.star) =
      scalarSection 𝕜 (scalarQuotient 𝕜 a*scalarQuotient 𝕜 b) := by
  simp only [taggedPairCoefficient,taggedCoefficient_star,HaarLabel.groupValue_star,unitizationAction_section,map_mul]

@[simp] private theorem taggedPairCoefficient_star_group (a b : B) (g : G) :
    taggedPairCoefficient α a b (HaarLabel.star,HaarLabel.ofGroup g) =
      includeIdeal 𝕜 (scalarQuotient 𝕜 a • (ofLp b).snd g) := by
  simp only [taggedPairCoefficient,taggedCoefficient_star,taggedCoefficient_ofGroup,
    HaarLabel.groupValue_star,IsometricAction.one_apply]
  change algebraMap 𝕜 A₁ (scalarQuotient 𝕜 a) * includeIdeal 𝕜 ((ofLp b).snd g) = _
  rw [← Algebra.smul_def,map_smul]

@[simp] private theorem taggedPairCoefficient_group_star (a b : B) (g : G) :
    taggedPairCoefficient α a b (HaarLabel.ofGroup g,HaarLabel.star) =
      includeIdeal 𝕜 (scalarQuotient 𝕜 b • (ofLp a).snd g) := by
  simp only [taggedPairCoefficient,taggedCoefficient_star,taggedCoefficient_ofGroup,
    HaarLabel.groupValue_ofGroup,unitizationAction_section]
  change includeIdeal 𝕜 ((ofLp a).snd g) * algebraMap 𝕜 A₁ (scalarQuotient 𝕜 b) = _
  rw [← Algebra.commutes,← Algebra.smul_def,map_smul]

@[simp] private theorem taggedPairCoefficient_group_group (a b : B) (g h : G) :
    taggedPairCoefficient α a b (HaarLabel.ofGroup g,HaarLabel.ofGroup h) =
      includeIdeal 𝕜 (productKernel α (ofLp a).snd (ofLp b).snd (g,h)) := by
  simp only [taggedPairCoefficient,taggedCoefficient_ofGroup,HaarLabel.groupValue_ofGroup,
    unitizationAction_include,productKernel,map_mul]

set_option backward.isDefEq.respectTransparency false in
theorem integral_taggedPair_set (a b : B) {E : Set (HaarLabel G)} (hE : MeasurableSet E) :
    (∫ g in E, taggedCoefficient α (a*b) g ∂HaarLabel.measure μ) =
      ∫ z in (fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) ⁻¹' E,
        taggedPairCoefficient α a b z ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
  let m : HaarLabel G × HaarLabel G → HaarLabel G := fun z => HaarLabel.mul z.1 z.2
  let u := E.indicator (taggedCoefficient α (a*b))
  let w := (m ⁻¹' E).indicator (taggedPairCoefficient α a b)
  let i := (includeIdealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ
  let f := (ofLp a).snd
  let k := (ofLp b).snd
  let out := (ofLp (a*b)).snd
  let F : G → A := fun g => f g
  let K : G → A := fun g => k g
  let Out : G → A := fun g => out g
  let S := HaarLabel.ofGroup ⁻¹' E
  have hS : MeasurableSet S := HaarLabel.measurableEmbedding_ofGroup.measurable hE
  have hm : Measurable m := HaarLabel.measurable_mul
  have hP : MeasurableSet (m ⁻¹' E) := hm hE
  have hu := HaarLabel.integral_split ((integrable_taggedCoefficient α (a*b)).indicator hE)
    ((stronglyMeasurable_taggedCoefficient α (a*b)).indicator hE)
  have hw := HaarLabel.integral_prod_split μ ((integrable_taggedPairCoefficient α a b).indicator hP)
    ((stronglyMeasurable_taggedPairCoefficient α a b).indicator hP)
  rw [← integral_indicator hE,← integral_indicator hP,hu,hw]
  change u HaarLabel.star + (∫ g, u (HaarLabel.ofGroup g) ∂μ) =
    (w (HaarLabel.star,HaarLabel.star)+(∫ g, w (HaarLabel.star,HaarLabel.ofGroup g) ∂μ)) +
      ((∫ g, w (HaarLabel.ofGroup g,HaarLabel.star) ∂μ)+
        ∫ z, w (HaarLabel.ofGroup z.1,HaarLabel.ofGroup z.2) ∂μ.prod μ)
  have hstar : u HaarLabel.star = w (HaarLabel.star,HaarLabel.star) := by
    dsimp only [u,w]
    by_cases h : HaarLabel.star ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (show (HaarLabel.star,HaarLabel.star) ∈ m ⁻¹' E from h)]
      simp only [taggedCoefficient_star,taggedPairCoefficient_star_star,map_mul]
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show (HaarLabel.star,HaarLabel.star) ∉ m ⁻¹' E from h)]
  have ha (g : G) : u (HaarLabel.ofGroup g) =
      i (S.indicator Out g) := by
    dsimp only [u]
    by_cases hg : g ∈ S
    · rw [indicator_of_mem (show HaarLabel.ofGroup g ∈ E from hg),indicator_of_mem hg]
      rfl
    · rw [indicator_of_notMem (show HaarLabel.ofGroup g ∉ E from hg),indicator_of_notMem hg,map_zero]
  have hb (g : G) : w (HaarLabel.star,HaarLabel.ofGroup g) =
      i (S.indicator (fun g => scalarQuotient 𝕜 a • K g) g) := by
    dsimp only [w]
    by_cases hg : g ∈ S
    · rw [indicator_of_mem (show (HaarLabel.star,HaarLabel.ofGroup g) ∈ m ⁻¹' E from hg),indicator_of_mem hg]
      exact taggedPairCoefficient_star_group α a b g
    · rw [indicator_of_notMem (show (HaarLabel.star,HaarLabel.ofGroup g) ∉ m ⁻¹' E from hg),
        indicator_of_notMem hg,map_zero]
  have hc (g : G) : w (HaarLabel.ofGroup g,HaarLabel.star) =
      i (S.indicator (fun g => scalarQuotient 𝕜 b • F g) g) := by
    have he : (HaarLabel.ofGroup g,HaarLabel.star) ∈ m ⁻¹' E ↔ g ∈ S := by
      change HaarLabel.mul (HaarLabel.ofGroup g) HaarLabel.star ∈ E ↔ _
      rw [HaarLabel.mul_star]; rfl
    dsimp only [w]
    by_cases hg : g ∈ S
    · rw [indicator_of_mem (he.mpr hg),indicator_of_mem hg]
      exact taggedPairCoefficient_group_star α a b g
    · rw [indicator_of_notMem (fun h => hg (he.mp h)),indicator_of_notMem hg,map_zero]
  let T := (fun z : G × G => m (HaarLabel.ofGroup z.1,HaarLabel.ofGroup z.2)) ⁻¹' E
  have hT : MeasurableSet T :=
    (hm.comp ((HaarLabel.measurableEmbedding_ofGroup.prodMap HaarLabel.measurableEmbedding_ofGroup).measurable)) hE
  have hd (z : G × G) : w (HaarLabel.ofGroup z.1,HaarLabel.ofGroup z.2) =
      i (T.indicator (productKernel α F K) z) := by
    dsimp only [w]
    by_cases hz : z ∈ T
    · rw [indicator_of_mem (show (HaarLabel.ofGroup z.1,HaarLabel.ofGroup z.2) ∈ m ⁻¹' E from hz),indicator_of_mem hz]
      exact taggedPairCoefficient_group_group α a b z.1 z.2
    · rw [indicator_of_notMem (show (HaarLabel.ofGroup z.1,HaarLabel.ofGroup z.2) ∉ m ⁻¹' E from hz),
        indicator_of_notMem hz,map_zero]
  have hfi : Integrable F μ := f.integrable
  have hki : Integrable K μ := k.integrable
  have hoi : Integrable Out μ := out.integrable
  have hKi : Integrable (fun g => scalarQuotient 𝕜 a • K g) μ := hki.smul _
  have hFi : Integrable (fun g => scalarQuotient 𝕜 b • F g) μ := hfi.smul _
  simp_rw [hstar,ha,hb,hc,hd]
  rw [i.integral_comp_comm (hoi.indicator hS),
    i.integral_comp_comm (hKi.indicator hS),i.integral_comp_comm (hFi.indicator hS),
    i.integral_comp_comm ((integrable_productKernel α μ hfi hki).indicator hT)]
  rw [add_assoc,← map_add,← map_add]
  congr 1
  apply congrArg i
  rw [integral_indicator hS,integral_indicator hS,integral_indicator hS,integral_smul,integral_smul]
  simpa only [add_assoc,S,T,m,F,K,Out,f,k] using HaarCrossedProduct.tagged_product_setIntegral a b hE

theorem integral_taggedPair_merge (a b : B) (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : StronglyMeasurable L) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖L x‖ ≤ M) :
    (∫ g, L g (taggedCoefficient α (a*b) g) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, L (HaarLabel.mul z.1 z.2) (taggedPairCoefficient α a b z)
        ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) :=
  integral_endpointOperator_eq measurable_id HaarLabel.measurable_mul
    (integrable_taggedCoefficient α (a*b)) (integrable_taggedPairCoefficient α a b)
    (fun _ hE => integral_taggedPair_set α a b hE) L hL hM hb

theorem integral_taggedPair_merge_of_continuous_apply (a b : B) (L : HaarLabel G → A₁ →L[ℝ] V)
    (hL : ∀ v, Continuous (fun g => L g v)) {M : ℝ} (hb : ∀ g, ‖L g‖ ≤ M) :
    (∫ g, L g (taggedCoefficient α (a*b) g) ∂HaarLabel.measure μ) =
      ∫ z : HaarLabel G × HaarLabel G, L (HaarLabel.mul z.1 z.2) (taggedPairCoefficient α a b z)
        ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) := by
  exact integral_endpointOperator_eq_of_continuous_apply measurable_id HaarLabel.measurable_mul
    (integrable_taggedCoefficient α (a*b)) (integrable_taggedPairCoefficient α a b)
    (fun _ hE => integral_taggedPair_set α a b hE) L hL hb HaarLabel.stronglyMeasurable_id

end HaarWords

end Bost.LocallyCompact
