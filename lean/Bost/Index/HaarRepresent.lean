module

public import Bost.Index.Paths
public import Bost.LocallyCompact.HaarJointRows
public import Bost.LocallyCompact.HaarTaggedMerge
public import Bost.LocallyCompact.HaarTaggedWordRows

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped ENNReal

namespace Bost.Index.Haar

open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

section Labels

variable {G : Type*}

instance [Monoid G] : Monoid (HaarLabel G) where
  mul := HaarLabel.mul
  one := HaarLabel.star
  mul_assoc := HaarLabel.mul_assoc
  one_mul := HaarLabel.star_mul
  mul_one := HaarLabel.mul_star

theorem labelMul_def [Monoid G] (x y : HaarLabel G) : x * y = HaarLabel.mul x y := rfl

def labelBar (G : Type*) [Monoid G] : HaarLabel G →* G where
  toFun := HaarLabel.groupValue
  map_one' := rfl
  map_mul' := HaarLabel.groupValue_mul

theorem measurableSet_star [MeasurableSpace G] : MeasurableSet ({HaarLabel.star} : Set (HaarLabel G)) := by
  apply measurableSet_sum_iff.mpr
  have h₁ : (Sum.inl : Unit → HaarLabel G) ⁻¹' {HaarLabel.star} = univ := by
    ext u
    cases u
    simp [HaarLabel.star]
  have h₂ : (Sum.inr : G → HaarLabel G) ⁻¹' {HaarLabel.star} = ∅ := by
    ext g
    simp [HaarLabel.star]
  rw [h₁, h₂]
  exact ⟨MeasurableSet.univ, MeasurableSet.empty⟩

theorem measurableSet_starWord [MeasurableSpace G] (n : ℕ) :
    MeasurableSet ({fun _ => HaarLabel.star} : Set (Fin n → HaarLabel G)) := by
  rw [show ({fun _ => HaarLabel.star} : Set (Fin n → HaarLabel G)) =
      Set.univ.pi (fun _ => {HaarLabel.star}) from by
    ext u
    simp only [mem_singleton_iff, Set.mem_univ_pi]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩]
  exact MeasurableSet.univ_pi fun _ => measurableSet_star

end Labels

section Actions

variable {𝕜 G R : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing R] [NormedSpace 𝕜 R]
  [NormedSpace ℝ R] [IsScalarTower ℝ 𝕜 R]

def actionRCLM (γ : IsometricAction 𝕜 G R) (g : G) : R →L[ℝ] R :=
  LinearMap.mkContinuous
    { toFun := γ g
      map_add' := map_add (γ g)
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← algebraMap_smul 𝕜 r a, γ.map_smul, algebraMap_smul] } 1
    (fun a => by rw [one_mul]; exact (γ.norm_apply g a).le)

end Actions

section Unitization

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

def idealCLM : A →L[𝕜] BanachUnitization 𝕜 A :=
  LinearMap.mkContinuous
    { toFun := includeIdeal 𝕜
      map_add' := map_add (includeIdeal 𝕜)
      map_smul' := map_smul (includeIdeal 𝕜) } 1
    (fun a => by change ‖includeIdeal 𝕜 a‖ ≤ 1*‖a‖; rw [one_mul,includeIdeal_norm])

theorem quotient_tag (c : 𝕜) (a : A) : scalarQuotient 𝕜 (scalarSection 𝕜 c + includeIdeal 𝕜 a) = c := by
  change c + 0 = c
  rw [add_zero]

theorem snd_tag (c : 𝕜) (a : A) : (ofLp (scalarSection 𝕜 c + includeIdeal 𝕜 a)).snd = a := by
  change 0 + a = a
  rw [zero_add]

theorem tag_decomp (x : BanachUnitization 𝕜 A) :
    scalarSection 𝕜 (scalarQuotient 𝕜 x) + includeIdeal 𝕜 ((ofLp x).snd) = x := by
  apply ofLp_injective 1
  refine Unitization.ext ?_ ?_
  · change (ofLp x).fst + 0 = (ofLp x).fst
    rw [add_zero]
  · change 0 + (ofLp x).snd = (ofLp x).snd
    rw [zero_add]

end Unitization

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def tagCLM (S : Set (HaarLabel G)) : B →L[𝕜] A₁ :=
  S.indicator (fun _ => (1:𝕜)) HaarLabel.star •
      ((scalarSection 𝕜 (I := A)).toContinuousLinearMap.comp
        (scalarQuotient 𝕜 (I := HaarCrossedProduct α μ)).toContinuousLinearMap) +
    idealCLM.comp (haarEndpointIntegral α μ (HaarLabel.ofGroup ⁻¹' S))

theorem tagCLM_apply (S : Set (HaarLabel G)) (X : B) :
    tagCLM α μ S X = S.indicator (fun _ => scalarSection 𝕜 (scalarQuotient 𝕜 X)) HaarLabel.star +
      includeIdeal 𝕜 (∫ g in HaarLabel.ofGroup ⁻¹' S, (ofLp X).snd g ∂μ) := by
  change S.indicator (fun _ => (1:𝕜)) HaarLabel.star • scalarSection 𝕜 (scalarQuotient 𝕜 X) +
    includeIdeal 𝕜 (∫ g in HaarLabel.ofGroup ⁻¹' S, (ofLp X).snd g ∂μ) = _
  by_cases h : HaarLabel.star ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, one_smul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_smul]

theorem setIntegral_taggedCoefficient {S : Set (HaarLabel G)} (hS : MeasurableSet S) (X : B) :
    (∫ g in S, taggedCoefficient α X g ∂HaarLabel.measure μ) = tagCLM α μ S X := by
  have hS' : MeasurableSet (HaarLabel.ofGroup ⁻¹' S) := HaarLabel.measurableEmbedding_ofGroup.measurable hS
  have h1 : S.indicator (taggedCoefficient α X) HaarLabel.star =
      S.indicator (fun _ => scalarSection 𝕜 (scalarQuotient 𝕜 X)) HaarLabel.star := by
    by_cases h : HaarLabel.star ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h, taggedCoefficient_star]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have he : (fun g => S.indicator (taggedCoefficient α X) (HaarLabel.ofGroup g)) =
      fun g => (idealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ
        ((HaarLabel.ofGroup ⁻¹' S).indicator (fun g => (ofLp X).snd g) g) := by
    funext g
    by_cases h : HaarLabel.ofGroup g ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (show g ∈ HaarLabel.ofGroup ⁻¹' S from h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show g ∉ HaarLabel.ofGroup ⁻¹' S from h), map_zero]
  have h2 : (∫ g, S.indicator (taggedCoefficient α X) (HaarLabel.ofGroup g) ∂μ) =
      includeIdeal 𝕜 (∫ g in HaarLabel.ofGroup ⁻¹' S, (ofLp X).snd g ∂μ) := by
    rw [he, ContinuousLinearMap.integral_comp_comm _
      ((HaarCrossedProduct.integrable (ofLp X).snd).indicator hS'), integral_indicator hS']
    rfl
  rw [← integral_indicator hS, HaarLabel.integral_split ((integrable_taggedCoefficient α X).indicator hS)
    ((stronglyMeasurable_taggedCoefficient α X).indicator hS), tagCLM_apply, h1, h2]

theorem eq_of_tagCLM [T2Space G] {X Y : B} (h : ∀ S : Set (HaarLabel G), MeasurableSet S → tagCLM α μ S X = tagCLM α μ S Y) :
    X = Y := by
  apply unitizedHaar_ext_of_setIntegral α μ
  · have hs := h {HaarLabel.star} measurableSet_star
    rw [tagCLM_apply, tagCLM_apply, indicator_of_mem (mem_singleton _),
      indicator_of_mem (mem_singleton _)] at hs
    have hq := congrArg (scalarQuotient 𝕜) hs
    rwa [quotient_tag, quotient_tag] at hq
  · intro V hV
    have hE : MeasurableSet (HaarLabel.ofGroup '' V) :=
      HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hV
    have hn : HaarLabel.star ∉ HaarLabel.ofGroup '' V := by
      rintro ⟨g, -, hg⟩
      exact Sum.inr_ne_inl hg
    have hs := h _ hE
    rw [tagCLM_apply, tagCLM_apply, indicator_of_notMem hn, indicator_of_notMem hn,
      HaarLabel.measurableEmbedding_ofGroup.injective.preimage_image V] at hs
    have hq := congrArg (fun x : A₁ => (ofLp x).snd) hs
    simpa only [zero_add, includeIdeal_second] using hq

def Represents {Z : Type*} [MeasurableSpace Z] (X : B) (ξ : Measure Z) (h : Z → HaarLabel G)
    (F : Z → A₁) : Prop :=
  ∀ S : Set (HaarLabel G), MeasurableSet S → tagCLM α μ S X = ∫ z in h ⁻¹' S, F z ∂ξ

variable {α μ}
variable {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']

theorem Represents.unique [T2Space G] {X Y : B} {ξ : Measure Z} {h : Z → HaarLabel G} {F : Z → A₁}
    (hX : Represents α μ X ξ h F) (hY : Represents α μ Y ξ h F) : X = Y :=
  eq_of_tagCLM α μ fun S hS => (hX S hS).trans (hY S hS).symm

theorem Represents.sum {ι : Type*} (s : Finset ι) {X : ι → B} {ξ : Measure Z} {h : Z → HaarLabel G}
    {F : ι → Z → A₁} (hF : ∀ k ∈ s, Integrable (F k) ξ)
    (hX : ∀ k ∈ s, Represents α μ (X k) ξ h (F k)) :
    Represents α μ (∑ k ∈ s, X k) ξ h (fun z => ∑ k ∈ s, F k z) := fun S hS => by
  rw [_root_.map_sum, integral_finsetSum _ (fun k hk => (hF k hk).integrableOn)]
  exact Finset.sum_congr rfl fun k hk => hX k hk S hS

theorem Represents.comp_equiv {X : B} {ξ : Measure Z} {ξ' : Measure Z'} {h : Z → HaarLabel G}
    {F : Z → A₁} (e : Z' ≃ᵐ Z) (he : MeasurePreserving e ξ' ξ) (hX : Represents α μ X ξ h F) :
    Represents α μ X ξ' (h ∘ e) (F ∘ e) := fun S hS =>
  (hX S hS).trans (he.setIntegral_preimage_emb e.measurableEmbedding F (h ⁻¹' S)).symm

theorem Represents.setIntegral_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {X : B} {ξ : Measure Z} {h : Z → HaarLabel G} {F : Z → A₁}
    (hh : Measurable h) (hF : Integrable F ξ) (hX : Represents α μ X ξ h F)
    {E : Set (HaarLabel G)} (hE : MeasurableSet E)
    (L : HaarLabel G → A₁ →L[ℝ] V) (hL : ∀ a, Continuous fun x => L x a) {M : ℝ}
    (hb : ∀ x, ‖L x‖ ≤ M) :
    (∫ x in E, L x (taggedCoefficient α X x) ∂HaarLabel.measure μ) = ∫ z in h ⁻¹' E, L (h z) (F z) ∂ξ := by
  have key := integral_endpointOperator_eq_of_continuous_apply (read := id) measurable_id hh
    ((integrable_taggedCoefficient α X).indicator hE) (hF.indicator (hh hE))
    (fun S hS => by
      rw [preimage_id, setIntegral_indicator hE, setIntegral_indicator (hh hE), ← preimage_inter,
        setIntegral_taggedCoefficient α μ (hS.inter hE), hX _ (hS.inter hE)])
    L hL hb HaarLabel.stronglyMeasurable_id
  have e1 : ∀ x, E.indicator (fun x => L x (taggedCoefficient α X x)) x =
      L (id x) (E.indicator (taggedCoefficient α X) x) := fun x => by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  have e2 : ∀ z, (h ⁻¹' E).indicator (fun z => L (h z) (F z)) z = L (h z) ((h ⁻¹' E).indicator F z) :=
    fun z => by
      by_cases hz : z ∈ h ⁻¹' E
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, map_zero]
  rw [← integral_indicator hE, ← integral_indicator (hh hE), integral_congr_ae (ae_of_all _ e1),
    integral_congr_ae (ae_of_all _ e2)]
  exact key

theorem pairProduct_integrable {R : Type*} [NormedRing R] [NormedSpace 𝕜 R] (γ : IsometricAction 𝕜 G R)
    [γ.StronglyContinuous] {ξ : Measure Z} {ξ' : Measure Z'} [SFinite ξ']
    {k : Z → HaarLabel G} (hk : Measurable k) {F : Z → R} {F' : Z' → R}
    (hF : Integrable F ξ) (hF' : Integrable F' ξ')
    (hFs : StronglyMeasurable F) (hFs' : StronglyMeasurable F') :
    StronglyMeasurable (fun q : Z × Z' => F q.1 * γ (HaarLabel.groupValue (k q.1)) (F' q.2)) ∧
    Integrable (fun q : Z × Z' => F q.1 * γ (HaarLabel.groupValue (k q.1)) (F' q.2)) (ξ.prod ξ') := by
  have hg : StronglyMeasurable fun q : Z × Z' => HaarLabel.groupValue (k q.1) :=
    (HaarLabel.measurable_groupValue.comp (hk.comp measurable_fst)).stronglyMeasurable
  have hs := (hFs.comp_measurable measurable_fst).mul (γ.continuous_uncurry.comp_stronglyMeasurable
    (hg.prodMk (hFs'.comp_measurable measurable_snd)))
  refine ⟨hs, (hF.norm.mul_prod hF'.norm).mono' hs.aestronglyMeasurable (ae_of_all _ fun q => ?_)⟩
  exact (norm_mul_le _ _).trans_eq (by rw [γ.norm_apply])

theorem integrable_mul_orbit {R : Type*} [NormedRing R] [NormedSpace 𝕜 R] (γ : IsometricAction 𝕜 G R)
    [γ.StronglyContinuous] {ξ : Measure Z} {k : Z → HaarLabel G} (hk : Measurable k) {F : Z → R}
    (hF : Integrable F ξ) (hFs : StronglyMeasurable F) (c : R) :
    StronglyMeasurable (fun z => F z * γ (HaarLabel.groupValue (k z)) c) ∧
    Integrable (fun z => F z * γ (HaarLabel.groupValue (k z)) c) ξ := by
  have hg : StronglyMeasurable fun z => HaarLabel.groupValue (k z) :=
    (HaarLabel.measurable_groupValue.comp hk).stronglyMeasurable
  have hs := hFs.mul ((IsometricAction.StronglyContinuous.continuous_orbit (α := γ) c).comp_stronglyMeasurable hg)
  refine ⟨hs, (hF.norm.mul_const ‖c‖).mono' hs.aestronglyMeasurable (ae_of_all _ fun z => ?_)⟩
  exact (norm_mul_le _ _).trans_eq (by rw [γ.norm_apply])

theorem Represents.mul {ξ : Measure Z} {ξ' : Measure Z'} [SFinite ξ] [SFinite ξ'] {X Y : B}
    {h : Z → HaarLabel G} {h' : Z' → HaarLabel G} {F : Z → A₁} {F' : Z' → A₁}
    (hh : Measurable h) (hh' : Measurable h') (hF : Integrable F ξ) (hF' : Integrable F' ξ')
    (hFs : StronglyMeasurable F) (hFs' : StronglyMeasurable F')
    (hX : Represents α μ X ξ h F) (hY : Represents α μ Y ξ' h' F') :
    Represents α μ (X * Y) (ξ.prod ξ') (fun z => HaarLabel.mul (h z.1) (h' z.2))
      (fun z => F z.1 * unitizationAction α (HaarLabel.groupValue (h z.1)) (F' z.2)) := by
  intro S hS
  have hm : Measurable (fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) := HaarLabel.measurable_mul
  let Ψs : Set (HaarLabel G × Z') := {q | HaarLabel.mul q.1 (h' q.2) ∈ S}
  have hΨs : MeasurableSet Ψs := (hm.comp (measurable_fst.prodMk (hh'.comp measurable_snd))) hS
  let Θs : Set (Z × Z') := (fun z => HaarLabel.mul (h z.1) (h' z.2)) ⁻¹' S
  have hΘs : MeasurableSet Θs := (hm.comp ((hh.comp measurable_fst).prodMk (hh'.comp measurable_snd))) hS
  let ψ : HaarLabel G × Z' → A₁ := fun q =>
    taggedCoefficient α X q.1 * unitizationAction α (HaarLabel.groupValue q.1) (F' q.2)
  let θ : Z × Z' → A₁ := fun q => F q.1 * unitizationAction α (HaarLabel.groupValue (h q.1)) (F' q.2)
  have I1 := (integrable_taggedPairCoefficient α X Y).indicator (hm hS)
  have I2 : Integrable (Ψs.indicator ψ) ((HaarLabel.measure μ).prod ξ') :=
    (pairProduct_integrable (unitizationAction α) measurable_id (integrable_taggedCoefficient α X) hF'
      (stronglyMeasurable_taggedCoefficient α X) hFs').2.indicator hΨs
  have I3 : Integrable (Θs.indicator θ) (ξ.prod ξ') :=
    (pairProduct_integrable (unitizationAction α) hh hF hF' hFs hFs').2.indicator hΘs
  have hB : ∀ x, (∫ y, ((fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) ⁻¹' S).indicator
      (taggedPairCoefficient α X Y) (x, y) ∂HaarLabel.measure μ) = ∫ w, Ψs.indicator ψ (x, w) ∂ξ' := by
    intro x
    let K : A₁ →L[ℝ] A₁ :=
      ((ContinuousLinearMap.mul 𝕜 A₁ (taggedCoefficient α X x)).restrictScalars ℝ).comp
        (actionRCLM (unitizationAction α) (HaarLabel.groupValue x))
    let Sx : Set (HaarLabel G) := (fun y => HaarLabel.mul x y) ⁻¹' S
    have hSx : MeasurableSet Sx := (hm.comp (measurable_const.prodMk measurable_id)) hS
    have e1 : ∀ y, ((fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) ⁻¹' S).indicator
        (taggedPairCoefficient α X Y) (x, y) = Sx.indicator (fun y => K (taggedCoefficient α Y y)) y :=
      fun y => rfl
    have e2 : ∀ w, Ψs.indicator ψ (x, w) = (h' ⁻¹' Sx).indicator (fun w => K (F' w)) w := fun w => rfl
    rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2), integral_indicator hSx,
      integral_indicator (hh' hSx)]
    exact hY.setIntegral_operator hh' hF' hSx (fun _ => K) (fun _ => continuous_const) (fun _ => le_rfl)
  have hD : ∀ w, (∫ x, Ψs.indicator ψ (x, w) ∂HaarLabel.measure μ) = ∫ v, Θs.indicator θ (v, w) ∂ξ := by
    intro w
    let R : HaarLabel G → A₁ →L[ℝ] A₁ := fun x =>
      ((ContinuousLinearMap.mul 𝕜 A₁).flip (unitizationAction α (HaarLabel.groupValue x) (F' w))).restrictScalars ℝ
    let Sw : Set (HaarLabel G) := {x | HaarLabel.mul x (h' w) ∈ S}
    have hSw : MeasurableSet Sw := (hm.comp (measurable_id.prodMk measurable_const)) hS
    have e3 : ∀ x, Ψs.indicator ψ (x, w) = Sw.indicator (fun x => R x (taggedCoefficient α X x)) x :=
      fun x => rfl
    have e4 : ∀ v, Θs.indicator θ (v, w) = (h ⁻¹' Sw).indicator (fun v => R (h v) (F v)) v := fun v => rfl
    rw [integral_congr_ae (ae_of_all _ e3), integral_congr_ae (ae_of_all _ e4), integral_indicator hSw,
      integral_indicator (hh hSw)]
    refine hX.setIntegral_operator hh hF hSw R (fun a => ?_) (M := ‖F' w‖) (fun x => ?_)
    · show Continuous fun x => a * unitizationAction α (HaarLabel.groupValue x) (F' w)
      exact continuous_const.mul ((IsometricAction.StronglyContinuous.continuous_orbit
        (α := unitizationAction α) (F' w)).comp HaarLabel.continuous_groupValue)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
      show ‖a * unitizationAction α (HaarLabel.groupValue x) (F' w)‖ ≤ ‖F' w‖ * ‖a‖
      rw [mul_comm ‖F' w‖]
      exact (norm_mul_le _ _).trans_eq (by rw [(unitizationAction α).norm_apply])
  calc tagCLM α μ S (X * Y)
      = ∫ g in S, taggedCoefficient α (X * Y) g ∂HaarLabel.measure μ :=
        (setIntegral_taggedCoefficient α μ hS _).symm
    _ = ∫ z in (fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) ⁻¹' S,
          taggedPairCoefficient α X Y z ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) :=
        integral_taggedPair_set α X Y hS
    _ = ∫ z, ((fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) ⁻¹' S).indicator
          (taggedPairCoefficient α X Y) z ∂(HaarLabel.measure μ).prod (HaarLabel.measure μ) :=
        (integral_indicator (hm hS)).symm
    _ = ∫ x, ∫ y, ((fun z : HaarLabel G × HaarLabel G => HaarLabel.mul z.1 z.2) ⁻¹' S).indicator
          (taggedPairCoefficient α X Y) (x, y) ∂HaarLabel.measure μ ∂HaarLabel.measure μ :=
        integral_prod _ I1
    _ = ∫ x, ∫ w, Ψs.indicator ψ (x, w) ∂ξ' ∂HaarLabel.measure μ := integral_congr_ae (ae_of_all _ hB)
    _ = ∫ w, ∫ x, Ψs.indicator ψ (x, w) ∂HaarLabel.measure μ ∂ξ' := integral_integral_swap I2
    _ = ∫ w, ∫ v, Θs.indicator θ (v, w) ∂ξ ∂ξ' := integral_congr_ae (ae_of_all _ hD)
    _ = ∫ v, ∫ w, Θs.indicator θ (v, w) ∂ξ' ∂ξ := (integral_integral_swap (f := fun v w => Θs.indicator θ (v, w)) I3).symm
    _ = ∫ z, Θs.indicator θ z ∂ξ.prod ξ' := (integral_prod _ I3).symm
    _ = ∫ z in Θs, θ z ∂ξ.prod ξ' := integral_indicator hΘs

theorem exists_represents_word [T2Space G] (n : ℕ) (F : (Fin n → HaarLabel G) → A₁)
    (hF : Integrable F (wordMeasure (HaarLabel.measure μ) n))
    (hFs : ∀ u, u ≠ (fun _ => HaarLabel.star) → scalarQuotient 𝕜 (F u) = 0)
    (hF₀ : (ofLp (F fun _ => HaarLabel.star)).snd = 0) :
    ∃ X : B, Represents α μ X (wordMeasure (HaarLabel.measure μ) n) (taggedEndpoint n) F ∧
      ‖X‖ ≤ ∫ u, ‖F u‖ ∂wordMeasure (HaarLabel.measure μ) n := by
  let ξ := wordMeasure (HaarLabel.measure μ) n
  let o : Fin n → HaarLabel G := fun _ => HaarLabel.star
  let a := scalarQuotient 𝕜 (F o)
  let f : (Fin n → HaarLabel G) → A := fun u => (ofLp (F u)).snd
  have hf : Integrable f ξ := (idealCoordinateCLM (𝕜 := 𝕜) (A := A)).integrable_comp hF
  obtain ⟨P, hPa, hPn, hPE⟩ := exists_unitized_word α μ n a f hf hF₀
  have ho : MeasurableSet ({o} : Set (Fin n → HaarLabel G)) := measurableSet_starWord n
  have hξo : ξ.real {o} = 1 := by
    rw [measureReal_def, wordMeasure_star μ n, ENNReal.toReal_one]
  have heo : taggedEndpoint n o = HaarLabel.star := (taggedEndpoint_eq_star_iff o).mpr rfl
  have hsc : ∀ u, scalarSection 𝕜 (I := A) (scalarQuotient 𝕜 (F u)) =
      ({o} : Set (Fin n → HaarLabel G)).indicator (fun _ => scalarSection 𝕜 (I := A) a) u := by
    intro u
    by_cases hu : u = o
    · rw [hu, indicator_of_mem (mem_singleton o)]
    · rw [indicator_of_notMem (show u ∉ ({o} : Set (Fin n → HaarLabel G)) from hu), hFs u hu, map_zero]
  have hFd : ∀ u, F u = ({o} : Set (Fin n → HaarLabel G)).indicator (fun _ => scalarSection 𝕜 (I := A) a) u +
      (idealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ (f u) := fun u => by
    rw [← hsc u]
    exact (tag_decomp (F u)).symm
  have hscI : Integrable (fun u => ({o} : Set (Fin n → HaarLabel G)).indicator
      (fun _ => scalarSection 𝕜 (I := A) a) u) ξ :=
    (((scalarSection 𝕜 (I := A)).toContinuousLinearMap.comp
      (scalarQuotient 𝕜 (I := A)).toContinuousLinearMap).integrable_comp hF).congr (ae_of_all _ hsc)
  refine ⟨P, fun S hS => ?_, ?_⟩
  · let T := taggedEndpoint n ⁻¹' S
    have e1 : (∫ u in T, F u ∂ξ) = (∫ u in T, ({o} : Set (Fin n → HaarLabel G)).indicator
        (fun _ => scalarSection 𝕜 (I := A) a) u ∂ξ) +
        ∫ u in T, (idealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ (f u) ∂ξ := by
      rw [← integral_add hscI.integrableOn
        (((idealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ).integrable_comp hf).integrableOn]
      exact integral_congr_ae (ae_of_all _ hFd)
    have e2 : (∫ u in T, ({o} : Set (Fin n → HaarLabel G)).indicator (fun _ => scalarSection 𝕜 (I := A) a) u ∂ξ) =
        S.indicator (fun _ => scalarSection 𝕜 (I := A) a) HaarLabel.star := by
      rw [integral_indicator_const _ ho, measureReal_restrict_apply ho]
      by_cases hs : HaarLabel.star ∈ S
      · have hT : ({o} : Set (Fin n → HaarLabel G)) ∩ T = {o} :=
          inter_eq_left.mpr (singleton_subset_iff.mpr (show taggedEndpoint n o ∈ S by rwa [heo]))
        rw [hT, indicator_of_mem hs, hξo, one_smul]
      · have hT : ({o} : Set (Fin n → HaarLabel G)) ∩ T = ∅ := by
          refine eq_empty_of_forall_notMem fun u hu => hs ?_
          obtain ⟨hu1, hu2⟩ := hu
          rw [mem_singleton_iff] at hu1
          subst hu1
          rwa [← heo]
        rw [hT, indicator_of_notMem hs, measureReal_empty, zero_smul]
    have e3 : (∫ u in T, (idealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ (f u) ∂ξ) =
        includeIdeal 𝕜 (∫ u in T, f u ∂ξ) :=
      ((idealCLM (𝕜 := 𝕜) (A := A)).restrictScalars ℝ).integral_comp_comm hf.integrableOn
    rw [tagCLM_apply, hPa, hPE S hS, e1, e2, e3]
  · have h1 : ∀ u, ‖F u‖ = ({o} : Set (Fin n → HaarLabel G)).indicator (fun _ => ‖a‖) u + ‖f u‖ := by
      intro u
      rw [unitization_norm_def]
      by_cases hu : u = o
      · rw [hu, indicator_of_mem (mem_singleton o)]
        rfl
      · rw [indicator_of_notMem (show u ∉ ({o} : Set (Fin n → HaarLabel G)) from hu)]
        have h0 : (ofLp (F u)).fst = 0 := hFs u hu
        rw [h0, norm_zero]
    have hi1 : Integrable (fun u => ({o} : Set (Fin n → HaarLabel G)).indicator (fun _ => ‖a‖) u) ξ := by
      refine ((scalarQuotient 𝕜 (I := A)).toContinuousLinearMap.integrable_comp hF).norm.congr
        (ae_of_all _ fun u => ?_)
      show ‖scalarQuotient 𝕜 (F u)‖ = ({o} : Set (Fin n → HaarLabel G)).indicator (fun _ => ‖a‖) u
      by_cases hu : u = o
      · rw [hu, indicator_of_mem (mem_singleton o)]
      · rw [indicator_of_notMem (show u ∉ ({o} : Set (Fin n → HaarLabel G)) from hu), hFs u hu, norm_zero]
    have hnorm : (∫ u, ‖F u‖ ∂ξ) = ‖a‖ + ∫ u, ‖f u‖ ∂ξ := by
      rw [integral_congr_ae (ae_of_all _ h1), integral_add hi1 hf.norm, integral_indicator_const _ ho,
        hξo, one_smul]
    exact hPn.trans_eq hnorm.symm

theorem exists_word_vectorMeasure [T2Space G] (n : ℕ) (F : (Fin n → HaarLabel G) → A₁)
    (hF : Integrable F (wordMeasure (HaarLabel.measure μ) n))
    (hFs : ∀ u, u ≠ (fun _ => HaarLabel.star) → scalarQuotient 𝕜 (F u) = 0)
    (hF₀ : (ofLp (F fun _ => HaarLabel.star)).snd = 0) :
    ∃ Q : VectorMeasure (Fin n → HaarLabel G) B,
      (∀ C, MeasurableSet C →
        Represents α μ (Q C) (wordMeasure (HaarLabel.measure μ) n) (taggedEndpoint n) (C.indicator F)) ∧
      ∀ C, MeasurableSet C → ‖Q C‖ ≤ ∫ u in C, ‖F u‖ ∂wordMeasure (HaarLabel.measure μ) n := by
  classical
  let ξ := wordMeasure (HaarLabel.measure μ) n
  have hP (C : Set (Fin n → HaarLabel G)) (hC : MeasurableSet C) :=
    exists_represents_word (α := α) (μ := μ) n (C.indicator F) (hF.indicator hC)
      (fun u hu => by
        by_cases h : u ∈ C
        · rw [indicator_of_mem h]
          exact hFs u hu
        · rw [indicator_of_notMem h, map_zero])
      (by
        by_cases h : (fun _ => HaarLabel.star) ∈ C
        · rw [indicator_of_mem h]
          exact hF₀
        · rw [indicator_of_notMem h]
          rfl)
  let P := fun C : Set (Fin n → HaarLabel G) => if hC : MeasurableSet C then (hP C hC).choose else 0
  have hp (C : Set (Fin n → HaarLabel G)) (hC : MeasurableSet C) :
      Represents α μ (P C) ξ (taggedEndpoint n) (C.indicator F) ∧ ‖P C‖ ≤ ∫ u in C, ‖F u‖ ∂ξ := by
    rw [show P C = (hP C hC).choose from dite_eq_left hC]
    obtain ⟨h1, h2⟩ := (hP C hC).choose_spec
    refine ⟨h1, h2.trans_eq ?_⟩
    simp_rw [norm_indicator_eq_indicator_norm]
    exact integral_indicator hC
  let ρ := ξ.withDensity (fun u => ‖F u‖ₑ)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp hF.hasFiniteIntegral).ne
  have hb (C : Set (Fin n → HaarLabel G)) (hC : MeasurableSet C) : ‖P C‖ₑ ≤ ρ C := by
    rw [← ofReal_norm, withDensity_apply _ hC, ← ofReal_integral_norm_eq_lintegral_enorm hF.integrableOn]
    exact ENNReal.ofReal_le_ofReal (hp C hC).2
  let Q : VectorMeasure (Fin n → HaarLabel G) B :=
    { measureOf' := P
      empty' := by
        have h := hb ∅ MeasurableSet.empty
        rwa [measure_empty, nonpos_iff_eq_zero, enorm_eq_zero] at h
      not_measurable' := fun {C} hC => dite_eq_right hC
      m_iUnion' := by
        intro C hC hdisj
        have hN : Summable (fun i => ρ.real (C i)) := summable_measure_toReal hC hdisj
        have hsum : Summable (fun i => P (C i)) :=
          hN.of_norm_bounded fun i => by
            rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (hb _ (hC i))
        have hu : (∑' i, P (C i)) = P (⋃ i, C i) := by
          refine eq_of_tagCLM α μ fun S hS => ?_
          have hT : MeasurableSet (taggedEndpoint n ⁻¹' S) := measurable_taggedEndpoint n hS
          have h₁ := (tagCLM α μ S).hasSum hsum.hasSum
          have h₂ := hasSum_integral_iUnion (μ := ξ) (f := F) (fun i => hT.inter (hC i))
            (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right) hF.integrableOn
          have e (i : ℕ) : tagCLM α μ S (P (C i)) = ∫ u in taggedEndpoint n ⁻¹' S ∩ C i, F u ∂ξ := by
            rw [(hp _ (hC i)).1 S hS, setIntegral_indicator (hC i)]
          rw [(hp _ (MeasurableSet.iUnion hC)).1 S hS, setIntegral_indicator (MeasurableSet.iUnion hC),
            inter_iUnion]
          exact h₁.unique (h₂.congr_fun e)
        rw [← hu]
        exact hsum.hasSum }
  exact ⟨Q, fun C hC => (hp C hC).1, fun C hC => (hp C hC).2⟩

end Bost.Index.Haar
