module

public import Bost.Amenable.HigsonKasparovDeformationSection
public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public noncomputable section

open Filter Topology Set TopologicalSpace OAI.WeakPureInfiniteness
open scoped BoundedContinuousFunction ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ContinuousField

open Deformation (Time zeroFilter)

instance zeroFilter_neBot : NeBot zeroFilter := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hs
  have hm : min (ε/2) 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min (half_pos hε) one_pos,min_le_right _ _⟩
  refine ⟨⟨_,hm⟩,h ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hm.1.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

def endTime : Time := ⟨1,by norm_num⟩

variable (A C : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]

abbrev Sections := A × (Time →ᵇ C)

def nullSections : NonUnitalStarSubalgebra ℂ (Sections A C) where
  carrier := {z | z.1=0 ∧ Tendsto (fun t => z.2 t) zeroFilter (𝓝 0) ∧ z.2 endTime=0}
  zero_mem' := ⟨rfl,tendsto_const_nhds,rfl⟩
  add_mem' := by
    rintro x y ⟨hx₁,hx₂,hx₃⟩ ⟨hy₁,hy₂,hy₃⟩
    refine ⟨?_,?_,?_⟩
    · change x.1+y.1=0
      rw [hx₁,hy₁,add_zero]
    · change Tendsto (fun t => x.2 t+y.2 t) zeroFilter (𝓝 0)
      simpa only [add_zero] using hx₂.add hy₂
    · change x.2 endTime+y.2 endTime=0
      rw [hx₃,hy₃,add_zero]
  mul_mem' := by
    rintro x y ⟨hx₁,hx₂,hx₃⟩ ⟨hy₁,hy₂,hy₃⟩
    refine ⟨?_,?_,?_⟩
    · change x.1*y.1=0
      rw [hx₁,zero_mul]
    · change Tendsto (fun t => x.2 t*y.2 t) zeroFilter (𝓝 0)
      simpa only [mul_zero] using hx₂.mul hy₂
    · change x.2 endTime*y.2 endTime=0
      rw [hx₃,zero_mul]
  smul_mem' := by
    rintro c x ⟨hx₁,hx₂,hx₃⟩
    refine ⟨?_,?_,?_⟩
    · change c • x.1=0
      rw [hx₁,smul_zero]
    · change Tendsto (fun t => c • x.2 t) zeroFilter (𝓝 0)
      simpa only [smul_zero] using hx₂.const_smul c
    · change c • x.2 endTime=0
      rw [hx₃,smul_zero]
  star_mem' := by
    rintro x ⟨hx₁,hx₂,hx₃⟩
    refine ⟨?_,?_,?_⟩
    · change star x.1=0
      rw [hx₁,star_zero]
    · change Tendsto (fun t => star (x.2 t)) zeroFilter (𝓝 0)
      simpa only [star_zero] using hx₂.star
    · change star (x.2 endTime)=0
      rw [hx₃,star_zero]

variable {A C}

theorem mem_nullSections {z : Sections A C} : z ∈ nullSections A C ↔
    z.1=0 ∧ Tendsto (fun t => z.2 t) zeroFilter (𝓝 0) ∧ z.2 endTime=0 := Iff.rfl

theorem mul_mem_nullSections_left (w : Sections A C) {n : Sections A C} (hn : n ∈ nullSections A C) :
    w*n ∈ nullSections A C := by
  obtain ⟨h₁,h₂,h₃⟩ := hn
  refine ⟨?_,?_,?_⟩
  · change w.1*n.1=0
    rw [h₁,mul_zero]
  · change Tendsto (fun t => w.2 t*n.2 t) zeroFilter (𝓝 0)
    refine squeeze_zero_norm (a:=fun t => ‖w.2‖*‖n.2 t‖) (fun t => ?_)
      (by simpa only [norm_zero,mul_zero] using h₂.norm.const_mul ‖w.2‖)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (w.2.norm_coe_le_norm t) (norm_nonneg _))
  · change w.2 endTime*n.2 endTime=0
    rw [h₃,mul_zero]

theorem mul_mem_nullSections_right (w : Sections A C) {n : Sections A C} (hn : n ∈ nullSections A C) :
    n*w ∈ nullSections A C := by
  have h := star_mem (mul_mem_nullSections_left (star w) (star_mem hn))
  rwa [star_mul,star_star,star_star] at h

variable {I : Type*} [Preorder I] {F : I → Type*} [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i, F i →⋆ₙₐ[ℂ] Sections A C)

structure IsBasicFamily : Prop where
  end_zero : ∀ i x, (σ i x).2 endTime=0
  norm_limit : ∀ i x, Tendsto (fun t => ‖(σ i x).2 t‖) zeroFilter (𝓝 ‖(σ i x).1‖)
  compatible : ∀ i j, i ≤ j → ∀ x, ∃ y, σ j y-σ i x ∈ nullSections A C
  dense : Dense (⋃ i, range fun x => (σ i x).1)

variable [IsDirectedOrder I] [Nonempty I]

def algebraicField (hσ : IsBasicFamily σ) : NonUnitalStarSubalgebra ℂ (Sections A C) where
  carrier := {z | ∃ i x, z-σ i x ∈ nullSections A C}
  zero_mem' := ⟨Classical.arbitrary I,0,by rw [map_zero,sub_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro z w ⟨i,x,hz⟩ ⟨j,y,hw⟩
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    obtain ⟨x',hx⟩ := hσ.compatible i k hik x
    obtain ⟨y',hy⟩ := hσ.compatible j k hjk y
    refine ⟨k,x'+y',?_⟩
    have h := sub_mem (sub_mem (add_mem hz hw) hx) hy
    have he : z-σ i x+(w-σ j y)-(σ k x'-σ i x)-(σ k y'-σ j y)=z+w-σ k (x'+y') := by
      rw [map_add]
      abel
    rwa [he] at h
  mul_mem' := by
    rintro z w ⟨i,x,hz⟩ ⟨j,y,hw⟩
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    obtain ⟨x',hx⟩ := hσ.compatible i k hik x
    obtain ⟨y',hy⟩ := hσ.compatible j k hjk y
    have hz' : z-σ k x' ∈ nullSections A C := by
      have h := sub_mem hz hx
      rwa [sub_sub_sub_cancel_right] at h
    have hw' : w-σ k y' ∈ nullSections A C := by
      have h := sub_mem hw hy
      rwa [sub_sub_sub_cancel_right] at h
    refine ⟨k,x'*y',?_⟩
    have h := add_mem (mul_mem_nullSections_right w hz') (mul_mem_nullSections_left (σ k x') hw')
    have he : (z-σ k x')*w+σ k x'*(w-σ k y')=z*w-σ k (x'*y') := by
      rw [map_mul,sub_mul,mul_sub]
      abel
    rwa [he] at h
  smul_mem' := by
    rintro c z ⟨i,x,hz⟩
    refine ⟨i,c • x,?_⟩
    have h := SMulMemClass.smul_mem c hz
    rwa [smul_sub,← map_smul] at h
  star_mem' := by
    rintro z ⟨i,x,hz⟩
    refine ⟨i,star x,?_⟩
    have h := star_mem hz
    rwa [star_sub,← map_star] at h

def field (hσ : IsBasicFamily σ) : NonUnitalStarSubalgebra ℂ (Sections A C) :=
  (algebraicField σ hσ).topologicalClosure

variable (hσ : IsBasicFamily σ)

theorem isClosed_field : IsClosed (field σ hσ : Set (Sections A C)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

theorem algebraicField_le_field : algebraicField σ hσ ≤ field σ hσ :=
  NonUnitalStarSubalgebra.le_topologicalClosure _

theorem basic_mem_field (i : I) (x : F i) : σ i x ∈ field σ hσ :=
  algebraicField_le_field σ hσ ⟨i,x,by rw [sub_self]; exact zero_mem _⟩

theorem nullSections_le_field : nullSections A C ≤ field σ hσ := fun z hz =>
  algebraicField_le_field σ hσ ⟨Classical.arbitrary I,0,by rwa [map_zero,sub_zero]⟩

theorem field_limit {z : Sections A C} (hz : z ∈ field σ hσ) :
    z.2 endTime=0 ∧ Tendsto (fun t => ‖z.2 t‖) zeroFilter (𝓝 ‖z.1‖) := by
  let S : Set (Sections A C) :=
    {w | w.2 endTime=0 ∧ Tendsto (fun t => ‖w.2 t‖) zeroFilter (𝓝 ‖w.1‖)}
  have hS : (algebraicField σ hσ : Set (Sections A C)) ⊆ S := by
    rintro w ⟨i,x,h₁,h₂,h₃⟩
    have he₁ : w.1=(σ i x).1 := sub_eq_zero.mp h₁
    have he₃ : w.2 endTime=(σ i x).2 endTime := sub_eq_zero.mp h₃
    refine ⟨he₃.trans (hσ.end_zero i x),?_⟩
    have h₄ : Tendsto (fun t => ‖w.2 t‖-‖(σ i x).2 t‖) zeroFilter (𝓝 0) :=
      squeeze_zero_norm (a:=fun t => ‖(w-σ i x).2 t‖) (fun t => abs_norm_sub_norm_le _ _)
        (by simpa only [norm_zero] using h₂.norm)
    rw [he₁]
    simpa only [sub_add_cancel,zero_add] using h₄.add (hσ.norm_limit i x)
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun w hw => ⟨?_,?_⟩
    · exact closure_minimal (s:={v : Sections A C | v ∈ S})
        (t:={v : Sections A C | v.2 endTime=0}) (fun _ hv => hv.1)
        (isClosed_eq ((continuous_eval_const (F:=Time →ᵇ C) endTime).comp
          continuous_snd) continuous_const) hw
    · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hw (ε/3) (by positivity)
      rw [dist_eq_norm] at hd
      have h₁ : |‖w.1‖-‖v.1‖|<ε/3 :=
        (abs_norm_sub_norm_le _ _).trans_lt ((norm_fst_le (w-v)).trans_lt hd)
      filter_upwards [Metric.tendsto_nhds.mp hv.2 (ε/3) (by positivity)] with t ht
      have h₂ : |‖w.2 t‖-‖v.2 t‖|<ε/3 :=
        (abs_norm_sub_norm_le _ _).trans_lt
          ((((w-v).2.norm_coe_le_norm t).trans (norm_snd_le (w-v))).trans_lt hd)
      rw [Real.dist_eq] at ht ⊢
      rw [abs_lt] at h₁ h₂ ht ⊢
      constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ht.1,ht.2]
  exact closure_minimal hS hSc hz

abbrev Field := (field σ hσ : NonUnitalStarSubalgebra ℂ (Sections A C))

instance fieldCStar : NonUnitalCStarAlgebra (Field σ hσ) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := isClosed_field σ hσ)

def evaluateZero : Field σ hσ →⋆ₙₐ[ℂ] A :=
  (NonUnitalStarAlgHom.fst ℂ A (Time →ᵇ C)).comp (NonUnitalStarSubalgebraClass.subtype _)

theorem evaluateZero_apply (z : Field σ hσ) : evaluateZero σ hσ z=z.val.1 := rfl

def evaluatePositive (t : Time) : Field σ hσ →⋆ₙₐ[ℂ] C where
  toFun z := z.val.2 t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem evaluateZero_surjective : Function.Surjective (evaluateZero σ hσ) := by
  intro a
  refine (nonUnitalStarHom_isClosed_range (evaluateZero σ hσ)).closure_subset
    (closure_mono ?_ (hσ.dense a))
  rintro _ ⟨_,⟨i,rfl⟩,x,rfl⟩
  exact ⟨⟨σ i x,basic_mem_field σ hσ i x⟩,rfl⟩

theorem evaluateZero_eq_zero_iff (z : Field σ hσ) :
    evaluateZero σ hσ z=0 ↔ z.val ∈ nullSections A C := by
  constructor
  · intro h
    change z.val.1=0 at h
    obtain ⟨h₁,h₂⟩ := field_limit σ hσ z.property
    rw [h,norm_zero] at h₂
    exact ⟨h,tendsto_zero_iff_norm_tendsto_zero.mpr h₂,h₁⟩
  · exact fun h => h.1

section Suspension

abbrev OpenTime := Ioo (0:ℝ) 1

def openTime (s : OpenTime) : Time := ⟨s,s.property.1,s.property.2.le⟩

theorem continuous_openTime : Continuous openTime :=
  continuous_subtype_val.subtype_mk _

def closedValue (b : Time →ᵇ C) (s : Icc (0:ℝ) 1) : C :=
  if h : 0<s.val then b ⟨s,h,s.property.2⟩ else 0

theorem closedValue_positive (b : Time →ᵇ C) (s : Icc (0:ℝ) 1) (h : 0<s.val) :
    closedValue b s=b ⟨s,h,s.property.2⟩ := dite_eq_left h

theorem continuous_closedValue (b : Time →ᵇ C) (hb : Tendsto (fun t => b t) zeroFilter (𝓝 0)) :
    Continuous (closedValue b) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  by_cases h : 0<s.val
  · have ho : IsOpen {r : Icc (0:ℝ) 1 | 0<r.val} := isOpen_lt continuous_const continuous_subtype_val
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun r : {r : Icc (0:ℝ) 1 // 0<r.val} =>
        b ⟨r.val.val,r.property,r.val.property.2⟩ :=
      b.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hc.congr fun r => show _=closedValue b r.val from (closedValue_positive b r.val r.property).symm
  · have h0 : closedValue b s=0 := dite_eq_right h
    have hs : s.val=0 := le_antisymm (not_lt.mp h) s.property.1
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    have he : ∀ᶠ t in zeroFilter, ‖b t‖<ε := by
      filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with t ht
      rwa [dist_zero_right] at ht
    obtain ⟨U,hU,hsub⟩ := mem_comap.mp he
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨δ,hδ,fun {r} hr => ?_⟩
    rw [h0,dist_zero_right]
    by_cases hr0 : 0<r.val
    · rw [closedValue_positive b r hr0]
      apply hsub
      apply hball
      rw [Subtype.dist_eq,hs] at hr
      exact hr
    · rw [closedValue,dite_eq_right hr0,norm_zero]
      exact hε

theorem zero_at_infty_openTime (b : Time →ᵇ C) (hb : Tendsto (fun t => b t) zeroFilter (𝓝 0))
    (h1 : b endTime=0) : Tendsto (fun s : OpenTime => b (openTime s)) (cocompact OpenTime) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K : Set (Icc (0:ℝ) 1) := {r | ε ≤ ‖closedValue b r‖}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuous_closedValue b hb).norm).isCompact
  have hsub : Subtype.val '' K ⊆ range (Subtype.val : OpenTime → ℝ) := by
    rintro _ ⟨r,hr,rfl⟩
    change ε ≤ ‖closedValue b r‖ at hr
    have hr0 : 0<r.val := by
      by_contra h
      rw [closedValue,dite_eq_right h,norm_zero] at hr
      exact (hε.trans_le hr).false
    refine ⟨⟨r.val,hr0,lt_of_le_of_ne r.property.2 fun he => ?_⟩,rfl⟩
    rw [closedValue_positive b r hr0,show (⟨r.val,hr0,r.property.2⟩ : Time)=endTime from
      Subtype.ext he,h1,norm_zero] at hr
    exact (hε.trans_le hr).false
  have hc : IsCompact (Subtype.val ⁻¹' (Subtype.val '' K) : Set OpenTime) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (hK.image continuous_subtype_val) hsub
  filter_upwards [hc.compl_mem_cocompact] with s hs
  rw [dist_zero_right]
  by_contra h
  apply hs
  refine ⟨⟨s.val,s.property.1.le,s.property.2.le⟩,?_,rfl⟩
  change ε ≤ ‖closedValue b _‖
  rw [closedValue_positive b _ s.property.1]
  exact not_lt.mp h

def openValue (f : C₀(OpenTime,C)) (t : Time) : C :=
  if h : t.val<1 then f ⟨t,t.property.1,h⟩ else 0

theorem openValue_open (f : C₀(OpenTime,C)) (s : OpenTime) : openValue f (openTime s)=f s :=
  dite_eq_left s.property.2

theorem norm_openValue_le (f : C₀(OpenTime,C)) (t : Time) : ‖openValue f t‖≤‖f‖ := by
  unfold openValue
  split_ifs
  · exact f.toBCF.norm_coe_le_norm _
  · rw [norm_zero]
    exact norm_nonneg _

theorem openTime_lt_of_compact {K : Set OpenTime} (hK : IsCompact K) :
    ∃ a b : ℝ, 0<a ∧ b<1 ∧ ∀ s ∈ K, a ≤ s.val ∧ s.val ≤ b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,0,one_pos,one_pos,fun s hs => hs.elim⟩
  · obtain ⟨m,_,hmin⟩ := hK.exists_isMinOn hne continuous_subtype_val.continuousOn
    obtain ⟨M,_,hmax⟩ := hK.exists_isMaxOn hne continuous_subtype_val.continuousOn
    exact ⟨m.val,M.val,m.property.1,M.property.2,fun s hs => ⟨hmin hs,hmax hs⟩⟩

theorem openValue_small (f : C₀(OpenTime,C)) {ε : ℝ} (hε : 0<ε) :
    ∃ a b : ℝ, 0<a ∧ b<1 ∧ ∀ t : Time, (t.val<a ∨ b<t.val) → ‖openValue f t‖<ε := by
  have h : ∀ᶠ s in cocompact OpenTime, ‖f s‖<ε := by
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty f) ε hε] with s hs
    rwa [dist_zero_right] at hs
  obtain ⟨K,hK,hKf⟩ := hasBasis_cocompact.eventually_iff.mp h
  obtain ⟨a,b,ha,hb,hab⟩ := openTime_lt_of_compact hK
  refine ⟨a,b,ha,hb,fun t ht => ?_⟩
  unfold openValue
  split_ifs with h1
  · refine hKf fun hm => ?_
    obtain ⟨h₁,h₂⟩ := hab _ hm
    rcases ht with ht | ht
    · exact (ht.trans_le h₁).false
    · exact (ht.trans_le h₂).false
  · rwa [norm_zero]

theorem tendsto_openValue (f : C₀(OpenTime,C)) :
    Tendsto (openValue f) zeroFilter (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,_,ha,_,h⟩ := openValue_small f hε
  have he : ∀ᶠ t : Time in zeroFilter, t.val<a :=
    Deformation.time_tendsto_zero.eventually (eventually_lt_nhds ha)
  filter_upwards [he] with t ht
  rw [dist_zero_right]
  exact h t (Or.inl ht)

theorem continuous_openValue (f : C₀(OpenTime,C)) : Continuous (openValue f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases h : t.val<1
  · have ho : IsOpen {r : Time | r.val<1} := isOpen_lt continuous_subtype_val continuous_const
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun r : {r : Time // r.val<1} =>
        f ⟨r.val.val,r.val.property.1,r.property⟩ :=
      (map_continuous f).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hc.congr fun r => (openValue_open f ⟨r.val.val,r.val.property.1,r.property⟩).symm
  · have h0 : openValue f t=0 := dite_eq_right h
    have ht : t.val=1 := le_antisymm t.property.2 (not_lt.mp h)
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨_,b,_,hb,hs⟩ := openValue_small f hε
    refine ⟨1-b,sub_pos.mpr hb,fun {r} hr => ?_⟩
    rw [h0,dist_zero_right]
    refine hs r (Or.inr ?_)
    rw [Subtype.dist_eq,ht,Real.dist_eq] at hr
    linarith [(abs_lt.mp hr).1]

def openSection (f : C₀(OpenTime,C)) : Time →ᵇ C :=
  BoundedContinuousFunction.ofNormedAddCommGroup (openValue f) (continuous_openValue f) ‖f‖
    (norm_openValue_le f)

theorem openSection_mem (f : C₀(OpenTime,C)) :
    ((0,openSection f) : Sections A C) ∈ nullSections A C :=
  ⟨rfl,tendsto_openValue f,dite_eq_right (lt_irrefl (1:ℝ))⟩

def nullToSuspension (z : nullSections A C) : C₀(OpenTime,C) :=
  ⟨⟨fun s => z.val.2 (openTime s),z.val.2.continuous.comp continuous_openTime⟩,
    zero_at_infty_openTime z.val.2 z.property.2.1 z.property.2.2⟩

def nullEquiv : nullSections A C ≃⋆ₐ[ℂ] C₀(OpenTime,C) where
  toFun := nullToSuspension
  invFun f := ⟨(0,openSection f),openSection_mem f⟩
  left_inv z := by
    refine Subtype.ext (Prod.ext z.property.1.symm (BoundedContinuousFunction.ext fun t => ?_))
    change openValue (nullToSuspension z) t=z.val.2 t
    unfold openValue
    split_ifs with h
    · rfl
    · have ht : t=endTime := Subtype.ext (le_antisymm t.property.2 (not_lt.mp h))
      rw [ht,z.property.2.2]
  right_inv f := ZeroAtInftyContinuousMap.ext fun s => openValue_open f s
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

def closedExtension (z : nullSections A C) : C(Icc (0:ℝ) 1,C) :=
  ⟨closedValue z.val.2,continuous_closedValue z.val.2 z.property.2.1⟩

theorem isometry_closedExtension : Isometry (closedExtension (A:=A) (C:=C)) := by
  refine Isometry.of_dist_eq fun z w => ?_
  have h₁ : dist z w=dist z.val.2 w.val.2 := by
    change max (dist z.val.1 w.val.1) (dist z.val.2 w.val.2)=_
    rw [z.property.1,w.property.1,dist_self,max_eq_right dist_nonneg]
  rw [h₁]
  apply le_antisymm
  · refine (ContinuousMap.dist_le dist_nonneg).mpr fun s => ?_
    change dist (closedValue z.val.2 s) (closedValue w.val.2 s)≤_
    by_cases h : 0<s.val
    · rw [closedValue_positive _ _ h,closedValue_positive _ _ h]
      exact BoundedContinuousFunction.dist_coe_le_dist _
    · rw [closedValue,closedValue,dite_eq_right h,dite_eq_right h,dist_self]
      exact dist_nonneg
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t => ?_
    have h := ContinuousMap.dist_apply_le_dist (f:=closedExtension z) (g:=closedExtension w)
      (⟨t.val,t.property.1.le,t.property.2⟩ : Icc (0:ℝ) 1)
    change dist (closedValue z.val.2 _) (closedValue w.val.2 _)≤_ at h
    rwa [closedValue_positive _ _ t.property.1,closedValue_positive _ _ t.property.1] at h

instance nullSections_separable [SeparableSpace C] : SeparableSpace (nullSections A C) := by
  have : SecondCountableTopology C := UniformSpace.secondCountable_of_separable C
  have : SecondCountableTopology (nullSections A C) :=
    isometry_closedExtension.isEmbedding.secondCountableTopology
  infer_instance

end Suspension

instance field_separable [SeparableSpace A] [SeparableSpace C] : SeparableSpace (Field σ hσ) := by
  obtain ⟨DA,hDAc,hDA⟩ := exists_countable_dense A
  obtain ⟨DN,hDNc,hDN⟩ := exists_countable_dense (nullSections A C)
  let p : Field σ hσ →L[ℂ] A :=
    LinearMap.mkContinuous
      { toFun := evaluateZero σ hσ
        map_add' := map_add _
        map_smul' := map_smul _ } 1 fun z => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le (evaluateZero σ hσ) z
  obtain ⟨M,hM,hlift⟩ := p.exists_preimage_norm_le (evaluateZero_surjective σ hσ)
  choose l hl using evaluateZero_surjective σ hσ
  let e : nullSections A C → Field σ hσ := fun n => ⟨n.val,nullSections_le_field σ hσ n.property⟩
  refine ⟨image2 (fun a n => l a+e n) DA DN,hDAc.image2 hDNc _,fun z => ?_⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨a,ha,had⟩ := Metric.mem_closure_iff.mp (hDA (evaluateZero σ hσ z)) (ε/(2*M))
    (by positivity)
  obtain ⟨w,hw,hwn⟩ := hlift (evaluateZero σ hσ z-a)
  change evaluateZero σ hσ w=_ at hw
  have hk : (z-l a-w).val ∈ nullSections A C := by
    refine (evaluateZero_eq_zero_iff σ hσ _).mp ?_
    rw [map_sub,map_sub,hl,hw,sub_self]
  obtain ⟨n,hn,hnd⟩ := Metric.mem_closure_iff.mp (hDN ⟨_,hk⟩) (ε/2) (half_pos hε)
  refine ⟨l a+e n,mem_image2_of_mem ha hn,?_⟩
  have h₁ : ‖w‖<ε/2 := by
    rw [dist_eq_norm] at had
    refine hwn.trans_lt ?_
    refine (mul_lt_mul_of_pos_left had hM).trans_eq ?_
    field_simp
  have h₂ : ‖z-l a-w-e n‖<ε/2 := by
    change dist (z-l a-w).val n.val<ε/2 at hnd
    rwa [dist_eq_norm] at hnd
  rw [dist_eq_norm]
  have he : z-(l a+e n)=w+(z-l a-w-e n) := by abel
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

section Action

variable {G : Type*} [Group G] (α : IsometricAction ℂ G A) (γ : Time → IsometricAction ℂ G C)
  (hγ : ∀ g (b : Time →ᵇ C), Continuous fun t => γ t g (b t))

def moveSection (g : G) (b : Time →ᵇ C) : Time →ᵇ C :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => γ t g (b t)) (hγ g b) ‖b‖ fun t =>
    ((γ t).norm_toMonoidHom g _).trans_le (b.norm_coe_le_norm t)

theorem moveSection_apply (g : G) (b : Time →ᵇ C) (t : Time) :
    moveSection γ hγ g b t=γ t g (b t) := rfl

def moveEquiv (g : G) : Sections A C ≃+* Sections A C where
  toFun z := (α g z.1,moveSection γ hγ g z.2)
  invFun z := (α g⁻¹ z.1,moveSection γ hγ g⁻¹ z.2)
  left_inv z := by
    refine Prod.ext ?_ (BoundedContinuousFunction.ext fun t => ?_)
    · change (α.toMonoidHom g⁻¹*α.toMonoidHom g) z.1=z.1
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    · change ((γ t).toMonoidHom g⁻¹*(γ t).toMonoidHom g) (z.2 t)=z.2 t
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
  right_inv z := by
    refine Prod.ext ?_ (BoundedContinuousFunction.ext fun t => ?_)
    · change (α.toMonoidHom g*α.toMonoidHom g⁻¹) z.1=z.1
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    · change ((γ t).toMonoidHom g*(γ t).toMonoidHom g⁻¹) (z.2 t)=z.2 t
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
  map_add' z w := Prod.ext (map_add (α g) _ _)
    (BoundedContinuousFunction.ext fun t => map_add ((γ t) g) _ _)
  map_mul' z w := Prod.ext (map_mul (α g) _ _)
    (BoundedContinuousFunction.ext fun t => map_mul ((γ t) g) _ _)

def sectionsAction : IsometricAction ℂ G (Sections A C) where
  toMonoidHom :=
    { toFun := moveEquiv α γ hγ
      map_one' := by
        refine RingEquiv.ext fun z => Prod.ext ?_ (BoundedContinuousFunction.ext fun t => ?_)
        · change α.toMonoidHom 1 z.1=z.1
          rw [map_one]
          rfl
        · change (γ t).toMonoidHom 1 (z.2 t)=z.2 t
          rw [map_one]
          rfl
      map_mul' := fun g h => by
        refine RingEquiv.ext fun z => Prod.ext ?_ (BoundedContinuousFunction.ext fun t => ?_)
        · change α.toMonoidHom (g*h) z.1=α g (α h z.1)
          rw [map_mul]
          rfl
        · change (γ t).toMonoidHom (g*h) (z.2 t)=γ t g (γ t h (z.2 t))
          rw [map_mul]
          rfl }
  norm_toMonoidHom g z := by
    have h : ‖moveSection γ hγ g z.2‖=‖z.2‖ := by
      apply le_antisymm
      · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t =>
          ((γ t).norm_toMonoidHom g _).trans_le (z.2.norm_coe_le_norm t)
      · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t =>
          ((γ t).norm_toMonoidHom g _).symm.trans_le
            ((moveSection γ hγ g z.2).norm_coe_le_norm t)
    change max ‖α g z.1‖ ‖moveSection γ hγ g z.2‖=max ‖z.1‖ ‖z.2‖
    rw [α.norm_toMonoidHom,h]
  smul_toMonoidHom g c z := Prod.ext (α.smul_toMonoidHom g c _)
    (BoundedContinuousFunction.ext fun t => (γ t).smul_toMonoidHom g c _)

theorem sectionsAction_fst (g : G) (z : Sections A C) : (sectionsAction α γ hγ g z).1=α g z.1 := rfl

theorem sectionsAction_snd (g : G) (z : Sections A C) (t : Time) :
    (sectionsAction α γ hγ g z).2 t=γ t g (z.2 t) := rfl

instance sectionsAction_preservesStar [α.PreservesStar] [∀ t, (γ t).PreservesStar] :
    (sectionsAction α γ hγ).PreservesStar where
  map_star g _ := Prod.ext (IsometricAction.PreservesStar.map_star g _)
    (BoundedContinuousFunction.ext fun _ => IsometricAction.PreservesStar.map_star g _)

theorem sectionsAction_isometry (g : G) : Isometry (sectionsAction α γ hγ g) :=
  AddMonoidHomClass.isometry_of_norm (sectionsAction α γ hγ g)
    ((sectionsAction α γ hγ).norm_toMonoidHom g)

theorem sectionsAction_nullSections (g : G) {z : Sections A C} (hz : z ∈ nullSections A C) :
    sectionsAction α γ hγ g z ∈ nullSections A C := by
  obtain ⟨h₁,h₂,h₃⟩ := hz
  refine ⟨?_,?_,?_⟩
  · rw [sectionsAction_fst,h₁,map_zero]
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (Tendsto.congr (fun t => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h₂))
    exact ((γ t).norm_toMonoidHom g _).symm
  · rw [sectionsAction_snd,h₃,map_zero]

variable (equivariant : ∀ g i x, ∃ j y, sectionsAction α γ hγ g (σ i x)-σ j y ∈ nullSections A C)
include equivariant

theorem sectionsAction_field (g : G) {z : Sections A C} (hz : z ∈ field σ hσ) :
    sectionsAction α γ hγ g z ∈ field σ hσ := by
  have h : MapsTo (sectionsAction α γ hγ g) (algebraicField σ hσ) (algebraicField σ hσ) := by
    rintro w ⟨i,x,hw⟩
    obtain ⟨j,y,hy⟩ := equivariant g i x
    refine ⟨j,y,?_⟩
    have h := add_mem (sectionsAction_nullSections α γ hγ g hw) hy
    rwa [map_sub,sub_add_sub_cancel] at h
  exact h.closure (sectionsAction_isometry α γ hγ g).continuous hz

def fieldAction : IsometricAction ℂ G (Field σ hσ) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := fun z => ⟨sectionsAction α γ hγ g z.val,
            sectionsAction_field σ hσ α γ hγ equivariant g z.property⟩
          invFun := fun z => ⟨sectionsAction α γ hγ g⁻¹ z.val,
            sectionsAction_field σ hσ α γ hγ equivariant g⁻¹ z.property⟩
          left_inv := fun z => Subtype.ext (by
            change (moveEquiv α γ hγ g⁻¹) (moveEquiv α γ hγ g z.val)=z.val
            have h := congrArg (fun e : Sections A C ≃+* Sections A C => e z.val)
              (map_mul (sectionsAction α γ hγ).toMonoidHom g⁻¹ g)
            rw [inv_mul_cancel,map_one] at h
            exact h.symm)
          right_inv := fun z => Subtype.ext (by
            change (moveEquiv α γ hγ g) (moveEquiv α γ hγ g⁻¹ z.val)=z.val
            have h := congrArg (fun e : Sections A C ≃+* Sections A C => e z.val)
              (map_mul (sectionsAction α γ hγ).toMonoidHom g g⁻¹)
            rw [mul_inv_cancel,map_one] at h
            exact h.symm)
          map_add' := fun z w => Subtype.ext (map_add (sectionsAction α γ hγ g) _ _)
          map_mul' := fun z w => Subtype.ext (map_mul (sectionsAction α γ hγ g) _ _) }
      map_one' := RingEquiv.ext fun z => Subtype.ext (by
        change sectionsAction α γ hγ 1 z.val=z.val
        rw [show sectionsAction α γ hγ 1=1 from map_one (sectionsAction α γ hγ).toMonoidHom]
        rfl)
      map_mul' := fun g h => RingEquiv.ext fun z => Subtype.ext (by
        change sectionsAction α γ hγ (g*h) z.val=
          sectionsAction α γ hγ g (sectionsAction α γ hγ h z.val)
        rw [show sectionsAction α γ hγ (g*h)=sectionsAction α γ hγ g*sectionsAction α γ hγ h from
          map_mul (sectionsAction α γ hγ).toMonoidHom g h]
        rfl) }
  norm_toMonoidHom g z := (sectionsAction α γ hγ).norm_toMonoidHom g z.val
  smul_toMonoidHom g c z := Subtype.ext ((sectionsAction α γ hγ).smul_toMonoidHom g c z.val)

theorem fieldAction_val (g : G) (z : Field σ hσ) :
    (fieldAction σ hσ α γ hγ equivariant g z).val=sectionsAction α γ hγ g z.val := rfl

theorem evaluateZero_equivariant (g : G) (z : Field σ hσ) :
    evaluateZero σ hσ (fieldAction σ hσ α γ hγ equivariant g z)=α g (evaluateZero σ hσ z) := rfl

theorem fieldAction_preservesStar [α.PreservesStar] [∀ t, (γ t).PreservesStar] :
    (fieldAction σ hσ α γ hγ equivariant).PreservesStar where
  map_star g z := Subtype.ext
    (IsometricAction.PreservesStar.map_star (α:=sectionsAction α γ hγ) g z.val)

theorem fieldAction_stronglyContinuous [TopologicalSpace G] [ContinuousMul G] [BaireSpace G]
    [SeparableSpace A] [SeparableSpace C] [α.StronglyContinuous] [∀ t, (γ t).StronglyContinuous] :
    (fieldAction σ hσ α γ hγ equivariant).StronglyContinuous := by
  let β := fieldAction σ hσ α γ hγ equivariant
  have hiso (g : G) (z w : Field σ hσ) : dist (β g z) (β g w)=dist z w := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,β.norm_toMonoidHom]
  have hmul (g h : G) (z : Field σ hσ) : β (g*h) z=β g (β h z) := by
    rw [show β (g*h)=β g*β h from map_mul β.toMonoidHom g h]
    rfl
  have hone (z : Field σ hσ) : β 1 z=z := by
    rw [show β 1=1 from map_one β.toMonoidHom]
    rfl
  have hclosed (z w : Field σ hσ) (r : ℝ) (hr : 0≤r) : IsClosed {g : G | dist (β g z) w≤r} := by
    have he : {g : G | dist (β g z) w≤r}={g | dist (α g z.val.1) w.val.1≤r} ∩
        ⋂ t, {g | dist (γ t g (z.val.2 t)) (w.val.2 t)≤r} := by
      ext g
      change max (dist (α g z.val.1) w.val.1) (dist (moveSection γ hγ g z.val.2) w.val.2)≤r ↔ _
      rw [max_le_iff,BoundedContinuousFunction.dist_le hr]
      simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq,moveSection_apply]
    rw [he]
    refine (isClosed_le ((IsometricAction.StronglyContinuous.continuous_orbit _).dist
      continuous_const) continuous_const).inter (isClosed_iInter fun t => ?_)
    exact isClosed_le ((IsometricAction.StronglyContinuous.continuous_orbit _).dist
      continuous_const) continuous_const
  have horbit (z : Field σ hσ) : ContinuousAt (fun g => β g z) 1 := by
    refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
    obtain ⟨u,hu⟩ := exists_dense_seq (Field σ hσ)
    have hcover : (⋃ n, {g : G | dist (β g z) (u n)≤ε/3})=univ := by
      refine eq_univ_of_forall fun g => ?_
      obtain ⟨_,⟨n,rfl⟩,hn⟩ := Metric.mem_closure_iff.mp (hu (β g z)) (ε/3) (by positivity)
      exact mem_iUnion.mpr ⟨n,hn.le⟩
    obtain ⟨n,h,hh⟩ := nonempty_interior_of_iUnion_of_closed
      (fun n => hclosed z (u n) (ε/3) (by positivity)) hcover
    have hn : ∀ᶠ g in 𝓝 (1:G), h*g ∈ interior {g : G | dist (β g z) (u n)≤ε/3} := by
      have hc : Tendsto (fun g : G => h*g) (𝓝 1) (𝓝 h) := by
        simpa only [mul_one] using (continuous_const_mul h).tendsto (1:G)
      exact hc.eventually (isOpen_interior.mem_nhds hh)
    filter_upwards [hn] with g hg
    have h₁ : h*g ∈ {k : G | dist (β k z) (u n) ≤ ε/3} := interior_subset hg
    have h₂ : h ∈ {k : G | dist (β k z) (u n) ≤ ε/3} := interior_subset hh
    change dist (β (h*g) z) (u n) ≤ ε/3 at h₁
    change dist (β h z) (u n) ≤ ε/3 at h₂
    rw [hone,← hiso h,← hmul]
    refine (dist_triangle_right _ _ (u n)).trans_lt ?_
    linarith
  refine ⟨fun z => continuous_iff_continuousAt.mpr fun g => ?_⟩
  have hc : Tendsto (fun k : G => g⁻¹*k) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul g⁻¹).tendsto g
  have h := (horbit z).tendsto.comp hc
  rw [hone] at h
  have h' := ((AddMonoidHomClass.isometry_of_norm (β g) (β.norm_toMonoidHom g)).continuous.tendsto z).comp h
  refine h'.congr fun k => ?_
  change β g (β (g⁻¹*k) z)=β k z
  rw [← hmul,mul_inv_cancel_left]

end Action

end Bost.Amenable.HigsonKasparov.ContinuousField
