module

public import Bost.KK.Coproduct.Object
public import Bost.KK.Orbit.Cosets
public import Bost.KK.Induction
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open Set Topology Filter CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal BoundedContinuousFunction

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Lafforgue.Dirac MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] (C : OpenSubgroup G)

local instance closedMackeyLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance openMackeyLocallyCompact : LocallyCompactSpace C.toSubgroup :=
  C.isOpen.locallyCompactSpace

abbrev DoubleCosetOrbit := MulAction.orbitRel.Quotient C.toSubgroup (G ⧸ H)

abbrev doubleCosetClass (x : G ⧸ H) : DoubleCosetOrbit H C := Quotient.mk _ x

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem countable_doubleCosetOrbit : Countable (DoubleCosetOrbit H C) := by
  have := countable_cosets C
  let f : G ⧸ C.toSubgroup → DoubleCosetOrbit H C :=
    Quotient.lift (fun g : G => doubleCosetClass H C (QuotientGroup.mk g⁻¹)) (by
      intro a b hab
      apply Quotient.sound
      refine ⟨⟨a⁻¹ * b,QuotientGroup.leftRel_apply.mp hab⟩,?_⟩
      change (QuotientGroup.mk (a⁻¹ * b * b⁻¹) : G ⧸ H) = QuotientGroup.mk a⁻¹
      rw [mul_inv_cancel_right])
  refine Function.Surjective.countable (f := f) fun o => ?_
  obtain ⟨x,rfl⟩ := Quotient.exists_rep o
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨QuotientGroup.mk g⁻¹,?_⟩
  change doubleCosetClass H C (QuotientGroup.mk g⁻¹⁻¹) = _
  rw [inv_inv]

local instance smallDoubleCosetOrbit : Small.{0} (DoubleCosetOrbit H C) := by
  have := countable_doubleCosetOrbit H C
  infer_instance

def DoubleCosetIndex : Type := Shrink.{0} (DoubleCosetOrbit H C)

def doubleCosetEquiv : DoubleCosetIndex H C ≃ DoubleCosetOrbit H C := (equivShrink.{0} _).symm

instance : Countable (DoubleCosetIndex H C) := by
  have := countable_doubleCosetOrbit H C
  exact Countable.of_equiv _ (doubleCosetEquiv H C).symm

def doubleCosetPoint (i : DoubleCosetIndex H C) : G ⧸ H := (doubleCosetEquiv H C i).out

def doubleCosetRep (i : DoubleCosetIndex H C) : G := (doubleCosetPoint H C i).out

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem mk_doubleCosetRep (i : DoubleCosetIndex H C) :
    (QuotientGroup.mk (doubleCosetRep H C i) : G ⧸ H) = doubleCosetPoint H C i :=
  QuotientGroup.out_eq' _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH in
theorem isOpenMap_doubleCosetTranslate (g : G) :
    IsOpenMap (fun c : C.toSubgroup => (QuotientGroup.mk ((c : G) * g) : G ⧸ H)) :=
  QuotientGroup.isOpenMap_coe.comp ((isOpenMap_mul_right g).comp C.isOpen.isOpenMap_subtype_val)

instance doubleCosetOrbit_discrete : DiscreteTopology (DoubleCosetOrbit H C) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro o
  obtain ⟨x,rfl⟩ := Quotient.exists_rep o
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  have he : doubleCosetClass H C ⁻¹' {doubleCosetClass H C (QuotientGroup.mk g)} =
      (fun c : C.toSubgroup => (QuotientGroup.mk ((c : G) * g) : G ⧸ H)) '' univ := by
    ext y
    constructor
    · intro hy
      obtain ⟨c,hc⟩ := Quotient.exact hy
      exact ⟨c,mem_univ _,hc⟩
    · rintro ⟨c,_,rfl⟩
      exact Quotient.sound ⟨c,rfl⟩
  change IsOpen (doubleCosetClass H C ⁻¹' {doubleCosetClass H C (QuotientGroup.mk g)})
  rw [he]
  exact isOpenMap_doubleCosetTranslate H C g _ isOpen_univ

def doubleCosetStabilizer (i : DoubleCosetIndex H C) : Subgroup C.toSubgroup :=
  MulAction.stabilizer C.toSubgroup (doubleCosetPoint H C i)

instance doubleCosetStabilizer_isClosed (i : DoubleCosetIndex H C) :
    IsClosed (doubleCosetStabilizer H C i : Set C.toSubgroup) :=
  isClosed_eq (show Continuous fun c : C.toSubgroup => c • doubleCosetPoint H C i from
    continuous_id.smul continuous_const) continuous_const

local instance doubleCosetStabilizer_locallyCompact (i : DoubleCosetIndex H C) :
    LocallyCompactSpace (doubleCosetStabilizer H C i) :=
  (doubleCosetStabilizer_isClosed H C i).locallyCompactSpace

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem doubleCosetConjugation_mem (i : DoubleCosetIndex H C) (k : doubleCosetStabilizer H C i) :
    (doubleCosetRep H C i)⁻¹ * (k.val.val : G) * doubleCosetRep H C i ∈ H := by
  have h : (k.val : C.toSubgroup) • doubleCosetPoint H C i = doubleCosetPoint H C i := k.property
  rw [← mk_doubleCosetRep] at h
  have hh := QuotientGroup.eq.mp h.symm
  rw [mul_assoc]
  exact hh

def doubleCosetConjugation (i : DoubleCosetIndex H C) : doubleCosetStabilizer H C i →* H where
  toFun k := ⟨(doubleCosetRep H C i)⁻¹ * (k.val.val : G) * doubleCosetRep H C i,
    doubleCosetConjugation_mem H C i k⟩
  map_one' := by
    apply Subtype.ext
    change (doubleCosetRep H C i)⁻¹ * 1 * doubleCosetRep H C i = 1
    group
  map_mul' a b := by
    apply Subtype.ext
    change (doubleCosetRep H C i)⁻¹ * ((a.val.val : G) * b.val.val) * doubleCosetRep H C i =
      ((doubleCosetRep H C i)⁻¹ * a.val.val * doubleCosetRep H C i) *
        ((doubleCosetRep H C i)⁻¹ * b.val.val * doubleCosetRep H C i)
    group

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem continuous_doubleCosetConjugation (i : DoubleCosetIndex H C) :
    Continuous (doubleCosetConjugation H C i) :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
    continuous_const).subtype_mk _

def doubleCosetOrbitMap (i : DoubleCosetIndex H C) :
    C.toSubgroup ⧸ doubleCosetStabilizer H C i → G ⧸ H :=
  MulAction.ofQuotientStabilizer C.toSubgroup (doubleCosetPoint H C i)

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem doubleCosetOrbitMap_mk (i : DoubleCosetIndex H C) (c : C.toSubgroup) :
    doubleCosetOrbitMap H C i (QuotientGroup.mk c) =
      QuotientGroup.mk ((c : G) * doubleCosetRep H C i) := by
  change c • doubleCosetPoint H C i = _
  rw [← mk_doubleCosetRep]
  rfl

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem doubleCosetClass_translate (i : DoubleCosetIndex H C) (c : C.toSubgroup) :
    doubleCosetClass H C (QuotientGroup.mk ((c : G) * doubleCosetRep H C i)) =
      doubleCosetEquiv H C i := by
  refine Eq.trans ?_ (Quotient.out_eq (doubleCosetEquiv H C i))
  apply Quotient.sound
  refine ⟨c,?_⟩
  change c • doubleCosetPoint H C i = _
  rw [← mk_doubleCosetRep]
  rfl

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem isClosedEmbedding_doubleCosetOrbitMap (i : DoubleCosetIndex H C) :
    IsClosedEmbedding (doubleCosetOrbitMap H C i) := by
  have hc : Continuous (doubleCosetOrbitMap H C i) := by
    apply (QuotientGroup.isQuotientMap_mk (doubleCosetStabilizer H C i)).continuous_iff.mpr
    exact show Continuous fun c : C.toSubgroup => c • doubleCosetPoint H C i from
      continuous_id.smul continuous_const
  have ho : IsOpenMap (doubleCosetOrbitMap H C i) := by
    intro U hU
    rw [← image_preimage_eq U QuotientGroup.mk_surjective,image_image]
    simp only [doubleCosetOrbitMap_mk]
    exact isOpenMap_doubleCosetTranslate H C _ _ (hU.preimage QuotientGroup.continuous_mk)
  have he : IsOpenEmbedding (doubleCosetOrbitMap H C i) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hc
      (MulAction.injective_ofQuotientStabilizer _ _) ho
  refine ⟨he.isEmbedding,?_⟩
  have hr : range (doubleCosetOrbitMap H C i) =
      doubleCosetClass H C ⁻¹' {doubleCosetEquiv H C i} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨c,rfl⟩ := QuotientGroup.mk_surjective z
      rw [doubleCosetOrbitMap_mk]
      exact doubleCosetClass_translate H C i c
    · intro hy
      have h : doubleCosetClass H C y = doubleCosetClass H C (doubleCosetPoint H C i) :=
        hy.trans (Quotient.out_eq (doubleCosetEquiv H C i)).symm
      obtain ⟨c,hc⟩ := Quotient.exact h
      exact ⟨QuotientGroup.mk c,hc⟩
  rw [hr]
  have hd : IsClosed ({doubleCosetEquiv H C i} : Set (DoubleCosetOrbit H C)) := isClosed_discrete _
  exact hd.preimage (show Continuous (doubleCosetClass H C) from continuous_quot_mk)

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem exists_doubleCoset_factorization (t : G) :
    ∃ (i : DoubleCosetIndex H C) (c : C.toSubgroup) (h : H),
      t = (c : G) * doubleCosetRep H C i * (h : G) := by
  let i := (doubleCosetEquiv H C).symm (doubleCosetClass H C (QuotientGroup.mk t))
  have h : doubleCosetClass H C (QuotientGroup.mk t) =
      doubleCosetClass H C (doubleCosetPoint H C i) :=
    ((doubleCosetEquiv H C).apply_symm_apply _).symm.trans
      (Quotient.out_eq (doubleCosetEquiv H C i)).symm
  obtain ⟨c,hc⟩ := Quotient.exact h
  change c • doubleCosetPoint H C i = QuotientGroup.mk t at hc
  rw [← mk_doubleCosetRep] at hc
  refine ⟨i,c,⟨((c : G) * doubleCosetRep H C i)⁻¹ * t,QuotientGroup.eq.mp hc⟩,?_⟩
  exact (mul_inv_cancel_left _ _).symm

variable (B : Obj.{max u v} ℂ H)

abbrev doubleCosetCoefficient (i : DoubleCosetIndex H C) :
    Obj.{max u v} ℂ (doubleCosetStabilizer H C i) :=
  B.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i)

abbrev doubleCosetBlock (i : DoubleCosetIndex H C) : Obj.{max u v} ℂ C.toSubgroup :=
  (doubleCosetCoefficient H C B i).ind (doubleCosetStabilizer H C i)

def doubleCosetComponent (i : DoubleCosetIndex H C) (f : Induced H B.alg.action) :
    Induced (doubleCosetStabilizer H C i) (doubleCosetCoefficient H C B i).alg.action := by
  refine ⟨f.val.compContinuous ⟨fun s : C.toSubgroup => (s : G) * doubleCosetRep H C i,
    continuous_subtype_val.mul continuous_const⟩,?_,?_⟩
  · intro s k
    change f.val (((s : G) * (k.val.val : G)) * doubleCosetRep H C i) =
      B.alg.action (doubleCosetConjugation H C i k⁻¹) (f.val ((s : G) * doubleCosetRep H C i))
    have he : ((s : G) * (k.val.val : G)) * doubleCosetRep H C i =
        ((s : G) * doubleCosetRep H C i) * (doubleCosetConjugation H C i k : G) := by
      change _ = ((s : G) * doubleCosetRep H C i) *
        ((doubleCosetRep H C i)⁻¹ * (k.val.val : G) * doubleCosetRep H C i)
      group
    rw [he,f.apply_mul,map_inv]
  · intro ε hε
    obtain ⟨K,hK,hKε⟩ := f.vanishes ε hε
    refine ⟨doubleCosetOrbitMap H C i ⁻¹' K,
      (isClosedEmbedding_doubleCosetOrbitMap H C i).isCompact_preimage hK,fun s hs => ?_⟩
    refine hKε _ fun h => hs ?_
    change doubleCosetOrbitMap H C i (QuotientGroup.mk s) ∈ K
    rw [doubleCosetOrbitMap_mk]
    exact h

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem doubleCosetComponent_apply (i : DoubleCosetIndex H C) (f : Induced H B.alg.action)
    (s : C.toSubgroup) :
    (doubleCosetComponent H C B i f).val s = f.val ((s : G) * doubleCosetRep H C i) := rfl

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem norm_doubleCosetComponent_le (i : DoubleCosetIndex H C) (f : Induced H B.alg.action) :
    ‖doubleCosetComponent H C B i f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ => f.val.norm_coe_le_norm _

omit [LocallyCompactSpace G] [T2Space G] hH in
theorem doubleCosetComponent_tail (f : Induced H B.alg.action) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset (DoubleCosetIndex H C), ∀ i ∉ s, ‖doubleCosetComponent H C B i f‖ ≤ ε := by
  obtain ⟨K,hK,hKε⟩ := f.vanishes ε hε
  have hf : (doubleCosetClass H C '' K).Finite :=
    (hK.image (show Continuous (doubleCosetClass H C) from continuous_quot_mk)).finite_of_discrete
  refine ⟨hf.toFinset.image (doubleCosetEquiv H C).symm,fun i hi => ?_⟩
  refine (BoundedContinuousFunction.norm_le hε.le).mpr fun s => ?_
  refine (hKε _ fun h => hi ?_).le
  refine Finset.mem_image.mpr ⟨doubleCosetEquiv H C i,hf.mem_toFinset.mpr ?_,
    (doubleCosetEquiv H C).symm_apply_apply i⟩
  exact ⟨_,h,doubleCosetClass_translate H C i s⟩

local notation "BL" => doubleCosetBlock H C B

def doubleCosetFamily (f : Induced H B.alg.action) : lp (fun i => (BL i).alg.carrier) ∞ :=
  ⟨fun i => doubleCosetComponent H C B i f,memℓp_infty_iff.mpr ⟨‖f‖,by
    rintro _ ⟨i,rfl⟩
    exact norm_doubleCosetComponent_le H C B i f⟩⟩

theorem doubleCosetFamily_mem (f : Induced H B.alg.action) :
    doubleCosetFamily H C B f ∈
      c0CoefficientSum (𝕜 := ℂ) (A := fun i => (BL i).alg.carrier) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := doubleCosetComponent_tail H C B f (ε/2) (half_pos hε)
  refine ⟨boundedTruncate s (doubleCosetFamily H C B f),⟨s,fun i hi => ?_⟩,?_⟩
  · exact ite_eq_right hi
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun i => ?_) (half_lt_self hε)
    rw [lp.coeFn_sub,Pi.sub_apply]
    by_cases hi : i ∈ s
    · rw [show (boundedTruncate s (doubleCosetFamily H C B f)) i =
        doubleCosetFamily H C B f i from ite_eq_left hi,sub_self,norm_zero]
      exact (half_pos hε).le
    · rw [show (boundedTruncate s (doubleCosetFamily H C B f)) i = 0 from ite_eq_right hi,
        sub_zero]
      exact hs i hi

def doubleCosetHom : EquivHom ((B.ind H).res C.toSubgroup) (Coproduct.obj BL) where
  toHom := {
    toFun := fun f => ⟨doubleCosetFamily H C B f,doubleCosetFamily_mem H C B f⟩
    map_zero' := Subtype.ext (lp.ext (funext fun _ => Subtype.ext
      (BoundedContinuousFunction.ext fun _ => rfl)))
    map_add' := fun _ _ => Subtype.ext (lp.ext (funext fun _ => Subtype.ext
      (BoundedContinuousFunction.ext fun _ => rfl)))
    map_mul' := fun _ _ => Subtype.ext (lp.ext (funext fun _ => Subtype.ext
      (BoundedContinuousFunction.ext fun _ => rfl)))
    map_smul' := fun _ _ => Subtype.ext (lp.ext (funext fun _ => Subtype.ext
      (BoundedContinuousFunction.ext fun _ => rfl)))
    map_star' := fun _ => Subtype.ext (lp.ext (funext fun _ => Subtype.ext
      (BoundedContinuousFunction.ext fun _ => rfl))) }
  equivariant g f := by
    refine Subtype.ext (lp.ext (funext fun i => Subtype.ext
      (BoundedContinuousFunction.ext fun s => ?_)))
    change (show Induced H B.alg.action from f).val
        ((g : G)⁻¹ * ((s : G) * doubleCosetRep H C i)) =
      (show Induced H B.alg.action from f).val (((g : G)⁻¹ * (s : G)) * doubleCosetRep H C i)
    rw [mul_assoc]

def doubleCosetCoordinate (y : (Coproduct.obj BL).alg.carrier) (i : DoubleCosetIndex H C) :
    Induced (doubleCosetStabilizer H C i) (doubleCosetCoefficient H C B i).alg.action :=
  y.val i

theorem norm_doubleCosetCoordinate_le (y : (Coproduct.obj BL).alg.carrier)
    (i : DoubleCosetIndex H C) : ‖doubleCosetCoordinate H C B y i‖ ≤ ‖y.val‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero y.val i

theorem doubleCosetCoordinate_tail (y : (Coproduct.obj BL).alg.carrier) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset (DoubleCosetIndex H C), ∀ i ∉ s, ‖doubleCosetCoordinate H C B y i‖ < ε := by
  have hy : y.val ∈ closure (finitelySupportedCoefficients (𝕜 := ℂ)
      (A := fun i => (BL i).alg.carrier) : Set (lp (fun i => (BL i).alg.carrier) ∞)) := y.property
  obtain ⟨z,⟨s,hs⟩,hd⟩ := Metric.mem_closure_iff.mp hy ε hε
  refine ⟨s,fun i hi => ?_⟩
  have hn := lp.norm_apply_le_norm ENNReal.top_ne_zero (y.val-z) i
  rw [lp.coeFn_sub,Pi.sub_apply,show z i = 0 from hs i hi,sub_zero] at hn
  rw [dist_eq_norm] at hd
  exact hn.trans_lt hd

def doubleCosetGlue (y : (Coproduct.obj BL).alg.carrier) (t : G) : B.alg.carrier :=
  let h := exists_doubleCoset_factorization H C t
  B.alg.action h.choose_spec.choose_spec.choose⁻¹
    ((doubleCosetCoordinate H C B y h.choose).val h.choose_spec.choose)

theorem doubleCosetGlue_apply (y : (Coproduct.obj BL).alg.carrier) (i : DoubleCosetIndex H C)
    (c : C.toSubgroup) (h : H) :
    doubleCosetGlue H C B y ((c : G) * doubleCosetRep H C i * (h : G)) =
      B.alg.action h⁻¹ ((doubleCosetCoordinate H C B y i).val c) := by
  have key : ∀ (j : DoubleCosetIndex H C) (d : C.toSubgroup) (l : H),
      (c : G) * doubleCosetRep H C i * (h : G) = (d : G) * doubleCosetRep H C j * (l : G) →
      B.alg.action l⁻¹ ((doubleCosetCoordinate H C B y j).val d) =
        B.alg.action h⁻¹ ((doubleCosetCoordinate H C B y i).val c) := by
    intro j d l he
    have hclass : ∀ (a : DoubleCosetIndex H C) (b : C.toSubgroup) (m : H),
        doubleCosetClass H C (QuotientGroup.mk ((b : G) * doubleCosetRep H C a * (m : G))) =
          doubleCosetEquiv H C a := by
      intro a b m
      rw [QuotientGroup.mk_mul_of_mem _ m.property]
      exact doubleCosetClass_translate H C a b
    have hij : i = j := by
      apply (doubleCosetEquiv H C).injective
      rw [← hclass i c h,← hclass j d l,he]
    subst j
    have hd : (c⁻¹ * d : C.toSubgroup).val =
        doubleCosetRep H C i * ((h : G) * (l : G)⁻¹) * (doubleCosetRep H C i)⁻¹ := by
      change (c : G)⁻¹ * (d : G) = _
      have h1 : (d : G) = (c : G) * doubleCosetRep H C i * (h : G) * (l : G)⁻¹ *
          (doubleCosetRep H C i)⁻¹ := by
        rw [he]
        group
      rw [h1]
      group
    have hk : c⁻¹ * d ∈ doubleCosetStabilizer H C i := by
      change (c⁻¹ * d) • doubleCosetPoint H C i = doubleCosetPoint H C i
      rw [← mk_doubleCosetRep]
      change (QuotientGroup.mk ((c⁻¹ * d : C.toSubgroup).val * doubleCosetRep H C i) : G ⧸ H) =
        QuotientGroup.mk (doubleCosetRep H C i)
      rw [hd,inv_mul_cancel_right]
      exact QuotientGroup.mk_mul_of_mem _ (H.mul_mem h.property (H.inv_mem l.property))
    let k : doubleCosetStabilizer H C i := ⟨c⁻¹ * d,hk⟩
    have hp : doubleCosetConjugation H C i k = h * l⁻¹ := by
      apply Subtype.ext
      change (doubleCosetRep H C i)⁻¹ * (c⁻¹ * d : C.toSubgroup).val * doubleCosetRep H C i =
        (h : G) * (l : G)⁻¹
      rw [hd]
      group
    have hv := (doubleCosetCoordinate H C B y i).apply_mul c k
    rw [show c * (k : C.toSubgroup) = d from mul_inv_cancel_left c d] at hv
    change _ = B.alg.action (doubleCosetConjugation H C i k⁻¹) _ at hv
    rw [hv,map_inv,hp]
    refine (B.alg.action.mul_apply _ _ _).symm.trans ?_
    rw [show l⁻¹ * (h * l⁻¹)⁻¹ = h⁻¹ by group]
  exact key _ _ _ (exists_doubleCoset_factorization H C
    ((c : G) * doubleCosetRep H C i * (h : G))).choose_spec.choose_spec.choose_spec

theorem continuous_doubleCosetGlue (y : (Coproduct.obj BL).alg.carrier) :
    Continuous (doubleCosetGlue H C B y) := by
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨i,c0,h0,ht⟩ := exists_doubleCoset_factorization H C t0
  let F : C.toSubgroup × H → B.alg.carrier := fun p =>
    B.alg.action p.2⁻¹ ((doubleCosetCoordinate H C B y i).val p.1)
  have : B.alg.action.StronglyContinuous := B.continuous
  have hF : Continuous F :=
    B.alg.action.continuous_uncurry.comp (continuous_snd.inv.prodMk
      ((doubleCosetCoordinate H C B y i).val.continuous.comp continuous_fst))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h1 : F ⁻¹' Metric.ball (F (c0,h0)) ε ∈ 𝓝 (c0,h0) :=
    hF.continuousAt (Metric.ball_mem_nhds _ hε)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp h1
  obtain ⟨W',hW',hWW⟩ := (mem_nhds_subtype _ _ _).mp hW
  have h2 : Continuous fun p : C.toSubgroup × G =>
      (doubleCosetRep H C i)⁻¹ * (p.1 : G)⁻¹ * p.2 :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst).inv).mul continuous_snd
  have h3 : (fun p : C.toSubgroup × G => (doubleCosetRep H C i)⁻¹ * (p.1 : G)⁻¹ * p.2) ⁻¹' W' ∈
      𝓝 (c0,t0) := by
    refine h2.continuousAt ?_
    change W' ∈ 𝓝 ((doubleCosetRep H C i)⁻¹ * (c0 : G)⁻¹ * t0)
    rw [show (doubleCosetRep H C i)⁻¹ * (c0 : G)⁻¹ * t0 = (h0 : G) by rw [ht]; group]
    exact hW'
  obtain ⟨V',hV',N,hN,hVN⟩ := mem_nhds_prod_iff.mp h3
  let O := (fun c : C.toSubgroup => (QuotientGroup.mk ((c : G) * doubleCosetRep H C i) : G ⧸ H)) ''
    interior (V ∩ V')
  have hO : IsOpen O := isOpenMap_doubleCosetTranslate H C _ _ isOpen_interior
  have ht0 : (QuotientGroup.mk t0 : G ⧸ H) ∈ O := by
    refine ⟨c0,mem_interior_iff_mem_nhds.mpr (inter_mem hV hV'),?_⟩
    rw [ht]
    exact (QuotientGroup.mk_mul_of_mem _ h0.property).symm
  filter_upwards [hN,(hO.preimage QuotientGroup.continuous_mk).mem_nhds ht0] with t htN htO
  obtain ⟨c,hc,he⟩ := htO
  have hm : ((c : G) * doubleCosetRep H C i)⁻¹ * t ∈ H := QuotientGroup.eq.mp he
  have hcV := interior_subset hc
  let h : H := ⟨_,hm⟩
  have hh : h ∈ W := by
    apply hWW
    change ((c : G) * doubleCosetRep H C i)⁻¹ * t ∈ W'
    rw [mul_inv_rev]
    exact hVN (show (c,t) ∈ V' ×ˢ N from ⟨hcV.2,htN⟩)
  have hp := hVW (show (c,h) ∈ V ×ˢ W from ⟨hcV.1,hh⟩)
  have e1 : doubleCosetGlue H C B y t = F (c,h) := by
    refine Eq.trans ?_ (doubleCosetGlue_apply H C B y i c h)
    exact congrArg _ (mul_inv_cancel_left _ _).symm
  have e0 : doubleCosetGlue H C B y t0 = F (c0,h0) := by
    rw [ht]
    exact doubleCosetGlue_apply H C B y i c0 h0
  rw [e1,e0]
  exact hp

theorem norm_doubleCosetGlue_le (y : (Coproduct.obj BL).alg.carrier) (t : G) :
    ‖doubleCosetGlue H C B y t‖ ≤ ‖y.val‖ := by
  exact (B.alg.action.norm_apply _ _).trans_le
    (((doubleCosetCoordinate H C B y _).val.norm_coe_le_norm _).trans
      (norm_doubleCosetCoordinate_le H C B y _))

def doubleCosetGlued (y : (Coproduct.obj BL).alg.carrier) : Induced H B.alg.action := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (doubleCosetGlue H C B y)
    (continuous_doubleCosetGlue H C B y) ‖y.val‖ (norm_doubleCosetGlue_le H C B y),?_,?_⟩
  · intro t l
    obtain ⟨i,c,h,rfl⟩ := exists_doubleCoset_factorization H C t
    change doubleCosetGlue H C B y ((c : G) * doubleCosetRep H C i * (h : G) * (l : G)) =
      B.alg.action l⁻¹ (doubleCosetGlue H C B y ((c : G) * doubleCosetRep H C i * (h : G)))
    rw [mul_assoc _ (h : G),show (h : G) * (l : G) = ((h * l : H) : G) from rfl,
      doubleCosetGlue_apply,doubleCosetGlue_apply,mul_inv_rev]
    exact B.alg.action.mul_apply _ _ _
  · intro ε hε
    obtain ⟨s,hs⟩ := doubleCosetCoordinate_tail H C B y ε hε
    have hv (i : DoubleCosetIndex H C) :=
      (doubleCosetCoordinate H C B y i).vanishes ε hε
    choose K hK hKε using hv
    refine ⟨⋃ i ∈ s, doubleCosetOrbitMap H C i '' K i,
      s.isCompact_biUnion fun i _ =>
        (hK i).image (isClosedEmbedding_doubleCosetOrbitMap H C i).continuous,fun t ht => ?_⟩
    obtain ⟨i,c,h,rfl⟩ := exists_doubleCoset_factorization H C t
    change ‖doubleCosetGlue H C B y ((c : G) * doubleCosetRep H C i * (h : G))‖ < ε
    rw [doubleCosetGlue_apply]
    refine (B.alg.action.norm_apply _ _).trans_lt ?_
    by_cases hi : i ∈ s
    · refine hKε i c fun hc => ht ?_
      refine mem_iUnion₂.mpr ⟨i,hi,_,hc,?_⟩
      rw [doubleCosetOrbitMap_mk]
      exact (QuotientGroup.mk_mul_of_mem _ h.property).symm
    · exact ((doubleCosetCoordinate H C B y i).val.norm_coe_le_norm c).trans_lt (hs i hi)

theorem doubleCosetComponent_glued (y : (Coproduct.obj BL).alg.carrier)
    (i : DoubleCosetIndex H C) :
    doubleCosetComponent H C B i (doubleCosetGlued H C B y) = doubleCosetCoordinate H C B y i := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun c => ?_)
  change doubleCosetGlue H C B y ((c : G) * doubleCosetRep H C i) = _
  have h := doubleCosetGlue_apply H C B y i c 1
  refine (congrArg (doubleCosetGlue H C B y) (mul_one _).symm).trans (h.trans ?_)
  rw [inv_one]
  exact B.alg.action.one_apply _

theorem doubleCosetHom_glued (y : (Coproduct.obj BL).alg.carrier) :
    (doubleCosetHom H C B).toHom (doubleCosetGlued H C B y) = y :=
  Subtype.ext (lp.ext (funext fun i => doubleCosetComponent_glued H C B y i))

theorem doubleCosetHom_bijective : Function.Bijective (doubleCosetHom H C B).toHom := by
  constructor
  · intro f g hfg
    refine Subtype.ext (BoundedContinuousFunction.ext fun t => ?_)
    obtain ⟨i,c,h,rfl⟩ := exists_doubleCoset_factorization H C t
    change (show Induced H B.alg.action from f).val ((c : G) * doubleCosetRep H C i * (h : G)) =
      (show Induced H B.alg.action from g).val ((c : G) * doubleCosetRep H C i * (h : G))
    rw [Induced.apply_mul,Induced.apply_mul]
    apply congrArg (B.alg.action h⁻¹)
    exact DFunLike.congr_fun (congrArg Subtype.val (congrFun (congrArg
      (fun y : (Coproduct.obj BL).alg.carrier => (y.val : ∀ j, (BL j).alg.carrier)) hfg) i)) c
  · exact fun y => ⟨_,doubleCosetHom_glued H C B y⟩

def doubleCosetIso : (B.ind H).res C.toSubgroup ≅ Coproduct.obj BL :=
  KKCone.isoOfBijective (doubleCosetHom H C B) (doubleCosetHom_bijective H C B)

end Bost.KK.Orbit
