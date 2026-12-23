module

public import Bost.KK.Orbit.RestrictionBasic
public import Bost.KK.Orbit.ProductFibers
public import Bost.KK.Orbit.CompactCorrespondence

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open CategoryTheory ContinuousLinearMap

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] ProductWith Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U) (Y : Obj.{u} 𝕜 G)

local instance orbitOriginRotationCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance orbitOriginRotationResCoeff : Fact (IsCStar 𝕜 (Y.res U.toSubgroup).alg.carrier) := ⟨Y.admissible.2.1⟩

variable {X Y}
  (c : X.Cycle (Y.res U.toSubgroup)) (e : (indObj U X).Cycle Y)

local notation "M₀" => c.E.hilbert
local notation "N" => e.E.hilbert
local notation "IC" => indCycle U c
local notation "CC" => counitPullback U Y
local notation "o" => origin U
local notation "A" => X.alg.carrier
local notation "E" => fiberModules U c

variable {T : (indCycle U c).E.hilbert.V →L[𝕜] (counitPullback U Y).E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith (indCycle U c).toKasparovCycle (counitPullback U Y).toKasparovCycle e.toKasparovCycle T)

local notation "P" => fiberProjection U c e hT o
local notation "J" => fiberInclusion U c e hT o

include hT in
omit [T2Space G] in
theorem origin_projection_adjoint (x : (N).V) (y : (M₀).V) :
    (M₀).inner (P x) y = (N).inner x (J y) := by
  have h := fiberProjection_adjoint U c e hT o x y
  rw [twistedModule_inner,representatives_origin,Y.alg.action.one_apply] at h
  exact h

include hT in
omit [T2Space G] in
theorem origin_rep_factor (a : A) :
    e.representation ((baseInclude U X).toHom a) = (J).comp ((c.representation a).comp P) := by
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨i,x,b⟩,rfl⟩
  rw [fiberGen_rep U c e hT ((baseInclude U X).toHom a) i x b,baseInclude_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fiberProjection_gen U c e hT]
  by_cases h : i=o
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    change fiberGen U c e T (o,c.representation a x,b) =
      (fiberEquiv U c e hT).symm (Coproduct.inj E o (c.representation a ((E o).right b x)))
    apply (fiberEquiv U c e hT).injective
    rw [fiberEquiv_gen,LinearIsometryEquiv.apply_symm_apply]
    change Coproduct.inj E o ((E o).right b (c.representation a x)) = _
    rw [twisted_rep_right U c]
  · rw [ite_eq_right h]
    refine Eq.trans ?_ ((congrArg (fun z => J (c.representation a z)) (ite_eq_right (Ne.symm h))).trans
      ((congrArg (J) (map_zero (c.representation a))).trans (map_zero (J)))).symm
    have h0 : c.representation (0 : A) x = 0 :=
      DFunLike.congr_fun (map_zero c.representation) x
    refine (congrArg (fun z => fiberGen U c e T (i,z,b)) h0).trans ?_
    have hz : HilbertModule.singletonSection i (0 : (M₀).V) = 0 := by
      ext j; by_cases hj : j=i <;> simp [HilbertModule.singletonSection,hj]
    refine (congrArg (fun z => T z (Coproduct.inj (fun j => (selfEquivariantModule Y.alg.action).hilbert) i b)) hz).trans ?_
    exact congrArg (fun f => f (Coproduct.inj (fun j => (selfEquivariantModule Y.alg.action).hilbert) i b)) T.map_zero

include hT in
omit [T2Space G] in
theorem origin_projection_action (k : U) (x : (N).V) :
    P (e.E.act (k:G) x) = c.E.act k (P x) := by
  rw [fiberProjection_act,fixes_origin U k.val⁻¹ (U.inv_mem k.property)]
  change c.E.act (stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U) (representatives_smul U) (k:G) (origin U))) (P x) = _
  rw [cocycle_origin]

local instance orbitRestrictionSource : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

variable (hc : star (indCycle U c).operator = (indCycle U c).operator)
  (hdg : (counitPullback U Y).grading = 1)
  (hd : ∀ b, (counitPullback U Y).representation b ∈ (counitPullback U Y).E.hilbert.compactOperators)

local notation "e'" => compactCorrProduct (IC) (CC) e hT hc hdg hd
local notation "r" => restrictedCycle U X Y e'

def originCreation : A →L[𝕜] ((N).V →L[𝕜] (M₀).V) :=
  ((compL 𝕜 (N).V (M₀).V (M₀).V).flip P).comp
    (KasparovCycle.representationCLM _ c.toKasparovCycle)

include hT in
omit [T2Space G] in
theorem originCreation_apply (a : A) (x : (N).V) :
    originCreation U c e hT a x = c.representation a (P x) := rfl

include hT in
omit [T2Space G] in
theorem originCreation_dense (he : Essential c) : Dense (Submodule.span 𝕜
    (Set.range fun p : A × (N).V => originCreation U c e hT p.1 p.2) : Set (M₀).V) := by
  refine Dense.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_)) he
  rintro _ ⟨⟨a,x⟩,rfl⟩
  obtain ⟨y,hy⟩ := fiberProjection_surj U c e hT o x
  exact ⟨(a,y),(originCreation_apply U c e hT a y).trans (congrArg (c.representation a) hy)⟩

include hT in
omit [T2Space G] in
theorem originCreation_rep (a b : A) (x : (N).V) :
    c.representation a (originCreation U c e hT b x) = originCreation U c e hT (a*b) x :=
  (DFunLike.congr_fun (c.representation.map_mul a b) (P x)).symm

include hT in
omit [T2Space G] in
theorem originCreation_connection (a : A) :
    (originCreation U c e hT a).comp (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val -
      c.operator.val.comp (originCreation U c e hT a) ∈ (N).mixedCompactOperators (M₀) := by
  let K := c.operator.val*c.representation a-c.representation a*c.operator.val
  have hk : (-K).comp P ∈ (N).mixedCompactOperators (M₀) :=
    (N).compact_comp_mem_mixedCompact (M₀) P J (origin_projection_adjoint U c e hT)
      ((M₀).compactOperators.neg_mem (c.compact_commutator a))
  have hEq : (originCreation U c e hT a).comp (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val -
      c.operator.val.comp (originCreation U c e hT a) = (-K).comp P := by
    ext x
    simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,originCreation_apply]
    rw [fiberProjection_amp U c e hT o x]
    simp only [K,neg_sub,_root_.sub_apply,mul_apply_eq_comp]
  rw [hEq]
  exact hk

def originRotation (he : Essential c) : Unit.RotationData r c where
  creation := originCreation U c e hT
  inner a b x y := by
    change (M₀).inner (originCreation U c e hT a x) (originCreation U c e hT b y) =
      (N).inner x (e.representation ((baseInclude U X).toHom (star a*b)) y)
    rw [originCreation_apply,originCreation_apply,c.representation_star,origin_rep_factor U c e hT,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← origin_projection_adjoint U c e hT,map_mul]
    rfl
  dense := originCreation_dense U c e hT he
  rep := originCreation_rep U c e hT
  grading a x := by
    change c.grading.val (originCreation U c e hT a x) = originCreation U c e hT a (e.grading.val x)
    rw [originCreation_apply,originCreation_apply,fiberProjection_grade]
    exact DFunLike.congr_fun (c.representation_even a) _
  action k a x := by
    change c.E.act k (originCreation U c e hT a x) =
      originCreation U c e hT (X.alg.action k a) (e.E.act (k:G) x)
    rw [originCreation_apply,originCreation_apply,origin_projection_action]
    rw [← c.representation_equivariant, EquivariantHilbertModule.translateMap_apply,← c.E.act_mul,inv_mul_cancel,c.E.act_one]
  connection := originCreation_connection U c e hT


variable (X Y)

theorem restriction_induction (x : X ⟶ Y.res U.toSubgroup) :
    restriction U X Y (induction U X Y x) = x := by
  obtain ⟨c,hc,hsa⟩ := exists_sa_cls x
  obtain ⟨d,hd,hs,hess⟩ := exists_essential c hsa
  rw [← hc,← hd,induction_cls]
  have : Fact (IsCStar 𝕜 (indObj U X).alg.carrier) := ⟨(indObj U X).admissible.2.1⟩
  have : Fact (IsCStar 𝕜 (indObj U (Y.res U.toSubgroup)).alg.carrier) :=
    ⟨(indObj U (Y.res U.toSubgroup)).admissible.2.1⟩
  have hps := indCycle_sa U d hs
  have hqs : star (counitPullback U Y).operator = (counitPullback U Y).operator := star_zero _
  have : (indObj U X).alg.action.PreservesStar := (indObj U X).admissible.1
  have : (indObj U (Y.res U.toSubgroup)).alg.action.PreservesStar := (indObj U (Y.res U.toSubgroup)).admissible.1
  obtain ⟨z,hprod⟩ := exists_isKasparovProduct_cycle (indCycle U d) (counitPullback U Y) hps hqs
  rw [comp_eq_of_isKasparovProduct _ _ _ hprod]
  obtain ⟨-, -, hzs, T, hT⟩ := hprod
  have hqg : (counitPullback U Y).grading = 1 := rfl
  have hqc : ∀ b, (counitPullback U Y).representation b ∈ (counitPullback U Y).E.hilbert.compactOperators :=
    counitPullback_compact U (Y := Y)
  let z' := compactCorrProduct (indCycle U d) (counitPullback U Y) z hT hps hqg hqc
  have hz' : cls z' = cls z := compactCorrProduct_cls _ _ _ hT hps hzs hqg hqc
  rw [← hz',restriction_cls]
  have hzs' : star z'.operator = z'.operator := by
    exact compactCorr_star (indCycle U d) (counitPullback U Y) z hT hps
  have : (Y.res U.toSubgroup).alg.action.StronglyContinuous := (Y.res U.toSubgroup).continuous
  exact (originRotation U d z hT hps hqg hqc hess).sameClass (Coproduct.dense_products X) hzs' hs

end Bost.KK.Orbit
