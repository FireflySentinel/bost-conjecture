module

public import Bost.KK.Graded.CyclePositivePath
public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.KK.Graded

open Bost.Analytic Bost.KK.Uniqueness Bost.KK.Group Bost.Statement ContinuousLinearMap

universe w

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    {κA : CoefficientGrading α} {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
    {x : GradedKasparovCycle.{w,_,_,_} κA κB} {y : GradedKasparovCycle.{w,_,_,_} κB κC}
    {z z' : GradedKasparovCycle.{w,_,_,_} κA κC}
    {T : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] z.E.hilbert.V)}
    {T' : x.E.hilbert.V →L[ℂ] (y.E.hilbert.V →L[ℂ] z'.E.hilbert.V)}

def gradedProductEquiv (hT : GradedCycleProductWith κB x y z T) (hT' : GradedCycleProductWith κB x y z' T') :
    z.E.hilbert.V ≃ₗᵢ[ℂ] z'.E.hilbert.V :=
  spanEquiv z.E.hilbert z'.E.hilbert (fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2)
    (fun p => T' p.1 p.2) hT.2.1 hT'.2.1 (fun _ _ => (hT'.1 _ _ _ _).trans (hT.1 _ _ _ _).symm)

variable (hT : GradedCycleProductWith κB x y z T) (hT' : GradedCycleProductWith κB x y z' T')

theorem gradedProductEquiv_apply (e : x.E.hilbert.V) (η : y.E.hilbert.V) :
    gradedProductEquiv hT hT' (T e η) = T' e η :=
  spanEquiv_apply z.E.hilbert z'.E.hilbert (fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2)
    (fun p => T' p.1 p.2) hT.2.1 hT'.2.1 _ (e, η)

theorem gradedProductEquiv_inner (v w : z.E.hilbert.V) :
    z'.E.hilbert.inner (gradedProductEquiv hT hT' v) (gradedProductEquiv hT hT' w) = z.E.hilbert.inner v w :=
  spanEquiv_inner _ _ _ _ _ _ _ v w

theorem gradedProductEquiv_comm {L : z.E.hilbert.V →L[ℂ] z.E.hilbert.V}
    {L' : z'.E.hilbert.V →L[ℂ] z'.E.hilbert.V}
    (hL : ∀ e η, gradedProductEquiv hT hT' (L (T e η)) = L' (T' e η)) (v : z.E.hilbert.V) :
    gradedProductEquiv hT hT' (L v) = L' (gradedProductEquiv hT hT' v) := by
  let Uc := (gradedProductEquiv hT hT').toLinearIsometry.toContinuousLinearMap
  have h : Uc.comp L = L'.comp Uc := by
    apply ContinuousLinearMap.ext_on hT.2.1
    rintro _ ⟨⟨e, η⟩, rfl⟩
    change gradedProductEquiv hT hT' (L (T e η)) = L' (gradedProductEquiv hT hT' (T e η))
    rw [hL, gradedProductEquiv_apply]
  exact congrArg (fun S : z.E.hilbert.V →L[ℂ] z'.E.hilbert.V => S v) h

theorem gradedProductEquiv_act (g : G) (v : z.E.hilbert.V) :
    gradedProductEquiv hT hT' (z.E.act g v) = z'.E.act g (gradedProductEquiv hT hT' v) :=
  gradedProductEquiv_comm hT hT' (L := (z.E.act g).toLinearIsometry.toContinuousLinearMap)
    (L' := (z'.E.act g).toLinearIsometry.toContinuousLinearMap) (fun e η => by
      change gradedProductEquiv hT hT' (z.E.act g (T e η)) = z'.E.act g (T' e η)
      rw [hT.2.2.2.2.1, gradedProductEquiv_apply, hT'.2.2.2.2.1]) v

theorem gradedProductEquiv_grading (v : z.E.hilbert.V) :
    gradedProductEquiv hT hT' (z.grading v) = z'.grading (gradedProductEquiv hT hT' v) :=
  gradedProductEquiv_comm hT hT'
    (L := z.grading.toContinuousLinearMap) (L' := z'.grading.toContinuousLinearMap)
    (fun e η => by
      change gradedProductEquiv hT hT' (z.grading (T e η)) = z'.grading (T' e η)
      rw [hT.2.2.2.1,gradedProductEquiv_apply,hT'.2.2.2.1]) v

theorem gradedProductEquiv_representation (a : A) (v : z.E.hilbert.V) :
    gradedProductEquiv hT hT' (z.representation a v) = z'.representation a (gradedProductEquiv hT hT' v) :=
  gradedProductEquiv_comm hT hT' (fun e η => by
    rw [hT.2.2.1, gradedProductEquiv_apply, hT'.2.2.1]) v

local notation "UU" => gradedProductEquiv hT hT'
local notation "hUI" => gradedProductEquiv_inner hT hT'

theorem gradedTranslateMap_conjL (g : G) (S : z'.E.hilbert.V →L[ℂ] z'.E.hilbert.V) :
    z.E.translateMap g (conjL (UU) S) = conjL (UU) (z'.E.translateMap g S) := by
  ext v
  simp only [EquivariantHilbertModule.translateMap_apply, conjL_apply]
  apply (UU).injective
  simp only [gradedProductEquiv_act hT hT', LinearIsometryEquiv.apply_symm_apply]

theorem gradedRepresentation_eq_conjL (a : A) : z.representation a = conjL (UU) (z'.representation a) :=
  eq_conjL_of_comm _ (gradedProductEquiv_representation hT hT' a)

def gradedTransportOperator : z.E.hilbert.adjointable := conjAdj (UU) (hUI) z'.operator

theorem gradedTransport_admissible : z.GradedAdmissibleOperator (gradedTransportOperator hT hT') := by
  have hρ := gradedRepresentation_eq_conjL hT hT'
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a => ?_, fun g a => ?_⟩
  · intro v
    apply (UU).injective
    rw [map_neg,gradedProductEquiv_grading hT hT']
    have he (u : z.E.hilbert.V) :
        (UU) ((gradedTransportOperator hT hT').val u) = z'.operator.val ((UU) u) :=
      apply_conjL _ _ u
    rw [he,he,gradedProductEquiv_grading hT hT',z'.operator_odd]
  · rw [hρ a, hρ (κA.grade a), gradedTransportOperator, conjAdj_val, ← conjL_mul, ← conjL_mul, ← map_sub]
    exact conjL_mem_compact _ (hUI) (z'.compact_commutator a)
  · rw [hρ, gradedTransportOperator, conjAdj_val, ← conjL_mul, ← conjL_one (UU), ← map_sub, ← conjL_mul]
    exact conjL_mem_compact _ (hUI) (z'.compact_square a)
  · rw [hρ, gradedTransportOperator, star_conjAdj, conjAdj_val, conjAdj_val, ← map_sub, ← conjL_mul]
    exact conjL_mem_compact _ (hUI) (z'.compact_adjoint a)
  · rw [hρ, gradedTransportOperator, conjAdj_val, gradedTranslateMap_conjL hT hT', ← map_sub, ← conjL_mul]
    exact conjL_mem_compact _ (hUI) (z'.compact_equivariance g a)

theorem gradedTransportOperator_apply (v : z.E.hilbert.V) :
    (gradedTransportOperator hT hT').val v = (UU).symm (z'.operator.val ((UU) v)) :=
  rfl

theorem gradedTransport_productWith
    (hC : ∀ a, Continuous fun g : G =>
      (z.E.translateMap g (gradedTransportOperator hT hT').val-(gradedTransportOperator hT hT').val)*
        z.representation a) :
    GradedCycleProductWith κB x y
      (z.gradedWithOperator (gradedTransportOperator hT hT') (gradedTransport_admissible hT hT') hC) T := by
  obtain ⟨P, hP, hpos⟩ := hT'.2.2.2.2.2.2
  have hρ := gradedRepresentation_eq_conjL hT hT'
  have hW : ∀ v b, (UU).symm.toLinearIsometry.toContinuousLinearMap (z'.E.hilbert.right b v) =
      z.E.hilbert.right b ((UU).symm.toLinearIsometry.toContinuousLinearMap v) :=
    fun v b => right_of_inner_symm _ (hUI) v b
  have hsymm (e : x.E.hilbert.V) (w : y.E.hilbert.V) : (UU).symm (T' e w) = T e w := by
    rw [← gradedProductEquiv_apply hT hT', LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun e => ?_, ?_⟩
  · show (T e).comp y.operator.val - (gradedTransportOperator hT hT').val.comp (T (x.grading e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert
    have hc := comp_mem_mixedCompact (M := z.E.hilbert) (N := z'.E.hilbert)
      (UU).symm.toLinearIsometry.toContinuousLinearMap hW (hT'.2.2.2.2.2.1 e)
    have he : (T e).comp y.operator.val -
        (gradedTransportOperator hT hT').val.comp (T (x.grading e)) =
        (UU).symm.toLinearIsometry.toContinuousLinearMap.comp
          ((T' e).comp y.operator.val - z'.operator.val.comp (T' (x.grading e))) := by
      ext η
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        gradedTransportOperator_apply, gradedProductEquiv_apply hT hT', hsymm]
    rw [he]
    exact hc
  · refine ⟨(conjAdj (UU) (hUI) P : z.E.hilbert.adjointable), fun e η => ?_, fun a => ?_⟩
    · change (UU).symm (P.val ((UU) (T e η))) = _
      rw [gradedProductEquiv_apply, hP, hsymm]
      rfl
    · obtain ⟨k, hk, hkpos⟩ := hpos a
      refine ⟨(conjL (UU) k : z.E.hilbert.V →L[ℂ] z.E.hilbert.V), conjL_mem_compact _ (hUI) hk, ?_⟩
      have hS := conjL_isPositive (UU) (hUI) hkpos
      simp only [map_add, conjL_mul] at hS
      rw [← hρ, ← hρ] at hS
      exact hS

theorem gradedTransport_star (hz' : star z'.operator = z'.operator) :
    star (gradedTransportOperator hT hT') = gradedTransportOperator hT hT' := by
  rw [gradedTransportOperator, star_conjAdj, hz']

theorem gradedTransportOrbit (hC : Continuous fun g : G => z'.E.translate g z'.operator) :
    Continuous fun g : G => z.E.translate g (gradedTransportOperator hT hT') := by
  apply continuous_induced_rng.mpr
  exact ((conjL (UU)).continuous.comp (continuous_subtype_val.comp hC)).congr fun g =>
    (gradedTranslateMap_conjL hT hT' g z'.operator.val).symm

theorem gradedTransportDefect (a : A) :
    Continuous fun g : G =>
      (z.E.translateMap g (gradedTransportOperator hT hT').val-(gradedTransportOperator hT hT').val)*
        z.representation a := by
  have h := (conjL (UU)).continuous.comp (z'.continuous_equivariance_defect a)
  refine h.congr fun g => ?_
  change conjL (UU) _ =
    (z.E.translateMap g (conjL (UU) z'.operator.val)-conjL (UU) z'.operator.val)*z.representation a
  rw [gradedTranslateMap_conjL hT hT',gradedRepresentation_eq_conjL hT hT',← map_sub,← conjL_mul]

variable [Fact (IsCStar ℂ C)]

theorem gradedTransportHomotopic
    (hC : ∀ a, Continuous fun g : G =>
      (z.E.translateMap g (gradedTransportOperator hT hT').val-(gradedTransportOperator hT hT').val)*
        z.representation a) :
    GradedHomotopic
      (z.gradedWithOperator (gradedTransportOperator hT hT') (gradedTransport_admissible hT hT') hC) z' := by
  let F := gradedTransportOperator hT hT'
  let P := ContinuousMap.const I F
  let hP (t : I) : z.GradedAdmissibleOperator (P t) := gradedTransport_admissible hT hT'
  have hJ (a : A) : Continuous fun p : G × I =>
      (z.E.translateMap p.1 (P p.2).val-(P p.2).val)*z.representation a := (hC a).comp continuous_fst
  let Z := z.gradedOperatorPathCycle P hP hJ
  let ev₁ := z.gradedOperatorPathEvaluation P hP hJ 1
  let E := (UU).toLinearIsometry.toContinuousLinearMap
  refine ⟨⟨Z,z.gradedOperatorPathEvaluation P hP hJ 0,?_⟩⟩
  refine {
    map := E.comp ev₁.map
    dense := (UU).surjective.denseRange.comp ev₁.dense (UU).continuous
    right := fun v a => ?_
    inner := fun v w => ?_
    action := fun g v => ?_
    grading := fun v => ?_
    representation := fun a v => ?_
    operator := fun v => ?_ }
  · exact right_of_inner (UU) (hUI) ((show ContinuousMap I z.E.hilbert.V from v) 1) ((show ContinuousMap I C from a) 1)
  · exact (hUI) ((show ContinuousMap I z.E.hilbert.V from v) 1) ((show ContinuousMap I z.E.hilbert.V from w) 1)
  · exact gradedProductEquiv_act hT hT' g ((show ContinuousMap I z.E.hilbert.V from v) 1)
  · exact gradedProductEquiv_grading hT hT' ((show ContinuousMap I z.E.hilbert.V from v) 1)
  · exact gradedProductEquiv_representation hT hT' a ((show ContinuousMap I z.E.hilbert.V from v) 1)
  · exact apply_conjL (UU) z'.operator.val ((show ContinuousMap I z.E.hilbert.V from v) 1)

end Bost.KK.Graded
