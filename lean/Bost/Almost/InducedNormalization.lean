module

public import Bost.Almost.InducedLocalizedDefect
public import Bost.LocallyCompact.KasparovSelfAdjointNormalization
public import Bost.LocallyCompact.KasparovContinuousOperatorPath
public import Bost.LocallyCompact.HaarDescentCompactKernel

@[expose] public section

noncomputable section
open scoped unitInterval
open Set Filter Topology ContinuousLinearMap
open Bost.Analytic

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : ContinuousKasparovCycle α β)

local instance : c.E.StronglyContinuous := c.continuous_module

local notation "V" => c.E.hilbert.V
local instance normalizationFibreNorm : NormedAddCommGroup V := c.E.hilbert.normedGroup
local instance normalizationFibreSpace : NormedSpace ℂ V := c.E.hilbert.normedSpace
local instance normalizationOperatorRing : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing

set_option backward.isDefEq.respectTransparency false

theorem continuousLocalDefect_of_localCompact (D : c.E.hilbert.adjointable)
    (hD : ∀ a, D.val*c.representation a ∈ c.E.hilbert.compactOperators) (a : A) :
    Continuous fun g : G => (c.E.translateMap g D.val-D.val)*c.representation a := by
  let Q (g : G) : c.E.hilbert.compactOperators := ⟨D.val*c.representation (α g⁻¹ a),hD _⟩
  have hQ : Continuous Q :=
    (continuous_const.mul (c.representationCLM.continuous.comp
      ((c.continuous_domain.continuous_orbit a).comp continuous_inv))).subtype_mk _
  have h := (c.E.continuous_translate_compact_uncurry.comp (continuous_id.prodMk hQ)).sub
    (continuous_const (y := D.val*c.representation a))
  refine h.congr fun g => ?_
  change c.E.translateMap g (D.val*c.representation (α g⁻¹ a))-D.val*c.representation a = _
  rw [c.E.translateMap_mul,c.representation_equivariant,← α.mul_apply,mul_inv_cancel,α.one_apply,sub_mul]

def localSelfAdjointCycle : ContinuousKasparovCycle α β where
  toKasparovCycle := c.toKasparovCycle.selfAdjointCycle
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect a := by
    let D := c.toKasparovCycle.selfAdjointPerturbation
    have h := (c.continuous_equivariance_defect a).add
      (c.continuousLocalDefect_of_localCompact D c.toKasparovCycle.selfAdjointPerturbation_right a)
    refine h.congr (fun g => ?_)
    change (c.E.translateMap g c.operator.val-c.operator.val)*c.representation a+
      (c.E.translateMap g D.val-D.val)*c.representation a =
      (c.E.translateMap g (c.operator.val+D.val)-(c.operator.val+D.val))*c.representation a
    rw [map_add]
    noncomm_ring

theorem localSelfAdjointCycle_selfAdjoint : IsSelfAdjoint c.localSelfAdjointCycle.operator :=
  c.toKasparovCycle.selfAdjointCycle_selfAdjoint

theorem localSelfAdjointCycle_operator_val_zero (h : c.operator = 0) :
    c.localSelfAdjointCycle.operator.val = 0 := by
  let : StarRing c.E.hilbert.adjointable :=
    HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable c.E.hilbert
  change c.toKasparovCycle.selfAdjointCycle.operator.val = 0
  rw [c.toKasparovCycle.selfAdjointCycle_operator_eq, h, star_zero, add_zero, smul_zero]
  rfl

theorem continuous_localSelfAdjointPathDefect (a : A) :
    Continuous fun p : G × I =>
      let F : V →L[ℂ] V := c.operator.val + (p.2.val : ℂ) • c.toKasparovCycle.selfAdjointPerturbation.val
      (c.E.translateMap p.1 F - F) * c.representation a := by
  let D := c.toKasparovCycle.selfAdjointPerturbation
  let r (p : G × I) : ℂ := (p.2.val : ℝ)
  have hr : Continuous r := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have hD := (c.continuousLocalDefect_of_localCompact D c.toKasparovCycle.selfAdjointPerturbation_right a).comp
    (continuous_fst : Continuous fun p : G × I => p.1)
  refine (((c.continuous_equivariance_defect a).comp continuous_fst).add (hr.smul hD)).congr (fun p => ?_)
  change (c.E.translateMap p.1 c.operator.val-c.operator.val)*c.representation a+
    (r p) • ((c.E.translateMap p.1 D.val-D.val)*c.representation a) =
    (c.E.translateMap p.1 (c.operator.val+(r p) • D.val)-(c.operator.val+(r p) • D.val))*c.representation a
  simp only [map_add,map_smul,sub_mul,add_mul,smul_mul_assoc,smul_sub]
  abel

variable [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I,B)]

def localSelfAdjointHomotopy : ContinuousKasparovHomotopy c c.localSelfAdjointCycle := by
  let P := c.toKasparovCycle.selfAdjointCycle_operatorPath
  let Q := c.realizeContinuousOperatorPath P (continuous_localSelfAdjointPathDefect c)
  refine ⟨Q,?_,?_⟩
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 0 c.toKasparovCycle
    have h := c.toKasparovCycle.realizeOperatorEvaluation P 0
    simpa only [P.source,KasparovCycle.ofOperator_operatorPoint] using h
  · change KasparovFiberEvaluation (c.toKasparovCycle.realizeOperatorHomotopy P) 1 c.toKasparovCycle.selfAdjointCycle
    have h := c.toKasparovCycle.realizeOperatorEvaluation P 1
    rw [P.target] at h
    exact h


end Bost.Analytic.ContinuousKasparovCycle
