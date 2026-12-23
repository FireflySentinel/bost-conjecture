module

public import Bost.KK.Uniqueness.Homotopy
public import Bost.KK.Uniqueness.EquivariantLocal
public import Bost.KK.Category

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory TopologicalSpace
open scoped unitInterval

namespace Bost.KK.Factorization

open Analytic Statement Uniqueness

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "K" => c.E.hilbert.compactOperators

local instance comparisonPerturbationCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩


omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem localPerturbation_defect_continuous (T : D) (hT : ∀ a, T.val*c.representation a∈K)
    (a : X.alg.carrier) :
    Continuous fun g => (c.E.translateMap g T.val-T.val)*c.representation a := by
  let : c.E.StronglyContinuous := c.continuous_module
  let k : G → K := fun g => ⟨T.val*c.representation (X.alg.action g⁻¹ a),hT _⟩
  have hrep : Continuous c.representation :=
    AddMonoidHomClass.continuous_of_bound c.representation 1 (fun a => by rw [one_mul]; exact c.representation_bound a)
  have hc : Continuous k :=
    (continuous_const.mul (hrep.comp
      ((IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) a).comp continuous_inv))).subtype_mk _
  have h := (c.E.continuous_translate_compact_uncurry.comp (continuous_id.prodMk hc)).sub (continuous_const : Continuous fun _ : G => T.val*c.representation a)
  apply h.congr
  intro g
  change c.E.translateMap g (T.val*c.representation (X.alg.action g⁻¹ a))-T.val*c.representation a=_
  rw [c.E.translateMap_mul,c.representation_equivariant,← X.alg.action.mul_apply,mul_inv_cancel,
    X.alg.action.one_apply,sub_mul]

def localPerturbationPoint (T : ↥(c.E.hilbert.adjointable))
    (ho : c.grading*T= -(T*c.grading))
    (hl : ∀ a : X.alg.carrier, c.representation a*T.val ∈ c.E.hilbert.compactOperators)
    (hr : ∀ a : X.alg.carrier, T.val*c.representation a ∈ c.E.hilbert.compactOperators) : c.toKasparovCycle.Operator :=
  ⟨c.operator+T, admissible_add_local c.toKasparovCycle T ho hl hr⟩

def localPerturbationPath (T : ↥(c.E.hilbert.adjointable))
    (ho : c.grading*T= -(T*c.grading))
    (hl : ∀ a : X.alg.carrier, c.representation a*T.val ∈ c.E.hilbert.compactOperators)
    (hr : ∀ a : X.alg.carrier, T.val*c.representation a ∈ c.E.hilbert.compactOperators) :
    Path c.toKasparovCycle.operatorPoint (localPerturbationPoint c T ho hl hr) := by
  let S (t : I) : 𝕜 := ((t : ℝ) : 𝕜)
  have hS : Continuous S := RCLike.continuous_ofReal.comp continuous_subtype_val
  have hx (t : I) : c.toKasparovCycle.admissibleOperator (c.operator+S t • T) := by
    apply admissible_add_local c.toKasparovCycle
    · rw [mul_smul_comm,smul_mul_assoc,ho,smul_neg]
    · intro a
      change c.representation a*(S t • T.val) ∈ K
      rw [mul_smul_comm]
      exact (K).smul_mem _ (hl a)
    · intro a
      change (S t • T.val)*c.representation a ∈ K
      rw [smul_mul_assoc]
      exact (K).smul_mem _ (hr a)
  refine ⟨⟨fun t=>⟨c.operator+S t • T,hx t⟩,(continuous_const.add (hS.smul continuous_const)).subtype_mk _⟩,?_ ,?_⟩
  · apply Subtype.ext
    change c.operator + ((0:ℝ):𝕜) • T = c.operator
    simp
  · apply Subtype.ext
    change c.operator + ((1:ℝ):𝕜) • T = c.operator+T
    simp

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem localPerturbationPath_defect (T : ↥(c.E.hilbert.adjointable))
    (ho : c.grading*T= -(T*c.grading))
    (hl : ∀ a : X.alg.carrier, c.representation a*T.val ∈ c.E.hilbert.compactOperators)
    (hr : ∀ a : X.alg.carrier, T.val*c.representation a ∈ c.E.hilbert.compactOperators) (a : X.alg.carrier) :
    Continuous fun p : G×I => (c.E.translateMap p.1 (localPerturbationPath c T ho hl hr p.2).val.val-
      (localPerturbationPath c T ho hl hr p.2).val.val)*c.representation a := by
  let r (p : G×I) : 𝕜 := ((p.2:ℝ):𝕜)
  have hr' : Continuous r := RCLike.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  refine (((c.continuous_equivariance_defect a).comp continuous_fst).add
    (hr'.smul ((localPerturbation_defect_continuous c T hr a).comp continuous_fst))).congr fun p => ?_
  change (c.E.translateMap p.1 c.operator.val-c.operator.val)*c.representation a+
    r p • ((c.E.translateMap p.1 T.val-T.val)*c.representation a)=
      (c.E.translateMap p.1 (c.operator.val+r p • T.val)-(c.operator.val+r p • T.val))*c.representation a
  simp only [map_add,map_smul,sub_mul,add_mul,smul_mul_assoc,smul_sub]
  abel

def localPerturbationCycle (T : ↥(c.E.hilbert.adjointable))
    (ho : c.grading*T= -(T*c.grading))
    (hl : ∀ a : X.alg.carrier, c.representation a*T.val ∈ c.E.hilbert.compactOperators)
    (hr : ∀ a : X.alg.carrier, T.val*c.representation a ∈ c.E.hilbert.compactOperators) : X.Cycle Y where
  toKasparovCycle := c.toKasparovCycle.ofOperator (localPerturbationPoint c T ho hl hr)
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect a := by
    let P := localPerturbationPath c T ho hl hr
    have h := (localPerturbationPath_defect c T ho hl hr a).comp ((continuous_id : Continuous fun g : G=>g).prodMk
      (continuous_const : Continuous fun _ : G => (1:I)))
    change Continuous fun g : G => (c.E.translateMap g (P 1).val.val-(P 1).val.val)*c.representation a at h
    rw [P.target] at h
    exact h

theorem localPerturbation_class (T : ↥(c.E.hilbert.adjointable))
    (ho : c.grading*T= -(T*c.grading))
    (hl : ∀ a : X.alg.carrier, c.representation a*T.val ∈ c.E.hilbert.compactOperators)
    (hr : ∀ a : X.alg.carrier, T.val*c.representation a ∈ c.E.hilbert.compactOperators) : cls c=cls (localPerturbationCycle c T ho hl hr) := by
  let P := localPerturbationPath c T ho hl hr
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨⟨Group.realizeContinuousOperatorPath c P
    (localPerturbationPath_defect c T ho hl hr),?_,?_⟩⟩)
  · have h := Group.realizeOperatorEvaluation c.toKasparovCycle P 0
    change KasparovFiberEvaluation (Group.realizeOperatorHomotopy c.toKasparovCycle P) 0 c.toKasparovCycle
    simpa only [P.source,KasparovCycle.ofOperator_operatorPoint] using h
  · have h := Group.realizeOperatorEvaluation c.toKasparovCycle P 1
    change KasparovFiberEvaluation (Group.realizeOperatorHomotopy c.toKasparovCycle P) 1
      (c.toKasparovCycle.ofOperator (localPerturbationPoint c T ho hl hr))
    simpa only [P.target] using h

end Bost.KK.Factorization
