module

public import Bost.Almost.DiracCliffordMultiplierGraph

@[expose] public noncomputable section

open Set MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "Test" => testFormSubmodule (V := V)
local notation "u" => C.hilbertTestForm
local notation "v" => (fun ω : Test => u (testFormDerivative ω) + u (C.hilbertTestCodifferential ω))
local notation "D0" => C.unweightedDirac hs
local instance cliffordCoreRangeExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordCoreRangeL2Norm : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordCoreRangeL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordCoreRangeInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordCoreRangeComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def hilbertTestFormLinear : Test →ₗ[ℂ] L2 :=
  C.zeroWeightedEquiv.toLinearEquiv.toLinearMap.comp
    ((LinearMap.fst ℂ (C.wLp 0 2) (C.wLp 0 2)).comp
      ((C.Edom 0 2).subtype.comp (C.testFormGraphEmb (s := 0) (p := 2))))


private theorem graph_pair_linear {X E : Type*} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : E →ₗ.[ℂ] E)
    (f : X →ₗ[ℂ] E) (g : X → E) (h : ∀ x, (f x,g x) ∈ D.graph) :
    ∃ L : X →ₗ[ℂ] E × E, ∀ x, L x=(f x,g x) := by
  let a : X →ₗ[ℂ] D.domain := f.codRestrict D.domain (fun x => LinearPMap.mem_domain_of_mem_graph (h x))
  refine ⟨f.prod (D.toFun.comp a),fun x => Prod.ext rfl ?_⟩
  change D (a x) = g x
  exact (tot_coe (a x)).symm.trans (tot_eq_of_graph (h x))

private theorem graph_pair_span_eq {X E : Type*} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : E →ₗ.[ℂ] E)
    (f : X →ₗ[ℂ] E) (g : X → E) (h : ∀ x, (f x,g x) ∈ D.graph) :
    (Submodule.span ℂ (Set.range fun x => (f x,g x)) : Set (E × E)) =
      Set.range (fun x => (f x,g x)) := by
  obtain ⟨L,hL⟩ := graph_pair_linear D f g h
  have he : Set.range (fun x => (f x,g x)) = (LinearMap.range L : Set (E × E)) := by
    change Set.range _ = Set.range L
    rw [show (fun x => (f x,g x)) = L from funext (fun x => (hL x).symm)]
  rw [he,Submodule.span_eq]

set_option backward.isDefEq.respectTransparency false in
include hs in
theorem unweightedTestGraph_span_eq : (Submodule.span ℂ (Set.range fun ω : Test => (u ω,v ω)) : Set (L2 × L2)) =
    Set.range (fun ω : Test => (u ω,v ω)) := by
  have hg (ω : Test) : (C.hilbertTestFormLinear ω,v ω) ∈ (D0).graph := C.testDiracGraph hs ω
  have h := @graph_pair_span_eq Test L2 (inferInstanceAs (AddCommGroup Test)) (inferInstanceAs (Module ℂ Test))
    (cliffordCoreRangeL2Norm C) (cliffordCoreRangeInner C) D0 C.hilbertTestFormLinear v hg
  exact h

end Bost.Lafforgue.Chart
