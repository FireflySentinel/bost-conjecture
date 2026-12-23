module

public import Bost.Almost.DiracCliffordDefectGraphData

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "Test" => testFormSubmodule (V := V)
local notation "u" => C.hilbertTestForm
local notation "v" => (fun ω : Test => u (testFormDerivative ω) + u (C.hilbertTestCodifferential ω))
local instance cliffordBGExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordBGNormedAdd : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordBGComplex : NormedSpace ℂ H := inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordBGReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordBGOpNormedAdd : NormedAddCommGroup (H →L[ℂ] H) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordBGOpComplex : NormedSpace ℂ (H →L[ℂ] H) := ContinuousLinearMap.toNormedSpace
local instance cliffordBGOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordBGL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordBGInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordBGComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

structure BoundedDiracFields where
  A : V → H →L[ℂ] H
  B : V → H →L[ℂ] H
  hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A
  hB : Continuous B
  rA : ℝ
  rB : ℝ
  rZ : ℝ
  hrA : 0 ≤ rA
  hAb : ∀ x : V, ‖A x‖ ≤ rA
  hrB : 0 ≤ rB
  hBb : ∀ x : V, ‖B x‖ ≤ rB
  hrZ : 0 ≤ rZ
  hZb : ∀ x : V, ‖C.localDiracDefect A B x‖ ≤ rZ
  hprincipal : ∀ (i : Fin (Module.finrank ℝ V)) (x : V), C.localDiracPrincipal i x * A x = B x * C.localDiracPrincipal i x

namespace BoundedDiracFields

variable {C}

def MA (d : BoundedDiracFields C) : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 d.A d.hA.continuous d.hrA d.hAb

def MB (d : BoundedDiracFields C) : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 d.B d.hB d.hrB d.hBb

def MZ (d : BoundedDiracFields C) : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 (C.localDiracDefect d.A d.B) (C.localDiracDefect_continuous d.A d.B d.hA d.hB) d.hrZ d.hZb

end BoundedDiracFields

theorem pointFieldDirac_test_eq (d : BoundedDiracFields C) (ω : Test) :
    v (C.testPointFieldMul d.A d.hA ω) = d.MB (v ω) + d.MZ (u ω) := by
  let ξ := C.testPointFieldMul d.A d.hA ω
  let y (η : Test) (x : V) := C.frmT η.val.d x + C.frmT (C.hilbertTestCodifferential η).val x
  have hb : (d.MB (v ω) : V → H) =ᵐ[C.vol] fun x => d.B x (y ω x) := by
    refine (C.hilbertPointField_coe 0 d.B d.hB d.hrB d.hBb (v ω)).trans ?_
    filter_upwards [C.diracTestValue_coe ω] with x hx
    exact congrArg (d.B x) hx
  have hc : (d.MZ (u ω) : V → H) =ᵐ[C.vol] fun x => C.localDiracDefect d.A d.B x (C.frmT ω.val x) := by
    refine (C.hilbertPointField_coe 0 (C.localDiracDefect d.A d.B) (C.localDiracDefect_continuous d.A d.B d.hA d.hB) d.hrZ d.hZb (u ω)).trans ?_
    filter_upwards [C.hilbertTestForm_coe ω] with x hx
    exact congrArg (C.localDiracDefect d.A d.B x) hx
  refine lp_eq_add_of_ae (v ξ) (d.MB (v ω)) (d.MZ (u ω)) (y ξ) _ _ (C.diracTestValue_coe ξ) hb hc ?_
  intro x
  have hMul : C.frmT ξ.val = fun y => d.A y (C.frmT ω.val y) := funext (C.frmT_testPointFieldMul d.A d.hA ω)
  have he := C.localDiracDefect_formula ω ξ d.A d.B x (d.hA.differentiable (by simp) x) hMul (fun i => d.hprincipal i x)
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

variable {s : ℝ} (hs : C.region s 2)
local notation "D0" => C.unweightedDirac hs
local notation "hD0" => C.unweightedDirac_selfAdjoint hs

theorem pointFieldDirac_test_graph (d : BoundedDiracFields C) (ω : Test) :
    (d.MA (u ω),d.MB (v ω)+d.MZ (u ω)) ∈ (D0).graph := by
  have h₁ := C.hilbertPointField_hilbertTestForm 0 d.A d.hA d.hrA d.hAb ω
  have h₂ := C.pointFieldDirac_test_eq d ω
  have he := congrArg₂ Prod.mk h₁ h₂.symm
  exact he.symm ▸ C.testDiracGraph hs (C.testPointFieldMul d.A d.hA ω)

theorem pointFieldDirac_graph (d : BoundedDiracFields C) (hCore : C.unweightedTestGraphCore hs) (p : L2 × L2) (hp : p ∈ (D0).graph) :
    (d.MA p.1,d.MB p.2+d.MZ p.1) ∈ (D0).graph :=
  graph_map_mem_range_closure D0 (hD0).isClosed d.MA d.MB d.MZ (fun ω : Test => (u ω,v ω))
    (C.pointFieldDirac_test_graph hs d) p (hCore p hp)

theorem pointFieldDirac_domain (d : BoundedDiracFields C) (hCore : C.unweightedTestGraphCore hs) (x : L2) (hx : x ∈ (D0).domain) :
    d.MA x ∈ (D0).domain ∧ tot D0 (d.MA x) = d.MB (tot D0 x)+d.MZ x :=
  graph_map_domain_of_graph D0 d.MA d.MB d.MZ (C.pointFieldDirac_graph hs d hCore) x hx

end Bost.Lafforgue.Chart
