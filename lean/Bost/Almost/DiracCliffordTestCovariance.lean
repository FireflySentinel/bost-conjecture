module

public import Bost.Almost.DiracCliffordTestGraph
public import Bost.Almost.UntwistedDiracCovariance
public import Bost.Almost.Clifford

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac MeasureTheory ContinuousLinearMap LinearPMap Filter
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {d : H →ₗ.[ℂ] H}

theorem addAdjoint_test_graph {x y z : H} (hy : (x,y) ∈ d.graph) (hz : (x,z) ∈ d†.graph) :
    (x,y+z) ∈ (addAdjoint d).graph := by
  have hx : x ∈ (d+d†).domain := ⟨LinearPMap.mem_domain_of_mem_graph hy,LinearPMap.mem_domain_of_mem_graph hz⟩
  have h := graph_of_mem_domain hx
  rw [tot_add_adjoint hx,tot_eq_of_graph hy,tot_eq_of_graph hz] at h
  exact h

variable {T : H →ₗ.[ℂ] H} (U : H →L[ℂ] H)
    (hU : ∀ x ∈ T.domain, U x ∈ T.domain ∧ tot T (U x)=U (tot T x))

omit [CompleteSpace H] in
include hU in
theorem output_eq_of_graph_covariant {x y x' z : H}
    (h : (x,y) ∈ T.graph) (h' : (x',z) ∈ T.graph) (hx : U x=x') : z=U y := by
  rw [← tot_eq_of_graph h',← hx,(hU x (LinearPMap.mem_domain_of_mem_graph h)).2,tot_eq_of_graph h]

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "Test" => testFormSubmodule (V:=V)
local instance cliffordTestCovarianceExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordTestCovarianceInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordTestCovarianceComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordTestCovarianceReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

def framedTestDirac (ω : Test) (x : V) : H :=
  C.frmT (testFormDerivative ω).val x+C.frmT (C.hilbertTestCodifferential ω).val x

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_framedTestDirac (ω : Test) : Continuous (C.framedTestDirac ω) :=
  (C.pt_isTest_continuous (testFormDerivative ω).val (testFormDerivative ω).property).add
    (C.pt_isTest_continuous (C.hilbertTestCodifferential ω).val (C.hilbertTestCodifferential ω).property)

def cliffordActTestForm (g : Q) (ω : Test) : Test :=
  ⟨TForm.act g ω.val,C.pt_isTest_act g ω.val ω.property⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_actTestForm (g : Q) (ω : Test) (x : V) :
    C.frmT (C.cliffordActTestForm g ω).val x = C.lamTransport g x (C.frmT ω.val (g⁻¹ • x)) := by
  have h := C.pt_actRaw_eq g (C.frmT ω.val) x
  change C.frmT (TForm.act g (C.unfrm (C.frmT ω.val))) x =
    C.lamTransport g x (C.frmT ω.val (g⁻¹ • x)) at h
  rw [C.unfrm_frmT] at h
  exact h

theorem hilbertTestForm_act (g : Q) (ω : Test) :
    C.deRhamHilbertAct g (C.hilbertTestForm ω) = C.hilbertTestForm (C.cliffordActTestForm g ω) := by
  apply Lp.ext
  have hω := (C.measurePreserving_smul g⁻¹).quasiMeasurePreserving.ae_eq_comp (C.hilbertTestForm_coe ω)
  filter_upwards [C.deRhamHilbertAct_coe g (C.hilbertTestForm ω),hω,
    C.hilbertTestForm_coe (C.cliffordActTestForm g ω)] with x hx hw hy
  rw [hx,hy,C.frmT_actTestForm,C.pt_actRaw_eq]
  exact congrArg (C.lamTransport g x) hw

variable {s : ℝ} (hs : C.region s 2)

theorem unweightedDirac_testGraph (ω : Test) :
    (C.hilbertTestForm ω,C.hilbertTestForm (testFormDerivative ω)+
      C.hilbertTestForm (C.hilbertTestCodifferential ω)) ∈ (C.unweightedDirac hs).graph :=
  addAdjoint_test_graph (C.hilbertTestForm_graph hs ω) (C.hilbertTestCodifferential_graph hs ω)

def hilbertTestDiracOutput (ω : Test) : L2 :=
  C.hilbertTestForm (testFormDerivative ω)+C.hilbertTestForm (C.hilbertTestCodifferential ω)

theorem hilbertTestDiracOutput_coe (ω : Test) :
    (C.hilbertTestDiracOutput ω : V → H) =ᵐ[C.vol] C.framedTestDirac ω := by
  have h₁ := C.hilbertTestForm_coe (testFormDerivative ω)
  have h₂ := C.hilbertTestForm_coe (C.hilbertTestCodifferential ω)
  have h₃ := Lp.coeFn_add (C.hilbertTestForm (testFormDerivative ω))
    (C.hilbertTestForm (C.hilbertTestCodifferential ω))
  filter_upwards [h₁,h₂,h₃] with x hx hy hz
  change (C.hilbertTestForm (testFormDerivative ω)+C.hilbertTestForm (C.hilbertTestCodifferential ω)) x=_
  rw [hz,Pi.add_apply,hx,hy]
  rfl

include hs in
theorem hilbertTestDiracOutput_act (g : Q) (ω : Test) :
    C.hilbertTestDiracOutput (C.cliffordActTestForm g ω) =
      C.deRhamHilbertAct g (C.hilbertTestDiracOutput ω) :=
  @output_eq_of_graph_covariant L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (C.unweightedDirac hs)
    (C.deRhamHilbertGroupOperator g) (C.unweightedDirac_groupCovariant hs g)
    (C.hilbertTestForm ω) (C.hilbertTestDiracOutput ω)
    (C.hilbertTestForm (C.cliffordActTestForm g ω)) (C.hilbertTestDiracOutput (C.cliffordActTestForm g ω))
    (C.unweightedDirac_testGraph hs ω) (C.unweightedDirac_testGraph hs (C.cliffordActTestForm g ω))
    (C.hilbertTestForm_act g ω)


include hs in
theorem framedTestDirac_act (g : Q) (ω : Test) (x : V) :
    C.framedTestDirac (C.cliffordActTestForm g ω) x =
      C.lamTransport g x (C.framedTestDirac ω (g⁻¹ • x)) := by
  let : C.vol.IsOpenPosMeasure := C.volume_le_vol.isOpenPosMeasure
  have he := C.hilbertTestDiracOutput_act hs g ω
  have hL := C.hilbertTestDiracOutput_coe (C.cliffordActTestForm g ω)
  have hR := C.deRhamHilbertAct_coe g (C.hilbertTestDiracOutput ω)
  have hR' := (C.measurePreserving_smul g⁻¹).quasiMeasurePreserving.ae_eq_comp
    (C.hilbertTestDiracOutput_coe ω)
  have heq : C.framedTestDirac (C.cliffordActTestForm g ω) =ᵐ[C.vol]
      fun x => C.lamTransport g x (C.framedTestDirac ω (g⁻¹ • x)) := by
    filter_upwards [hL,hR,hR'] with y hy hz hw
    have h := congrFun (congrArg (fun v : L2 => (v : V → H)) he) y
    rw [← hy,h,hz,C.pt_actRaw_eq]
    exact congrArg (C.lamTransport g y) hw
  have hc : Continuous fun y => C.lamTransport g y (C.framedTestDirac ω (g⁻¹ • y)) :=
    (C.continuous_lamTransport.comp (continuous_const.prodMk continuous_id)).clm_apply
      ((C.continuous_framedTestDirac ω).comp (C.contDiff_smul g⁻¹).continuous)
  exact congrFun ((C.continuous_framedTestDirac (C.cliffordActTestForm g ω)).ae_eq_iff_eq C.vol hc |>.mp heq) x

end Bost.Lafforgue.Chart
