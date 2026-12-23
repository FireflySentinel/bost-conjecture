module

public import Bost.Almost.DeRhamTestCodifferential
public import Bost.Almost.UntwistedDirac
public import Bost.Almost.DeRhamGroupWedge

@[expose] public noncomputable section

open Set Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local instance cliffordTestExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordTestInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordTestComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordTestRealSpace : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

def formConjReal : H →L[ℝ] H where
  toFun := Lam.cj V
  map_add' a b := by
    ext k s
    simp only [Lam.cj_apply,WithLp.ofLp_add,Pi.add_apply,Submodule.coe_add,_root_.map_add]
  map_smul' r a := by
    change Lam.cj V ((r : ℂ) • a) = (r : ℂ) • Lam.cj V a
    ext k s
    simp only [Lam.cj_apply,WithLp.ofLp_smul,Pi.smul_apply,Submodule.coe_smul,smul_eq_mul,map_mul,
      Complex.conj_ofReal]
  cont := Lam.continuous_cj V

def testFormConj (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨C.unfrm (fun x => formConjReal (C.frmT ω.val x)), C.dense_isTest_unfrm
    (formConjReal.contDiff.comp (C.contDiff_frmT fun k => (ω.property k).1))
    ((C.pt_isTest_hasCompactSupport ω.val ω.property).mono fun x hx hz => hx (by change formConjReal (C.frmT ω.val x) = 0; rw [hz,_root_.map_zero]))⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_testFormConj (ω : testFormSubmodule (V := V)) (x : V) :
    C.frmT (C.testFormConj ω).val x = Lam.cj V (C.frmT ω.val x) :=
  congrFun (C.frmT_unfrm (fun x => formConjReal (C.frmT ω.val x))) x

def hilbertTestForm (ω : testFormSubmodule (V := V)) : L2 :=
  C.zeroWeightedEquiv (C.testFormWeighted (s := 0) (p := 2) ω)

theorem hilbertTestForm_coe (ω : testFormSubmodule (V := V)) :
    (C.hilbertTestForm ω : V → H) =ᵐ[C.vol] C.frmT ω.val :=
  (C.zeroWeightedEquiv_coe (C.testFormWeighted ω)).trans
    (C.pt_coe_ambOf (C.pt_isTest_continuous ω.val ω.property).aestronglyMeasurable)

variable {s : ℝ} (hs : C.region s 2)

local notation "d" => C.unweightedExteriorDerivative hs

theorem hilbertTestForm_graph (ω : testFormSubmodule (V := V)) :
    (C.hilbertTestForm ω,C.hilbertTestForm (testFormDerivative ω)) ∈ (d).graph := by
  apply (graphPartial_mem _ _).2
  apply (C.unweightedEdom_mem _ _).2
  change ((C.wLpToLp 0 2).symm ((C.wLpToLp 0 2) (C.testFormWeighted ω)),
    (C.wLpToLp 0 2).symm ((C.wLpToLp 0 2) (C.testFormWeighted (testFormDerivative ω)))) ∈ C.Edom 0 2
  let e := C.wLpToLp 0 2
  have h₁ := e.symm_apply_apply (C.testFormWeighted (s := 0) (p := 2) ω)
  have h₂ := e.symm_apply_apply (C.testFormWeighted (s := 0) (p := 2) (testFormDerivative ω))
  exact (congrArg₂ Prod.mk h₁ h₂).symm ▸ (C.testFormGraphEmb (s := 0) (p := 2) ω).property

def hilbertTestCodifferential (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  C.testFormConj (C.testCodifferential (C.testFormConj ω))

private theorem hilbertTestCodifferential_pair (ω ξ : testFormSubmodule (V := V)) :
    ⟪C.hilbertTestForm (C.hilbertTestCodifferential ω), C.hilbertTestForm ξ⟫_ℂ =
      ⟪C.hilbertTestForm ω,C.hilbertTestForm (testFormDerivative ξ)⟫_ℂ := by
  let η := C.testFormConj ω
  have h : C.testFormPairing (C.testCodifferential η) ξ = C.testFormPairing η (testFormDerivative ξ) :=
    (C.testCodifferential_mem η) ξ
  rw [C.testFormPairing_apply,C.testFormPairing_apply] at h
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, Lam.bil V (C.frmT (C.testCodifferential η).val x) (C.frmT ξ.val x) ∂C.vol := by
      apply integral_congr_ae
      filter_upwards [C.hilbertTestForm_coe (C.hilbertTestCodifferential ω),C.hilbertTestForm_coe ξ] with x hx hξ
      rw [hx,hξ,hilbertTestCodifferential,C.frmT_testFormConj,← Lam.bil_eq_inner]
    _ = ∫ x, Lam.bil V (C.frmT η.val x) (C.frmT (testFormDerivative ξ).val x) ∂C.vol := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [C.hilbertTestForm_coe ω,C.hilbertTestForm_coe (testFormDerivative ξ)] with x hx hξ
      rw [hx,hξ,C.frmT_testFormConj,Lam.bil_cj_left]

private theorem adjointGraph_of_dense_tests {X E S : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Dop : E →ₗ.[ℂ] E) (hd : Dense (Dop.domain : Set E)) (e : X ≃ₗᵢ[ℂ] E)
    (D : Submodule ℂ (X × X)) (hD : ∀ a b, (a,b) ∈ Dop.graph ↔ (e.symm a,e.symm b) ∈ D)
    (i : S → D) (hi : DenseRange i) (u v : E)
    (h : ∀ x, ⟪v,e (i x).val.1⟫_ℂ = ⟪u,e (i x).val.2⟫_ℂ) : (u,v) ∈ Dop†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff]
  intro a b hab
  have hpair : ∀ z : D, ⟪e z.val.2,u⟫_ℂ = ⟪e z.val.1,v⟫_ℂ := by
    refine isClosed_property (p := fun z : D => ⟪e z.val.2,u⟫_ℂ = ⟪e z.val.1,v⟫_ℂ) hi ?_ ?_
    · exact isClosed_eq ((e.continuous.comp (continuous_snd.comp continuous_subtype_val)).inner continuous_const)
        ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).inner continuous_const)
    · intro x
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (h x).symm
  have hh := hpair ⟨(e.symm a,e.symm b),(hD a b).mp hab⟩
  change ⟪e (e.symm b),u⟫_ℂ = ⟪e (e.symm a),v⟫_ℂ at hh
  rw [e.apply_symm_apply,e.apply_symm_apply] at hh
  exact sub_eq_zero.mpr hh

theorem hilbertTestCodifferential_graph (ω : testFormSubmodule (V := V)) :
    (C.hilbertTestForm ω,C.hilbertTestForm (C.hilbertTestCodifferential ω)) ∈ (d)†.graph := by
  have hD (a b : L2) : (a,b) ∈ (d).graph ↔ ((C.zeroWeightedEquiv).symm a,(C.zeroWeightedEquiv).symm b) ∈ C.Edom 0 2 :=
    (graphPartial_mem _ _).trans (C.unweightedEdom_mem a b)
  exact adjointGraph_of_dense_tests _ (C.unweightedExteriorDerivative_dense hs) C.zeroWeightedEquiv _ hD
    (C.testFormGraphEmb (s := 0) (p := 2)) C.testFormGraphEmb_dense _ _ (C.hilbertTestCodifferential_pair ω)

end Bost.Lafforgue.Chart
