module

public import Bost.Almost.CliffordRepresentation
public import Bost.Almost.CliffordRadial
public import Bost.Almost.DiracCliffordTestGraph

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap MeasureTheory Set Topology
open scoped ENNReal ZeroAtInfty

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "CS" => C₀(V,CliffordFibre V)

local instance cliffordProductDensityExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordDensityFibre : CStarAlgebra (CliffordFibre V) := cliffordFibreCStar V
local instance cliffordDensityFibreNonUnital : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)
local instance cliffordDensityFibreReal : NormedSpace ℝ (CliffordFibre V) := cliffordFibreRealNormedSpace V
local instance cliffordDensityFibreNormedAdd : NormedAddCommGroup (CliffordFibre V) :=
  cliffordDensityFibreNonUnital.toNonUnitalNormedRing.toNormedAddCommGroup
local instance cliffordDensitySections : NonUnitalCStarAlgebra CS := inferInstance

def scalarLineMap {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (z : D) : ℝ →L[ℝ] D :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight z).mkContinuous ‖z‖ (fun r => by
    change ‖r • z‖ ≤ ‖z‖*‖r‖
    rw [norm_smul,mul_comm])

def cliffordScalarCutoff (R : ℝ) (hR : 0 < R) : CS :=
  radialSectionMap (scalarLineMap (1 : CliffordFibre V))
    ⟨⟨GraphCutoff.cut R,(GraphCutoff.contDiff_cut R).continuous⟩,
      (GraphCutoff.hasCompactSupport_cut hR.ne').is_zero_at_infty⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordScalarCutoff_apply (R : ℝ) (hR : 0 < R) (x : V) :
    (cliffordScalarCutoff (V:=V) R hR x).val = GraphCutoff.cut R x • (1 : H →L[ℂ] H) := rfl

theorem cliffordHilbertTestForm_dense : DenseRange (C.hilbertTestForm) := by
  let e := C.zeroWeightedEquiv
  have h := C.dense_test (s:=0) (p:=2) ENNReal.ofNat_ne_top
  have h' : Dense (e '' {f : C.wLp 0 2 | ∃ ω : TForm V, ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω)}) :=
    e.surjective.denseRange.dense_image e.continuous h
  apply h'.mono
  rintro x ⟨f,⟨ω,hω,hf⟩,rfl⟩
  refine ⟨⟨ω,hω⟩,?_⟩
  change e (C.testFormWeighted ⟨ω,hω⟩)=e f
  congr 1
  apply Subtype.ext
  exact hf.symm

theorem cliffordMultiply_fixes_testForm (ω : testFormSubmodule (V:=V)) :
    ∃ f : CS, C.cliffordMultiply f (C.hilbertTestForm ω)=C.hilbertTestForm ω := by
  obtain ⟨R,hR⟩ := (C.pt_isTest_hasCompactSupport ω.val ω.property).isBounded.subset_closedBall (0:V)
  let S := max R 1
  have hS : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  let f : CS := cliffordScalarCutoff (V:=V) S hS
  refine ⟨f,?_⟩
  apply Lp.ext
  filter_upwards [C.cliffordMultiply_coe f (C.hilbertTestForm ω),C.hilbertTestForm_coe ω] with x hx hu
  rw [hx,hu,cliffordScalarCutoff_apply]
  change (GraphCutoff.cut S x:ℝ) • C.frmT ω.val x=C.frmT ω.val x
  by_cases hx' : x ∈ Function.support (C.frmT ω.val)
  · have hxR := hR (subset_tsupport _ hx')
    rw [Metric.mem_closedBall,dist_zero_right] at hxR
    rw [GraphCutoff.cut_eq_one hS (hxR.trans (le_max_left _ _)),one_smul]
  · rw [Function.notMem_support.mp hx',smul_zero]

theorem cliffordRepresentation_dense : Dense (Submodule.span ℂ
    (range fun p : CS × L2 => C.cliffordMultiply p.1 p.2) : Set L2) := by
  apply (C.cliffordHilbertTestForm_dense).mono
  rintro _ ⟨ω,rfl⟩
  obtain ⟨f,hf⟩ := C.cliffordMultiply_fixes_testForm ω
  exact Submodule.subset_span ⟨(f,C.hilbertTestForm ω),hf⟩

end Bost.Lafforgue.Chart
