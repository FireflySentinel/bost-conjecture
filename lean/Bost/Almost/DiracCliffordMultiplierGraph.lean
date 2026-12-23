module

public import Bost.Almost.DiracCliffordSmoothDensity
public import Bost.Almost.DiracCliffordTestGraph

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Dirac

section GraphClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem graph_map_mem_closure (D : E →ₗ.[ℂ] E) (hD : D.IsClosed)
    (A B Z : E →L[ℂ] E) (S : Set (E × E))
    (h : ∀ p ∈ S, (A p.1,B p.2+Z p.1) ∈ D.graph)
    (p : E × E) (hp : p ∈ closure S) : (A p.1,B p.2+Z p.1) ∈ D.graph := by
  have hc : Continuous (fun z : E × E => (A z.1,B z.2+Z z.1)) :=
    (A.continuous.comp continuous_fst).prodMk
      ((B.continuous.comp continuous_snd).add (Z.continuous.comp continuous_fst))
  change IsClosed (D.graph : Set (E × E)) at hD
  exact closure_minimal h (hD.preimage hc) hp

end GraphClosure

section AddAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem addAdjoint_mem_graph {d : E →ₗ.[ℂ] E} {x y z : E}
    (h₁ : (x,y) ∈ d.graph) (h₂ : (x,z) ∈ d†.graph) :
    (x,y+z) ∈ (addAdjoint d).graph := by
  have hx : x ∈ (d+d†).domain := ⟨LinearPMap.mem_domain_of_mem_graph h₁,LinearPMap.mem_domain_of_mem_graph h₂⟩
  have hg := graph_of_mem_domain hx
  rw [tot_add_adjoint hx,tot_eq_of_graph h₁,tot_eq_of_graph h₂] at hg
  exact hg

end AddAdjoint

theorem complex_restrictScalars_tower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    IsScalarTower ℝ ℂ E :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem smooth_complexLinear_comp {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
    (i : A →L[ℂ] B) {f : X → A} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => i (f x)) :=
  (i.restrictScalars ℝ).contDiff.comp hf

theorem smooth_complexField_apply {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {A : X → H →L[ℂ] H} {u : X → H} (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => A x (u x)) :=
  (((restrictScalarsIsometry ℂ H H ℝ ℝ).toContinuousLinearMap).contDiff.comp hA).clm_apply hu

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local instance cliffordMultiplierExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordMultiplierInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordMultiplierComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordMultiplierComplex : NormedSpace ℂ H := inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordMultiplierReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordMultiplierOpComplex : NormedSpace ℂ (H →L[ℂ] H) := ContinuousLinearMap.toNormedSpace
local instance cliffordMultiplierOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordMultiplierFibre : CStarAlgebra CF := cliffordFibreCStar V
local instance cliffordMultiplierFibreNonUnital : NonUnitalCStarAlgebra CF :=
  @CStarAlgebra.toNonUnitalCStarAlgebra CF (cliffordFibreCStar V)
local instance cliffordMultiplierFibreRing : NonUnitalNormedRing CF := cliffordMultiplierFibreNonUnital.toNonUnitalNormedRing
local instance cliffordMultiplierFibreAdd : NormedAddCommGroup CF :=
  @NonUnitalNormedRing.toNormedAddCommGroup CF cliffordMultiplierFibreRing
local instance cliffordMultiplierFibreComplex : NormedSpace ℂ CF := cliffordMultiplierFibreNonUnital.toNormedSpace
local instance cliffordMultiplierFibreReal : NormedSpace ℝ CF := cliffordFibreRealNormedSpace V
local instance cliffordMultiplierFibreTower : IsScalarTower ℝ ℂ CF :=
  complex_restrictScalars_tower (E := CF)
local instance cliffordMultiplierHTower : IsScalarTower ℝ ℂ H :=
  complex_restrictScalars_tower (E := H)
local instance cliffordMultiplierOpTower : IsScalarTower ℝ ℂ (H →L[ℂ] H) :=
  complex_restrictScalars_tower (E := H →L[ℂ] H)

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordSectionValue_smooth (f : CS) (hf : CliffordSmoothSection f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (f x).val) := by
  let i : CF →L[ℂ] (H →L[ℂ] H) := (ClAlg V).toSubalgebra.toSubmodule.subtypeL
  exact smooth_complexLinear_comp i hf.1

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordSectionValue_compactSupport (f : CS) (hf : CliffordSmoothSection f) :
    HasCompactSupport (fun x => (f x).val) :=
  hf.2.mono fun _ hx hz => hx (congrArg Subtype.val hz)

def testPointFieldMul (P : V → H →L[ℂ] H) (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    (ω : testFormSubmodule (V := V)) : testFormSubmodule (V := V) :=
  ⟨C.unfrm (fun x => P x (C.frmT ω.val x)), C.dense_isTest_unfrm
    (smooth_complexField_apply hP (C.contDiff_frmT fun k => (ω.property k).1))
    ((C.pt_isTest_hasCompactSupport ω.val ω.property).mono fun x hx hz => hx (by
      change P x (C.frmT ω.val x) = 0
      rw [hz,_root_.map_zero]))⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_testPointFieldMul (P : V → H →L[ℂ] H)
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) (ω : testFormSubmodule (V := V)) (x : V) :
    C.frmT (C.testPointFieldMul P hP ω).val x = P x (C.frmT ω.val x) :=
  congrFun (C.frmT_unfrm (fun y => P y (C.frmT ω.val y))) x

def testCliffordMul (f : CS) (hf : CliffordSmoothSection f) (ω : testFormSubmodule (V := V)) :
    testFormSubmodule (V := V) :=
  C.testPointFieldMul (fun x => (f x).val) (cliffordSectionValue_smooth f hf) ω

omit [MeasurableSpace V] [BorelSpace V] in
theorem frmT_testCliffordMul (f : CS) (hf : CliffordSmoothSection f)
    (ω : testFormSubmodule (V := V)) (x : V) :
    C.frmT (C.testCliffordMul f hf ω).val x = (f x).val (C.frmT ω.val x) :=
  congrFun (C.frmT_unfrm (fun y => (f y).val (C.frmT ω.val y))) x

theorem hilbertPointField_testForm_coe (t : ℝ) (P : V → H →L[ℂ] H) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (ω : testFormSubmodule (V := V)) :
    (C.hilbertPointField t P hP hB hPb (C.hilbertTestForm ω) : V → H) =ᵐ[C.vol]
      fun x => P x (C.frmT ω.val x) := by
  refine (C.hilbertPointField_coe t P hP hB hPb (C.hilbertTestForm ω)).trans ?_
  filter_upwards [C.hilbertTestForm_coe ω] with x hx
  rw [hx]

theorem eq_hilbertTestForm_of_ae (u : L2) (ω : testFormSubmodule (V := V))
    (hu : (u : V → H) =ᵐ[C.vol] C.frmT ω.val) : u = C.hilbertTestForm ω :=
  Lp.ext (hu.trans (C.hilbertTestForm_coe ω).symm)

theorem hilbertPointField_hilbertTestForm (t : ℝ) (P : V → H →L[ℂ] H)
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (ω : testFormSubmodule (V := V)) :
    C.hilbertPointField t P hP.continuous hB hPb (C.hilbertTestForm ω) =
      C.hilbertTestForm (C.testPointFieldMul P hP ω) := by
  apply C.eq_hilbertTestForm_of_ae
  filter_upwards [C.hilbertPointField_testForm_coe t P hP.continuous hB hPb ω] with x hx
  exact hx.trans (C.frmT_testPointFieldMul P hP ω x).symm

theorem cliffordMultiply_hilbertTestForm (f : CS) (hf : CliffordSmoothSection f)
    (ω : testFormSubmodule (V := V)) :
    C.cliffordMultiply f (C.hilbertTestForm ω) = C.hilbertTestForm (C.testCliffordMul f hf ω) := by
  apply C.eq_hilbertTestForm_of_ae
  filter_upwards [C.cliffordMultiply_coe f (C.hilbertTestForm ω),C.hilbertTestForm_coe ω] with x h₁ h₂
  rw [h₁,h₂,C.frmT_testCliffordMul]

variable {s : ℝ} (hs : C.region s 2)

theorem testDiracGraph (ω : testFormSubmodule (V := V)) :
    (C.hilbertTestForm ω,C.hilbertTestForm (testFormDerivative ω)+
      C.hilbertTestForm (C.hilbertTestCodifferential ω)) ∈ (C.unweightedDirac hs).graph :=
  addAdjoint_mem_graph (C.hilbertTestForm_graph hs ω) (C.hilbertTestCodifferential_graph hs ω)

end Bost.Lafforgue.Chart
