module

public import Bost.Almost.DiracCliffordDefect
public import Bost.Almost.DiracCliffordMultiplierGraph
public import Bost.Almost.UntwistedDiracCovariance
public import Bost.Almost.DiracCliffordTransform

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Dirac

theorem compactSupport_norm_bound {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {P : X → E} (hP : Continuous P) (hS : HasCompactSupport P) : ∃ M ≥ 0, ∀ x, ‖P x‖ ≤ M := by
  obtain ⟨M,hM⟩ := hP.bounded_above_of_compact_support hS
  exact ⟨|M|,abs_nonneg _,fun x => (hM x).trans (le_abs_self _)⟩

theorem compactSupport_vanishing_norm {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
    {P : X → E} (hS : HasCompactSupport P) : ∀ ε > 0, ∃ R, ∀ x, R < ‖x‖ → ‖P x‖ ≤ ε := by
  intro ε hε
  obtain ⟨R,hR⟩ := hS.isCompact.isBounded.subset_closedBall (0 : X)
  refine ⟨R,fun x hx => ?_⟩
  have hz : P x = 0 := by
    by_contra hn
    exact hx.not_ge (mem_closedBall_zero_iff.mp (hR (subset_tsupport _ hn)))
  rw [hz,norm_zero]
  exact hε.le

theorem lp_eq_add_of_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} (a b c : Lp E 2 μ) (f g h : X → E)
    (ha : (a : X → E) =ᵐ[μ] f) (hb : (b : X → E) =ᵐ[μ] g) (hc : (c : X → E) =ᵐ[μ] h)
    (he : ∀ x, f x = g x + h x) : a = b+c := by
  apply Lp.ext
  filter_upwards [ha,hb,hc,Lp.coeFn_add b c] with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def GraphCore {I : Type*} (D : E →ₗ.[ℂ] E) (p : I → E × E) : Prop :=
  ∀ q ∈ D.graph, q ∈ closure (Set.range p)

omit [CompleteSpace E] in
theorem graph_map_mem_range_closure {I : Type*} (D : E →ₗ.[ℂ] E) (hD : D.IsClosed)
    (A B Z : E →L[ℂ] E) (p : I → E × E)
    (h : ∀ i, (A (p i).1,B (p i).2+Z (p i).1) ∈ D.graph)
    (q : E × E) (hq : q ∈ closure (Set.range p)) : (A q.1,B q.2+Z q.1) ∈ D.graph :=
  graph_map_mem_closure D hD A B Z (Set.range p) (fun _ ⟨i,hi⟩ => hi ▸ h i) q hq

omit [CompleteSpace E] in
theorem graph_map_domain_of_graph (D : E →ₗ.[ℂ] E) (A B Z : E →L[ℂ] E)
    (h : ∀ p ∈ D.graph, (A p.1,B p.2+Z p.1) ∈ D.graph) (x : E) (hx : x ∈ D.domain) :
    A x ∈ D.domain ∧ tot D (A x) = B (tot D x)+Z x := by
  have hg := h (x,tot D x) (graph_of_mem_domain hx)
  exact ⟨LinearPMap.mem_domain_of_mem_graph hg,tot_eq_of_graph hg⟩

theorem btr_gradedCompact_of_sign {D : E →ₗ.[ℂ] E} (hD : IsSelfAdjoint D)
    (G A B Z : E →L[ℂ] E) (hG : G*G=1)
    (hGd : ∀ x ∈ D.domain, G x ∈ D.domain ∧ tot D (G x) = -G (tot D x))
    (h : ∀ x ∈ D.domain, A x ∈ D.domain ∧ tot D (A x) = B (tot D x) + Z x)
    (hK : IsCompactOperator (Z*res hD)) (hB : B=A ∨ B= -A) :
    IsCompactOperator (btr hD*A-B*btr hD) := by
  rcases hB with rfl | rfl
  · apply btr_intertwine_compact hD hD (fun x hx => (h x hx).1) ?_ hK
    intro x hx
    rw [(h x hx).2,add_sub_cancel_left]
  · rw [neg_mul,sub_neg_eq_add]
    apply btr_gradedAnticommutator_compact hD G A Z hG hGd ?_ hK
    intro x hx
    refine ⟨(h x hx).1,?_⟩
    rw [(h x hx).2,_root_.neg_apply]
    abel

omit [CompleteSpace E] in
theorem compact_graded_add (F A₁ B₁ A₂ B₂ A B : E →L[ℂ] E)
    (hA : A₁+A₂=A) (hB : B₁+B₂=B)
    (h₁ : IsCompactOperator (F*A₁-B₁*F)) (h₂ : IsCompactOperator (F*A₂-B₂*F)) :
    IsCompactOperator (F*A-B*F) := by
  have he : (F*A₁-B₁*F)+(F*A₂-B₂*F)=F*A-B*F := by
    rw [← hA,← hB,mul_add,add_mul]
    abel
  have h := h₁.add h₂
  change IsCompactOperator (↑((F*A₁-B₁*F)+(F*A₂-B₂*F)) : E → E) at h
  rwa [he] at h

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
local notation "Γ" => cliffordSectionGrade (V := V)
local instance cliffordDGExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordDGInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordDGComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordDGNormedAdd : NormedAddCommGroup H := inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordDGComplex : NormedSpace ℂ H := inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordDGReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordDGL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordDGL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordDGEndRing : NormedRing (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedRing
local instance cliffordDGEndNormedAdd : NormedAddCommGroup (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordDGEndAdd : AddCommGroup (L2 →L[ℂ] L2) := ContinuousLinearMap.addCommGroup
local instance cliffordDGEndNeg : Neg (L2 →L[ℂ] L2) := ContinuousLinearMap.neg
local instance cliffordDGEndSub : Sub (L2 →L[ℂ] L2) := ContinuousLinearMap.sub
local instance cliffordDGEndPlus : Add (L2 →L[ℂ] L2) := ContinuousLinearMap.add
local instance cliffordDGEndMul : Mul (L2 →L[ℂ] L2) := ContinuousLinearMap.instMul
local instance cliffordDGOpNormedAdd : NormedAddCommGroup (H →L[ℂ] H) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordDGOpComplex : NormedSpace ℂ (H →L[ℂ] H) := ContinuousLinearMap.toNormedSpace
local instance cliffordDGOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordDGFibre : CStarAlgebra CF := cliffordFibreCStar V
local instance cliffordDGFibreNonUnital : NonUnitalCStarAlgebra CF :=
  @CStarAlgebra.toNonUnitalCStarAlgebra CF (cliffordFibreCStar V)
local instance cliffordDGFibreRing : NonUnitalNormedRing CF := cliffordDGFibreNonUnital.toNonUnitalNormedRing
local instance cliffordDGFibreAdd : NormedAddCommGroup CF := @NonUnitalNormedRing.toNormedAddCommGroup CF cliffordDGFibreRing
local instance cliffordDGFibreComplex : NormedSpace ℂ CF := cliffordDGFibreNonUnital.toNormedSpace
local instance cliffordDGFibreReal : NormedSpace ℝ CF := cliffordFibreRealNormedSpace V
local instance cliffordDGSection : NonUnitalCStarAlgebra CS := inferInstance
local instance cliffordDGSectionRing : NonUnitalNormedRing CS := cliffordDGSection.toNonUnitalNormedRing
local instance cliffordDGSectionNormedAdd : NormedAddCommGroup CS := @NonUnitalNormedRing.toNormedAddCommGroup CS cliffordDGSectionRing
local instance cliffordDGSectionComplex : NormedSpace ℂ CS := cliffordDGSection.toNormedSpace
local instance cliffordDGSectionAdd : AddCommGroup CS := cliffordDGSectionNormedAdd.toAddCommGroup
local instance cliffordDGSectionPlus : Add CS := cliffordDGSectionAdd.toAddCommMonoid.toAddMonoid.toAddZeroClass.toAdd
local instance cliffordDGSectionNeg : Neg CS := cliffordDGSectionAdd.toAddGroup.toSubNegMonoid.toNeg

def cliffordDiracField (f : CS) : V → H →L[ℂ] H :=
  C.localDiracDefect (fun x => (f x).val) (fun x => ((Γ f) x).val)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordDiracField_continuous (f : CS) (hf : CliffordSmoothSection f) : Continuous (C.cliffordDiracField f) :=
  C.localDiracDefect_continuous _ _ (cliffordSectionValue_smooth f hf) (continuous_subtype_val.comp (Γ f).continuous)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cliffordDiracField_compact (f : CS) (hf : CliffordSmoothSection f) : HasCompactSupport (C.cliffordDiracField f) :=
  C.localDiracDefect_compactSupport _ _ (cliffordSectionValue_compactSupport f hf)
    (cliffordSectionValue_compactSupport (Γ f) (cliffordSectionGrade_smooth hf))

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem cliffordDiracField_bound (f : CS) (hf : CliffordSmoothSection f) : ∃ M ≥ 0, ∀ x, ‖C.cliffordDiracField f x‖ ≤ M :=
  @compactSupport_norm_bound V (H →L[ℂ] H) _ cliffordDGOpNormedAdd (C.cliffordDiracField f)
    (C.cliffordDiracField_continuous f hf) (C.cliffordDiracField_compact f hf)

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem cliffordDiracField_far (f : CS) (hf : CliffordSmoothSection f) :
    ∀ ε > 0, ∃ R, ∀ x, R < ‖x‖ → ‖C.cliffordDiracField f x‖ ≤ ε :=
  @compactSupport_vanishing_norm V (H →L[ℂ] H) _ cliffordDGOpNormedAdd (C.cliffordDiracField f)
    (C.cliffordDiracField_compact f hf)

def cliffordDiracBounded (f : CS) (hf : CliffordSmoothSection f) : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 (C.cliffordDiracField f) (C.cliffordDiracField_continuous f hf)
    (C.cliffordDiracField_bound f hf).choose_spec.1 (C.cliffordDiracField_bound f hf).choose_spec.2

theorem cliffordDiracBounded_coe (f : CS) (hf : CliffordSmoothSection f) (u : L2) :
    (C.cliffordDiracBounded f hf u : V → H) =ᵐ[C.vol] fun x => C.cliffordDiracField f x (u x) :=
  C.hilbertPointField_coe _ _ _ _ _ _

variable {s : ℝ} (hs : C.region s 2)

local notation "D0" => C.unweightedDirac hs
local notation "hD0" => C.unweightedDirac_selfAdjoint hs

set_option backward.isDefEq.respectTransparency false in
theorem cliffordDiracBounded_compact_res (f : CS) (hf : CliffordSmoothSection f) :
    IsCompactOperator (↑(C.cliffordDiracBounded f hf * res hD0) : L2 → L2) := by
  have h := C.hilbertPointField_unweightedGraphBounded_compact hs 0 (C.cliffordDiracField f)
    (C.cliffordDiracField_continuous f hf) (C.cliffordDiracField_bound f hf).choose_spec.1
    (C.cliffordDiracField_bound f hf).choose_spec.2 (C.cliffordDiracField_far f hf)
    (res hD0) 1 (res_mem hD0) (fun x => (one_mul ‖x‖).symm ▸ resFun_T_norm_le hD0 x)
  exact h

local notation "Test" => testFormSubmodule (V := V)
local notation "u" => C.hilbertTestForm
local notation "v" => (fun ω : Test => u (testFormDerivative ω) + u (C.hilbertTestCodifferential ω))
local notation "ρ" => C.cliffordMultiply

theorem diracTestValue_coe (ω : Test) :
    (v ω : V → H) =ᵐ[C.vol] fun x => C.frmT ω.val.d x + C.frmT (C.hilbertTestCodifferential ω).val x := by
  filter_upwards [C.hilbertTestForm_coe (testFormDerivative ω),C.hilbertTestForm_coe (C.hilbertTestCodifferential ω),
    Lp.coeFn_add (u (testFormDerivative ω)) (u (C.hilbertTestCodifferential ω))] with x h₁ h₂ h₃
  rw [h₃,Pi.add_apply,h₁,h₂]
  rfl

theorem cliffordDiracBounded_test_eq (f : CS) (hf : CliffordSmoothSection f) (ω : Test) :
    v (C.testCliffordMul f hf ω) = ρ (Γ f) (v ω) + C.cliffordDiracBounded f hf (u ω) := by
  let ξ := C.testCliffordMul f hf ω
  let Z := C.cliffordDiracBounded f hf
  let y (η : Test) (x : V) := C.frmT η.val.d x + C.frmT (C.hilbertTestCodifferential η).val x
  have hb : (ρ (Γ f) (v ω) : V → H) =ᵐ[C.vol] fun x => ((Γ f) x).val (y ω x) := by
    refine (C.cliffordMultiply_coe (Γ f) (v ω)).trans ?_
    filter_upwards [C.diracTestValue_coe ω] with x hx
    exact congrArg ((Γ f) x).val hx
  have hc : (Z (u ω) : V → H) =ᵐ[C.vol] fun x => C.cliffordDiracField f x (C.frmT ω.val x) := by
    refine (C.cliffordDiracBounded_coe f hf (u ω)).trans ?_
    filter_upwards [C.hilbertTestForm_coe ω] with x hx
    exact congrArg (C.cliffordDiracField f x) hx
  refine lp_eq_add_of_ae (v ξ) (ρ (Γ f) (v ω)) (Z (u ω)) (y ξ) _ _ (C.diracTestValue_coe ξ) hb hc ?_
  intro x
  have hA := (cliffordSectionValue_smooth f hf).differentiable (by simp) x
  have hMul : C.frmT ξ.val = fun y => (f y).val (C.frmT ω.val y) := funext (C.frmT_testCliffordMul f hf ω)
  have he := C.localDiracDefect_formula ω ξ (fun y => (f y).val) (fun y => ((Γ f) y).val) x hA hMul
    (fun i => by
      change (C.localDiracPrincipal i x) * (f x).val = (cliffordGrade V (f x)).val * C.localDiracPrincipal i x
      exact C.framedPrincipal_graded i x (f x))
  change _ - _ = C.cliffordDiracField f x (C.frmT ω.val x) at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

include hs in
theorem cliffordDiracBounded_test_graph (f : CS) (hf : CliffordSmoothSection f) (ω : Test) :
    (ρ f (u ω),ρ (Γ f) (v ω) + C.cliffordDiracBounded f hf (u ω)) ∈ (D0).graph := by
  have h₁ := C.cliffordMultiply_hilbertTestForm f hf ω
  have h₂ := C.cliffordDiracBounded_test_eq f hf ω
  have he := congrArg₂ Prod.mk h₁ h₂.symm
  exact he.symm ▸ C.testDiracGraph hs (C.testCliffordMul f hf ω)

def unweightedTestGraphCore : Prop :=
  GraphCore D0 (fun ω : Test => ((u ω,v ω) : L2 × L2))

theorem cliffordDiracBounded_graph (hCore : C.unweightedTestGraphCore hs) (f : CS) (hf : CliffordSmoothSection f) (p : L2 × L2) (hp : p ∈ (D0).graph) :
    (ρ f p.1,ρ (Γ f) p.2 + C.cliffordDiracBounded f hf p.1) ∈ (D0).graph :=
  graph_map_mem_range_closure D0 (hD0).isClosed (ρ f) (ρ (Γ f)) (C.cliffordDiracBounded f hf)
    (fun ω : Test => (u ω,v ω)) (C.cliffordDiracBounded_test_graph hs f hf) p (hCore p hp)

theorem cliffordDiracBounded_domain (hCore : C.unweightedTestGraphCore hs) (f : CS) (hf : CliffordSmoothSection f) (x : L2) (hx : x ∈ (D0).domain) :
    ρ f x ∈ (D0).domain ∧ tot D0 (ρ f x) = ρ (Γ f) (tot D0 x) + C.cliffordDiracBounded f hf x :=
  graph_map_domain_of_graph D0 (ρ f) (ρ (Γ f)) (C.cliffordDiracBounded f hf)
    (C.cliffordDiracBounded_graph hs hCore f hf) x hx

end Bost.Lafforgue.Chart
