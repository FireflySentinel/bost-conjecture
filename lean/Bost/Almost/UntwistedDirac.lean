module

public import Bost.Almost.DeRhamVanishingMultiplier
public import Bost.Almost.TwistFormula

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d e : E →ₗ.[ℂ] E} (B : E →L[ℂ] E)
    (hd : Dense (d.domain : Set E)) (he : Dense (e.domain : Set E))
    (h : ∀ x y : E, (x,y) ∈ e.graph ↔ (x,y-B x) ∈ d.graph)

include hd he h in
theorem adjointGraph_bounded_perturbation {x y : E} (hx : (x,y) ∈ d†.graph) :
    (x,y+star B x) ∈ e†.graph := by
  rw [adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff] at hx
  rw [adjoint_graph_eq_graph_adjoint he,Submodule.mem_adjoint_iff]
  intro a b hab
  have hh := hx a (b-B a) ((h a b).mp hab)
  change ⟪b-B a,x⟫_ℂ-⟪a,y⟫_ℂ = 0 at hh
  change ⟪b,x⟫_ℂ-⟪a,y+star B x⟫_ℂ = 0
  rw [inner_sub_left] at hh
  rw [inner_add_right,star_eq_adjoint,adjoint_inner_right]
  linear_combination hh

include hd he h in
theorem dirac_bounded_perturbation {x : E} (hx : x ∈ (d+d†).domain) :
    x ∈ (e+e†).domain ∧ tot (e+e†) x=tot (d+d†) x+B x+star B x := by
  have h₀ : (x,tot d x+B x) ∈ e.graph := (h _ _).mpr (by rw [add_sub_cancel_right]; exact graph_of_mem_domain hx.1)
  have h₁ : (x,tot (d†) x+star B x) ∈ e†.graph := adjointGraph_bounded_perturbation B hd he h (graph_of_mem_domain hx.2)
  have hm : x ∈ (e+e†).domain := ⟨LinearPMap.mem_domain_of_mem_graph h₀,LinearPMap.mem_domain_of_mem_graph h₁⟩
  refine ⟨hm,?_⟩
  rw [tot_add_adjoint hm,tot_eq_of_graph h₀,tot_eq_of_graph h₁,tot_add_adjoint hx]
  abel

private theorem boundedDiracGraphPerturbation_norm (d e : E →ₗ.[ℂ] E) (A S : E →L[ℂ] E) (c : ℝ)
    (h : ∀ x : E, tot e (S x)=tot d (S x)+A (S x)+star A (S x))
    (hBound : ∀ x, ‖tot d (S x)‖ ≤ c*‖x‖) (x : E) :
    ‖tot e (S x)‖ ≤ (c+‖A‖*‖S‖+‖star A‖*‖S‖)*‖x‖ := by
  rw [h x,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hBound x)
    (((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg A))).trans_eq (mul_assoc _ _ _).symm)))
    ((((star A).le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm))

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance untwistedDiracExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance untwistedDiracInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance untwistedDiracComplete : CompleteSpace L2 := Lp.instCompleteSpace

abbrev unweightedDirac : L2 →ₗ.[ℂ] L2 := Dirac.addAdjoint (E := L2) (C.unweightedExteriorDerivative hs)

theorem unweightedDirac_selfAdjoint : @IsSelfAdjoint (L2 →ₗ.[ℂ] L2)
    (LinearPMap.instStar (𝕜 := ℂ) (E := L2)) (C.unweightedDirac hs) :=
  @Dirac.addAdjoint_selfAdjoint L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedExteriorDerivative hs) (C.unweightedExteriorDerivative_closed hs)
    (C.unweightedExteriorDerivative_dense hs) (C.unweightedExteriorDerivative_square hs)

def unweightedDiracPerturbation : L2 →L[ℂ] L2 := (s:ℂ) • C.hilbertRadialWedge

theorem twistedExteriorDerivative_graph_iff (x y : L2) :
    (x,y) ∈ (C.twistedExteriorDerivative hs).graph ↔
      (x,y-C.unweightedDiracPerturbation (s:=s) x) ∈ (C.unweightedExteriorDerivative hs).graph := by
  change (x,y) ∈ (graphPartial (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)).graph ↔
    (x,y-C.unweightedDiracPerturbation (s:=s) x) ∈ (graphPartial C.unweightedEdom (C.unweightedEdom_vertical_zero hs)).graph
  rw [graphPartial_mem,graphPartial_mem]
  exact C.twistedEdom_iff_unweighted x y

theorem unweightedDirac_to_twisted (x : L2) (hx : x ∈ (C.unweightedDirac hs).domain) :
    x ∈ (C.twistedDirac hs).domain ∧ Dirac.tot (C.twistedDirac hs) x = Dirac.tot (C.unweightedDirac hs) x+
      C.unweightedDiracPerturbation (s:=s) x+star (C.unweightedDiracPerturbation (s:=s)) x :=
  @Dirac.dirac_bounded_perturbation L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedExteriorDerivative hs) (C.twistedExteriorDerivative hs) (C.unweightedDiracPerturbation (s:=s))
    (C.unweightedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_dense hs)
    (C.twistedExteriorDerivative_graph_iff hs) x hx

theorem hilbertPointField_unweightedGraphBounded_compact (t : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε > 0, ∃ R, ∀ x, R < ‖x‖ → ‖P x‖ ≤ ε)
    (S : L2 →L[ℂ] L2) (c : ℝ) (hS : ∀ x, S x ∈ (C.unweightedDirac hs).domain)
    (hBound : ∀ x, ‖Dirac.tot (C.unweightedDirac hs) (S x)‖ ≤ c*‖x‖) :
    IsCompactOperator (↑(C.hilbertPointField t P hP hB hPb*S) : L2 → L2) := by
  let A : L2 →L[ℂ] L2 := C.unweightedDiracPerturbation (s:=s)
  let d := C.unweightedDirac hs
  let e := C.twistedDirac hs
  have hSe (x : L2) : S x ∈ e.domain := (C.unweightedDirac_to_twisted hs (S x) (hS x)).1
  have hEq (x : L2) : Dirac.tot e (S x)=Dirac.tot d (S x)+A (S x)+star A (S x) :=
    (C.unweightedDirac_to_twisted hs (S x) (hS x)).2
  have hB' := @Dirac.boundedDiracGraphPerturbation_norm L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) d e A S c hEq hBound
  exact C.hilbertPointField_graphBounded_compact hs t P hP hB hPb hfar S _ hSe hB'

end Bost.Lafforgue.Chart
