module

public import Bost.Almost.GraphShiftEquiv

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d e : E →ₗ.[ℂ] E} (B : E →L[ℂ] E)
    (hd : Dense (d.domain : Set E)) (he : Dense (e.domain : Set E))
    (h : ∀ x y : E, (x,y) ∈ e.graph ↔ (x,y-B x) ∈ d.graph)

include hd he h in
theorem adjointGraph_bounded_perturbation_iff (x y : E) : (x,y) ∈ e†.graph ↔ (x,y-star B x) ∈ d†.graph := by
  constructor
  · intro hx
    have hinv (x y : E) : (x,y) ∈ d.graph ↔ (x,y-(-B) x) ∈ e.graph := by
      rw [h,_root_.neg_apply,sub_neg_eq_add,add_sub_cancel_right]
    have hr := adjointGraph_bounded_perturbation (-B) he hd hinv hx
    rwa [star_neg,_root_.neg_apply,← sub_eq_add_neg] at hr
  · intro hx
    have hr := adjointGraph_bounded_perturbation B hd he h hx
    rwa [sub_add_cancel] at hr

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance graphShiftAdjointExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance graphShiftAdjointInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance graphShiftAdjointComplete : CompleteSpace L2 := Lp.instCompleteSpace

def unweightedExteriorAdjoint : L2 →ₗ.[ℂ] L2 :=
  @LinearPMap.adjoint ℂ L2 L2 _ _ _ _ _ (C.unweightedExteriorDerivative hs) _

def twistedExteriorAdjoint : L2 →ₗ.[ℂ] L2 :=
  @LinearPMap.adjoint ℂ L2 L2 _ _ _ _ _ (C.twistedExteriorDerivative hs) _

theorem twistedExteriorAdjoint_graph_iff (x y : L2) :
    (x,y) ∈ (C.twistedExteriorAdjoint hs).graph ↔ (x,y-star (C.unweightedDiracPerturbation (s:=s)) x) ∈ (C.unweightedExteriorAdjoint hs).graph :=
  by
    unfold twistedExteriorAdjoint unweightedExteriorAdjoint
    exact @Dirac.adjointGraph_bounded_perturbation_iff L2 (inferInstanceAs (NormedAddCommGroup L2)) (graphShiftAdjointInner C) (graphShiftAdjointComplete C) (C.unweightedExteriorDerivative hs) (C.twistedExteriorDerivative hs)
      (C.unweightedDiracPerturbation (s:=s)) (C.unweightedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_graph_iff hs) x y

def unweightedToTwistedAdjointGraph : (C.unweightedExteriorAdjoint hs).graph ≃L[ℂ] (C.twistedExteriorAdjoint hs).graph :=
  @Dirac.graphShiftEquiv L2 (inferInstanceAs (NormedAddCommGroup L2)) (inferInstanceAs (NormedSpace ℂ L2)) (C.unweightedExteriorAdjoint hs) (C.twistedExteriorAdjoint hs)
    (star (C.unweightedDiracPerturbation (s:=s))) (C.twistedExteriorAdjoint_graph_iff hs)

@[simp] theorem unweightedToTwistedAdjointGraph_apply (x : (C.unweightedExteriorAdjoint hs).graph) :
    (C.unweightedToTwistedAdjointGraph hs x).val=(x.val.1,x.val.2+star (C.unweightedDiracPerturbation (s:=s)) x.val.1) := rfl

end Bost.Lafforgue.Chart
