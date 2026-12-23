module

public import Bost.Almost.UntwistedDirac
public import Bost.Almost.HodgeGraphDifferential

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d e : E →ₗ.[ℂ] E} (B : E →L[ℂ] E)
    (h : ∀ x y : E, (x,y) ∈ e.graph ↔ (x,y-B x) ∈ d.graph)

def graphShiftForward : d.graph →L[ℂ] e.graph := by
  let f := (fst ℂ E E).prod (snd ℂ E E+B.comp (fst ℂ E E))
  exact (f.comp d.graph.subtypeL).codRestrict e.graph (fun x => (h _ _).mpr (by
    change (x.val.1,x.val.2+B x.val.1-B x.val.1) ∈ d.graph
    rw [add_sub_cancel_right]
    exact x.property))

def graphShiftBackward : e.graph →L[ℂ] d.graph := by
  let f := (fst ℂ E E).prod (snd ℂ E E-B.comp (fst ℂ E E))
  exact (f.comp e.graph.subtypeL).codRestrict d.graph (fun x => (h _ _).mp x.property)

def graphShiftEquiv : d.graph ≃L[ℂ] e.graph :=
  ContinuousLinearEquiv.equivOfInverse (graphShiftForward B h) (graphShiftBackward B h)
    (fun x => Subtype.ext (Prod.ext rfl (add_sub_cancel_right x.val.2 (B x.val.1))))
    (fun x => Subtype.ext (Prod.ext rfl (sub_add_cancel x.val.2 (B x.val.1))))

@[simp] theorem graphShiftEquiv_apply (x : d.graph) : (graphShiftEquiv B h x).val=(x.val.1,x.val.2+B x.val.1) := rfl

@[simp] theorem graphShiftEquiv_symm_apply (x : e.graph) : ((graphShiftEquiv B h).symm x).val=(x.val.1,x.val.2-B x.val.1) := rfl

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance graphShiftExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

def unweightedToTwistedGraph : (C.unweightedExteriorDerivative hs).graph ≃L[ℂ] (C.twistedExteriorDerivative hs).graph :=
  @Dirac.graphShiftEquiv L2 (inferInstanceAs (NormedAddCommGroup L2)) (inferInstanceAs (NormedSpace ℂ L2))
    (C.unweightedExteriorDerivative hs) (C.twistedExteriorDerivative hs)
    (C.unweightedDiracPerturbation (s:=s)) (C.twistedExteriorDerivative_graph_iff hs)

@[simp] theorem unweightedToTwistedGraph_apply (x : (C.unweightedExteriorDerivative hs).graph) :
    (C.unweightedToTwistedGraph hs x).val=(x.val.1,x.val.2+C.unweightedDiracPerturbation (s:=s) x.val.1) := rfl

def graphIsoOfMembership {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (D : Submodule ℂ (X × X)) (E : Submodule ℂ (Y × Y))
    (e : X ≃L[ℂ] Y) (h : ∀ x y, (e x,e y) ∈ E ↔ (x,y) ∈ D) : D ≃L[ℂ] E := by
  let f := (e.toContinuousLinearMap.comp (fst ℂ X X)).prod (e.toContinuousLinearMap.comp (snd ℂ X X))
  let g := (e.symm.toContinuousLinearMap.comp (fst ℂ Y Y)).prod (e.symm.toContinuousLinearMap.comp (snd ℂ Y Y))
  have hf (x : D) : f x.val ∈ E := (h _ _).mpr x.property
  have hg (x : E) : g x.val ∈ D := by
    apply (h (e.symm x.val.1) (e.symm x.val.2)).mp
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact x.property
  exact ContinuousLinearEquiv.equivOfInverse ((f.comp D.subtypeL).codRestrict _ hf)
    ((g.comp E.subtypeL).codRestrict _ hg)
    (fun x => Subtype.ext (Prod.ext (e.symm_apply_apply x.val.1) (e.symm_apply_apply x.val.2)))
    (fun x => Subtype.ext (Prod.ext (e.apply_symm_apply x.val.1) (e.apply_symm_apply x.val.2)))

theorem rightGraphToUnweighted_mem (x y : C.wLp 0 2) :
    (C.wLpToLp 0 2 x,C.wLpToLp 0 2 y) ∈ (C.unweightedExteriorDerivative hs).graph ↔ (x,y) ∈ C.Edom 0 2 := by
  let e := C.wLpToLp 0 2
  change (e x,e y) ∈ (graphPartial C.unweightedEdom (C.unweightedEdom_vertical_zero hs)).graph ↔ _
  rw [graphPartial_mem,C.unweightedEdom_mem]
  change (e.symm (e x),e.symm (e y)) ∈ _ ↔ _
  exact Iff.of_eq (congrArg (· ∈ C.Edom 0 2) (Prod.ext (e.symm_apply_apply x) (e.symm_apply_apply y)))

def rightGraphToUnweighted : C.Edom 0 2 ≃L[ℂ] (C.unweightedExteriorDerivative hs).graph :=
  @graphIsoOfMembership (C.wLp 0 2) L2 _ _ _ _ (C.Edom 0 2) (C.unweightedExteriorDerivative hs).graph
    (C.wLpToLp 0 2).toContinuousLinearEquiv (C.rightGraphToUnweighted_mem hs)

@[simp] theorem rightGraphToUnweighted_apply (x : C.Edom 0 2) :
    (C.rightGraphToUnweighted hs x).val=(C.wLpToLp 0 2 x.val.1,C.wLpToLp 0 2 x.val.2) := rfl

end Bost.Lafforgue.Chart
