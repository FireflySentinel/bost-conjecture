module

public import Bost.Almost.TwistedGraph
public import Bost.Almost.GraphCohomology

@[expose] public section

noncomputable section
open Set Topology LinearPMap MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance twistedCohomologyExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

variable (hs : C.region s 2)

theorem mem_twistedDerivativeGraph (x y : L2) :
    (x,y) ∈ (C.twistedExteriorDerivative hs).graph ↔
      ((C.twistLpEquiv s).symm x,(C.twistLpEquiv s).symm y) ∈ C.Edom s 2 :=
  (graphPartial_mem (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)).trans (C.twistedEdom_mem s x y)

theorem mem_twistedDerivativeRange (y : L2) :
    y ∈ (C.twistedExteriorDerivative hs).toFun.range ↔
      (C.twistLpEquiv s).symm y ∈ (C.deRhamPartial hs).toFun.range := by
  let e := C.twistLpEquiv s
  constructor
  · rintro ⟨x,hx⟩
    have hg : ((x : L2),y) ∈ (C.twistedExteriorDerivative hs).graph :=
      (C.twistedExteriorDerivative hs).mem_graph_iff.mpr ⟨x,rfl,hx⟩
    have ha := (C.mem_twistedDerivativeGraph hs x y).mp hg
    have hb := (graphPartial_mem (C.Edom s 2) (C.Edom_vertical_zero hs)).mpr ha
    obtain ⟨z,_,hz⟩ := (C.deRhamPartial hs).mem_graph_iff.mp hb
    exact ⟨z,hz⟩
  · rintro ⟨x,hx⟩
    have hg : ((x : C.wLp s 2),e.symm y) ∈ (C.deRhamPartial hs).graph :=
      (C.deRhamPartial hs).mem_graph_iff.mpr ⟨x,rfl,hx⟩
    have hd := (graphPartial_mem (C.Edom s 2) (C.Edom_vertical_zero hs)).mp hg
    have ht : (e x,y) ∈ (C.twistedExteriorDerivative hs).graph := by
      apply (C.mem_twistedDerivativeGraph hs _ _).mpr
      change (e.symm (e x),e.symm y) ∈ C.Edom s 2
      rw [e.symm_apply_apply]
      exact hd
    obtain ⟨z,_,hz⟩ := (C.twistedExteriorDerivative hs).mem_graph_iff.mp ht
    exact ⟨z,hz⟩

private theorem closed_of_mem_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {U : Set Y} {f : X → Y} (hf : Continuous f) (hU : IsClosed U)
    (h : ∀ x, x ∈ S ↔ f x ∈ U) : IsClosed S := by
  have he : S = f ⁻¹' U := Set.ext h
  rw [he]
  exact hU.preimage hf

theorem twistedDerivativeRange_closed :
    IsClosed ((C.twistedExteriorDerivative hs).toFun.range : Set L2) :=
  closed_of_mem_pullback (X := L2) (Y := C.wLp s 2)
    (S := (C.twistedExteriorDerivative hs).toFun.range) (U := (C.deRhamPartial hs).toFun.range)
    (f := (C.twistLpEquiv s).symm) (C.twistLpEquiv s).symm.continuous (C.deRhamRange_closed hs)
    (C.mem_twistedDerivativeRange hs)

def twistedCohomologyVector : L2 := C.twistLpEquiv s (C.oneW hs)

def twistedCohomologyFunctional : L2 →L[ℂ] ℂ :=
  C.deRhamAugmentationCoefficient.comp (C.twistLpEquiv s).symm.toContinuousLinearMap

theorem twistedCohomologyFunctional_vector :
    C.twistedCohomologyFunctional (s := s) (C.twistedCohomologyVector hs) = 1 := by
  change C.deRhamAugmentationCoefficient ((C.twistLpEquiv s).symm (C.twistLpEquiv s (C.oneW hs))) = 1
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact C.deRhamCoefficient_one hs

theorem twistedCohomologyVector_closed :
    (C.twistedCohomologyVector hs,0) ∈ (C.twistedExteriorDerivative hs).graph := by
  apply (C.mem_twistedDerivativeGraph hs _ _).mpr
  rw [_root_.map_zero]
  change ((C.twistLpEquiv s).symm (C.twistLpEquiv s (C.oneW hs)),0) ∈ C.Edom s 2
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact C.one_mem_Edom hs

theorem mem_twistedDerivativeRange_iff_cycle (x : L2) :
    x ∈ (C.twistedExteriorDerivative hs).toFun.range ↔
      (x,0) ∈ (C.twistedExteriorDerivative hs).graph ∧ C.twistedCohomologyFunctional (s := s) x = 0 := by
  rw [C.mem_twistedDerivativeRange hs,C.mem_deRhamRange_iff hs,C.mem_twistedDerivativeGraph hs,_root_.map_zero]
  rfl

end Bost.Lafforgue.Chart
