module

public import Bost.Almost.TwistedGraph
public import Bost.Almost.ThetaGraphTransport

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance unweightedDerivativeExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol

theorem deRhamZeroWeight_vertical_zero (hs : C.region s 2) (y : C.wLp 0 2)
    (hy : (0,y) ∈ C.Edom 0 2) : y = 0 := by
  let f := C.thetaFormOp (t := 0) (s := s) (p := 2) (-s) (by ring)
  have h := C.thetaGraphMap_mem (t := 0) (s := s) (p := 2) s (zero_add s).symm _ hy
  rw [C.thetaDerivGraphMap_apply] at h
  change (f 0,f (y+(s:ℂ) • C.rhoWedgeOp 0 2 0)) ∈ C.Edom s 2 at h
  have h' : (0,f y) ∈ C.Edom s 2 := by
    simpa only [_root_.map_zero,smul_zero,add_zero] using h
  have hz := C.Edom_vertical_zero hs _ h'
  have he : (C.thetaLpEquiv s).symm y = f y := rfl
  apply (C.thetaLpEquiv s).symm.injective
  rw [he,_root_.map_zero,hz]

def unweightedEdom : Submodule ℂ (L2 × L2) :=
  graphTransport (C.Edom 0 2) (C.wLpToLp 0 2).symm.toLinearEquiv.toLinearMap

theorem unweightedEdom_mem (x y : L2) :
    (x,y) ∈ C.unweightedEdom ↔ ((C.wLpToLp 0 2).symm x,(C.wLpToLp 0 2).symm y) ∈ C.Edom 0 2 :=
  graphTransport_mem _ _ x y

theorem unweightedEdom_closed : IsClosed (C.unweightedEdom : Set (L2 × L2)) :=
  graphTransport_isClosed _ (C.wLpToLp 0 2).symm.continuous (C.testGraph 0 2).isClosed_topologicalClosure

theorem wLpToLp_symm_zero : (C.wLpToLp 0 2).symm (0 : L2) = 0 :=
  (C.wLpToLp 0 2).symm.toLinearEquiv.map_zero

theorem unweightedEdom_vertical_zero (hs : C.region s 2) (y : L2)
    (hy : (0,y) ∈ C.unweightedEdom) : y = 0 := by
  have h := (C.unweightedEdom_mem 0 y).mp hy
  rw [C.wLpToLp_symm_zero] at h
  apply (C.wLpToLp 0 2).symm.injective
  rw [C.wLpToLp_symm_zero,C.deRhamZeroWeight_vertical_zero hs _ h]

def unweightedExteriorDerivative (hs : C.region s 2) : L2 →ₗ.[ℂ] L2 :=
  graphPartial C.unweightedEdom (C.unweightedEdom_vertical_zero hs)

theorem unweightedExteriorDerivative_closed (hs : C.region s 2) :
    (C.unweightedExteriorDerivative hs).IsClosed := by
  change IsClosed ((graphPartial C.unweightedEdom (C.unweightedEdom_vertical_zero hs)).graph : Set (L2 × L2))
  rw [graphPartial_graph]
  exact C.unweightedEdom_closed

theorem unweightedExteriorDerivative_dense (hs : C.region s 2) :
    Dense ((C.unweightedExteriorDerivative hs).domain : Set L2) := by
  let e := C.wLpToLp 0 2
  have h := e.surjective.denseRange.dense_image e.continuous (C.dense_test (s := 0) ENNReal.ofNat_ne_top)
  apply h.mono
  rintro _ ⟨u,⟨ω,hω,hωu⟩,rfl⟩
  let z := C.testFormGraphEmb (s := 0) (p := 2) ⟨ω,hω⟩
  have hx : z.val.1 = u := Subtype.ext hωu.symm
  have he : (e u,e z.val.2) ∈ C.unweightedEdom := by
    apply (C.unweightedEdom_mem _ _).mpr
    change (e.symm (e u),e.symm (e z.val.2)) ∈ C.Edom 0 2
    rw [e.symm_apply_apply,e.symm_apply_apply,← hx]
    exact z.property
  exact LinearPMap.mem_domain_of_mem_graph (show (e u,e z.val.2) ∈ (C.unweightedExteriorDerivative hs).graph from
    (graphPartial_mem _ _).mpr he)

theorem unweightedExteriorDerivative_square (hs : C.region s 2)
    (x : (C.unweightedExteriorDerivative hs).domain) :
    ∃ h : C.unweightedExteriorDerivative hs x ∈ (C.unweightedExteriorDerivative hs).domain,
      C.unweightedExteriorDerivative hs ⟨C.unweightedExteriorDerivative hs x,h⟩ = 0 := by
  apply graphPartial_square
  rintro ⟨u,v⟩ h
  apply (C.unweightedEdom_mem v 0).mpr
  rw [C.wLpToLp_symm_zero]
  exact C.mem_Edom_d ((C.unweightedEdom_mem u v).mp h)

end Bost.Lafforgue.Chart
