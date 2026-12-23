module

public import Bost.Almost.DeRhamContraction
public import Bost.Almost.TwistedCohomology
public import Bost.Almost.DiracAdjointCovariance
public import Bost.Lafforgue.Poincare.EquivariantJLocal
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open Set Topology MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance deRhamHilbertContractionExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamHilbertContractionInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamHilbertContractionComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

variable (hs : C.region s 2)

def deRhamHilbertContraction : L2 →L[ℂ] L2 :=
  let e := C.twistLpEquiv s
  e.toContinuousLinearMap.comp (C.deRhamHomotopyRight.comp e.symm.toContinuousLinearMap)

def deRhamHilbertCohomologyProjection : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.toSpanSingleton ℂ (C.twistedCohomologyVector hs)).comp
    (C.twistedCohomologyFunctional (s := s))

theorem deRhamHilbertCohomologyProjection_compact :
    IsCompactOperator (C.deRhamHilbertCohomologyProjection hs) := by
  let P : ℂ →L[ℂ] L2 := ContinuousLinearMap.toSpanSingleton ℂ (C.twistedCohomologyVector hs)
  exact (isCompactOperator_of_locallyCompactSpace_rng P).comp_clm (C.twistedCohomologyFunctional (s := s))

def twistedRestrictBall (s R : ℝ) : L2 →L[ℂ] L2 :=
  let e := C.twistLpEquiv s
  e.toContinuousLinearMap.comp ((C.restrictWOp R).comp e.symm.toContinuousLinearMap)

private theorem conjugate_compact_product {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (N J : X →L[ℂ] X)
    (h : IsCompactOperator (N.comp J)) :
    IsCompactOperator ((e.toContinuousLinearMap.comp (N.comp e.symm.toContinuousLinearMap)).comp
      (e.toContinuousLinearMap.comp (J.comp e.symm.toContinuousLinearMap))) := by
  have he : (e.toContinuousLinearMap.comp (N.comp e.symm.toContinuousLinearMap)).comp
      (e.toContinuousLinearMap.comp (J.comp e.symm.toContinuousLinearMap)) =
      e.toContinuousLinearMap.comp ((N.comp J).comp e.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    change e (N (e.symm (e (J (e.symm x))))) = e (N (J (e.symm x)))
    rw [e.symm_apply_apply]
  rw [he]
  exact (h.comp_clm e.symm.toContinuousLinearMap).clm_comp e.toContinuousLinearMap

include hs in
theorem twistedRestrictBall_compact_contraction (R : ℝ) :
    IsCompactOperator ((C.twistedRestrictBall s R).comp (C.deRhamHilbertContraction (s := s))) := by
  exact conjugate_compact_product (C.twistLpEquiv s) (C.restrictWOp (s := s) (p := 2) R)
    (C.JformOp hs) (C.JformOp_local_compact hs R)

private theorem graphTransferContraction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (J : X →L[ℂ] X)
    (ℓ : X →L[ℂ] ℂ) (p : X) (x y : Y) :
    e (e.symm x - J (e.symm y) - ℓ (e.symm x) • p) =
      x - e (J (e.symm y)) - ℓ (e.symm x) • e p := by
  rw [e.map_sub,e.map_sub,e.map_smul,e.apply_symm_apply]

theorem deRhamHilbertContraction_graph {x y : L2} (h : (x,y) ∈ (C.twistedExteriorDerivative hs).graph) :
    (C.deRhamHilbertContraction (s := s) x,
      x-C.deRhamHilbertContraction (s := s) y-C.deRhamHilbertCohomologyProjection hs x) ∈
      (C.twistedExteriorDerivative hs).graph := by
  let e := C.twistLpEquiv s
  let J := C.deRhamHomotopyRight (s := s) (p := 2)
  let ℓ := C.deRhamAugmentationCoefficient (s := s) (p := 2)
  let p := C.oneW hs
  have h₁ := (C.mem_twistedDerivativeGraph hs x y).mp h
  have h₂ := C.deRhamHomotopyRight_graph hs (e.symm x,e.symm y) h₁
  have h₃ := (C.mem_twistedDerivativeGraph hs (e (J (e.symm x)))
    (e (e.symm x - J (e.symm y) - ℓ (e.symm x) • p))).mpr (by
      change (e.symm (e (J (e.symm x))),e.symm (e (e.symm x - J (e.symm y) - ℓ (e.symm x) • p))) ∈ C.Edom s 2
      simpa only [e.symm_apply_apply] using h₂)
  have he : e (e.symm x - J (e.symm y) - ℓ (e.symm x) • p) =
      x-C.deRhamHilbertContraction (s := s) y-C.deRhamHilbertCohomologyProjection hs x :=
    graphTransferContraction e J ℓ p x y
  exact (congrArg (fun z : L2 => (e (J (e.symm x)),z) ∈ (C.twistedExteriorDerivative hs).graph) he).mp h₃

theorem deRhamHilbertContraction_domain {x : L2} (h : x ∈ (C.twistedExteriorDerivative hs).domain) :
    C.deRhamHilbertContraction (s := s) x ∈ (C.twistedExteriorDerivative hs).domain :=
  LinearPMap.mem_domain_of_mem_graph (C.deRhamHilbertContraction_graph hs
    ((C.twistedExteriorDerivative hs).mem_graph ⟨x,h⟩))

end Bost.Lafforgue.Chart
