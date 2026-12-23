module

public import Bost.Almost.DeRhamHilbertCutoff
public import Bost.Almost.DiracLocalizedCompact
public import Bost.Almost.DiracGraphBounded

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance deRhamLocalCompactExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamLocalCompactInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamLocalCompactComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem smoothScalarHilbertOp_d_graph (m : C.SmoothRealMultiplier) {x y : L2}
    (h : (x,y) ∈ (C.twistedExteriorDerivative hs).graph) :
    (C.smoothScalarHilbertOp m s x,
      C.smoothScalarHilbertOp m s y+C.smoothWedgeHilbertOp m s x) ∈ (C.twistedExteriorDerivative hs).graph := by
  let d := C.twistedExteriorDerivative hs
  have hd (a b : L2) : (a,b) ∈ d.graph ↔ (a,b) ∈ C.twistedEdom s :=
    graphPartial_mem (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)
  exact (hd _ _).mpr (C.smoothScalarHilbertOp_graph m s x y ((hd x y).mp h))

theorem smoothScalarHilbertOp_graphBounded_compact (m : C.SmoothRealMultiplier)
    (R : ℝ) (hR : tsupport m.f ⊆ Metric.closedBall (0 : V) R) (S : L2 →L[ℂ] L2) (c : ℝ)
    (hS : ∀ x, S x ∈ (C.twistedDirac hs).domain)
    (hBound : ∀ x, ‖Dirac.tot (E := L2) (C.twistedDirac hs) (S x)‖ ≤ c * ‖x‖) :
    IsCompactOperator (↑(C.smoothScalarHilbertOp m s * S) : L2 → L2) := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  let J : L2 →L[ℂ] L2 := C.deRhamHilbertContraction (s := s)
  let P : L2 →L[ℂ] L2 := C.deRhamHilbertCohomologyProjection hs
  let M : L2 →L[ℂ] L2 := C.smoothScalarHilbertOp m s
  let W : L2 →L[ℂ] L2 := C.smoothWedgeHilbertOp m s
  let N : L2 →L[ℂ] L2 := C.twistedRestrictBall s R
  have hd : Dense (d.domain : Set L2) := C.twistedExteriorDerivative_dense hs
  have hsquare (x : d.domain) : ∃ h : d x ∈ d.domain, d ⟨d x,h⟩ = 0 :=
    C.twistedExteriorDerivative_square hs x
  have hN : IsSelfAdjoint N := C.twistedRestrictBall_selfAdjoint s R
  have hM : IsSelfAdjoint M := C.smoothScalarHilbertOp_selfAdjoint m s
  have hMN : M*N=M := C.smoothScalarHilbertOp_mul_restrict m s R hR
  have hWN : W*N=W := C.smoothWedgeHilbertOp_mul_restrict m s R hR
  have hJ : IsCompactOperator (↑(N*J) : L2 → L2) := C.twistedRestrictBall_compact_contraction hs R
  have hP : IsCompactOperator (P : L2 → L2) := C.deRhamHilbertCohomologyProjection_compact hs
  exact @Dirac.localizedContraction_compact_multiplier L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) d hd hsquare J P M N W S
    hM hN hMN hWN hJ hP (fun _ _ h => C.deRhamHilbertContraction_graph hs h)
    (fun _ _ h => C.smoothScalarHilbertOp_d_graph hs m h) c hS hBound

end Bost.Lafforgue.Chart
