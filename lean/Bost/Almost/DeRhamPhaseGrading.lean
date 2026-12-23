module

public import Bost.Almost.DeRhamPhase
public import Bost.Almost.DeRhamHilbertParity
public import Bost.Almost.DeRhamGroupWedge
public import Bost.Almost.GraphGrading
public import Bost.Almost.DiracPhaseGrading

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance deRhamPhaseGradingExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamPhaseGradingInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamPhaseGradingComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem deRhamHilbertParity_coe (x : L2) :
    ((C.deRhamHilbertParity x : L2) : V → Lam V) =ᵐ[C.vol] fun v => lamGrading V (x v) := by
  let e := C.zeroWeightedEquiv
  let u := e.symm x
  let z := C.weightedFormGrading 0 2 u
  have hu := C.zeroWeightedEquiv_coe u
  rw [show C.zeroWeightedEquiv u = x from e.apply_symm_apply x] at hu
  filter_upwards [C.zeroWeightedEquiv_coe z,hu,C.weightedFormGrading_apply u] with v hv h₁ h₂
  change (e z : V → Lam V) v = _
  rw [hv,h₁,h₂]

theorem twistLpEquiv_grading (s : ℝ) (x : C.wLp s 2) :
    C.twistLpEquiv s (C.weightedFormGrading s 2 x) = C.deRhamHilbertParity (C.twistLpEquiv s x) := by
  apply Lp.ext
  filter_upwards [C.twistLpEquiv_coe s (C.weightedFormGrading s 2 x),C.twistLpEquiv_coe s x,
    C.deRhamHilbertParity_coe (C.twistLpEquiv s x),C.weightedFormGrading_apply x] with v hv h₁ h₂ h₃
  refine hv.trans (Eq.trans ?_ (h₂.trans (congrArg (lamGrading V) h₁)).symm)
  change ((Real.exp (-(s*rhoP v)):ℝ):ℂ) • (C.weightedFormGrading s 2 x).val v =
    lamGrading V (((Real.exp (-(s*rhoP v)):ℝ):ℂ) • x.val v)
  rw [h₃,(lamGrading V).map_smul]

private theorem graphParityTransport {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (D : Submodule ℂ (X × X))
    (G : X →L[ℂ] X) (P : Y →L[ℂ] Y) (hP : ∀ z, e (G z) = P (e z))
    (hD : ∀ x y, (x,y) ∈ D → (G x,-G y) ∈ D) (x y : Y)
    (h : (e.symm x,e.symm y) ∈ D) : (e.symm (P x),e.symm (-P y)) ∈ D := by
  have hmap (z : Y) : e.symm (P z) = G (e.symm z) := by
    refine e.injective ?_
    rw [e.apply_symm_apply,hP,e.apply_symm_apply]
  rw [e.symm.map_neg,hmap,hmap]
  exact hD _ _ h

theorem deRhamHilbertParity_twistedGraph (x y : L2) (h : (x,y) ∈ C.twistedEdom s) :
    (C.deRhamHilbertParity x,-C.deRhamHilbertParity y) ∈ C.twistedEdom s := by
  let e := C.twistLpEquiv s
  let G := C.weightedFormGrading s 2
  exact (C.twistedEdom_mem s _ _).mpr (graphParityTransport e (C.Edom s 2) G
    C.deRhamHilbertParity.toLinearIsometry.toContinuousLinearMap (C.twistLpEquiv_grading s)
    (fun x y h => C.wGrade_mem_Edom (s := s) (p := 2) (x,y) h) x y ((C.twistedEdom_mem s x y).mp h))

variable (hs : C.region s 2)

def deRhamParityOperator : L2 →L[ℂ] L2 := C.deRhamHilbertParity.toLinearIsometry.toContinuousLinearMap

theorem twistedDirac_anticommute_parity (x : L2) (hx : x ∈ (C.twistedDirac hs).domain) :
    C.deRhamParityOperator x ∈ (C.twistedDirac hs).domain ∧
      Dirac.tot (E := L2) (C.twistedDirac hs) (C.deRhamParityOperator x) =
        -C.deRhamParityOperator (Dirac.tot (E := L2) (C.twistedDirac hs) x) := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  have hd : Dense (d.domain : Set L2) := C.twistedExteriorDerivative_dense hs
  have hG (x y : L2) : (x,y) ∈ d.graph ↔ (x,y) ∈ C.twistedEdom s :=
    graphPartial_mem (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)
  have h (x y : L2) (hg : (x,y) ∈ d.graph) :
      (C.deRhamParityOperator x,-C.deRhamParityOperator y) ∈ d.graph :=
    (hG _ _).mpr (C.deRhamHilbertParity_twistedGraph x y ((hG x y).mp hg))
  exact @Dirac.addAdjoint_anticommute L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    d hd C.deRhamParityOperator C.deRhamHilbertParity_selfAdjoint h x hx

theorem deRhamHilbertPhase_odd : C.deRhamHilbertPhase hs * C.deRhamParityOperator =
    -(C.deRhamParityOperator * C.deRhamHilbertPhase hs) :=
  Dirac.phase_anticommute (C.twistedDirac_selfAdjoint hs) C.deRhamParityOperator
    (C.twistedDirac_anticommute_parity hs) C.deRhamHilbertParity_selfAdjoint

end Bost.Lafforgue.Chart
