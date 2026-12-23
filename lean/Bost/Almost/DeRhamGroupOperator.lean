module

public import Bost.Almost.DeRhamGroupWedge
public import Bost.Almost.DiracGraphBounded

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ}

local instance deRhamGroupOperatorExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamGroupOperatorInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamGroupOperatorComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def deRhamHilbertGroupOperator (g : Q) : L2 →L[ℂ] L2 := (C.deRhamHilbertAct g).toLinearIsometry.toContinuousLinearMap

theorem deRhamHilbertGroupOperator_star (g : Q) : star (C.deRhamHilbertGroupOperator g) =
    C.deRhamHilbertGroupOperator g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [star_eq_adjoint,adjoint_inner_left]
  change ⟪x,C.deRhamHilbertAct g y⟫_ℂ = ⟪C.deRhamHilbertAct g⁻¹ x,y⟫_ℂ
  have he : C.deRhamHilbertAct g (C.deRhamHilbertAct g⁻¹ x) = x := by
    rw [← C.deRhamHilbertAct_mul,mul_inv_cancel,C.deRhamHilbertAct_one]
  exact (congrArg (fun z : L2 => ⟪z,C.deRhamHilbertAct g y⟫_ℂ) he).symm.trans
    ((C.deRhamHilbertAct g).inner_map_map _ _)

def twistedExteriorGroupDefect (s : ℝ) (g : Q) : L2 →L[ℂ] L2 :=
  ((-s : ℝ) : ℂ) • (C.hilbertDeltaWedge g * C.deRhamHilbertGroupOperator g)

private theorem group_twistedGraph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (U W L : X →L[ℂ] X) (D D₀ : Set (X × X)) (a : ℝ)
    (hD : ∀ x y, (x,y) ∈ D ↔ (x,y-(a:ℂ) • W x) ∈ D₀)
    (hU : ∀ x y, (x,y) ∈ D₀ → (U x,U y) ∈ D₀)
    (hW : ∀ x, U (W x) = W (U x)+L (U x)) {x y : X} (hxy : (x,y) ∈ D) :
    (U x,U y+(((-a:ℝ):ℂ) • L (U x))) ∈ D := by
  have hg := hU _ _ ((hD x y).mp hxy)
  have he : U (y-(a:ℂ) • W x) = U y+(((-a:ℝ):ℂ) • L (U x))-(a:ℂ) • W (U x) := by
    rw [U.map_sub,U.map_smul,hW,smul_add,Complex.ofReal_neg,neg_smul]
    abel
  rw [he] at hg
  exact (hD _ _).mpr hg

theorem deRhamHilbertGroupOperator_twistedGraph (g : Q) (x y : L2)
    (hxy : (x,y) ∈ C.twistedEdom s) :
    (C.deRhamHilbertGroupOperator g x,C.deRhamHilbertGroupOperator g y+C.twistedExteriorGroupDefect s g x) ∈
      C.twistedEdom s := by
  exact group_twistedGraph (X := L2) (C.deRhamHilbertGroupOperator g) C.hilbertRadialWedge
    (C.hilbertDeltaWedge g) (C.twistedEdom s) C.unweightedEdom s C.twistedEdom_iff_unweighted
    (C.unweightedEdom_act g) (C.hilbertRadialWedge_conjugate g) hxy

variable (hs : C.region s 2)

theorem deRhamHilbertGroupOperator_d_graph (g : Q) {x y : L2}
    (h : (x,y) ∈ (C.twistedExteriorDerivative hs).graph) :
    (C.deRhamHilbertGroupOperator g x,C.deRhamHilbertGroupOperator g y+C.twistedExteriorGroupDefect s g x) ∈
      (C.twistedExteriorDerivative hs).graph := by
  let d := C.twistedExteriorDerivative hs
  have hd (a b : L2) : (a,b) ∈ d.graph ↔ (a,b) ∈ C.twistedEdom s :=
    graphPartial_mem (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)
  exact (hd _ _).mpr (C.deRhamHilbertGroupOperator_twistedGraph g x y ((hd x y).mp h))

def twistedDiracGroupDefect (s : ℝ) (g : Q) : L2 →L[ℂ] L2 :=
  C.twistedExteriorGroupDefect s g - star (C.twistedExteriorGroupDefect s g⁻¹)

theorem twistedDiracGroupCovariant (g : Q) {x : L2} (hx : x ∈ (C.twistedDirac hs).domain) :
    C.deRhamHilbertGroupOperator g x ∈ (C.twistedDirac hs).domain ∧
      Dirac.tot (E := L2) (C.twistedDirac hs) (C.deRhamHilbertGroupOperator g x) -
        C.deRhamHilbertGroupOperator g (Dirac.tot (E := L2) (C.twistedDirac hs) x) =
        C.twistedDiracGroupDefect s g x := by
  let d : L2 →ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  let A := C.deRhamHilbertGroupOperator g
  let A' := C.deRhamHilbertGroupOperator g⁻¹
  let K := C.twistedExteriorGroupDefect s g
  let K' := C.twistedExteriorGroupDefect s g⁻¹
  have hd : Dense (d.domain : Set L2) := C.twistedExteriorDerivative_dense hs
  have hA : star A' = A := (C.deRhamHilbertGroupOperator_star g⁻¹).trans
    (congrArg C.deRhamHilbertGroupOperator (inv_inv g))
  exact @Dirac.addAdjoint_covariant L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    d hd A A' K K' hA (fun _ _ h => C.deRhamHilbertGroupOperator_d_graph hs g h)
    (fun _ _ h => C.deRhamHilbertGroupOperator_d_graph hs g⁻¹ h) x hx

end Bost.Lafforgue.Chart
