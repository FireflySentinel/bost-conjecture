module

public import Bost.Almost.DeRhamHilbertMultiplication

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance deRhamSmoothMultiplierExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamSmoothMultiplierLamInner : InnerProductSpace ℂ (Lam V) := Dirac.instInnerProductSpaceLam
local instance deRhamSmoothMultiplierLamComplete : CompleteSpace (Lam V) := Dirac.instCompleteSpaceLam
local instance deRhamSmoothMultiplierInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamSmoothMultiplierComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

structure SmoothRealMultiplier where
  f : V → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f
  bound : ℝ
  derivativeBound : ℝ
  bound_nonneg : 0 ≤ bound
  derivativeBound_nonneg : 0 ≤ derivativeBound
  bounded : ∀ x, |f x| ≤ bound
  bounded_derivative : ∀ x, ‖(fderiv ℝ f x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ derivativeBound

variable (m : C.SmoothRealMultiplier) (s : ℝ)

def smoothScalarHilbertOp : L2 →L[ℂ] L2 :=
  C.hilbertPointField s (scalarField m.f) (scalarField_continuous m.smooth.continuous) m.bound_nonneg
    (fun x => (scalarField_bound m.f x).trans (m.bounded x))

def smoothWedgeHilbertOp : L2 →L[ℂ] L2 :=
  let e := C.twistLpEquiv s
  e.toContinuousLinearMap.comp ((C.wedgeMulOp (fderiv ℝ m.f) (m.smooth.continuous_fderiv (by simp))
    m.derivativeBound_nonneg m.bounded_derivative).comp e.symm.toContinuousLinearMap)

theorem smoothScalarHilbertOp_coe (x : L2) :
    ((C.smoothScalarHilbertOp m s x : L2) : V → Lam V) =ᵐ[C.vol] fun v => (m.f v : ℂ) • x v :=
  C.hilbertPointField_coe _ _ _ _ _ x

theorem smoothScalarHilbertOp_selfAdjoint : IsSelfAdjoint (C.smoothScalarHilbertOp m s) := by
  show star (C.smoothScalarHilbertOp m s) = C.smoothScalarHilbertOp m s
  unfold smoothScalarHilbertOp
  rw [C.hilbertPointField_star]
  apply C.hilbertPointField_congr
  intro x
  change star ((m.f x : ℂ) • (1 : Lam V →L[ℂ] Lam V)) = _
  rw [star_smul,show star (m.f x : ℂ) = (m.f x : ℂ) from Complex.conj_ofReal _]
  change (m.f x : ℂ) • (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ (Lam V))) = _
  rw [ContinuousLinearMap.adjoint_id]
  rfl

private theorem transportScalarGraph {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y)
    (D : Submodule ℂ (X × X)) (M W : X →L[ℂ] X) (x y : Y)
    (h : (M (e.symm x),M (e.symm y)+W (e.symm x)) ∈ D) :
    (e (M (e.symm x)),e (M (e.symm y))+e (W (e.symm x))) ∈
      graphTransport D e.symm.toLinearEquiv.toLinearMap := by
  change (e.symm (e (M (e.symm x))),e.symm (e (M (e.symm y))+e (W (e.symm x)))) ∈ D
  simpa only [← e.map_add,e.symm_apply_apply] using h

theorem smoothScalarHilbertOp_graph (x y : L2) (hx : (x,y) ∈ C.twistedEdom s) :
    (C.smoothScalarHilbertOp m s x,
      C.smoothScalarHilbertOp m s y+C.smoothWedgeHilbertOp m s x) ∈ C.twistedEdom s := by
  let e := C.twistLpEquiv s
  let M : C.wLp s 2 →L[ℂ] C.wLp s 2 := C.scalarMulOp m.f m.smooth.continuous m.bound_nonneg m.bounded
  let W : C.wLp s 2 →L[ℂ] C.wLp s 2 := C.wedgeMulOp (fderiv ℝ m.f)
    (m.smooth.continuous_fderiv (by simp)) m.derivativeBound_nonneg m.bounded_derivative
  have hx' : (e.symm x,e.symm y) ∈ C.Edom s 2 := (C.twistedEdom_mem s x y).mp hx
  have h : (M (e.symm x),M (e.symm y)+W (e.symm x)) ∈ C.Edom s 2 :=
    C.scalarMul_graph (s := s) (p := 2) m.f m.smooth m.bound_nonneg m.derivativeBound_nonneg m.bounded
      m.bounded_derivative (e.symm x,e.symm y) hx'
  exact transportScalarGraph e (C.Edom s 2) M W x y h

end Bost.Lafforgue.Chart
