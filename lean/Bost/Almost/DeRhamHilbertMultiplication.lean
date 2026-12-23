module

public import Bost.Almost.TwistedDirac
public import Bost.Lafforgue.Poincare.EquivariantMultiplierGraph
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

noncomputable section
open Set Topology MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance deRhamMultiplicationExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamMultiplicationLamInner : InnerProductSpace ℂ (Lam V) := Dirac.instInnerProductSpaceLam
local instance deRhamMultiplicationLamComplete : CompleteSpace (Lam V) := Dirac.instCompleteSpaceLam
local instance deRhamMultiplicationInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamMultiplicationComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem twistLpEquiv_coe (s : ℝ) (x : C.wLp s 2) :
    ((C.twistLpEquiv s x : L2) : V → Lam V) =ᵐ[C.vol] thetaRaw s (x.val : V → Lam V) := by
  let u := C.thetaLpEquiv s x
  have hu : (u : C.Amb) = C.thetaAmb s x.val := rfl
  have hw := C.wEquiv_apply 0 2 u
  have hθ := C.th_coe_thetaAmb s x.val
  rw [← hu] at hθ
  filter_upwards [hw,hθ] with v hv hθv
  change (C.wEquiv 0 2 u : V → Lam V) v = _
  rw [hv,hθv]
  simp [wt]

def hilbertPointField (s : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) : L2 →L[ℂ] L2 :=
  let e := C.twistLpEquiv s
  e.toContinuousLinearMap.comp ((C.pointFieldOp P hP hB hPb).comp e.symm.toContinuousLinearMap)

theorem hilbertPointField_coe (s : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (x : L2) :
    ((C.hilbertPointField s P hP hB hPb x : L2) : V → Lam V) =ᵐ[C.vol] fun v => P v (x v) := by
  let e := C.twistLpEquiv s
  let u := e.symm x
  let z := C.pointFieldOp P hP hB hPb u
  have hu := C.twistLpEquiv_coe s u
  rw [show C.twistLpEquiv s u = x from e.apply_symm_apply x] at hu
  filter_upwards [C.twistLpEquiv_coe s z,hu,C.pointFieldOp_coe P hP hB hPb u] with v hv huv hzv
  change (e z : V → Lam V) v = P v (x v)
  rw [hv,huv]
  change ((Real.exp (-(s*rhoP v)) : ℝ):ℂ) • z.val v = P v (((Real.exp (-(s*rhoP v)) : ℝ):ℂ) • u.val v)
  rw [hzv, (P v).map_smul]
  rfl

theorem hilbertPointField_star (s : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) :
    star (C.hilbertPointField s P hP hB hPb) =
      C.hilbertPointField s (fun x => star (P x))
        ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Lam V) (F := Lam V)).continuous.comp hP) hB
        (fun x => ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Lam V) (F := Lam V)).norm_map (P x)).le.trans (hPb x)) := by
  let A := C.hilbertPointField s P hP hB hPb
  let D := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Lam V) (F := Lam V)
  let T := C.hilbertPointField s (fun x => D (P x)) (D.continuous.comp hP) hB
    (fun x => (D.norm_map (P x)).le.trans (hPb x))
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪star A x,y⟫_ℂ = ⟪T x,y⟫_ℂ
  rw [star_eq_adjoint, adjoint_inner_left, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hT := C.hilbertPointField_coe s (fun x => D (P x)) (D.continuous.comp hP) hB
    (fun x => (D.norm_map (P x)).le.trans (hPb x)) x
  filter_upwards [C.hilbertPointField_coe s P hP hB hPb y, hT] with v hv hw
  change ⟪x v,(A y) v⟫_ℂ = ⟪(T x) v,y v⟫_ℂ
  rw [hv,hw]
  exact (adjoint_inner_left (P v) (y v) (x v)).symm

theorem hilbertPointField_congr (s t : ℝ) (P R : V → Lam V →L[ℂ] Lam V)
    (hP : Continuous P) (hR : Continuous R) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hPb : ∀ x, ‖P x‖ ≤ B) (hRb : ∀ x, ‖R x‖ ≤ D) (h : ∀ x, P x = R x) :
    C.hilbertPointField s P hP hB hPb = C.hilbertPointField t R hR hD hRb := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [C.hilbertPointField_coe s P hP hB hPb x,C.hilbertPointField_coe t R hR hD hRb x] with v hv hw
  exact hv.trans ((congrArg (fun A : Lam V →L[ℂ] Lam V => A (x v)) (h v)).trans hw.symm)

end Bost.Lafforgue.Chart
