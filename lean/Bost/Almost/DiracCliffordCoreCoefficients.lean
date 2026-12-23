module

public import Bost.Almost.DiracCliffordPrincipalSmooth
public import Bost.Almost.DiracCliffordMultiplierGraph

@[expose] public noncomputable section

open Set Topology MeasureTheory ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "n" => Module.finrank ℝ V
local notation "b" => stdOrthonormalBasis ℝ V
local instance cliffordCoreCoeffComplex : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordCoreCoeffReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordCoreCoeffTower : IsScalarTower ℝ ℂ H := complex_restrictScalars_tower (E := H)
local instance cliffordCoreCoeffRealOp : NormedSpace ℝ (H →L[ℝ] H) := ContinuousLinearMap.toNormedSpace
local instance cliffordCoreCoeffOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _

def coreSmoothingWeight (R : ℝ) (x : V) : ℝ :=
  GraphCutoff.cut R x / Real.sqrt (C.volumeDensity x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingWeight_smooth (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.coreSmoothingWeight R) :=
  (GraphCutoff.contDiff_cut R).div (C.volumeDensity_smooth.sqrt fun x => (C.volumeDensity_pos x).ne')
    (fun x => (Real.sqrt_pos.2 (C.volumeDensity_pos x)).ne')

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingWeight_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (C.coreSmoothingWeight R) :=
  (GraphCutoff.hasCompactSupport_cut hR.ne').mono fun x hx hz => hx (by
    change GraphCutoff.cut R x / Real.sqrt (C.volumeDensity x) = 0
    rw [hz,zero_div])

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingWeight_outside {R : ℝ} (hR : 0 < R) {x : V} (hx : 2*R ≤ ‖x‖) :
    C.coreSmoothingWeight R x = 0 := by
  unfold coreSmoothingWeight
  rw [GraphCutoff.cut_eq_zero hR hx,zero_div]

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingWeight_support {R : ℝ} (hR : 0 < R) :
    tsupport (C.coreSmoothingWeight R) ⊆ Metric.closedBall (0:V) (2*R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  exact hx (C.coreSmoothingWeight_outside hR (lt_of_not_ge (fun h' => h (mem_closedBall_zero_iff.mpr h'))).le)

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingWeight_cancel {R : ℝ} (hR : 0 < R) {x : V} (hx : ‖x‖ ≤ R) :
    C.coreSmoothingWeight R x * (C.volumeDensity x * C.coreSmoothingWeight R x)=1 := by
  unfold coreSmoothingWeight
  rw [GraphCutoff.cut_eq_one hR hx]
  have h := Real.sq_sqrt (C.volumeDensity_pos x).le
  have hn := (Real.sqrt_pos.2 (C.volumeDensity_pos x)).ne'
  field_simp
  nlinarith

def coreSmoothingPrincipal (R : ℝ) (i : Fin n) (x : V) : H →L[ℝ] H :=
  GraphCutoff.cut (2*R) x • (C.localDiracPrincipal i x).restrictScalars ℝ

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem coreSmoothingPrincipal_smooth (R : ℝ) (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.coreSmoothingPrincipal R i) :=
  (GraphCutoff.contDiff_cut (2*R)).smul (((restrictScalarsIsometry ℂ H H ℝ ℝ).toContinuousLinearMap).contDiff.comp
    (C.localDiracPrincipal_smooth i))

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingPrincipal_compact {R : ℝ} (hR : 0 < R) (i : Fin n) :
    HasCompactSupport (C.coreSmoothingPrincipal R i) :=
  (GraphCutoff.hasCompactSupport_cut (mul_ne_zero two_ne_zero hR.ne')).mono fun x hx hz => hx (by
    change GraphCutoff.cut (2*R) x • (C.localDiracPrincipal i x).restrictScalars ℝ = 0
    rw [hz]
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • _ = (0 : H)
    exact zero_smul ℝ _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingPrincipal_eq {R : ℝ} (hR : 0 < R) (i : Fin n) {x : V} (hx : ‖x‖ ≤ 2*R) (v : H) :
    C.coreSmoothingPrincipal R i x v = C.localDiracPrincipal i x v := by
  unfold coreSmoothingPrincipal
  rw [GraphCutoff.cut_eq_one (by positivity) hx,one_smul]
  rfl

def coreSmoothingLower (R : ℝ) (x : V) : H →L[ℝ] H :=
  GraphCutoff.cut (2*R) x • (C.localDiracLower x).restrictScalars ℝ

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem coreSmoothingLower_continuous (R : ℝ) : Continuous (C.coreSmoothingLower R) :=
  (GraphCutoff.contDiff_cut (2*R)).continuous.smul (((restrictScalarsIsometry ℂ H H ℝ ℝ).toContinuousLinearMap).continuous.comp
    C.localDiracLower_continuous)

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingLower_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (C.coreSmoothingLower R) :=
  (GraphCutoff.hasCompactSupport_cut (mul_ne_zero two_ne_zero hR.ne')).mono fun x hx hz => hx (by
    change GraphCutoff.cut (2*R) x • (C.localDiracLower x).restrictScalars ℝ = 0
    rw [hz]
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • _ = (0 : H)
    exact zero_smul ℝ _)

omit [MeasurableSpace V] [BorelSpace V] in
theorem coreSmoothingLower_eq {R : ℝ} (hR : 0 < R) {x : V} (hx : ‖x‖ ≤ 2*R) (v : H) :
    C.coreSmoothingLower R x v = C.localDiracLower x v := by
  unfold coreSmoothingLower
  rw [GraphCutoff.cut_eq_one (by positivity) hx,one_smul]
  rfl

end Bost.Lafforgue.Chart
