module

public import Bost.Almost.DeRhamLeftJContinuity
public import Bost.Almost.DeRhamCorrectedBounds
public import Bost.Lafforgue.Poincare.EquivariantKernelSmooth
public import Bost.Lafforgue.Poincare.EquivariantTestKernel

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

set_option backward.isDefEq.respectTransparency false

local instance wedgeLamComplex : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance wedgeLamReal : NormedSpace ℝ (Lam V) := NormedSpace.restrictScalars ℝ ℂ (Lam V)
local instance wedgeLamCLMReal : NormedSpace ℝ (Lam V →L[ℂ] Lam V) :=
  NormedSpace.restrictScalars ℝ ℂ (Lam V →L[ℂ] Lam V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_smooth {β : V → V →L[ℝ] ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.wedgeField β) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  apply contDiff_complex_clm
  intro v
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.wedgeRaw β fun _ => v)
  apply C.contDiff_frmT
  intro k
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => wedge1 (β x) (C.unfrm (fun _ => v) k x))
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp
      (hβ.smulRight (C.contDiff_unfrm contDiff_const k))

def rhoWedgeAdjointField (x : V) : Lam V →L[ℂ] Lam V := Lam.bilTranspose (C.wedgeField (fderiv ℝ rhoP) x)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoWedgeAdjointField_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C.rhoWedgeAdjointField :=
  ((Lam.bilTransposeCLM (V := V)).restrictScalars ℝ).contDiff.comp
    (C.wedgeField_smooth ((Chart.contDiff_rhoP (V := V)).fderiv_right (by simp)))

def rhoWedgeAdjointBound : ℝ := ‖Lam.bilTransposeCLM (V := V)‖ * C.rhoWedgeBound

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoWedgeAdjointBound_nonneg : 0 ≤ C.rhoWedgeAdjointBound := mul_nonneg (norm_nonneg (Lam.bilTransposeCLM (V := V))) C.rhoWedgeBound_nonneg

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoWedgeAdjointField_bound (x : V) : ‖C.rhoWedgeAdjointField x‖ ≤ C.rhoWedgeAdjointBound := by
  exact ((Lam.bilTransposeCLM (V := V)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((Classical.choose_spec C.wedgeField_bound).2 _ x).trans
      ((mul_le_mul_of_nonneg_left (C.rhoDerivative_frame_bound x) C.rhoWedgeBound_nonneg).trans_eq (mul_one _))) (norm_nonneg _))

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoWedgeAdjointField_test {f : V → Lam V} (hf : C.IsTestF f) :
    C.IsTestF (fun x => C.rhoWedgeAdjointField x (f x)) := by
  obtain ⟨hs,hc⟩ := (C.isTestF_iff_contDiff_hasCompactSupport f).mp hf
  apply (C.isTestF_iff_contDiff_hasCompactSupport _).mpr
  have h := (((ContinuousLinearMap.restrictScalarsIsometry ℂ (Lam V) (Lam V) ℝ ℝ).toContinuousLinearMap).contDiff.comp C.rhoWedgeAdjointField_smooth).clm_apply hs
  refine ⟨h,hc.mono ?_⟩
  intro x hx he
  exact hx (by
    change C.rhoWedgeAdjointField x (f x) = 0
    rw [he,map_zero])

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

def rhoWedgeAdjointOp (s : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] : C.wLp s q →L[ℂ] C.wLp s q :=
  C.pointFieldOp C.rhoWedgeAdjointField C.rhoWedgeAdjointField_smooth.continuous
    C.rhoWedgeAdjointBound_nonneg C.rhoWedgeAdjointField_bound

theorem rhoWedgeAdjointOp_coe (y : C.wLp (-s) q) :
    ((C.rhoWedgeAdjointOp (-s) q y : C.Amb) : V → Lam V) =ᵐ[C.vol]
      fun x => C.rhoWedgeAdjointField x ((y : C.Amb) x) :=
  C.pointFieldOp_coe _ _ _ _ y

theorem rhoWedgeAdjointOp_pair (y : C.wLp (-s) q) (x : C.wLp s p) :
    C.formBilinear (s := s) (p := p) (q := q) (C.rhoWedgeAdjointOp (-s) q y) x =
      C.formBilinear (s := s) (p := p) (q := q) y (C.rhoWedgeOp s p x) := by
  refine (C.formBilinear_apply (C.rhoWedgeAdjointOp (-s) q y) x).trans ?_
  apply Eq.trans _ (C.formBilinear_apply y (C.rhoWedgeOp s p x)).symm
  apply integral_congr_ae
  filter_upwards [C.rhoWedgeAdjointOp_coe y,C.rhoWedgeOp_coe x] with z hy hx
  rw [hy,hx]
  exact Lam.bilTranspose_apply _ _ _

theorem formTranspose_rhoWedgeOp (hp1 : 1 < p) (hpt : p ≠ ∞) (y : C.wLp (-s) q) :
    C.formTranspose hp1 hpt (C.rhoWedgeOp s p) y = C.rhoWedgeAdjointOp (-s) q y := by
  apply C.formPair_unique hp1 hpt
  intro x
  exact (C.formTranspose_pair hp1 hpt _ y x).trans (C.rhoWedgeAdjointOp_pair y x).symm

end Bost.Lafforgue.Chart
