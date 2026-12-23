module

public import Bost.MeyerNest.DeRhamStabilizerFixed
public import Bost.MeyerNest.DeRhamStabilizerEven
public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.DeRhamHilbertCutoff
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public noncomputable section

open Set MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

theorem starProjection_eq_rankOne_of_eq_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (v : H) (hv : ‖v‖ = 1) (hK : K = ℂ ∙ v) (x : H) :
    K.starProjection x = InnerProductSpace.rankOne ℂ v v x := by
  subst hK
  simp [Submodule.starProjection_singleton, hv]

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance stabilizerExponentP : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerInnerP : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerCompleteP : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def deRhamKernelUnit : L2 := ((‖C.twistedHarmonicVector hs‖⁻¹ : ℝ) : ℂ) • C.twistedHarmonicVector hs

theorem deRhamKernelUnit_norm : ‖C.deRhamKernelUnit hs‖ = 1 := by
  have h₀ : C.twistedHarmonicVector hs ≠ 0 := by
    intro h
    have he := C.twistedHarmonicVector_coefficient hs
    rw [h,_root_.map_zero] at he
    exact zero_ne_one he
  unfold deRhamKernelUnit
  rw [norm_smul,Complex.norm_real,norm_inv,norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)

theorem deRhamKernelUnit_even : C.deRhamParityOperator (C.deRhamKernelUnit hs) = C.deRhamKernelUnit hs := by
  change C.deRhamHilbertParity (C.deRhamKernelUnit hs) = C.deRhamKernelUnit hs
  unfold deRhamKernelUnit
  exact (C.deRhamHilbertParity.map_smul _ _).trans (congrArg _ (C.twistedHarmonicVector_even hs))

theorem deRhamKernelUnit_fixed (g : Q) (hg : g • (0 : V) = 0) :
    C.deRhamHilbertAct g (C.deRhamKernelUnit hs) = C.deRhamKernelUnit hs := by
  unfold deRhamKernelUnit
  exact ((C.deRhamHilbertAct g).map_smul _ _).trans (congrArg _ (C.twistedHarmonicVector_fixed hs g hg))

theorem deRhamKernelUnit_span : Dirac.pker (C.twistedDirac hs) = ℂ ∙ C.deRhamKernelUnit hs := by
  rw [C.twistedDirac_kernel hs]
  symm
  unfold deRhamKernelUnit
  apply Submodule.span_singleton_smul_eq
  refine isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero ?_))
  intro h
  have he := C.deRhamKernelUnit_norm hs
  simp [deRhamKernelUnit,h] at he

theorem deRhamHilbertPhase_unit_square : C.deRhamHilbertPhase hs * C.deRhamHilbertPhase hs =
    1 - InnerProductSpace.rankOne ℂ (C.deRhamKernelUnit hs) (C.deRhamKernelUnit hs) := by
  rw [C.deRhamHilbertPhase_square hs]
  congr 1
  let K := Dirac.pker (C.twistedDirac hs)
  let : CompleteSpace K := (Dirac.isClosed_pker (C.twistedDirac_selfAdjoint hs).isClosed).completeSpace_coe
  let v := C.deRhamKernelUnit hs
  apply ContinuousLinearMap.ext
  intro x
  exact Dirac.starProjection_eq_rankOne_of_eq_span K v (C.deRhamKernelUnit_norm hs)
    (C.deRhamKernelUnit_span hs) x

theorem deRhamHilbertPhase_on_unit : C.deRhamHilbertPhase hs (C.deRhamKernelUnit hs) = 0 := by
  let F := C.deRhamHilbertPhase hs
  let v := C.deRhamKernelUnit hs
  have h := congrArg (fun T : L2 →L[ℂ] L2 => T v) (C.deRhamHilbertPhase_unit_square hs)
  change F (F v) = v - ⟪v,v⟫_ℂ • v at h
  have hv₁ : ⟪v,v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,show ‖v‖ = 1 from C.deRhamKernelUnit_norm hs]
    simp
  rw [hv₁,one_smul,sub_self] at h
  have h' := Dirac.sa_inner' (C.deRhamHilbertPhase_selfAdjoint hs) (F v) v
  rw [h,inner_zero_left] at h'
  exact inner_self_eq_zero.mp h'.symm

end Bost.Lafforgue.Chart
