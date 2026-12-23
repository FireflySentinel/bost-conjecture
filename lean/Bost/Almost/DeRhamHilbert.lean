module

public import Bost.Almost.GraphAction
public import Bost.Lafforgue.Dirac.Clifford
public import Bost.LocallyCompact.KasparovCycle
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open Bost.Analytic MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

set_option Elab.async false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance deRhamHilbertExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def zeroWeightedEquiv : C.wLp 0 2 ≃ₗᵢ[ℂ] Lp (Lam V) 2 C.vol :=
  ⟨C.wEquiv 0 2, fun _ => rfl⟩

theorem chartAct_zero_norm (g : Q) (x : C.wLp 0 2) :
    ‖C.chartAct 0 2 g x‖ = ‖x‖ := by
  have h (g : Q) (x : C.wLp 0 2) : ‖C.chartAct 0 2 g x‖ ≤ ‖x‖ := by
    change ‖C.actLin 0 2 g x‖ ≤ ‖x‖
    simpa only [abs_zero,zero_mul,Real.exp_zero,one_mul] using C.chartAct_norm 0 2 g x
  refine le_antisymm (h g x) ?_
  have he : C.chartAct 0 2 g⁻¹ (C.chartAct 0 2 g x) = x :=
    (C.chartActEquiv 0 2 g).symm_apply_apply x
  simpa only [he] using h g⁻¹ (C.chartAct 0 2 g x)

def deRhamHilbertAct (g : Q) : Lp (Lam V) 2 C.vol ≃ₗᵢ[ℂ] Lp (Lam V) 2 C.vol :=
  (C.zeroWeightedEquiv.symm.trans ⟨(C.chartActEquiv 0 2 g).toLinearEquiv,C.chartAct_zero_norm g⟩).trans
    C.zeroWeightedEquiv

theorem deRhamHilbertAct_continuous (x : Lp (Lam V) 2 C.vol) :
    Continuous fun g : Q => C.deRhamHilbertAct g x :=
  C.zeroWeightedEquiv.continuous.comp (C.continuous_chartAct 0 2 ENNReal.ofNat_ne_top (C.zeroWeightedEquiv.symm x))

section TransportAction

variable {G X Y : Type*} [Monoid G] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (e : X ≃ₗᵢ[ℂ] Y) (ρ : G →* (X ≃L[ℂ] X))

private theorem isometricAction_transport_one (x : Y) : e (ρ 1 (e.symm x))=x :=
  (congrArg e (DFunLike.congr_fun (map_one ρ) (e.symm x))).trans (e.apply_symm_apply x)

private theorem isometricAction_transport_mul (g h : G) (x : Y) :
    e (ρ (g*h) (e.symm x))=e (ρ g (e.symm (e (ρ h (e.symm x))))) := by
  calc
    e (ρ (g*h) (e.symm x))=e (ρ g (ρ h (e.symm x))) :=
      congrArg e (DFunLike.congr_fun (map_mul ρ g h) (e.symm x))
    _=e (ρ g (e.symm (e (ρ h (e.symm x))))) :=
      congrArg (fun y => e (ρ g y)) (e.symm_apply_apply (ρ h (e.symm x))).symm

end TransportAction

theorem deRhamHilbertAct_one (x : Lp (Lam V) 2 C.vol) : C.deRhamHilbertAct 1 x = x :=
  isometricAction_transport_one C.zeroWeightedEquiv (C.formWeightedAction 0 2 ENNReal.ofNat_ne_top).action x

theorem deRhamHilbertAct_mul (g h : Q) (x : Lp (Lam V) 2 C.vol) :
    C.deRhamHilbertAct (g*h) x = C.deRhamHilbertAct g (C.deRhamHilbertAct h x) :=
  isometricAction_transport_mul C.zeroWeightedEquiv (C.formWeightedAction 0 2 ENNReal.ofNat_ne_top).action g h x

local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamHilbertInnerProductSpace : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamHilbertCompleteSpace : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

def deRhamHilbertModule : HilbertModule ℂ ℂ where
  V := L2
  right := ContinuousLinearMap.lsmul ℂ ℂ
  right_mul b c x := by change (b*c) • x = c • b • x; rw [mul_comm,mul_smul]
  right_bound := norm_smul_le
  inner := inner ℂ
  inner_add := inner_add_right
  inner_smul := fun r x y => inner_smul_right x y r
  inner_right x y b := by change ⟪x,b • y⟫_ℂ = _; rw [inner_smul_right,mul_comm]
  inner_star x y := inner_conj_symm (𝕜 := ℂ) y x
  inner_positive x := by
    refine ⟨(‖x‖:ℂ),?_⟩
    rw [inner_self_eq_norm_sq_to_K,pow_two]
    change (‖x‖:ℂ) * (‖x‖:ℂ) = star (‖x‖:ℂ) * (‖x‖:ℂ)
    rw [Complex.star_def,Complex.conj_ofReal]
  inner_norm x := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg x)]
  inner_bound := norm_inner_le_norm

def deRhamEquivariantModule :
    EquivariantHilbertModule (IsometricAction.trivial : IsometricAction ℂ Q ℂ) where
  hilbert := C.deRhamHilbertModule
  act := C.deRhamHilbertAct
  act_one := C.deRhamHilbertAct_one
  act_mul := C.deRhamHilbertAct_mul
  act_right g x b := (C.deRhamHilbertAct g).map_smul b x
  act_inner g x y := (C.deRhamHilbertAct g).inner_map_map x y

instance : C.deRhamEquivariantModule.StronglyContinuous :=
  ⟨C.deRhamHilbertAct_continuous⟩

end Bost.Lafforgue.Chart
