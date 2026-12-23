module

public import Bost.KK.Excision.Frame
public import Bost.KK.BottCycle

@[expose] public noncomputable section

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Criterion.Universal.HilbertTensor.hilb

open ContinuousLinearMap CategoryTheory TopologicalSpace Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator

namespace Bost.KK.Excision

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford BottTensor
  Suspension BottCycle

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (J : Obj.{u} ℂ G) (w : Frame)

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "A" => J.alg.carrier
local notation "M₀" => selfHilbertModule (𝕜 := ℂ) (B := J.alg.carrier)
local notation "L" => HilbertTensor.hilb (𝕜 := ℂ) M₀ H
local notation "J₀" => openCube 8
local notation "Q" => c0Module (And.left (And.right J.admissible)) L J₀

local instance : Fact (IsCStar ℂ A) := ⟨J.admissible.2.1⟩

local instance : (selfEquivariantModule J.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := J.alg.action) x⟩

local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

local instance : StarRing (Q).adjointable := Suspension.c0Module_starRing _ _ _

def frameAt (x : openCube 8) : (L).adjointable :=
  BottCycle.matrixAmp J (cliffLinear ℂ (w.w x))

theorem continuous_frameAt : Continuous (frameAt J w) :=
  (BottCycle.matrixAmp_continuous J).comp (continuous_cliffLinear.comp w.continuous)

theorem frameAt_norm_le (x : openCube 8) : ‖(frameAt J w x).val‖ ≤ 1 := by
  refine (BottCycle.matrixAmp_norm_le J _).trans ?_
  have h := norm_cliffLinear_sq (w.w x)
  have h1 := w.radius_le x
  exact le_of_sq_le_sq (by rw [pow_two, h, one_pow]; exact h1) zero_le_one

theorem frameAt_star (x : openCube 8) : star (frameAt J w x) = frameAt J w x := by
  rw [frameAt, ← map_star, cliffLinear_star]

def frameBounded : J₀ →ᵇ ((L).V →L[ℂ] (L).V) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (frameAt J w x).val)
    (continuous_subtype_val.comp (continuous_frameAt J w)) 1 (frameAt_norm_le J w)

theorem frame_adjoint : (Q).IsAdjoint (field (frameBounded J w)) (field (frameBounded J w)) :=
  isAdjoint_field J.admissible.2.1 fun x => by
    change (L).IsAdjoint (frameAt J w x).val (frameAt J w x).val
    have h := (L).isAdjoint_star (frameAt J w x)
    rwa [frameAt_star] at h

def frameOperator : (Q).adjointable :=
  ⟨field (frameBounded J w), field (frameBounded J w), frame_adjoint J w⟩

theorem frameOperator_star : star (frameOperator J w) = frameOperator J w :=
  Subtype.ext (((Q).isAdjoint_star (frameOperator J w)).unique (frame_adjoint J w))

theorem ringHom_anticommute {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) {a b : R} (h : a * b = -(b * a)) : φ a * φ b = -(φ b * φ a) :=
  (map_mul φ a b).symm.trans
    ((congrArg φ h).trans ((map_neg φ _).trans (congrArg Neg.neg (map_mul φ b a))))

theorem frameOperator_odd : BottCycle.grading J * frameOperator J w =
    -(frameOperator J w * BottCycle.grading J) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_)
  have h : BottCycle.matrixAmp J (parity ℂ) * frameAt J w x =
      -(frameAt J w x * BottCycle.matrixAmp J (parity ℂ)) :=
    ringHom_anticommute (BottCycle.matrixAmp J) (parity_cliffLinear ℂ (w.w x))
  exact congrArg (fun T : (L).adjointable => T.val (v x)) h

theorem frameOperator_commute (a : A) :
    (frameOperator J w).val * BottCycle.representation J a =
      BottCycle.representation J a * (frameOperator J w).val := by
  refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
  exact congrArg (fun T : (L).adjointable => T.val (v x))
    (BottCycle.matrixAmp_commute_repBase J (cliffLinear ℂ (w.w x)) a).eq

theorem frameAt_square (x : openCube 8) :
    (frameAt J w x).val * (frameAt J w x).val - 1 =
      ((radiusSq (w.w x) - 1 : ℝ) : ℂ) • 1 := by
  have h : frameAt J w x * frameAt J w x = (radiusSq (w.w x) : ℂ) • 1 := by
    rw [frameAt, ← map_mul, cliffLinear_square, map_smul, map_one]
    rfl
  have h' := congrArg Subtype.val h
  change (frameAt J w x).val * (frameAt J w x).val = (radiusSq (w.w x) : ℂ) • 1 at h'
  rw [h', Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

theorem tendsto_sub_one_smul {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : X → ℝ} {l : Filter X} (h : Tendsto f l (𝓝 1)) (T : E) :
    Tendsto (fun x => ((f x - 1 : ℝ) : ℂ) • T) l (𝓝 0) := by
  have h' := ((Complex.continuous_ofReal.tendsto _).comp (h.sub_const 1)).smul_const T
  rw [sub_self, Complex.ofReal_zero, zero_smul] at h'
  exact h'

def frameDefect (a : A) : C₀(J₀, (L).V →L[ℂ] (L).V) where
  toFun x := ((radiusSq (w.w x) - 1 : ℝ) : ℂ) • (BottCycle.repBase J a).val
  continuous_toFun := by
    have h : Continuous fun x => radiusSq (w.w x) :=
      continuous_finsetSum _ fun k _ => ((_root_.continuous_apply k).comp w.continuous).pow 2
    exact (Complex.continuous_ofReal.comp (h.sub continuous_const)).smul continuous_const
  zero_at_infty' := tendsto_sub_one_smul w.boundary (BottCycle.repBase J a).val

theorem frameDefect_apply (a : A) (x : openCube 8) :
    frameDefect J w a x = ((radiusSq (w.w x) - 1 : ℝ) : ℂ) • (BottCycle.repBase J a).val := rfl

theorem frameOperator_square (a : A) :
    ((frameOperator J w).val * (frameOperator J w).val - 1) * BottCycle.representation J a ∈
      (Q).compactOperators := by
  have he : ((frameOperator J w).val * (frameOperator J w).val - 1) *
      BottCycle.representation J a = field (toBCFCLM (𝕜 := ℂ) (frameDefect J w a)) := by
    refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
    change ((frameAt J w x).val * (frameAt J w x).val - 1)
        ((BottCycle.repBase J a).val (v x)) =
      ((radiusSq (w.w x) - 1 : ℝ) : ℂ) • (BottCycle.repBase J a).val (v x)
    exact congrArg (fun S : (L).V →L[ℂ] (L).V => S ((BottCycle.repBase J a).val (v x)))
      (frameAt_square J w x)
  exact (congrArg (fun S => S ∈ (Q).compactOperators) he).mpr
    (field_mem_compact J.admissible.2.1 (M := L) (Y := J₀) (frameDefect J w a) fun x =>
      (congrArg (fun S : (L).V →L[ℂ] (L).V => S ∈ (L).compactOperators) (frameDefect_apply J w a x)).mpr
        (Submodule.smul_mem _ _ (BottCycle.repBase_compact J a)))

theorem act_act_inv {R : Type*} [NonUnitalNormedRing R] [StarRing R] [CStarRing R] [NormedSpace ℂ R]
    {Γ : Type*} [Group Γ] {α : IsometricAction ℂ Γ R} (E : EquivariantHilbertModule α) (g : Γ)
    (y : E.hilbert.V) : E.act g (E.act g⁻¹ y) = y := by
  rw [← E.act_mul, mul_inv_cancel, E.act_one]

theorem frameOperator_invariant (g : G) :
    (BottCycle.moduleE J).translateMap g (frameOperator J w).val = (frameOperator J w).val := by
  refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun x => ?_
  change (BottCycle.tensorModule J).act g ((BottCycle.matrixAmp J (cliffLinear ℂ (w.w x))).val
    ((BottCycle.tensorModule J).act g⁻¹ (v x))) =
    (BottCycle.matrixAmp J (cliffLinear ℂ (w.w x))).val (v x)
  exact (BottCycle.matrixAmp_act J g (cliffLinear ℂ (w.w x)) _).trans
    (congrArg (BottCycle.matrixAmp J (cliffLinear ℂ (w.w x))).val
      (act_act_inv (BottCycle.tensorModule J) g (v x)))

theorem frame_admissible :
    (BottCycle.bottCycle J).toKasparovCycle.admissibleOperator (frameOperator J w) := by
  refine ⟨frameOperator_odd J w, fun a => ?_, frameOperator_square J w, fun a => ?_,
    fun g a => ?_⟩
  · have h : (frameOperator J w).val * BottCycle.representation J a -
        BottCycle.representation J a * (frameOperator J w).val = 0 :=
      sub_eq_zero.mpr (frameOperator_commute J w a)
    exact h ▸ Submodule.zero_mem _
  · have h : (frameOperator J w).val - (star (frameOperator J w)).val = 0 := by
      rw [frameOperator_star, sub_self]
    change ((frameOperator J w).val - (star (frameOperator J w)).val) *
      BottCycle.representation J a ∈ (Q).compactOperators
    exact (congrArg (fun S => S * BottCycle.representation J a ∈ (Q).compactOperators) h).mpr
      ((congrArg (fun S => S ∈ (Q).compactOperators) (zero_mul _)).mpr (Submodule.zero_mem _))
  · have h : (BottCycle.moduleE J).translateMap g (frameOperator J w).val -
        (frameOperator J w).val = 0 := by rw [frameOperator_invariant, sub_self]
    change ((BottCycle.moduleE J).translateMap g (frameOperator J w).val -
      (frameOperator J w).val) * BottCycle.representation J a ∈ (Q).compactOperators
    exact (congrArg (fun S => S * BottCycle.representation J a ∈ (Q).compactOperators) h).mpr
      ((congrArg (fun S => S ∈ (Q).compactOperators) (zero_mul _)).mpr (Submodule.zero_mem _))

end Bost.KK.Excision
