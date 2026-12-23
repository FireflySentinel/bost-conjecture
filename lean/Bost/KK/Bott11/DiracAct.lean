module

public import Bost.KK.Bott11.DiracHom
public import Bost.KK.Bott11.DiracCompact
public import Bost.KK.RealCStar.Adjointable

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction ENNReal

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

theorem exists_plane_unit : ∃ x : Plane.EucL2 ℝ, ‖x‖ = 1 := by
  let s := Metric.ball (0 : Plane.Euc) 1
  have hmeas : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hfin : volume s ≠ ∞ := measure_ball_lt_top.ne
  have hpos : 0 < volume s := Metric.measure_ball_pos volume 0 zero_lt_one
  have hn : ‖(indicatorConstLp 2 hmeas hfin (1 : ℝ) : Plane.EucL2 ℝ)‖ ≠ 0 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin) _).ne'
  exact ⟨_, norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.1 hn)⟩

theorem exists_spinor_unit : ∃ v : Plane.HS ℝ, ‖v‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_plane_unit
  refine ⟨PiLp.single (β := fun _ : Plane.Spin => Plane.EucL2 ℝ) 2 0 x, ?_⟩
  simpa using hx

def spinorUnit : Plane.HS ℝ := exists_spinor_unit.choose

theorem norm_spinorUnit : ‖spinorUnit‖ = 1 := exists_spinor_unit.choose_spec

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

instance : TopologicalSpace.SeparableSpace (Plane.HS ℝ) := by infer_instance

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local notation "B₀" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B₀)
local notation "H" => Plane.HS ℝ
local notation "L" => HilbertTensor.hilb M H
local notation "W" => C₀(Plane.Euc, B₀)

local instance actFact : Fact (IsCStar ℝ B₀) := ⟨X.admissible.2.1⟩

local instance actStar : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

abbrev diracModule : EquivariantHilbertModule X.alg.action :=
  BottScalarCycle.tensorModule X H spinorUnit norm_spinorUnit

attribute [local irreducible] rho flipOp

theorem flipOp_act (g : G) (z : (L).V) :
    (diracModule X).act g (flipOp X z) = flipOp X ((diracModule X).act g z) := by
  unfold flipOp
  exact BottScalarCycle.matrixAmp_act X H spinorUnit norm_spinorUnit g (Plane.reflection ℝ) z

def actCLM (g : G) : B₀ →L[ℝ] B₀ :=
  LinearMap.mkContinuous
    { toFun := X.alg.action g
      map_add' := map_add (X.alg.action g)
      map_smul' := X.alg.action.smul_toMonoidHom g } 1
    (fun b => by
      change ‖X.alg.action g b‖ ≤ 1 * ‖b‖
      rw [X.alg.action.norm_apply, one_mul])

def actValue (g : G) (h : W) : W where
  toFun s := actCLM X g (h s)
  continuous_toFun := (actCLM X g).continuous.comp h.continuous
  zero_at_infty' := by
    have hc := (actCLM X g).continuous.tendsto 0
    rw [map_zero] at hc
    exact hc.comp h.zero_at_infty'

def actValueCLM (g : G) : W →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := actValue X g
      map_add' := fun a b => ZeroAtInftyContinuousMap.ext fun s => map_add (actCLM X g) (a s) (b s)
      map_smul' := fun r a => ZeroAtInftyContinuousMap.ext fun s => map_smul (actCLM X g) r (a s) } 1
    (fun h => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg h)).2 fun s =>
        (X.alg.action.norm_apply g (h s)).trans_le (h.toBCF.norm_coe_le_norm s))

theorem act_elementary (g : G) (φ : C₀(Plane.Euc, ℝ)) (b : B₀) (z : (L).V) :
    (diracModule X).act g (rho X (scalarCoefficientSection φ b) z) =
      rho X (scalarCoefficientSection φ (X.alg.action g b)) ((diracModule X).act g z) := by
  rw [rho_elementary, rho_elementary]
  change (diracModule X).act g ((BottScalarCycle.matrixAmp X H (Plane.rep ℝ φ.toBCF)).val
      ((BottScalarCycle.repBase X H b).val z)) =
    (BottScalarCycle.matrixAmp X H (Plane.rep ℝ φ.toBCF)).val
      ((BottScalarCycle.repBase X H (X.alg.action g b)).val ((diracModule X).act g z))
  rw [BottScalarCycle.matrixAmp_act, BottScalarCycle.repBase_act]

theorem rho_act (g : G) (h : W) (z : (L).V) :
    (diracModule X).act g (rho X h z) = rho X (actValueCLM X g h) ((diracModule X).act g z) := by
  refine rho_induction X (fun h => (diracModule X).act g (rho X h z) =
    rho X (actValueCLM X g h) ((diracModule X).act g z)) ?_ ?_ ?_ h
  · exact isClosed_eq
      (((diracModule X).act g).continuous.comp ((continuous_rho X).clm_apply continuous_const))
      (((continuous_rho X).comp (actValueCLM X g).continuous).clm_apply continuous_const)
  · intro f f' hf hf'
    rw [rho_add, map_add (actValueCLM X g), rho_add, add_apply, add_apply, map_add, hf, hf']
  · intro φ b
    have e : actValueCLM X g (scalarCoefficientSection φ b) =
        scalarCoefficientSection φ (X.alg.action g b) :=
      ZeroAtInftyContinuousMap.ext fun s => X.alg.action.smul_toMonoidHom g (φ s) b
    rw [e]
    exact act_elementary X g φ b z

theorem diracValue_act (g : G) (a : sub X) (z : (L).V) :
    (diracModule X).act g (diracValue X a z) =
      diracValue X (subAction X g a) ((diracModule X).act g z) := by
  have he : actValueCLM X g (evenPart X a) = evenPart X (subAction X g a) :=
    ZeroAtInftyContinuousMap.ext fun s => (evenPart_act X g a s).symm
  have ho : actValueCLM X g (oddPart X a) = oddPart X (subAction X g a) :=
    ZeroAtInftyContinuousMap.ext fun s => (oddPart_act X g a s).symm
  change (diracModule X).act g (rho X (evenPart X a) z + rho X (oddPart X a) (flipOp X z)) =
    rho X (evenPart X (subAction X g a)) ((diracModule X).act g z) +
      rho X (oddPart X (subAction X g a)) (flipOp X ((diracModule X).act g z))
  rw [map_add, rho_act, rho_act, flipOp_act, he, ho]

theorem diracValue_translateMap (g : G) (a : sub X) :
    (diracModule X).translateMap g (diracValue X a) = diracValue X (subAction X g a) := by
  refine ContinuousLinearMap.ext fun z => ?_
  change (diracModule X).act g (diracValue X a ((diracModule X).act g⁻¹ z)) =
    diracValue X (subAction X g a) z
  rw [diracValue_act, ← (diracModule X).act_mul, mul_inv_cancel, (diracModule X).act_one]

theorem operatorValue_translateMap (g : G) :
    (diracModule X).translateMap g (operatorValue X) = operatorValue X :=
  congrArg Subtype.val
    (BottScalarCycle.amp_equivariant X H spinorUnit norm_spinorUnit g (Plane.F ℝ))

theorem norm_diracValue_le (a : sub X) : ‖diracValue X a‖ ≤ ‖a‖ := by
  let : CStarRing (L).adjointable := adjointableCStarRing L
  let : CompleteSpace (L).adjointable := adjointableCompleteSpace L
  exact RealCStar.norm_map_le (RealCStar.adjointable_isCStar (𝕜 := ℝ) L) (diracHom X) a

end Bost.KK.Bott11
