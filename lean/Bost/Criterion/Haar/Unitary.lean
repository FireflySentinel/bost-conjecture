module

public import Bost.Criterion.Universal.StabilizationModule
public import Bost.LocallyCompact.HaarUntwistingK

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

abbrev trivialV : GHilbertSpace 𝕜 G where
  H := V.H
  U := 1
  isUnitary _ := one_mem _
  continuous _ := continuous_const
  unit := V.unit
  norm_unit := V.norm_unit

local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "t" => tmul (𝕜 := 𝕜) B V.H

theorem trivial_tmul (g : G) (v : V.H) (b : B) :
    (P) g ((t) v b) = (t) v (X.alg.action g b) :=
  actionCLM_tmul (trivialV V) X g v b

def unitaryCLM (g : G) : (M).V →L[𝕜] (M).V := (S) g * (P) g⁻¹

local notation "R" => unitaryCLM V X

theorem unitary_tmul (g : G) (v : V.H) (b : B) :
    (R) g ((t) v b) = (t) (V.U g v) b := by
  rw [unitaryCLM, mul_apply_eq_comp, trivial_tmul, actionCLM_tmul,
    ← X.alg.action.mul_apply, mul_inv_cancel, X.alg.action.one_apply]

theorem unitary_mul (g h : G) : (R) (g*h) = (R) g * (R) h := by
  apply ext_tmul
  intro v b
  rw [mul_apply_eq_comp, unitary_tmul, unitary_tmul, unitary_tmul, map_mul, mul_apply_eq_comp]

theorem unitary_one : (R) 1 = 1 := by
  rw [unitaryCLM,inv_one,actionCLM_one,actionCLM_one,mul_one]

theorem unitary_left (g : G) : (R) g * (P) g = (S) g := by
  rw [unitaryCLM,mul_assoc,← actionCLM_mul,inv_mul_cancel,actionCLM_one,mul_one]

theorem unitary_right (g h : G) : (S) g⁻¹ * (R) (g*h) = (R) h * (P) g⁻¹ := by
  apply ext_tmul
  intro v b
  simp only [mul_apply_eq_comp, actionCLM_tmul, unitary_tmul]
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left]
  rfl

theorem unitary_inner (g : G) (x y : (M).V) :
    (M).inner ((R) g x) ((R) g y) = (M).inner x y := by
  rw [unitaryCLM, mul_apply_eq_comp,mul_apply_eq_comp,actionCLM_inner]
  exact (congrArg (X.alg.action g) (actionCLM_inner (trivialV V) X g⁻¹ x y)).trans
    (by rw [← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply])

theorem unitary_adjoint (g : G) : (M).IsAdjoint ((R) g) ((R) g⁻¹) := by
  intro x y
  rw [← unitary_inner V X g x ((R) g⁻¹ y),← mul_apply_eq_comp,← unitary_mul,mul_inv_cancel,
    unitary_one]
  rfl

def unitaryAdj (g : G) : (M).adjointable := ⟨(R) g, (R) g⁻¹, unitary_adjoint V X g⟩

theorem unitaryAdj_star (g : G) : star (unitaryAdj V X g) = unitaryAdj V X g⁻¹ :=
  Subtype.ext (((M).isAdjoint_star (unitaryAdj V X g)).unique (unitary_adjoint V X g))

theorem unitary_norm (g : G) (x : (M).V) : ‖(R) g x‖ = ‖x‖ :=
  ((actionIso V X g).norm_map ((P) g⁻¹ x)).trans ((actionIso (trivialV V) X g⁻¹).norm_map x)

theorem unitaryAdj_le (g : G) : ‖unitaryAdj V X g‖ ≤ 1 :=
  opNorm_le_bound ((R) g) zero_le_one fun x => by rw [unitary_norm,one_mul]

theorem unitary_continuous (x : (M).V) : Continuous fun g => (R) g x := by
  apply continuous_orbits_of_dense_span (R) (fun g =>
    AddMonoidHomClass.isometry_of_norm ((R) g) (unitary_norm V X g)) (dense_span_tmul (𝕜 := 𝕜) B V.H) _ x
  rintro _ ⟨⟨v,b⟩,rfl⟩
  exact (((t).flip b).continuous.comp (V.continuous v)).congr fun g => (unitary_tmul V X g v b).symm

end Bost.Criterion.Haar
