module

public import Bost.Amenable.HigsonKasparovStageLift

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V
local notation "α" => P.obj.alg.action
local notation "αC" => E.normContinuousEndomorphismAction
local notation "val" => E.normContinuousEndomorphism

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem act_adjoint (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (g : G) (x y : V) :
    E.hilbert.inner (E.act g x) y = E.hilbert.inner x (E.act g⁻¹ y) := by
  have h := E.act_inner g x (E.act g⁻¹ y)
  rwa [← E.act_mul, mul_inv_cancel, E.act_one, hD] at h

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem operator_adjoint (T : C) (x y : V) :
    E.hilbert.inner ((val T).val x) y = E.hilbert.inner x ((val (star T)).val y) :=
  E.hilbert.isAdjoint_star (val T) x y

omit [MeasurableSpace G] [BorelSpace G] in
theorem operator_translate (g : G) (T : C) (x : V) :
    (val (αC g T)).val (E.act g x) = E.act g ((val T).val x) := by
  change E.act g ((val T).val (E.act g⁻¹ (E.act g x))) = _
  rw [← E.act_mul, inv_mul_cancel, E.act_one]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem supported_left (w : Root P) (z : A) : Supported w.cut (w.element * z) := by
  rw [Supported, ← mul_assoc, w.supported]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem supported_action (w : Root P) (g : G) :
    Supported (translateCut P g⁻¹ w.cut) (α g w.element) := by
  rw [Supported, ← action_central, ← map_mul, w.supported]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem supported_action_left (w : Root P) (g : G) (z : A) :
    Supported (translateCut P g⁻¹ w.cut) (α g w.element * z) := by
  rw [Supported, ← mul_assoc, supported_action w g]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem supported_right {k : C_c(P.space, ℝ)} {y : A} (h : Supported k y) (z : A) :
    Supported k (z * y) := by
  rw [Supported, ← mul_assoc, (central_commute P k z).eq, mul_assoc, h]

variable (c : Cutoff μ P) (τ : ExtensionLift P E)

structure StageData (P : ProperSupportedObject.{u,v} G) extends Root P where
  fixed : C_c(P.space, ℝ)
  fixed_nonneg (x : P.space) : 0 ≤ fixed x
  fixed_one (x : P.space) : fixed x * cut x = cut x

variable (w : StageData P)

def stageUnit : C := averaged c w.fixed τ (w.element * w.element)

def stageDamping : C := damping (stageUnit c τ w)

def stageMap (g : G) : A →L[ℂ] C :=
  (ContinuousLinearMap.mul ℂ C (stageDamping c τ w)).comp
    (((ContinuousLinearMap.mul ℂ C).flip (αC g (stageDamping c τ w))).comp
      ((averaged c w.fixed τ).comp
        (((ContinuousLinearMap.mul ℂ A).flip (α g w.element)).comp
          (ContinuousLinearMap.mul ℂ A w.element))))

omit [μ.IsMulLeftInvariant] in
theorem stageMap_apply (g : G) (a : A) :
    stageMap c τ w g a = stageDamping c τ w *
      (averaged c w.fixed τ (w.element * a * α g w.element) * αC g (stageDamping c τ w)) := rfl

omit [μ.IsMulLeftInvariant] in
theorem stageMap_value (g : G) (a : A) (x : V) :
    (val (stageMap c τ w g a)).val (E.act g x) =
      (val (stageDamping c τ w)).val
        ((val (averaged c w.fixed τ (w.element * a * α g w.element))).val
          (E.act g ((val (stageDamping c τ w)).val x))) := by
  change (val (stageDamping c τ w)).val
    ((val (averaged c w.fixed τ (w.element * a * α g w.element))).val
      ((val (αC g (stageDamping c τ w))).val (E.act g x))) = _
  rw [operator_translate]

omit [μ.IsMulLeftInvariant] in
theorem stageDamping_adjoint (x y : V) :
    E.hilbert.inner ((val (stageDamping c τ w)).val x) y =
      E.hilbert.inner x ((val (stageDamping c τ w)).val y) := by
  have h := operator_adjoint (stageDamping c τ w) x y
  rwa [stageDamping, damping_star] at h

omit [μ.IsMulLeftInvariant] in
theorem stageUnit_selfAdjoint : IsSelfAdjoint (stageUnit c τ w) := by
  have h : star (w.element * w.element) = w.element * w.element := by
    rw [star_mul, w.selfAdjoint]
  change star (averaged c w.fixed τ (w.element * w.element)) = _
  rw [← averaged_star, h]
  rfl

theorem stageMap_adjoint (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (g : G) (a : A)
    (x y : V) :
    E.hilbert.inner ((val (stageMap c τ w g a)).val (E.act g x)) y =
      E.hilbert.inner x
        ((val (stageMap c τ w g⁻¹ (α g⁻¹ (star a)))).val (E.act g⁻¹ y)) := by
  have hs : star (α g w.element) = α g w.element := by
    have h : α g (star w.element) = star (α g w.element) :=
      IsometricAction.PreservesStar.map_star g w.element
    rw [w.selfAdjoint] at h
    exact h.symm
  have hz : star (w.element * a * α g w.element) =
      α g w.element * (star a * w.element) := by
    rw [star_mul, star_mul, w.selfAdjoint, hs]
  have h1 : Supported w.cut (α g w.element * (star a * w.element)) := by
    refine supported_right (supported_right ?_ _) _
    exact w.supported
  have h2 := supported_action_left w.toRoot g (star a * w.element)
  have h3 := translate_averaged_supported c τ w.fixed_nonneg w.fixed_one g h1 h2
  have h4 : α g⁻¹ (α g w.element * (star a * w.element)) =
      w.element * α g⁻¹ (star a) * α g⁻¹ w.element := by
    rw [map_mul, map_mul, ← P.obj.alg.action.mul_apply, inv_mul_cancel, P.obj.alg.action.one_apply, ← mul_assoc]
  rw [h4] at h3
  set z := w.element * a * α g w.element with hzdef
  set r := stageDamping c τ w with hr
  set u := (val r).val y with hu
  have h5 : (val (αC g⁻¹ (averaged c w.fixed τ (α g w.element * (star a * w.element))))).val
      (E.act g⁻¹ u) = E.act g⁻¹
        ((val (averaged c w.fixed τ (α g w.element * (star a * w.element)))).val u) :=
    operator_translate _ _ _
  rw [stageMap_value, stageMap_value, stageDamping_adjoint, operator_adjoint, ← averaged_star,
    hz, act_adjoint hD, ← h5, h3, ← stageDamping_adjoint]

end Bost.Amenable.HigsonKasparov.ProperExtension
