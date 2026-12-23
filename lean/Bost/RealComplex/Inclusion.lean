module

public import Bost.Analytic.Unitization
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic WithLp

namespace Bost.RealComplex

variable (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V]
    [SMulCommClass ℂ V V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ V V]
    [SMulCommClass ℝ V V]

instance (priority := high) unitizationRealAlgebra (W : Type*) [NonUnitalNormedRing W]
    [NormedSpace ℂ W] [IsScalarTower ℂ W W] [SMulCommClass ℂ W W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [IsScalarTower ℝ W W] [SMulCommClass ℝ W W] :
    NormedAlgebra ℝ (BanachUnitization ℂ W) :=
  { (inferInstance : Algebra ℝ (BanachUnitization ℂ W)) with
    norm_smul_le := fun r x => by
      rw [← algebraMap_smul ℂ r x, norm_smul]
      exact le_of_eq (congrArg (· * ‖x‖) (Complex.norm_real r)) }

def realIdeal : V →ₙₐ[ℝ] BanachUnitization ℂ V where
  toFun := includeIdeal ℂ
  map_smul' r x := by
    change includeIdeal ℂ (r • x) = r • includeIdeal ℂ x
    rw [← algebraMap_smul ℂ r x, map_smul]
    exact algebraMap_smul ℂ r (includeIdeal ℂ x)
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _

def incHom : BanachUnitization ℝ V →ₐ[ℝ] BanachUnitization ℂ V :=
  (Unitization.lift (realIdeal V)).comp (unitizationAlgEquiv ℝ).toAlgHom

theorem incHom_apply (z : BanachUnitization ℝ V) :
    incHom V z = toLp 1 ⟨(((ofLp z).fst : ℝ) : ℂ), (ofLp z).snd⟩ := by
  apply (WithLp.equiv 1 (Unitization ℂ V)).injective
  refine Unitization.ext ?_ ?_
  · change ((ofLp z).fst : ℂ) + 0 = ((ofLp z).fst : ℂ)
    exact add_zero _
  · change 0 + (ofLp z).snd = (ofLp z).snd
    exact zero_add _

theorem incHom_norm (z : BanachUnitization ℝ V) : ‖incHom V z‖ = ‖z‖ := by
  rw [incHom_apply, unitization_norm_def, unitization_norm_def]
  change ‖(((ofLp z).fst : ℝ) : ℂ)‖ + ‖(ofLp z).snd‖ = ‖(ofLp z).fst‖ + ‖(ofLp z).snd‖
  rw [Complex.norm_real]

theorem incHom_isometry : Isometry (incHom V) :=
  AddMonoidHomClass.isometry_of_norm _ (incHom_norm V)

def inc : BanachUnitization ℝ V →A[ℝ] BanachUnitization ℂ V :=
  ⟨incHom V, (incHom_isometry V).continuous⟩

def augC : BanachUnitization ℂ V →A[ℝ] ℂ :=
  ⟨(scalarQuotient ℂ («I» := V)).toAlgHom.restrictScalars ℝ, (scalarQuotient ℂ («I» := V)).cont⟩

def secC : ℂ →A[ℝ] BanachUnitization ℂ V :=
  ⟨(scalarSection ℂ («I» := V)).toAlgHom.restrictScalars ℝ, (scalarSection ℂ («I» := V)).cont⟩

def incQ : ℝ →A[ℝ] ℂ := ⟨Algebra.ofId ℝ ℂ, continuous_algebraMap ℝ ℂ⟩

theorem aug_square : (augC V).comp (inc V) = incQ.comp (scalarQuotient ℝ («I» := V)) := by
  apply ContinuousAlgHom.ext
  intro z
  change (ofLp (incHom V z)).fst = (((ofLp z).fst : ℝ) : ℂ)
  rw [incHom_apply]

omit [IsScalarTower ℝ V V] [SMulCommClass ℝ V V] in
theorem aug_section : (augC V).comp (secC V) = ContinuousAlgHom.id ℝ ℂ := by
  apply ContinuousAlgHom.ext
  intro z
  exact DFunLike.congr_fun (scalarQuotient_section ℂ («I» := V)) z

theorem aug_lift (e : BanachUnitization ℂ V) (h : augC V e = 0) :
    ∃ a, scalarQuotient ℝ («I» := V) a = 0 ∧ inc V a = e := by
  refine ⟨includeIdeal ℝ (ofLp e).snd, rfl, ?_⟩
  change incHom V (includeIdeal ℝ (ofLp e).snd) = e
  rw [incHom_apply]
  apply (WithLp.equiv 1 (Unitization ℂ V)).injective
  refine Unitization.ext ?_ rfl
  change ((0 : ℝ) : ℂ) = (ofLp e).fst
  rw [Complex.ofReal_zero]
  exact h.symm

end Bost.RealComplex
