module

public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public noncomputable section

open scoped TensorProduct BigOperators

namespace Bost.Analytic

universe u

variable (𝕜 V : Type u) [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

abbrev ScalarTensorFactor : Bool → Type u
  | false => 𝕜
  | true => V

instance (i : Bool) : NormedAddCommGroup (ScalarTensorFactor 𝕜 V i) :=
  match i with
  | false => inferInstanceAs (NormedAddCommGroup 𝕜)
  | true => inferInstanceAs (NormedAddCommGroup V)

instance (i : Bool) : NormedSpace 𝕜 (ScalarTensorFactor 𝕜 V i) :=
  match i with
  | false => inferInstanceAs (NormedSpace 𝕜 𝕜)
  | true => inferInstanceAs (NormedSpace 𝕜 V)

abbrev ProjectiveScalarTensor := ⨂[𝕜] i, ScalarTensorFactor 𝕜 V i

def scalarTensorCoordinates (a : 𝕜) (v : V) : ∀ i, ScalarTensorFactor 𝕜 V i
  | false => a
  | true => v

def scalarTensorMultiply : ContinuousMultilinearMap 𝕜 (ScalarTensorFactor 𝕜 V) V :=
  (show MultilinearMap 𝕜 (ScalarTensorFactor 𝕜 V) V from
    { toFun := fun f => (show 𝕜 from f false) • (show V from f true)
      map_update_add' := by
        intro _ f i x y
        cases i <;> simp [add_smul, smul_add]
      map_update_smul' := by
        intro _ f i c x
        cases i
        · simp only [Function.update_self, Function.update_of_ne (Bool.noConfusion : true ≠ false)]
          change (c * (x : 𝕜)) • (f true : V) = c • (x : 𝕜) • (f true : V)
          rw [mul_smul]
        · simp only [Function.update_self, Function.update_of_ne (Bool.noConfusion : false ≠ true)]
          exact smul_comm _ _ _ }).mkContinuous 1 fun f => by
    change ‖(show 𝕜 from f false) • (show V from f true)‖ ≤ 1 * ∏ i, ‖f i‖
    rw [one_mul, Fintype.prod_bool, norm_smul]
    exact (mul_comm _ _).le

def scalarTensorCollapse : ProjectiveScalarTensor 𝕜 V →L[𝕜] V :=
  PiTensorProduct.liftIsometry 𝕜 _ _ (scalarTensorMultiply 𝕜 V)

@[simp] theorem scalarTensorCollapse_tprod (f : ∀ i, ScalarTensorFactor 𝕜 V i) :
    scalarTensorCollapse 𝕜 V (PiTensorProduct.tprod 𝕜 f) = (show 𝕜 from f false) • (show V from f true) := by
  simp only [scalarTensorCollapse, PiTensorProduct.liftIsometry_apply_apply, PiTensorProduct.lift.tprod]
  rfl

def scalarTensorInsert : V →L[𝕜] ProjectiveScalarTensor 𝕜 V :=
  ((PiTensorProduct.tprodL 𝕜).toMultilinearMap.toLinearMap (scalarTensorCoordinates 𝕜 V 1 0) true).mkContinuous
    1 fun v => by
    change ‖PiTensorProduct.tprod 𝕜 (Function.update (scalarTensorCoordinates 𝕜 V 1 0) true v)‖ ≤ 1 * ‖v‖
    exact (PiTensorProduct.projectiveSeminorm_tprod_le _).trans (by
      rw [Fintype.prod_bool]; simp [scalarTensorCoordinates])

@[simp] theorem scalarTensorInsert_apply (v : V) :
    scalarTensorInsert 𝕜 V v = PiTensorProduct.tprod 𝕜 (scalarTensorCoordinates 𝕜 V 1 v) := by
  have h : Function.update (scalarTensorCoordinates 𝕜 V 1 0) true v = scalarTensorCoordinates 𝕜 V 1 v := by
    funext j
    cases j
    · rw [Function.update_of_ne (by decide : false ≠ true)]
      rfl
    · rw [Function.update_self]
      rfl
  change PiTensorProduct.tprod 𝕜 _ = _
  rw [h]

def projectiveScalarTensorIso : ProjectiveScalarTensor 𝕜 V ≃ₗᵢ[𝕜] V := by
  let F := scalarTensorCollapse 𝕜 V
  let R := scalarTensorInsert 𝕜 V
  have hFR (v : V) : F (R v) = v := by
    simp [F, R, scalarTensorCoordinates]
  have hRF (z : ProjectiveScalarTensor 𝕜 V) : R (F z) = z := by
    induction z using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod r f =>
      simp only [map_smul, F, R, scalarTensorCollapse_tprod, scalarTensorInsert_apply]
      apply congrArg (r • ·)
      let v := scalarTensorCoordinates 𝕜 V 1 (f true)
      have h : Function.update v false ((f false : 𝕜) • (1 : 𝕜)) = f := by
        funext i
        cases i
        · rw [Function.update_self]
          change (f false : 𝕜) • 1 = f false
          simp [smul_eq_mul]
        · rw [Function.update_of_ne (by decide : true ≠ false)]
          rfl
      have he := (PiTensorProduct.tprod 𝕜).map_update_smul v false (f false) 1
      have hv : Function.update v false (1 : 𝕜) = v := by
        change Function.update v false (v false) = v
        rw [Function.update_eq_self]
      rw [h, hv] at he
      exact he.symm
  let e : ProjectiveScalarTensor 𝕜 V ≃ₗ[𝕜] V :=
    { F.toLinearMap with invFun := R, left_inv := hRF, right_inv := hFR }
  apply LinearIsometryEquiv.ofBounds e
  · intro z
    change ‖F z‖ ≤ ‖z‖
    exact (PiTensorProduct.norm_eval_le_projectiveSeminorm _ z).trans
      (mul_le_of_le_one_left (norm_nonneg _) (MultilinearMap.mkContinuous_norm_le _ zero_le_one _))
  · intro v
    change ‖R v‖ ≤ ‖v‖
    rw [show R v = _ from scalarTensorInsert_apply 𝕜 V v]
    exact (PiTensorProduct.projectiveSeminorm_tprod_le _).trans (by
      rw [Fintype.prod_bool]; simp [scalarTensorCoordinates])

theorem completeSpace_projectiveScalarTensor [CompleteSpace V] : CompleteSpace (ProjectiveScalarTensor 𝕜 V) :=
  (projectiveScalarTensorIso 𝕜 V).toIsometryEquiv.completeSpace

def scalarTensorMap (T : V →L[𝕜] V) : ProjectiveScalarTensor 𝕜 V →L[𝕜] ProjectiveScalarTensor 𝕜 V :=
  PiTensorProduct.mapL fun i => match i with
  | false => ContinuousLinearMap.id 𝕜 𝕜
  | true => T

theorem scalarTensorCollapse_map (T : V →L[𝕜] V) (z : ProjectiveScalarTensor 𝕜 V) :
    scalarTensorCollapse 𝕜 V (scalarTensorMap 𝕜 V T z) = T (scalarTensorCollapse 𝕜 V z) := by
  induction z using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r f =>
    simp only [map_smul, scalarTensorMap, PiTensorProduct.mapL_apply, PiTensorProduct.map_tprod,
      scalarTensorCollapse_tprod]
    rfl

end Bost.Analytic
