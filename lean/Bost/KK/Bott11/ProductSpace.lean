module

public import Bost.KK.Bott11.Osc.Graph

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace Set
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.KK.Bott11

set_option backward.isDefEq.respectTransparency false

def productProj (i : Fin 2) : Osc.HZ →L[ℝ] Plane.HS ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => Plane.HS ℝ) i

def productInj (i : Fin 2) : Plane.HS ℝ →L[ℝ] Osc.HZ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Plane.HS ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 2 => if j = i then ContinuousLinearMap.id ℝ (Plane.HS ℝ) else 0)

theorem productProj_apply (i : Fin 2) (x : Osc.HZ) : productProj i x = x i := rfl

theorem productInj_apply (i : Fin 2) (d : Plane.HS ℝ) (j : Fin 2) :
    productInj i d j = if j = i then d else 0 := by
  change (if j = i then ContinuousLinearMap.id ℝ (Plane.HS ℝ) else 0) d = _
  split <;> rfl

theorem productProj_inj (i j : Fin 2) (d : Plane.HS ℝ) :
    productProj i (productInj j d) = if i = j then d else 0 := by
  rw [productProj_apply, productInj_apply]

theorem sum_productInj_proj (x : Osc.HZ) : ∑ i, productInj i (productProj i x) = x := by
  apply PiLp.ext
  intro j
  rw [Fin.sum_univ_two, PiLp.add_apply, productInj_apply, productInj_apply, productProj_apply,
    productProj_apply]
  fin_cases j <;> simp

theorem productInj_adjoint (i : Fin 2) : (productInj i).adjoint = productProj i := by
  have h : productInj i = (productProj i).adjoint := by
    rw [eq_adjoint_iff]
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two, productInj_apply, productInj_apply, productProj_apply]
    fin_cases i <;> simp
  rw [h, adjoint_adjoint]

theorem grading_productInj (i : Fin 2) (d : Plane.HS ℝ) :
    Osc.grading (productInj i d) =
      (if i = 0 then (1 : ℝ) else -1) • productInj i (Plane.gamma ℝ d) := by
  refine PiLp.ext fun a => PiLp.ext fun b => ?_
  rw [Osc.grading_apply, PiLp.smul_apply, PiLp.smul_apply, productInj_apply, productInj_apply]
  by_cases h : a = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, Osc.gamma_apply, smul_smul]
    fin_cases a <;> simp
  · rw [ite_eq_right h, ite_eq_right h, PiLp.zero_apply, smul_zero, smul_zero]

theorem clifford_productInj_zero (d : Plane.HS ℝ) : Osc.clifford (productInj 0 d) =
    productInj 1 ((Plane.rep ℝ Osc.reMul - Plane.rep ℝ Osc.imMul * Plane.reflection ℝ) d) := by
  refine PiLp.ext fun a => ?_
  fin_cases a
  · change Osc.clifford (productInj 0 d) 0 = productInj 1 _ 0
    rw [Osc.clifford_zero, productInj_apply, productInj_apply, ite_eq_right one_ne_zero,
      ite_eq_right zero_ne_one, map_zero]
  · change Osc.clifford (productInj 0 d) 1 = productInj 1 _ 1
    rw [Osc.clifford_one, productInj_apply, productInj_apply, ite_eq_left rfl, ite_eq_left rfl,
]
    simp [sub_eq_add_neg]

theorem clifford_productInj_one (d : Plane.HS ℝ) : Osc.clifford (productInj 1 d) =
    productInj 0 ((Plane.rep ℝ Osc.reMul + Plane.rep ℝ Osc.imMul * Plane.reflection ℝ) d) := by
  refine PiLp.ext fun a => ?_
  fin_cases a
  · change Osc.clifford (productInj 1 d) 0 = productInj 0 _ 0
    rw [Osc.clifford_zero, productInj_apply, productInj_apply, ite_eq_left rfl, ite_eq_left rfl,
      one_smul]
  · change Osc.clifford (productInj 1 d) 1 = productInj 0 _ 1
    rw [Osc.clifford_one, productInj_apply, productInj_apply, ite_eq_right zero_ne_one,
      ite_eq_right one_ne_zero, map_zero]

end Bost.KK.Bott11
