module

public import Bost.LieQuotient.Cartan.Bracket
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

set_option maxSynthPendingDepth 3

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

noncomputable def mulCL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := mulL
      map_add' := fun A B => ContinuousLinearMap.ext fun x => by
        simp [Matrix.add_mulVec]
      map_smul' := fun r A => ContinuousLinearMap.ext fun x => by
        simp [Matrix.smul_mulVec] }

noncomputable def compB : (Vec n →L[ℝ] Vec n) →L[ℝ] Br n →L[ℝ] Br n :=
  (ContinuousLinearMap.compL ℝ (Vec n) (Vec n →L[ℝ] Vec n) (Vec n →L[ℝ] Vec n)).comp
    (ContinuousLinearMap.compL ℝ (Vec n) (Vec n) (Vec n))

noncomputable def bcL (c : Br n) :
    (Vec n →L[ℝ] Vec n) →L[ℝ] (Vec n →L[ℝ] Vec n) →L[ℝ] Br n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => LinearMap.toContinuousLinearMap
        { toFun := fun Q => c.bilinearComp P Q
          map_add' := fun Q Q' => ContinuousLinearMap.ext fun x =>
            ContinuousLinearMap.ext fun y => by simp
          map_smul' := fun r Q => ContinuousLinearMap.ext fun x =>
            ContinuousLinearMap.ext fun y => by simp }
      map_add' := fun P P' => ContinuousLinearMap.ext fun Q => ContinuousLinearMap.ext fun x =>
        ContinuousLinearMap.ext fun y => by simp
      map_smul' := fun r P => ContinuousLinearMap.ext fun Q => ContinuousLinearMap.ext fun x =>
        ContinuousLinearMap.ext fun y => by simp }

theorem act_eq (A B : Matrix (Fin n) (Fin n) ℝ) (c : Br n) :
    act A B c = compB (mulL A) (bcL c (mulL B) (mulL B)) := rfl

noncomputable def actCL (A B : Matrix (Fin n) (Fin n) ℝ) : Br n →L[ℝ] Br n :=
  LinearMap.toContinuousLinearMap
    { toFun := act A B
      map_add' := fun c d => ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by
        simp [Matrix.mulVec_add]
      map_smul' := fun r c => ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by
        simp [Matrix.mulVec_smul] }

theorem actCL_apply (A B : Matrix (Fin n) (Fin n) ℝ) (c : Br n) : actCL A B c = act A B c := rfl

theorem hasStrictFDerivAt_act_exp (c : Br n) :
    HasStrictFDerivAt
      (fun X : Matrix (Fin n) (Fin n) ℝ => act (NormedSpace.exp X) (NormedSpace.exp (-X)) c)
      (infActL c) 0 := by
  have h0 : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℝ → _)
      (1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] _) 0 := hasStrictFDerivAt_exp_zero
  have hP : HasStrictFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => mulL (NormedSpace.exp X))
      (mulCL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Vec n →L[ℝ] Vec n) 0 :=
    (mulCL.hasStrictFDerivAt.comp (0 : Matrix (Fin n) (Fin n) ℝ) h0).congr_fderiv
      (ContinuousLinearMap.ext fun X => rfl)
  have hQ : HasStrictFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => mulL (NormedSpace.exp (-X)))
      (-mulCL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Vec n →L[ℝ] Vec n) 0 := by
    have h2 : HasStrictFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => mulL (NormedSpace.exp X))
        (mulCL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Vec n →L[ℝ] Vec n) (-0) := by
      rw [neg_zero]; exact hP
    exact (h2.comp (0 : Matrix (Fin n) (Fin n) ℝ)
      (hasStrictFDerivAt_id (0 : Matrix (Fin n) (Fin n) ℝ)).neg).congr_fderiv
      (ContinuousLinearMap.ext fun X => map_neg mulCL X)
  have h := (compB : (Vec n →L[ℝ] Vec n) →L[ℝ] Br n →L[ℝ] Br n).hasStrictFDerivAt_of_bilinear hP
    ((bcL c).hasStrictFDerivAt_of_bilinear hQ hQ)
  simp only [act_eq]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun x =>
    ContinuousLinearMap.ext fun y => ?_)
  show mulL (NormedSpace.exp 0) (c (mulL (NormedSpace.exp (-0)) x) (-(mulL X y)) +
      c (-(mulL X x)) (mulL (NormedSpace.exp (-0)) y)) +
      mulL X (c (mulL (NormedSpace.exp (-0)) x) (mulL (NormedSpace.exp (-0)) y)) =
    infAct X c x y
  rw [infAct_apply, neg_zero, NormedSpace.exp_zero]
  simp only [mulL_apply, Matrix.one_mulVec, map_neg, _root_.neg_apply]
  abel

theorem rho_expGL_of_infAct_eq_zero (c : Br n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : infAct X c = 0) : rho (expGL X) c = c := by
  have key : ∀ a b : ℝ, NormedSpace.exp ((a + b) • X) =
      NormedSpace.exp (a • X) * NormedSpace.exp (b • X) := fun a b => by
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left a).smul_right b)]
  have hG : HasDerivAt
      (fun h : ℝ => act (NormedSpace.exp (h • X)) (NormedSpace.exp (-(h • X))) c) 0 0 := by
    have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasStrictFDerivAt_act_exp c).hasFDerivAt
      (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) X) (by simp)
    exact HasDerivAt.congr_deriv h2 (by rw [one_smul]; exact hX)
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => act (NormedSpace.exp (s • X)) (NormedSpace.exp (-(s • X))) c) 0 t := by
    intro t
    have hG' : HasDerivAt
        (fun h : ℝ => act (NormedSpace.exp (h • X)) (NormedSpace.exp (-(h • X))) c) 0 (t - t) := by
      rw [sub_self]; exact hG
    have h3 := HasFDerivAt.comp_hasDerivAt (t - t)
      (actCL (NormedSpace.exp (t • X)) (NormedSpace.exp (-(t • X)))).hasFDerivAt hG'
    have h4 := HasDerivAt.comp_sub_const t t h3
    rw [map_zero] at h4
    refine HasDerivAt.congr_of_eventuallyEq h4 (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, actCL_apply, act_act]
    rw [← neg_smul, ← neg_smul, ← neg_smul, ← key, ← key,
      show t + (s - t) = s by ring, show -(s - t) + -t = -s by ring]
  have hdiff : Differentiable ℝ
      (fun s : ℝ => act (NormedSpace.exp (s • X)) (NormedSpace.exp (-(s • X))) c) :=
    fun t => HasDerivAt.differentiableAt (hderiv t)
  have hzero : ∀ t : ℝ,
      deriv (fun s : ℝ => act (NormedSpace.exp (s • X)) (NormedSpace.exp (-(s • X))) c) t = 0 :=
    fun t => HasDerivAt.deriv (hderiv t)
  have hconst := is_const_of_deriv_eq_zero hdiff hzero 1 0
  have hr : rho (expGL X) c = act (NormedSpace.exp X) (NormedSpace.exp (-X)) c := rfl
  rw [hr]
  simpa using hconst

end Bost.LieQuotient.Cartan
