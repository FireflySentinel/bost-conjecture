module

public import Bost.Almost.CliffordFibre
public import Bost.Almost.CliffordExterior

@[expose] public noncomputable section

open Bost.Lafforgue ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "dimV" => Module.finrank ℝ V

def contractionForm (v : V) (a : Lam V) (k : Fin (dimV+1)) : Fib V k :=
  if h : k.val+1 < dimV+1 then
    toFib V k (intMul v ((toFib V (k.val+1)).symm (a ⟨k.val+1,h⟩)))
  else 0

theorem extC_grade_zero (v : V) (a : Lam V) : (extC v a) 0 = 0 := rfl

theorem extC_grade_succ (v : V) (a : Lam V) (k : Fin dimV) :
    (extC v a) k.succ = toFib V k.succ (extMul v ((toFib V k).symm (a k.castSucc))) := rfl

theorem contractionForm_grade_last (v : V) (a : Lam V) :
    contractionForm v a (Fin.last dimV) = 0 := by
  simp [contractionForm]

theorem contractionForm_grade_castSucc (v : V) (a : Lam V) (k : Fin dimV) :
    contractionForm v a k.castSucc = toFib V k (intMul v ((toFib V k.succ).symm (a k.succ))) := by
  have hk : k.castSucc.val+1 < dimV+1 := Nat.succ_lt_succ k.isLt
  rw [contractionForm, dite_eq_left hk]
  rfl

theorem extC_adjoint_apply (v : V) (a : Lam V) :
    star (extC v) a = WithLp.toLp 2 (contractionForm v a) := by
  apply ext_inner_left ℂ
  intro b
  rw [star_eq_adjoint, adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [extC_grade_zero, inner_zero_left, zero_add, contractionForm_grade_last,
    inner_zero_right, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [extC_grade_succ, contractionForm_grade_castSucc]
  have h := extMul_inner_intMul v ((toFib V k).symm (b k.castSucc)) ((toFib V k.succ).symm (a k.succ))
  simpa only [Fin.val_succ, LinearEquiv.apply_symm_apply] using h

theorem extC_extC_self (v : V) : extC v * extC v = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply PiLp.ext
  intro ⟨k,hk⟩
  rcases k with _ | _ | k
  · rfl
  · change toFib V 1 (extMul v ((toFib V 0).symm 0)) = 0
    rw [map_zero]
    have h : extMul v (0 : Alt V 0) = 0 := by
      ext x
      simp [extMul,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [h,map_zero]
  · change toFib V (k+2) (extMul v ((toFib V (k+1)).symm
      (toFib V (k+1) (extMul v ((toFib V k).symm (a ⟨k, by omega⟩)))))) = 0
    rw [LinearEquiv.symm_apply_apply, extMul_extMul_self, map_zero]

theorem alt_eq_zero_of_finrank_lt {k : ℕ} (h : dimV < k) (a : Alt V k) : a = 0 := by
  ext x
  change a.toAlternatingMap x = 0
  apply AlternatingMap.map_linearDependent
  intro hx
  exact (not_lt_of_ge (by simpa only [Fintype.card_fin] using hx.fintype_card_le_finrank)) h

def formCoordinate (k : ℕ) : Lam V →ₗ[ℂ] Alt V k :=
  if hk : k < dimV+1 then
    { toFun := fun a => (toFib V k).symm (a ⟨k,hk⟩)
      map_add' a b := (toFib V k).symm.map_add (a ⟨k,hk⟩) (b ⟨k,hk⟩)
      map_smul' z a := (toFib V k).symm.map_smul z (a ⟨k,hk⟩) }
  else 0

theorem formCoordinate_eq (a : Lam V) (k : Fin (dimV+1)) :
    formCoordinate k.val a = (toFib V k).symm (a k) := by
  rw [formCoordinate, dite_eq_left k.isLt]
  rfl

theorem formCoordinate_eq_zero (a : Lam V) (k : ℕ) (hk : dimV < k) :
    formCoordinate k a = 0 := by
  rw [formCoordinate, dite_eq_right (by omega), LinearMap.zero_apply]

theorem formCoordinate_sep {a b : Lam V} (h : ∀ k, formCoordinate k a = formCoordinate k b) : a = b := by
  apply PiLp.ext
  intro k
  apply (toFib V k).symm.injective
  simpa only [formCoordinate_eq] using h k.val

theorem formCoordinate_extC_zero (v : V) (a : Lam V) : formCoordinate 0 (extC v a) = 0 := by
  rw [show (0 : ℕ) = (0 : Fin (dimV+1)).val from rfl, formCoordinate_eq, extC_grade_zero, map_zero]

theorem formCoordinate_extC_succ (v : V) (a : Lam V) (k : ℕ) :
    formCoordinate (k+1) (extC v a) = extMul v (formCoordinate k a) := by
  by_cases hk : k < dimV
  · let j : Fin dimV := ⟨k,hk⟩
    change formCoordinate j.succ.val (extC v a) = extMul v (formCoordinate j.castSucc.val a)
    rw [formCoordinate_eq, formCoordinate_eq, extC_grade_succ, LinearEquiv.symm_apply_apply]
    rfl
  · rw [formCoordinate_eq_zero _ _ (by omega), alt_eq_zero_of_finrank_lt (by omega) (extMul v (formCoordinate k a))]

omit [FiniteDimensional ℝ V] in
theorem intMul_zero_form (v : V) {k : ℕ} : intMul v (0 : Alt V (k+1)) = 0 := by
  ext x
  rfl

theorem formCoordinate_adjoint (v : V) (a : Lam V) (k : ℕ) :
    formCoordinate k (star (extC v) a) = intMul v (formCoordinate (k+1) a) := by
  rcases lt_trichotomy k dimV with hk | hk | hk
  · let j : Fin dimV := ⟨k,hk⟩
    change formCoordinate j.castSucc.val (star (extC v) a) = intMul v (formCoordinate j.succ.val a)
    rw [formCoordinate_eq, formCoordinate_eq, extC_adjoint_apply, PiLp.toLp_apply,
      contractionForm_grade_castSucc]
    exact (toFib V j.val).symm_apply_apply _
  · subst k
    change formCoordinate (Fin.last dimV).val (star (extC v) a) = intMul v (formCoordinate (dimV+1) a)
    rw [formCoordinate_eq, extC_adjoint_apply,
      PiLp.toLp_apply, contractionForm_grade_last, map_zero, formCoordinate_eq_zero _ _ (by omega), intMul_zero_form]
  · rw [formCoordinate_eq_zero _ _ hk, formCoordinate_eq_zero _ _ (by omega), intMul_zero_form]

omit [FiniteDimensional ℝ V] in
theorem intMul_extMul_zero (v w : V) (a : Alt V 0) :
    intMul v (extMul w a) = ⟪w,v⟫_ℝ • a := by
  ext x
  simp [intMul, extMul, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem adjoint_extC_add_extC_adjoint (v w : V) :
    star (extC v) * extC w + extC w * star (extC v) = ⟪w,v⟫_ℝ • (1 : Lam V →L[ℂ] Lam V) := by
  apply ContinuousLinearMap.ext
  intro a
  apply formCoordinate_sep
  intro k
  simp only [add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_add]
  have hs : formCoordinate k (⟪w,v⟫_ℝ • a) = ⟪w,v⟫_ℝ • formCoordinate k a := by
    have h := (formCoordinate k).map_smul (⟪w,v⟫_ℝ : ℂ) a
    simpa only [Complex.coe_smul] using h
  rw [hs]
  rcases k with _ | k
  · rw [formCoordinate_adjoint, formCoordinate_extC_succ, formCoordinate_extC_zero, add_zero,
      intMul_extMul_zero]
  · rw [formCoordinate_adjoint, formCoordinate_extC_succ, formCoordinate_extC_succ,
      formCoordinate_adjoint, intMul_extMul_add]

theorem star_zero_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    star (0 : H →L[ℂ] H) = 0 := star_zero (R := H →L[ℂ] H)

theorem star_mul_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : H →L[ℂ] H) : star (a*b) = star b * star a := star_mul a b

theorem norm_selfAdjoint_sq_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : H →L[ℂ] H) (h : IsSelfAdjoint a) : ‖a‖^2 = ‖a*a‖ := by
  rw [pow_two, ← CStarRing.norm_star_mul_self, h.star_eq]

theorem cliff_sq (v : V) : cliff v * cliff v = ‖v‖^2 • (1 : Lam V →L[ℂ] Lam V) := by
  have ha : star (extC v) * star (extC v) = 0 := calc
    _ = star (extC v * extC v) := (star_mul_clm (extC v) (extC v)).symm
    _ = _ := by rw [extC_extC_self]; exact star_zero_clm
  have h := adjoint_extC_add_extC_adjoint v v
  rw [real_inner_self_eq_norm_sq] at h
  calc
    cliff v * cliff v = (extC v * extC v + star (extC v) * star (extC v)) +
        (star (extC v) * extC v + extC v * star (extC v)) := by unfold cliff; noncomm_ring
    _ = _ := by rw [extC_extC_self, ha, zero_add, zero_add, h]

theorem norm_complex_smul_id_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ) • (1 : H →L[ℂ] H)‖ ≤ r := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr ContinuousLinearMap.norm_id_le

theorem cliff_norm_le (v : V) : ‖cliff v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_selfAdjoint_sq_clm (cliff v) (isSelfAdjoint_cliff v), cliff_sq]
  have h := norm_complex_smul_id_le (H := Lam V) (‖v‖^2) (sq_nonneg _)
  exact h

theorem extC_anticommute (v w : V) : extC v * extC w + extC w * extC v = 0 := by
  have h := extC_extC_self (v+w)
  rw [extC_add_left] at h
  have he : extC v * extC w + extC w * extC v =
      (extC v + extC w) * (extC v + extC w) - extC v * extC v - extC w * extC w := by noncomm_ring
  rw [he, h, extC_extC_self, extC_extC_self, sub_zero, sub_zero]

theorem principal_clifford_ring {R : Type*} [Ring R] (a b a' b' t : R)
    (hE : a*b+b*a=0) (hA : a'*b'+b'*a'=0)
    (h₁ : a'*b+b*a'=t) (h₂ : b'*a+a*b'=t) :
    (a-a')*(b+b')+(b+b')*(a-a')=0 := by
  have h : (a-a')*(b+b')+(b+b')*(a-a') =
      (a*b+b*a) - (a'*b'+b'*a') - (a'*b+b*a') + (b'*a+a*b') := by noncomm_ring
  rw [h,hE,hA,h₁,h₂,sub_zero,zero_sub,neg_add_cancel]

theorem principal_clifford_anticommute (v w : V) :
    (extC v - star (extC v)) * cliff w + cliff w * (extC v - star (extC v)) = 0 := by
  have hE := extC_anticommute v w
  have hA := congrArg star (extC_anticommute w v)
  rw [star_add_clm, star_mul_clm, star_mul_clm, star_zero_clm] at hA
  have h₁ := adjoint_extC_add_extC_adjoint v w
  have h₂ := adjoint_extC_add_extC_adjoint w v
  rw [real_inner_comm w v] at h₂
  exact principal_clifford_ring (extC v) (extC w) (star (extC v)) (star (extC w))
    (⟪w,v⟫_ℝ • (1 : Lam V →L[ℂ] Lam V)) hE hA h₁ h₂

end Bost.Lafforgue.Dirac
