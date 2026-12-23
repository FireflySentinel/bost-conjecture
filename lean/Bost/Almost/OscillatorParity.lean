module

public import Bost.Almost.OscillatorModuleCompact

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Set

namespace Bost.Amenable

variable {m : ℕ}


def oscillatorParity : OscillatorSpace m →L[ℂ] OscillatorSpace m :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => oscillatorBlockParity n (x n), by
        apply memℓp_gen' (C := ‖x‖ ^ 2)
        intro s
        simp only [oscillatorBlockParity_norm]
        have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h⟩
      map_add' x y := lp.ext (funext fun n => map_add (oscillatorBlockParity n) (x n) (y n))
      map_smul' c x := lp.ext (funext fun n => map_smul (oscillatorBlockParity n) c (x n)) }
    1 (fun x => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _) fun s => ?_
      have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,oscillatorBlockParity_norm,LinearMap.coe_mk,AddHom.coe_mk] using h)

@[simp] theorem oscillatorParity_apply (x : OscillatorSpace m) (n : Fin m → ℕ) :
    oscillatorParity x n = oscillatorBlockParity n (x n) := rfl

theorem oscillatorParity_square : (oscillatorParity (m := m))*oscillatorParity = 1 :=
  ContinuousLinearMap.ext fun x => lp.ext (funext fun n => oscillatorBlockParity_square n (x n))

theorem oscillatorParity_selfAdjoint (x y : OscillatorSpace m) :
    ⟪oscillatorParity x,y⟫_ℂ = ⟪x,oscillatorParity y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun n => oscillatorBlockParity_selfAdjoint n (x n) (y n)

theorem oscillatorParity_odd : (oscillatorParity (m := m))*oscillatorTransform = -(oscillatorTransform*oscillatorParity) :=
  ContinuousLinearMap.ext fun x => lp.ext (funext fun n => oscillatorBlockParity_odd n (x n))

theorem oscillatorParity_vacuum : oscillatorParity (oscillatorVacuum m) = oscillatorVacuum m := by
  apply lp.ext
  funext n
  change oscillatorBlockParity n ((oscillatorVacuum m) n) = _
  by_cases hn : n = 0
  · subst n
    rw [oscillatorVacuum,lp.single_apply_self]
    exact oscillatorVacuum_even (m := m)
  · change oscillatorBlockParity n (lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 0 (oscillatorVacuumBlock m) n) = _
    rw [oscillatorVacuum,lp.single_apply_ne _ _ _ hn,map_zero]

end Bost.Amenable
