module

public import Bost.LocallyCompact.CosetSoftMaximum

@[expose] public section

noncomputable section
open Set

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem softMaximum_le_add {Λ : ℝ} (hΛ : 0 < Λ) (x y : I → ℝ) {δ : ℝ}
    (h : ∀ i, |x i-y i| ≤ δ) : softMaximum Λ x ≤ softMaximum Λ y+δ := by
  unfold softMaximum
  apply (div_le_iff₀ hΛ).mpr
  rw [add_mul, div_mul_cancel₀ _ hΛ.ne', ← Real.log_exp (δ*Λ), ← Real.log_mul
    (softMaximum_sum_pos Λ y).ne' (Real.exp_pos _).ne']
  apply Real.log_le_log (softMaximum_sum_pos Λ x)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_mul, ← Real.exp_add, ← Real.exp_add]
  exact add_le_add (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (h i)).2]))
    (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (h i)).1]))

omit [Nonempty J] in
private theorem entropy_move_to_zero [DecidableEq J] (q : J → ℝ) (hq : q ∈ probabilityWeights J)
    (j : J) (hj : q j = 0) {ε : ℝ} (_ : 0 < ε) (hε' : ε < 1) :
    let q' := (1-ε) • q+ε • Pi.single j 1
    negativeEntropy q' = (1-ε)*negativeEntropy q+(1-ε)*Real.log (1-ε)+ε*Real.log ε := by
  classical
  let q' := (1-ε) • q+ε • Pi.single j 1
  have h1 : 0 < 1-ε := sub_pos.mpr hε'
  have he (i : J) : q' i * Real.log (q' i) = (1-ε)*(q i*Real.log (q i)) +
      (1-ε)*(q i*Real.log (1-ε)) + if i=j then ε*Real.log ε else 0 := by
    by_cases h : i=j
    · subst i
      simp [q',hj]
    · simp only [q', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h, mul_zero, add_zero, ite_eq_right h]
      by_cases hi : q i = 0
      · simp [hi]
      · rw [Real.log_mul h1.ne' hi]
        ring
  change (∑ i, q' i * Real.log (q' i)) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  simp [hq.2, negativeEntropy]

theorem entropy_fit_pos {Λ : ℝ} (hΛ : 0 < Λ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ)
    (q : J → ℝ) (hq : q ∈ probabilityWeights J)
    (hmin : IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q) : ∀ j, 0 < q j := by
  classical
  intro j
  by_contra! h
  have hj : q j = 0 := le_antisymm h (hq.1 j)
  let e : J → ℝ := Pi.single j 1
  let K := ∑ i, |T (e-q) i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε := Real.exp (-Λ*K + negativeEntropy q - 1)
  have hε : 0 < ε := Real.exp_pos _
  have hΛK : 0 ≤ Λ*K := mul_nonneg hΛ.le hK
  have hε' : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith [(negativeEntropy_bounds hq).2])
  let q' := (1-ε) • q+ε • e
  have hq' : q' ∈ probabilityWeights J := (convex_probabilityWeights J) hq (single_probabilityWeights j)
    (sub_nonneg.mpr hε'.le) hε.le (sub_add_cancel 1 ε)
  have hdiff : T q' - p - (T q-p) = ε • T (e-q) := by
    dsimp only [q']
    rw [map_add, map_smul, map_smul, map_sub, sub_smul, one_smul, smul_sub]
    abel
  have hδ (i : I) : |(T q'-p) i-(T q-p) i| ≤ ε*K := by
    change |(T q'-p-(T q-p)) i| ≤ _
    rw [hdiff, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => abs_nonneg (T (e-q) i)) (Finset.mem_univ i)) hε.le
  have H := softMaximum_le_add hΛ (T q'-p) (T q-p) hδ
  have hw : negativeEntropy q' ≤ (1-ε)*negativeEntropy q+ε*Real.log ε := by
    have hE := entropy_move_to_zero q hq j hj hε hε'
    change negativeEntropy q' = _ at hE
    rw [hE]
    have hlog := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hε'.le)
      (Real.log_nonpos (sub_nonneg.mpr hε'.le) (sub_le_self 1 hε.le))
    linarith
  have he : Real.log ε = -Λ*K + negativeEntropy q - 1 := Real.log_exp _
  have hl : entropicObjective Λ T p q' < entropicObjective Λ T p q := by
    unfold entropicObjective
    have hd := div_le_div_of_nonneg_right hw hΛ.le
    have hcalc : ε*K + ((1-ε)*negativeEntropy q+ε*Real.log ε)/Λ =
        negativeEntropy q/Λ - ε/Λ := by rw [he]; field_simp; ring
    linarith only [H, hd, hcalc, div_pos hε hΛ]
  exact (not_lt_of_ge (hmin hq')) hl

end Bost.LocallyCompact
