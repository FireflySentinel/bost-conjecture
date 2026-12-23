module

public import Bost.LocallyCompact.ProbabilityWeights
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set

namespace Bost.LocallyCompact

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def softMaximum (Λ : ℝ) (w : I → ℝ) : ℝ :=
  Real.log (∑ i, (Real.exp (Λ*w i) + Real.exp (-Λ*w i))) / Λ

def negativeEntropy (q : J → ℝ) : ℝ := ∑ j, q j * Real.log (q j)

def entropicObjective (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) (q : J → ℝ) : ℝ :=
  softMaximum Λ (T q-p) + negativeEntropy q / Λ

theorem softMaximum_sum_pos (Λ : ℝ) (w : I → ℝ) :
    0 < ∑ i, (Real.exp (Λ*w i) + Real.exp (-Λ*w i)) :=
  Finset.sum_pos (fun _ _ => add_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty

theorem continuous_softMaximum (Λ : ℝ) : Continuous (softMaximum (I := I) Λ) := by
  unfold softMaximum
  apply Continuous.div_const
  exact (continuous_finsetSum _ (fun i _ => by fun_prop)).log (fun w => (softMaximum_sum_pos Λ w).ne')

theorem abs_le_softMaximum {Λ : ℝ} (hΛ : 0 < Λ) (w : I → ℝ) (i : I) :
    |w i| ≤ softMaximum Λ w := by
  rw [softMaximum, le_div_iff₀ hΛ, mul_comm]
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (softMaximum_sum_pos Λ w), abs_eq_max_neg]
  by_cases hi : 0 ≤ w i
  · rw [max_eq_left (by linarith)]
    exact (le_add_of_nonneg_right (Real.exp_nonneg _)).trans
      (Finset.single_le_sum (fun j _ => (add_pos (Real.exp_pos (Λ*w j)) (Real.exp_pos (-Λ*w j))).le) (Finset.mem_univ i))
  · rw [max_eq_right (by linarith)]
    have hh : Λ * -w i = -Λ*w i := by ring
    rw [hh]
    exact (le_add_of_nonneg_left (Real.exp_nonneg _)).trans
      (Finset.single_le_sum (fun j _ => (add_pos (Real.exp_pos (Λ*w j)) (Real.exp_pos (-Λ*w j))).le) (Finset.mem_univ i))

omit [Nonempty I] in
@[simp] theorem softMaximum_zero (Λ : ℝ) :
    softMaximum (I := I) Λ 0 = Real.log (2 * Fintype.card I) / Λ := by
  simp [softMaximum, two_mul]

private theorem mul_log_ge_tangent {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) :
    -u * Real.log n + u - 1/n ≤ u * Real.log u := by
  by_cases h : u = 0
  · simp [h, hn.le]
  have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hn) hp)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hu
  rw [Real.log_div (inv_ne_zero hn.ne') h, Real.log_inv, mul_sub, mul_sub,
    show u * (n⁻¹ / u) = n⁻¹ by field_simp] at h₂
  rw [one_div]
  nlinarith

theorem negativeEntropy_bounds {q : J → ℝ} (hq : q ∈ probabilityWeights J) :
    - Real.log (Fintype.card J) ≤ negativeEntropy q ∧ negativeEntropy q ≤ 0 := by
  have hpos : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  constructor
  · calc
      _ = ∑ j, (-q j * Real.log (Fintype.card J) + q j - 1/(Fintype.card J:ℝ)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq.2]
        field_simp
        ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_log_ge_tangent hpos (hq.1 j)
  · exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hq.1 j)
      (Real.log_nonpos (hq.1 j) ((Finset.single_le_sum (fun i _ => hq.1 i) (Finset.mem_univ j)).trans_eq hq.2))

theorem exists_entropyMinimizer (Λ : ℝ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) :
    ∃ q ∈ probabilityWeights J, IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q := by
  classical
  have hc : Continuous (entropicObjective Λ T p) := by
    unfold entropicObjective
    exact ((continuous_softMaximum Λ).comp (T.continuous_of_finiteDimensional.sub continuous_const)).add
      ((continuous_finsetSum _ (fun j _ => Real.continuous_mul_log.comp (continuous_apply j))).div_const Λ)
  exact (compact_probabilityWeights J).exists_isMinOn
    ⟨_, single_probabilityWeights (Classical.arbitrary J)⟩ hc.continuousOn

theorem exists_entropy_fit {Λ : ℝ} (hΛ : 0 < Λ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ)
    {q₀ : J → ℝ} (hq₀ : q₀ ∈ probabilityWeights J) (hp₀ : T q₀ = p) :
    ∃ q ∈ probabilityWeights J, IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q ∧
      ∀ i, |T q i - p i| ≤ (Real.log (2 * Fintype.card I) + Real.log (Fintype.card J)) / Λ := by
  obtain ⟨q,hq,hmin⟩ := exists_entropyMinimizer Λ T p
  refine ⟨q,hq,hmin,fun i => ?_⟩
  have h₀ := hmin hq₀
  change softMaximum Λ (T q-p) + negativeEntropy q / Λ ≤
    softMaximum Λ (T q₀-p) + negativeEntropy q₀ / Λ at h₀
  rw [hp₀, sub_self, softMaximum_zero] at h₀
  have hl := (negativeEntropy_bounds hq).1
  have hu := (negativeEntropy_bounds hq₀).2
  have h₁ : softMaximum Λ (T q-p) + (-Real.log (Fintype.card J))/Λ ≤ Real.log (2*Fintype.card I)/Λ :=
    ((add_le_add le_rfl (div_le_div_of_nonneg_right hl hΛ.le)).trans h₀).trans
      (by linarith [div_nonpos_of_nonpos_of_nonneg hu hΛ.le])
  refine (abs_le_softMaximum hΛ (T q-p) i).trans ?_
  rw [add_div]
  rw [neg_div] at h₁
  linarith only [h₁]

theorem fisher_bound_of_stationarity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Λ : ℝ) (hΛ : 0 < Λ) (J : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hJ : ∀ x, 0 ≤ J x x)
    (hsym : ∀ x y, J x y = J y x) (w p : V) (F K : ℝ)
    (h : J w w + F/Λ = J w p) (hp : J p p ≤ Λ * K^2) :
    F ≤ (Λ*K/2)^2 := by
  have hh := hJ (w-(1/2:ℝ) • p)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  rw [hsym p w] at hh
  have hF : F/Λ ≤ Λ*K^2/4 := by linarith
  have hF' := (div_le_iff₀ hΛ).mp hF
  calc
    _ ≤ (Λ*K^2/4)*Λ := hF'
    _ = _ := by ring

end Bost.LocallyCompact
