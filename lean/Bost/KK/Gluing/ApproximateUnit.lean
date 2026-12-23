module

public import Bost.KK.RealCStar.Quotient

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.RealCStar.ClosedStarIdeal

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [CStarRing D]
  [StarModule ℝ D] [CompleteSpace D] (J : ClosedStarIdeal D)
  [Nontrivial D] [Fact (∀ s : D, ∀ c : ℝ, 0 < c → IsUnit (algebraMap ℝ D c + star s*s))]

theorem approx_finset (F : Finset (D × ℝ)) :
    ∃ r : D, 1-r ∈ J.ideal ∧ ‖r‖ ≤ 1 ∧
      ∀ p ∈ F, p.1 ∈ J.ideal → 0 < p.2 → ‖p.1 * r‖ < p.2 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp, by simp, by simp⟩
  | @insert p F _ ih =>
    obtain ⟨r, hr, hr', hF⟩ := ih
    by_cases h : p.1 ∈ J.ideal ∧ 0 < p.2
    · have hwr : p.1*r ∈ J.ideal := J.ideal.mul_mem_right _ _ h.1
      obtain ⟨e, he, -, he', hw⟩ := J.exists_ideal_contraction hwr h.2
      refine ⟨r * (1-e), ?_, (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr').trans he'), ?_⟩
      · rw [show 1 - r*(1-e) = 1-r + r*e by noncomm_ring]
        exact J.ideal.add_mem hr (J.ideal.mul_mem_left _ _ he)
      · intro q hq hqi hq0
        rw [← mul_assoc]
        rcases Finset.mem_insert.mp hq with rfl|hx
        · exact hw
        exact lt_of_le_of_lt ((norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) he')) (hF q hx hqi hq0)
    refine ⟨r, hr, hr', ?_⟩
    intro q hq hqi hq0
    rcases Finset.mem_insert.mp hq with rfl|hx
    · exact (h ⟨hqi,hq0⟩).elim
    exact hF q hx hqi hq0

theorem exists_approximation :
    ∃ r : Finset (D × ℝ) → D, (∀ i, 1-r i ∈ J.ideal) ∧ (∀ i, ‖r i‖ ≤ 1) ∧
      ∀ w ∈ J.ideal, Tendsto (fun i => w*r i) atTop (𝓝 0) := by
  classical
  choose r hr hr' hs using J.approx_finset
  refine ⟨r,hr,hr',?_⟩
  intro w hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop ({(w,ε)} : Finset (D × ℝ))] with i hi
  rw [dist_zero_right]
  exact hs i (w,ε) (hi (Finset.mem_singleton_self _)) hw hε

end Bost.KK.RealCStar.ClosedStarIdeal
