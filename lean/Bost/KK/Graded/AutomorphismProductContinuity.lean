module

public import Bost.KK.Graded.AutomorphismProductPartition
public import Bost.Analytic.GradedCalkinProductContinuity
public import Bost.Analytic.CStarSqrtUniform

@[expose] public section

noncomputable section

namespace Bost.Analytic.AutomorphismProductPartition

variable {G A D R : Type*} [TopologicalSpace G] [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra R] {τ : G → D → D} {q : D →⋆ₐ[ℂ] R} {Γ : D →⋆ₐ[ℂ] D} {P Q : D} {π : A → D} {K : Set D}
    (w : AutomorphismProductPartition τ q Γ P Q π K)

theorem continuous_operator_orbit (s : G → D →⋆ₐ[ℂ] D)
    (hm : Continuous fun g => s g w.m) (hn : Continuous fun g => s g w.n)
    (hP : Continuous fun g => s g P) (hQ : Continuous fun g => s g Q) :
    Continuous fun g => s g w.operator := by
  have hm₁ : w.m ≤ 1 := by
    rw [← w.sum_eq_one]
    exact le_add_of_nonneg_right w.n_nonneg
  have hn₁ : w.n ≤ 1 := by
    rw [← w.sum_eq_one]
    exact le_add_of_nonneg_left w.m_nonneg
  have h (a : D) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (g : G) : 0 ≤ s g a ∧ s g a ≤ 1 :=
    ⟨starAlgHom_preserves_nonneg (s g) ha,sub_nonneg.mp (by
      simpa only [map_sub,map_one] using starAlgHom_preserves_nonneg (s g) (sub_nonneg.mpr ha₁))⟩
  have hr : Continuous (fun g => s g w.rawOperator) := by
    have hL := GradedCalkinProductPartition.continuous_sqrt_of_positive_contractions (fun g => s g w.m) hm (h _ w.m_nonneg hm₁)
    have hR := GradedCalkinProductPartition.continuous_sqrt_of_positive_contractions (fun g => s g w.n) hn (h _ w.n_nonneg hn₁)
    refine ((hL.mul hP).add (hR.mul hQ)).congr (fun g => ?_)
    exact (map_kasparovProductOperator (s g) w.m_nonneg w.n_nonneg P Q).symm
  refine ((hr.add (continuous_star.comp hr)).const_smul ((1/2 : ℝ) : ℂ)).congr (fun g => ?_)
  change ((1/2 : ℝ) : ℂ) • (s g w.rawOperator + star (s g w.rawOperator)) = s g w.operator
  rw [operator,map_smul,map_add,map_star]

end Bost.Analytic.AutomorphismProductPartition
