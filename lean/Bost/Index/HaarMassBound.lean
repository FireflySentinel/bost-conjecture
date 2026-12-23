module

public import Bost.Index.HaarIncrements

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped ENNReal Matrix.Norms.Operator

namespace Bost.Index.Haar

open Bost.LocallyCompact Bost.LocallyCompact.HaarWords

variable {G A 𝕜 κ : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [Fintype κ] [DecidableEq κ]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

theorem pathMeasure_exponential_mass (p : Matrix κ κ (BanachUnitization 𝕜 (HaarCrossedProduct α μ))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, (pathMeasure p n).variation.real univ ≤ K^n := by
  let ν := HaarLabel.measure μ
  let K := max 1 (∫ x, ‖tagMatrix α p x‖ ∂ν)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,fun n => ?_⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have he : pathMeasure p n = 0 := by ext u _ i; exact isEmptyElim i
    rw [he,VectorMeasure.variation_zero]
    simp
    positivity
  · let : Nonempty κ := hκ
    let ρ := (wordMeasure ν n).withDensity fun u => ‖word α p n u‖ₑ
    have hν := integrable_norm_tagMatrix p
    have hV : (pathMeasure p n).variation ≤ ρ := by
      refine VectorMeasure.variation_le_of_forall_enorm_le fun C hC => ?_
      rw [← ofReal_norm, withDensity_apply _ hC,
        ← ofReal_integral_norm_eq_lintegral_enorm (Integrable.integrableOn (integrable_word p n))]
      exact ENNReal.ofReal_le_ofReal (norm_pathMeasure_le p n hC)
    have hρ : ρ univ ≤ ENNReal.ofReal (K^n) := by
      rw [show ρ univ = ∫⁻ u, ‖word α p n u‖ₑ ∂wordMeasure ν n by simp [ρ]]
      have hh := lintegral_weighted_word_le (wordAction α) (tagMatrix α p) ν
        (stronglyMeasurable_tagMatrix p) (fun _ : G => (0:ℝ)) measurable_const 0 n
      simp only [zero_mul,Real.exp_zero,one_smul,one_mul] at hh
      have he : (∫⁻ x, ENNReal.ofReal ‖tagMatrix α p x‖ ∂ν) = ENNReal.ofReal (∫ x, ‖tagMatrix α p x‖ ∂ν) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ fun _ => norm_nonneg _)
      rw [he] at hh
      refine hh.trans ?_
      rw [ENNReal.ofReal_pow (zero_le_one.trans hK)]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
    have hh := (hV univ).trans hρ
    simpa only [Measure.real,ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans hK) _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

end Bost.Index.Haar
