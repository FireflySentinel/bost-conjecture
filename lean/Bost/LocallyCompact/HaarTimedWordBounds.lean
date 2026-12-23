module

public import Bost.LocallyCompact.HaarWords

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G R T : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing R] [NormOneClass R] [NormedSpace 𝕜 R] [NormedSpace ℝ R] [CompleteSpace R]
  [MeasurableSpace T] (τ : Measure T) [SigmaFinite τ]
  (α : IsometricAction 𝕜 G R) [α.StronglyContinuous]
  (ν : Measure (HaarLabel G)) [SigmaFinite ν]

omit [CompleteSpace R] in
theorem timedWord_integrable_and_bound {p : HaarLabel G → R} (hp : StronglyMeasurable p)
    (ell : G → ℝ) (hell : Measurable ell) (a : ℝ)
    (hm : Integrable (fun x => Real.exp (a * ell (HaarLabel.groupValue x)) * ‖p x‖) ν)
    (n : ℕ) (k : (Fin n → HaarLabel G) × T → ℝ)
    (hk : AEStronglyMeasurable k ((wordMeasure ν n).prod τ))
    (W : T → ℝ) (hW : Integrable W τ)
    (hmajor : ∀ᵐ z : (Fin n → HaarLabel G) × T ∂(wordMeasure ν n).prod τ,
      |k z| ≤ W z.2 * Real.exp (a * totalLength ell n z.1)) :
    let F := fun z => k z • wordCoeff α p n z.1
    Integrable F ((wordMeasure ν n).prod τ) ∧
      (∫ z, ‖F z‖ ∂(wordMeasure ν n).prod τ) ≤
        (∫ u, ‖Real.exp (a * totalLength ell n u) • wordCoeff α p n u‖ ∂wordMeasure ν n) * ∫ t, W t ∂τ := by
  let ξ := wordMeasure ν n
  let D : (Fin n → HaarLabel G) → ℝ := fun u => ‖Real.exp (a * totalLength ell n u) • wordCoeff α p n u‖
  have hD : Integrable D ξ := (integrable_weighted_word α p ν hp ell hell a hm n).norm
  have hDW : Integrable (fun z => D z.1 * W z.2) (ξ.prod τ) := hD.mul_prod hW
  let F : (Fin n → HaarLabel G) × T → R := fun z => k z • wordCoeff α p n z.1
  have hF : AEStronglyMeasurable F (ξ.prod τ) := hk.smul
    (((stronglyMeasurable_wordCoeff α p hp n).comp_measurable measurable_fst).aestronglyMeasurable)
  have hb : ∀ᵐ z ∂ξ.prod τ, ‖F z‖ ≤ D z.1 * W z.2 := by
    change ∀ᵐ z : (Fin n → HaarLabel G) × T ∂ξ.prod τ,
      ‖k z • wordCoeff α p n z.1‖ ≤ ‖Real.exp (a * totalLength ell n z.1) • wordCoeff α p n z.1‖ * W z.2
    filter_upwards [hmajor] with z hz
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_eq (by ring)
  have hInt := hDW.mono' hF hb
  exact ⟨hInt, (integral_mono_ae hInt.norm hDW hb).trans_eq (integral_prod_mul _ _)⟩

end Bost.LocallyCompact.HaarWords
