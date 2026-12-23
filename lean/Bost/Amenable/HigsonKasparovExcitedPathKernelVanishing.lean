module

public import Bost.Amenable.HigsonKasparovExcitedSymbolRotation
public import Bost.Amenable.HigsonKasparovExtensionRepresentation

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v

theorem vanishing_linearPathSection_kernel {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {A : AffineData H G} {h : CompactWeight H} (hA : h.Adapted A)
    (g : G) (f : C₀(ℝ, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ R : ℝ, ∀ (l : I) (y : DiracBase.{u}),
      ((y.down.1 : ℝ) < δ ∨ 1 - δ < (y.down.1 : ℝ) ∨ R < |y.down.2|) →
        ‖((1 - (y.down.1 : ℝ) : ℝ) : ℂ) •
          ((secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv
              (excitedSymbol h l y.down.1 f y.down.2) -
            excitedSymbol h l y.down.1 f y.down.2)‖ ≤ ε := by
  obtain ⟨δ₁, hδ₁, hrot⟩ := exists_norm_rotate_excitedSymbol_le hA g f hε
  obtain ⟨R, hR⟩ := exists_norm_excitedSymbol_le h f (half_pos hε)
  have hM : (0 : ℝ) < 4 * ‖f‖ + 1 := by positivity
  refine ⟨min δ₁ (ε / (4 * ‖f‖ + 1)), lt_min hδ₁ (div_pos hε hM), R, fun l y hy => ?_⟩
  have h₀' := y.down.1.property.1
  have h₁ := y.down.1.property.2
  have hn : ‖((1 - (y.down.1 : ℝ) : ℝ) : ℂ)‖ = 1 - (y.down.1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h2 (S : Fock H →L[ℂ] Fock H) :
      ‖(secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv S - S‖ ≤ 2 * ‖S‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖(secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv S‖ = ‖S‖ from
      StarAlgEquiv.norm_map _ S, two_mul]
  rw [norm_smul, hn]
  rcases hy with hy | hy | hy
  · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
      (hrot _ _ _ (hy.trans_le (min_le_left _ _)))
  · have hb : 1 - (y.down.1 : ℝ) ≤ ε / (4 * ‖f‖ + 1) := by
      have := min_le_right δ₁ (ε / (4 * ‖f‖ + 1))
      linarith
    have hc' : ‖(secondQuantizationEquiv (A.linear g)).conjStarAlgEquiv
          (excitedSymbol h l y.down.1 f y.down.2) -
        excitedSymbol h l y.down.1 f y.down.2‖ ≤ 4 * ‖f‖ :=
      (h2 _).trans (by linarith [norm_excitedSymbol_le h l y.down.1 f y.down.2])
    refine (mul_le_mul hb hc' (norm_nonneg _) (div_pos hε hM).le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  · refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans ((h2 _).trans ?_)
    linarith [hR l y.down.1 y.down.2 hy.le]

end Bost.Amenable.HigsonKasparov
