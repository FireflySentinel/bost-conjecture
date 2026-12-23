module

public import Bost.Almost.OscillatorPhysical
public import Bost.Amenable.HilbertOps

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open Filter Set Topology ContinuousLinearMap

namespace Bost.Amenable

variable {m : ℕ}


def oscillatorDefectEigenvalue (p : (Fin m → ℕ) × Finset (Fin m)) : ℂ :=
  ((1+excitationEnergy (oscillatorExcitation p.1 p.2))⁻¹:ℝ)

theorem oscillatorDefectEigenvalue_norm_le (p : (Fin m → ℕ) × Finset (Fin m)) :
    ‖oscillatorDefectEigenvalue p‖ ≤ 1 := by
  rw [oscillatorDefectEigenvalue,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith [excitationEnergy_nonneg (oscillatorExcitation p.1 p.2)]))]
  exact inv_le_one_of_one_le₀ (by linarith [excitationEnergy_nonneg (oscillatorExcitation p.1 p.2)])

theorem oscillatorExcitation_finitePreimage {D : Set (Fin m → ℕ)} (hD : D.Finite) :
    {p : (Fin m → ℕ) × Finset (Fin m) | oscillatorExcitation p.1 p.2 ∈ D}.Finite := by
  let f : ((Fin m → ℕ) × Finset (Fin m)) → ((Fin m → ℕ) × Finset (Fin m)) := fun p => (oscillatorExcitation p.1 p.2,p.2)
  have hf : Function.Injective f := by
    rintro ⟨α,L⟩ ⟨β,K⟩ h
    have he : L = K := congrArg Prod.snd h
    subst K
    exact Prod.ext (oscillatorExcitation_injective L (congrArg Prod.fst h)) rfl
  have hpre : (f ⁻¹' (D ×ˢ (univ : Set (Finset (Fin m))))).Finite := (hD.prod finite_univ).preimage hf.injOn
  refine hpre.subset ?_
  intro p hp
  exact ⟨hp,mem_univ _⟩

theorem oscillatorDefectEigenvalue_tendsto : Tendsto (oscillatorDefectEigenvalue (m := m)) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D : Set (Fin m → ℕ) := {n | excitationEnergy n ≤ 2/ε}
  have hD := oscillatorExcitation_finitePreimage (oscillatorEnergy_finite (m := m) (2/ε))
  filter_upwards [hD.compl_mem_cofinite] with p hp
  have hn : 2/ε < excitationEnergy (oscillatorExcitation p.1 p.2) := lt_of_not_ge hp
  rw [dist_zero_right,oscillatorDefectEigenvalue,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith [excitationEnergy_nonneg (oscillatorExcitation p.1 p.2)]))]
  have hh : 0 < 1+excitationEnergy (oscillatorExcitation p.1 p.2) := by linarith [excitationEnergy_nonneg (oscillatorExcitation p.1 p.2)]
  refine (show (1+excitationEnergy (oscillatorExcitation p.1 p.2))⁻¹ ≤ ε/2 from ?_).trans_lt (half_lt_self hε)
  rw [inv_le_comm₀ hh (half_pos hε)]
  have h' : (ε/2)⁻¹ = 2/ε := by field_simp
  rw [h']
  linarith

theorem oscillatorDefect_diagonal : oscillatorDefect (m := m) =
    diag (oscillatorHilbertBasis m) oscillatorDefectEigenvalue zero_le_one oscillatorDefectEigenvalue_norm_le := by
  apply ContinuousLinearMap.ext
  intro x
  apply (oscillatorHilbertBasis m).repr.injective
  ext p
  rcases p with ⟨α,L⟩
  rw [repr_diag,(oscillatorHilbertBasis m).repr_apply_apply,(oscillatorHilbertBasis m).repr_apply_apply,
    oscillatorHilbertBasis_apply,oscillatorBasisVector_inner_atBlock,oscillatorDefect_apply,
    oscillatorBasisVector_inner_atBlock]
  change ⟪eK L,oscillatorDefectEigenvalue (α,L) • (x (oscillatorExcitation α L)).val⟫_ℂ = _
  rw [inner_smul_right]

theorem oscillatorDefect_moduleCompact : IsCpt (E := OscillatorSpace m) (oscillatorDefect (m := m)) := by
  rw [oscillatorDefect_diagonal]
  exact isCpt_diag (oscillatorHilbertBasis m) oscillatorDefectEigenvalue zero_le_one oscillatorDefectEigenvalue_norm_le oscillatorDefectEigenvalue_tendsto

end Bost.Amenable
