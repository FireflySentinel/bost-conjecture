module

public import Bost.Amenable.HilbertOps
public import Mathlib.Data.Finsupp.Basic

@[expose] public noncomputable section

open Filter Topology Set
open scoped lp

namespace Bost.Amenable.HigsonKasparov

abbrev Occupation := (ℕ →₀ ℕ) × Finset ℕ

def occupationEnergy (weight : ℕ → ℕ) (p : Occupation) : ℕ :=
  (∑ i ∈ p.1.support, weight i * p.1 i) + ∑ i ∈ p.2, weight i

theorem energy_boson_term_le (weight : ℕ → ℕ) (p : Occupation) (i : ℕ) :
    weight i * p.1 i ≤ occupationEnergy weight p := by
  by_cases hi : i ∈ p.1.support
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (weight j * p.1 j)) hi).trans
      (Nat.le_add_right _ _)
  · rw [Finsupp.notMem_support_iff.mp hi,mul_zero]
    exact Nat.zero_le _

theorem energy_fermion_term_le (weight : ℕ → ℕ) (p : Occupation) {i : ℕ} (hi : i ∈ p.2) :
    weight i ≤ occupationEnergy weight p :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (weight j)) hi).trans (Nat.le_add_left _ _)

theorem finite_energy_sublevel (weight : ℕ → ℕ) (hw : ∀ i, i+1 ≤ weight i) (N : ℕ) :
    {p : Occupation | occupationEnergy weight p ≤ N}.Finite := by
  let S := {p : Occupation | occupationEnergy weight p ≤ N}
  have hboson (p : S) (i : ℕ) : p.val.1 i ≤ N := by
    have hW : 1 ≤ weight i := (Nat.succ_le_succ (Nat.zero_le i)).trans (hw i)
    have h := (Nat.mul_le_mul_right (p.val.1 i) hW).trans
      ((energy_boson_term_le weight p.val i).trans p.property)
    rwa [one_mul] at h
  have hbosonSupport (p : S) {i : ℕ} (hi : i ∈ p.val.1.support) : i < N+1 := by
    have hP : 1 ≤ p.val.1 i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hW : weight i ≤ N := by
      simpa only [mul_one] using (Nat.mul_le_mul_left (weight i) hP).trans
        ((energy_boson_term_le weight p.val i).trans p.property)
    have h := (hw i).trans hW
    omega
  have hfermionSupport (p : S) {i : ℕ} (hi : i ∈ p.val.2) : i < N+1 := by
    have h := (hw i).trans ((energy_fermion_term_le weight p.val hi).trans p.property)
    omega
  let code : S → (Fin (N+1) → Fin (N+1)) × (Fin (N+1) → Bool) := fun p =>
    (fun i => ⟨p.val.1 i,Nat.lt_succ_of_le (hboson p i)⟩,fun i => decide ((i:ℕ) ∈ p.val.2))
  have hc : Function.Injective code := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · ext i
      by_cases hi : i < N+1
      · let j : Fin (N+1) := ⟨i,hi⟩
        exact congrArg (fun z : (Fin (N+1) → Fin (N+1)) × (Fin (N+1) → Bool) => (z.1 j).val) hpq
      · rw [Finsupp.notMem_support_iff.mp (fun h => hi (hbosonSupport p h)),
          Finsupp.notMem_support_iff.mp (fun h => hi (hbosonSupport q h))]
    · ext i
      by_cases hi : i < N+1
      · let j : Fin (N+1) := ⟨i,hi⟩
        exact decide_eq_decide.mp (congrArg
          (fun z : (Fin (N+1) → Fin (N+1)) × (Fin (N+1) → Bool) => z.2 j) hpq)
      · exact iff_of_false (fun h => hi (hfermionSupport p h)) (fun h => hi (hfermionSupport q h))
  exact @Set.toFinite _ S (Finite.of_injective code hc)

theorem tendsto_occupationEnergy (weight : ℕ → ℕ) (hw : ∀ i, i+1 ≤ weight i) :
    Tendsto (occupationEnergy weight) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro N
  apply Filter.eventually_cofinite.mpr
  apply (finite_energy_sublevel weight hw N).subset
  intro p h
  exact (lt_of_not_ge h).le

abbrev OscillatorHilbert := ℓ²(Occupation,ℂ)

def occupationBasis : HilbertBasis Occupation ℂ OscillatorHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

def energyResolventSymbol (weight : ℕ → ℕ) (a : ℝ) (p : Occupation) : ℂ :=
  ((a^2+2*(occupationEnergy weight p : ℝ))⁻¹ : ℝ)

theorem norm_energyResolventSymbol_le (weight : ℕ → ℕ) (a : ℝ) (ha : 0 < a) (p : Occupation) :
    ‖energyResolventSymbol weight a p‖ ≤ (a^2)⁻¹ := by
  rw [energyResolventSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (by positivity))

theorem tendsto_energyResolventSymbol (weight : ℕ → ℕ) (hw : ∀ i, i+1 ≤ weight i) (a : ℝ) :
    Tendsto (energyResolventSymbol weight a) cofinite (𝓝 0) := by
  have h : Tendsto (fun p => (occupationEnergy weight p : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_occupationEnergy weight hw)
  have h' : Tendsto (fun p => a^2+2*(occupationEnergy weight p : ℝ)) cofinite atTop :=
    tendsto_atTop_mono (fun p => by nlinarith [sq_nonneg a,Nat.cast_nonneg (α:=ℝ) (occupationEnergy weight p)]) h
  have hh : Tendsto (fun p => (a^2+2*(occupationEnergy weight p : ℝ))⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h'
  have ho := Complex.continuous_ofReal.tendsto 0
  rw [Complex.ofReal_zero] at ho
  exact ho.comp hh

def energyResolvent (weight : ℕ → ℕ) (a : ℝ) (ha : 0 < a) : OscillatorHilbert →L[ℂ] OscillatorHilbert :=
  diag occupationBasis (energyResolventSymbol weight a) (by positivity)
    (norm_energyResolventSymbol_le weight a ha)

theorem energyResolvent_compact (weight : ℕ → ℕ) (hw : ∀ i, i+1 ≤ weight i) (a : ℝ) (ha : 0 < a) :
    IsCpt (energyResolvent weight a ha) := by
  classical
  exact isCpt_diag occupationBasis (energyResolventSymbol weight a) (by positivity)
    (norm_energyResolventSymbol_le weight a ha) (tendsto_energyResolventSymbol weight hw a)

end Bost.Amenable.HigsonKasparov
