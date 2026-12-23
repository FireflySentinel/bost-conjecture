module

public import Bost.Amenable.HigsonKasparovOscillatorKernel

@[expose] public noncomputable section

open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov

theorem finite_energy_sublevel_of_proper_weight (weight : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ weight i) (hp : ∀ N, {i : ℕ | weight i ≤ N}.Finite) (N : ℕ) :
    {p : Occupation | occupationEnergy weight p ≤ N}.Finite := by
  let I := {i : ℕ | weight i ≤ N}
  let _ : Fintype I := (hp N).fintype
  let S := {p : Occupation | occupationEnergy weight p ≤ N}
  have hboson (p : S) (i : ℕ) : p.val.1 i ≤ N := by
    have h := (Nat.mul_le_mul_right (p.val.1 i) (hw i)).trans
      ((energy_boson_term_le weight p.val i).trans p.property)
    rwa [one_mul] at h
  have hbs (p : S) {i : ℕ} (hi : i ∈ p.val.1.support) : i ∈ I := by
    have hP : 1 ≤ p.val.1 i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    change weight i ≤ N
    have he := (Nat.mul_le_mul_left (weight i) hP).trans ((energy_boson_term_le weight p.val i).trans p.property)
    simpa only [mul_one] using he
  have hfs (p : S) {i : ℕ} (hi : i ∈ p.val.2) : i ∈ I :=
    (energy_fermion_term_le weight p.val hi).trans p.property
  let code : S → (I → Fin (N+1)) × (I → Bool) := fun p =>
    (fun i => ⟨p.val.1 i,Nat.lt_succ_of_le (hboson p i)⟩,fun i => decide (i.val ∈ p.val.2))
  have hc : Function.Injective code := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · ext i
      by_cases hi : i ∈ I
      · let j : I := ⟨i,hi⟩
        exact congrArg (fun z : (I → Fin (N+1)) × (I → Bool) => (z.1 j).val) hpq
      · rw [Finsupp.notMem_support_iff.mp (fun h => hi (hbs p h)),
          Finsupp.notMem_support_iff.mp (fun h => hi (hbs q h))]
    · ext i
      by_cases hi : i ∈ I
      · let j : I := ⟨i,hi⟩
        exact decide_eq_decide.mp (congrArg (fun z : (I → Fin (N+1)) × (I → Bool) => z.2 j) hpq)
      · exact iff_of_false (fun h => hi (hfs p h)) (fun h => hi (hfs q h))
  exact @Set.toFinite _ S (Finite.of_injective code hc)

theorem finite_excitationEnergy_sublevel_of_proper_weight (weight : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ weight i) (hp : ∀ N, {i : ℕ | weight i ≤ N}.Finite) (R : ℝ) :
    {ν : Excitation | excitationEnergy weight ν ≤ R}.Finite := by
  let N := ⌈max 0 R⌉₊
  refine Set.Finite.of_finite_image (f:=fun ν : Excitation => ((ν,∅):Occupation)) ?_
    (fun _ _ _ _ h => congrArg Prod.fst h)
  apply (finite_energy_sublevel_of_proper_weight weight hw hp N).subset
  rintro _ ⟨ν,hν,rfl⟩
  have he : excitationEnergy weight ν = 2 * (occupationEnergy weight (ν,∅) : ℝ) := by
    simp [occupationEnergy,excitationEnergy]
  change excitationEnergy weight ν ≤ R at hν
  have hn : R ≤ (N:ℝ) := (le_max_right 0 R).trans (Nat.le_ceil _)
  have hh : (occupationEnergy weight (ν,∅) : ℝ) ≤ (N:ℝ) := by
    rw [he] at hν
    nlinarith [Nat.cast_nonneg (α:=ℝ) (occupationEnergy weight (ν,∅))]
  exact_mod_cast hh

theorem oscillatorResolvent_compact_of_proper_weight (weight : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ weight i) (hp : ∀ N, {i : ℕ | weight i ≤ N}.Finite) :
    IsCompactOperator (oscillatorResolvent weight) := by
  apply HilbertSum.fromBlocks_compact
  have he : Tendsto (excitationEnergy weight) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro R
    exact Filter.eventually_cofinite.mpr ((finite_excitationEnergy_sublevel_of_proper_weight weight hw hp R).subset
      (fun ν hν => (lt_of_not_ge hν).le))
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun ν => le_add_of_nonneg_left (zero_le_one' ℝ)) he)
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_oscillatorBlockResolvent_le weight) h

end Bost.Amenable.HigsonKasparov
