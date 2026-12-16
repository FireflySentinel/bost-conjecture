import Bost.Proper.Unique

/-! # Decomposition by successive positive coordinate levels -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

namespace Layers

def empty (G : Type*) : Layers G where
  sets := ∅
  weight _ := 0
  pos := by simp
  zero := by simp
  inhabited := by simp
  chain := by simp

variable (u : Layers G) {F : Finset G} {t : ℝ}

def adjoin (hF : F.Nonempty) (h : ∀ A ∈ u.sets, A ⊂ F) (ht : 0 < t) : Layers G where
  sets := insert F u.sets
  weight A := if A = F then t else u.weight A
  pos := by
    intro A hA
    split
    · exact ht
    · rename_i hne
      exact u.pos A ((Finset.mem_insert.mp hA).resolve_left hne)
  zero := by
    intro A hA
    simp only [Finset.mem_insert,not_or] at hA
    rw [ite_eq_right hA.1,u.zero _ hA.2]
  inhabited := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|ha
    · exact hF
    exact u.inhabited A ha
  chain := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl|ha <;> rcases Finset.mem_insert.mp hB with rfl|hb
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr (h _ hb).1
    · exact Or.inl (h _ ha).1
    exact u.chain A ha B hb

theorem adjoin_profile (hF : F.Nonempty) (h : ∀ A ∈ u.sets, A ⊂ F) (ht : 0 < t) (g : G) :
    (u.adjoin hF h ht).profile g = (if g ∈ F then t else 0) + u.profile g := by
  have hn : F ∉ u.sets := fun hh => (h F hh).2 (Finset.Subset.refl _)
  simp only [profile,adjoin,Finset.sum_insert hn,ite_true]
  congr 1
  exact Finset.sum_congr rfl fun A ha => by
    rw [ite_eq_right (show A ≠ F from fun he => hn (he ▸ ha))]

theorem exists_profile (x : G → ℝ) (hn : ∀ g, 0 ≤ x g) (hf : x.support.Finite) :
    ∃ u : Layers G, u.profile = x := by
  suffices h : ∀ (n : ℕ) (x : G → ℝ), (∀ g, 0 ≤ x g) → x.support.Finite →
      x.support.ncard ≤ n → ∃ u : Layers G, u.profile = x from h _ x hn hf le_rfl
  clear x hn hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hn hf hc
    let F := hf.toFinset
    have mem (i : G) : i ∈ F ↔ x i ≠ 0 := Set.Finite.mem_toFinset hf
    rcases F.eq_empty_or_nonempty with hF|hF
    · refine ⟨empty G,funext fun i => ?_⟩
      have hx : x i = 0 := by
        by_contra h
        simpa [hF] using (mem i).mpr h
      simp [empty,profile,hx]
    obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image F x hF
    have ht := (hn g).lt_of_ne ((mem g).mp hg).symm
    let y := fun i => x i - (if i ∈ F then x g else 0)
    have hy (i : G) : 0 ≤ y i := by
      unfold y
      split
      · exact sub_nonneg.mpr (hmin _ ‹_›)
      · simpa using hn i
    have hs : y.support ⊆ x.support := by
      intro i hi he
      have hx : x i = 0 := he
      exact hi (by simp [y,mem,hx])
    have hz : y g = 0 := by simp [y,hg]
    have hlt : y.support ⊂ x.support := ⟨hs,fun h => h ht.ne' hz⟩
    obtain ⟨u,hu⟩ := ih _ ((Set.ncard_lt_ncard hlt hf).trans_le hc) y hy (hf.subset hs) le_rfl
    have hsub (A : Finset G) (ha : A ∈ u.sets) : A ⊂ F := by
      have he := u.subset_supp ha
      rw [hu] at he
      exact ⟨fun i hi => (mem i).mpr (hs (he hi)),fun h => he (h hg) hz⟩
    refine ⟨u.adjoin hF hsub ht,funext fun i => ?_⟩
    rw [u.adjoin_profile,hu]
    exact add_sub_cancel _ _

end Layers
end Bost.Proper
