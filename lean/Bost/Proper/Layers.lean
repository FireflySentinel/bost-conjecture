import Bost.Proper.Weak

/-! # Chains of nonempty finite subsets and their barycentric coordinates -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

/-- Barycentric coefficients divided by the size of the corresponding set.
The largest set carries the smallest positive coordinate of the point. -/
structure Layers (G : Type*) where
  sets : Finset (Finset G)
  weight : Finset G → ℝ
  pos : ∀ F ∈ sets, 0 < weight F
  zero : ∀ F ∉ sets, weight F = 0
  inhabited : ∀ F ∈ sets, F.Nonempty
  chain : ∀ A ∈ sets, ∀ B ∈ sets, A ⊆ B ∨ B ⊆ A

namespace Layers
variable (u : Layers G) {F A B : Finset G} {g : G}

@[ext] theorem ext {u v : Layers G} (hs : u.sets = v.sets) (hw : ∀ A, u.weight A = v.weight A) :
    u = v := by
  cases u; cases v; congr; exact funext hw

def profile (g : G) := ∑ F ∈ u.sets, if g ∈ F then u.weight F else 0

theorem nn (A : Finset G) : 0 ≤ u.weight A := by
  by_cases ha : A ∈ u.sets
  · exact (u.pos _ ha).le
  rw [u.zero _ ha]

theorem nonneg (g : G) : 0 ≤ u.profile g :=
  Finset.sum_nonneg fun A _ => ite_nonneg (u.nn A) le_rfl

theorem weight_le (hF : F ∈ u.sets) (hg : g ∈ F) : u.weight F ≤ u.profile g := by
  have h := Finset.single_le_sum (f:=fun S => if g ∈ S then u.weight S else 0)
    (fun S _ => ite_nonneg (u.nn S) le_rfl) hF
  rwa [ite_eq_left hg] at h

theorem supp_le {S : Finset G} (hs : ∀ A ∈ u.sets, A ⊆ S) :
    u.profile.support ⊆ (S : Set G) := by
  intro g hg
  by_contra h
  exact hg (Finset.sum_eq_zero fun A ha => ite_eq_right (fun hga => h (hs A ha hga)))

theorem subset_supp (hA : A ∈ u.sets) : (A : Set G) ⊆ u.profile.support :=
  fun _ hg => ((u.pos _ hA).trans_le (u.weight_le hA hg)).ne'

theorem below (hA : A ∈ u.sets) (hB : B ∈ u.sets) (hle : A.card ≤ B.card) : A ⊆ B := by
  rcases u.chain A hA B hB with h|h
  · exact h
  exact (Finset.eq_of_subset_of_card_le h hle).ge

theorem largest (h : u.sets.Nonempty) :
    ∃ F ∈ u.sets, ∀ A ∈ u.sets, A ⊆ F := by
  obtain ⟨F,hF,he⟩ := Finset.exists_max_image _ Finset.card h
  exact ⟨F,hF,fun A ha => u.below ha hF (he A ha)⟩

theorem exclusive (hF : F ∈ u.sets) (he : ∀ A ∈ u.sets, A ⊆ F) :
    ∃ i ∈ F, ∀ A ∈ u.sets.erase F, i ∉ A := by
  rcases (u.sets.erase F).eq_empty_or_nonempty with h|h
  · obtain ⟨i,hi⟩ := u.inhabited _ hF
    exact ⟨i,hi,by simp [h]⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image _ Finset.card h
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hB
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm (he _ hb) h))
  exact ⟨i,hi,fun A ha hia => hn (u.below (Finset.mem_erase.mp ha).2 hb (hmax A ha) hia)⟩

theorem peak (hF : F ∈ u.sets) (he : ∀ A ∈ u.sets, A ⊆ F) :
    ∃ i ∈ F, u.profile i = u.weight F := by
  obtain ⟨i,hi,hn⟩ := u.exclusive hF he
  refine ⟨i,hi,?_⟩
  rw [profile,Finset.sum_eq_single_of_mem F hF,ite_eq_left hi]
  exact fun A ha hne => ite_eq_right (hn A (Finset.mem_erase.mpr ⟨hne,ha⟩))

def erase (F : Finset G) : Layers G where
  sets := u.sets.erase F
  weight A := if A = F then 0 else u.weight A
  pos := by
    intro A ha
    exact (ite_eq_right (Finset.mem_erase.mp ha).1).symm ▸ u.pos A (Finset.mem_erase.mp ha).2
  zero := by
    intro A ha
    split
    · rfl
    · rename_i hne
      exact u.zero _ (fun h => ha (Finset.mem_erase.mpr ⟨hne,h⟩))
  inhabited _ h := u.inhabited _ (Finset.mem_erase.mp h).2
  chain _ h _ k := u.chain _ (Finset.mem_erase.mp h).2 _ (Finset.mem_erase.mp k).2

theorem erase_profile (hF : F ∈ u.sets) (g : G) :
    (u.erase F).profile g = u.profile g - if g ∈ F then u.weight F else 0 := by
  rw [profile,profile,← Finset.sum_erase_eq_sub hF]
  apply Finset.sum_congr rfl
  intro A ha
  simp only [erase,ite_eq_right (Finset.mem_erase.mp ha).1]

end Layers
end Bost.Proper
