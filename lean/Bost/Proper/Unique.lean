import Bost.Proper.Layers

/-! # Uniqueness of a nested decomposition -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

namespace Layers
variable {u v : Layers G}

theorem inhabited_iff (u : Layers G) :
    u.sets.Nonempty ↔ ∃ g, 0 < u.profile g := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨g,hg⟩ := u.inhabited F hF
    exact ⟨g,(u.pos _ hF).trans_le (u.weight_le hF hg)⟩
  · rintro ⟨g,hg⟩
    by_contra h
    simp [profile,Finset.not_nonempty_iff_eq_empty.mp h] at hg

theorem next_eq (he : u.profile = v.profile) (hu : u.sets.Nonempty) :
    ∃ F ∈ u.sets, F ∈ v.sets ∧ u.weight F = v.weight F ∧ (u.erase F).profile = (v.erase F).profile := by
  have hv : v.sets.Nonempty := (v.inhabited_iff).mpr (he ▸ (u.inhabited_iff).mp hu)
  obtain ⟨F,hF,hf⟩ := u.largest hu
  obtain ⟨A,hA,ha⟩ := v.largest hv
  have hf' : (F : Set G) = u.profile.support := Set.Subset.antisymm (u.subset_supp hF) (u.supp_le hf)
  have ha' : (A : Set G) = v.profile.support := Set.Subset.antisymm (v.subset_supp hA) (v.supp_le ha)
  rw [he] at hf'
  have h : F = A := Finset.coe_injective (hf'.trans ha'.symm)
  subst A
  obtain ⟨i,hi,he₁⟩ := u.peak hF hf
  obtain ⟨j,hj,he₂⟩ := v.peak hA ha
  have hw : u.weight F = v.weight F := by
    apply le_antisymm
    · rw [← he₂,← he]; exact u.weight_le hF hj
    · rw [← he₁,he]; exact v.weight_le hA hi
  exact ⟨F,hF,hA,hw,funext fun g => by rw [u.erase_profile hF,v.erase_profile hA,hw,he]⟩

theorem profile_injective : Function.Injective (profile (G:=G)) := by
  suffices h : ∀ (n : ℕ) (u v : Layers G), u.sets.card ≤ n → u.profile = v.profile → u = v from
    fun u v he => h _ u v le_rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hn he
    rcases u.sets.eq_empty_or_nonempty with hu|hu
    · have hv : v.sets = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty,inhabited_iff,← he,← inhabited_iff,hu]
        simp
      exact ext (hu.trans hv.symm) fun A => by
        rw [u.zero _ (by simp [hu]),v.zero _ (by simp [hv])]
    obtain ⟨F,hF,hF',hw,he'⟩ := next_eq he hu
    have h₀ : (u.erase F).sets.card < n :=
      (Finset.card_erase_lt_of_mem hF).trans_le hn
    have h := ih _ h₀ (u.erase F) (v.erase F) le_rfl he'
    apply ext
    · have h' := congrArg (fun t : Layers G => insert F t.sets) h
      simpa only [erase,Finset.insert_erase hF,Finset.insert_erase hF'] using h'
    · intro A
      by_cases hA : A = F
      · exact hA.symm ▸ hw
      simpa only [erase,ite_eq_right hA] using congrArg (fun t : Layers G => t.weight A) h

end Layers
end Bost.Proper
