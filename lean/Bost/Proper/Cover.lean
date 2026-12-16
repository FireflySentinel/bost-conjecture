import Bost.Proper.Flag
import Bost.Proper.Decomposition

/-! # The closed simplices cover and meet along common faces -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

namespace Layers
variable (u : Layers G)

def flag : Flag G := ⟨u.sets,u.inhabited,u.chain⟩

theorem total :
    ∑ F : ↥u.flag.sets, (F.val.card : ℝ) * u.weight F.val = ∑ᶠ g, u.profile g := by
  have hs : u.profile.support ⊆ (u.flag.vertices : Set G) :=
    u.supp_le fun _ h => u.flag.le_vertices h
  rw [finsum_eq_sum_of_support_subset _ hs]
  unfold profile
  rw [Finset.sum_comm,Finset.sum_subtype u.sets (p:=fun i => i ∈ u.sets) (fun _ => Iff.rfl)]
  symm
  apply Finset.sum_congr rfl
  intro F _
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (u.flag.le_vertices F.property),Finset.sum_const,nsmul_eq_mul]

def coordinates (h : ∑ᶠ g, u.profile g = 1) : u.flag.Points :=
  ⟨fun F => (F.val.card : ℝ) * u.weight F.val,fun _ => mul_nonneg (Nat.cast_nonneg _) (u.nn _),
    u.total.trans h⟩

theorem coordinates_pos (h : ∑ᶠ g, u.profile g = 1) (F : ↥u.flag.sets) :
    0 < (u.coordinates h).val F :=
  mul_pos (u.flag.card_pos _ F.property) (u.pos _ F.property)

theorem coord_eq (h : ∑ᶠ g, u.profile g = 1) (F : Finset G) :
    u.flag.coef (u.coordinates h) F = u.weight F := by
  by_cases hF : F ∈ u.flag.sets
  · rw [Flag.coef,dite_eq_left hF]
    exact mul_div_cancel_left₀ _ (u.flag.card_pos _ hF).ne'
  rw [Flag.coef,dite_eq_right hF,u.zero F hF]

theorem layers_coord (h : ∑ᶠ g, u.profile g = 1) : u.flag.layers (u.coordinates h) = u := by
  apply ext
  · apply Finset.filter_true_of_mem
    exact fun F hF => (u.coord_eq h F).symm ▸ u.pos F hF
  exact fun F => u.coord_eq h F

end Layers

namespace Flag
variable [Group G]

theorem cover (x : Simplex G) : ∃ (S : Flag G) (z : S.Points), S.point z = x ∧
    (∀ F, 0 < z.val F) ∧ (∀ A ∈ S.sets, (A : Set G) ⊆ x.val.val.support) := by
  obtain ⟨u,hu⟩ := Layers.exists_profile _ x.val.nonneg x.val.finite_supp
  have h : ∑ᶠ g, u.profile g = 1 := by rw [hu]; exact x.val.sum_eq
  refine ⟨u.flag,u.coordinates h,?_,u.coordinates_pos h,fun F hF => ?_⟩
  · apply val_injective
    apply Subtype.ext
    change (u.flag.layers (u.coordinates h)).profile = _
    rw [u.layers_coord,hu]
  · rw [← hu]
    exact u.subset_supp hF

theorem point_eq_iff {S T : Flag G} {z : S.Points} {w : T.Points} :
    S.point z = T.point w ↔ ∀ A, S.coef z A = T.coef w A := by
  constructor
  · intro h
    have he : S.layers z = T.layers w :=
      Layers.profile_injective (congrArg (fun y : Simplex G => y.val.val) h)
    exact fun A => congrArg (fun u : Layers G => u.weight A) he
  · intro h
    have e : S.layers z = T.layers w := by
      apply Layers.ext
      · ext A
        have aux (S : Flag G) (z : S.Points) :
            A ∈ (S.layers z).sets ↔ 0 < S.coef z A :=
          ⟨fun ha => (S.layers z).pos _ ha,
            fun ha => by
              by_contra hn
              exact ha.ne' ((S.layers z).zero _ hn)⟩
        rw [aux,aux,h]
      exact h
    exact val_injective (Subtype.ext (congrArg Layers.profile e))

end Flag
end Bost.Proper
