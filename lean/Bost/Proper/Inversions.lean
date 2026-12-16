import Bost.Proper.Action

/-! # The stabilizer of a simplex fixes it pointwise -/
noncomputable section
open scoped Classical
namespace Bost.Proper
variable {G : Type*}

namespace Flag
variable [Group G] (S : Flag G)

omit [Group G] in
theorem eq_of_same_card {F A : Finset G} (hF : F ∈ S.sets) (hA : A ∈ S.sets)
    (h : F.card = A.card) : F = A := by
  rcases S.chain F hF A hA with he|he
  · exact Finset.eq_of_subset_of_card_le he h.ge
  exact (Finset.eq_of_subset_of_card_le he h.le).symm

theorem fixes_vertices {g : G} (h : S.shift g = S) {F : Finset G} (hF : F ∈ S.sets) :
    translate g F = F := by
  have hm : translate g F ∈ (S.shift g).sets := Finset.mem_map.mpr ⟨F,hF,rfl⟩
  rw [h] at hm
  exact S.eq_of_same_card hm hF (card_translate g F)

theorem fixes_cell {g : G} (h : S.shift g = S) (z : S.Points) : g • S.point z = S.point z := by
  apply val_injective
  apply EFin.ext
  intro x
  rw [val_smul,EFin.smul_apply]
  change (S.layers z).profile (g⁻¹*x) = (S.layers z).profile x
  rw [profile,profile]
  apply Finset.sum_congr rfl
  intro A ha
  have e := mem_translate g A x
  rw [S.fixes_vertices h ha] at e
  simp only [e]

theorem fixes_simplex {g : G} (h : S.shift g = S) (z : S.Points) :
    g • glue ⟨S,z⟩ = glue ⟨S,z⟩ :=
  realization.injective ((realization_smul _ _).trans (S.fixes_cell h z))

theorem finite_cell (hS : S.sets.Nonempty) : {g : G | S.shift g = S}.Finite := by
  obtain ⟨A,hA⟩ := hS
  obtain ⟨a,ha⟩ := S.inhabited _ hA
  apply (A.finite_toSet.preimage (mul_left_injective a).injOn).subset
  intro g hg
  change g*a ∈ A
  have hm : g*a ∈ translate g A := (mem_translate _ _ _).mpr (by rwa [inv_mul_cancel_left])
  rwa [S.fixes_vertices hg hA] at hm

omit [Group G] in
theorem full_layers (z : S.Points) (h : ∀ i, 0 < z.val i) : (S.layers z).sets = S.sets := by
  refine Finset.filter_true_of_mem fun F hF => ?_
  rw [coef,dite_eq_left hF]
  exact div_pos (h _) (S.card_pos F hF)

theorem full_move (g : G) (z : S.Points) (h : ∀ i, 0 < z.val i) :
    ∀ j, 0 < (S.move g z).val j := fun _ => h _

theorem fixed_iff {g : G} (z : S.Points) (h : ∀ i, 0 < z.val i) :
    g • glue ⟨S,z⟩ = glue ⟨S,z⟩ ↔ S.shift g = S := by
  refine ⟨fun e => ?_,fun he => S.fixes_simplex he z⟩
  rw [smul_glue] at e
  have eh := congrArg (fun y : Nerve G => (realization y).val.val) e
  have hl : (S.shift g).layers (S.move g z) = S.layers z := Layers.profile_injective eh
  apply ext
  rw [← (S.shift g).full_layers _ (S.full_move g z h),hl,S.full_layers z h]

end Flag
end Bost.Proper
