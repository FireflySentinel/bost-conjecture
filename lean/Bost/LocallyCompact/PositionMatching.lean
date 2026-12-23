module

public import Bost.Proper.ProductLayers
public import Bost.Proper.Decomposition

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Proper.Layers

variable {X : Type*}

theorem weight_le_profile_sub (L : Layers X) {D : Finset X} (hD : D ∈ L.sets)
    {a b : X} (ha : a ∈ D) (hb : b ∉ D) : L.weight D ≤ L.profile a - L.profile b := by
  unfold profile
  rw [← Finset.sum_sub_distrib]
  have hm (E : Finset X) (hE : E ∈ L.sets) (hbE : b ∈ E) : a ∈ E :=
    (L.chain E hE D hD).elim (fun h => (hb (h hbE)).elim) (fun h => h ha)
  have hs (E : Finset X) (hE : E ∈ L.sets) :
      0 ≤ (if a ∈ E then L.weight E else 0) - (if b ∈ E then L.weight E else 0) := by
    by_cases hbE : b ∈ E
    · rw [ite_eq_left hbE, ite_eq_left (hm E hE hbE), sub_self]
    · rw [ite_eq_right hbE, sub_zero]
      exact ite_nonneg (L.nn E) le_rfl
  have h := Finset.single_le_sum hs hD
  simpa only [ite_eq_left ha, ite_eq_right hb, sub_zero] using h

theorem eq_of_card_eq_of_profile_error (L M : Layers X) {D E : Finset X}
    (hD : D ∈ L.sets) (hE : E ∈ M.sets) (hcard : D.card = E.card) {ε : ℝ}
    (hgap : 2 * ε < L.weight D) (hclose : ∀ a, |L.profile a - M.profile a| ≤ ε) :
    D = E := by
  by_contra hne
  have hde : ¬ D ⊆ E := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have hed : ¬ E ⊆ D := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨a, ha, haE⟩ := Finset.not_subset.mp hde
  obtain ⟨b, hb, hbD⟩ := Finset.not_subset.mp hed
  have h₁ := L.weight_le_profile_sub hD ha hbD
  have h₂ := M.weight_le_profile_sub hE hb haE
  have h₃ := (abs_le.mp (hclose a)).2
  have h₄ := (abs_le.mp (hclose b)).1
  linarith [M.pos E hE]

theorem eq_relabel_of_card_eq_of_profile_error (L M : Layers X) (e : X ≃ X) {D E : Finset X}
    (hD : D ∈ L.sets) (hE : E ∈ M.sets) (hcard : D.card = E.card) {ε : ℝ}
    (hgap : 2 * ε < L.weight D)
    (hclose : ∀ a, |L.profile a - M.profile (e.symm a)| ≤ ε) :
    D = e.finsetCongr E := by
  apply eq_of_card_eq_of_profile_error L (M.relabel e) hD
  · exact Finset.mem_map.mpr ⟨E, hE, rfl⟩
  · exact hcard.trans (Finset.card_map e.toEmbedding).symm
  · exact hgap
  · simpa only [relabel_profile] using hclose

def probabilityLayers (x : EFin X) : Layers X :=
  (exists_profile x.val x.property.1 x.property.2.1).choose

@[simp] theorem probabilityLayers_profile (x : EFin X) : (probabilityLayers x).profile = x.val :=
  (exists_profile x.val x.property.1 x.property.2.1).choose_spec

theorem probabilityLayers_rank_le (x : EFin X) {D : Finset X}
    (h : D ∈ (probabilityLayers x).sets) : D.card ≤ x.val.support.ncard := by
  have hs : (D : Set X) ⊆ x.val.support := by
    rw [← probabilityLayers_profile x]
    exact (probabilityLayers x).subset_supp h
  exact (Set.ncard_coe_finset D).symm.trans_le (Set.ncard_le_ncard hs x.property.2.1)

theorem probabilityLayers_mass (x : EFin X) :
    ∑ D ∈ (probabilityLayers x).sets, (D.card : ℝ) * (probabilityLayers x).weight D = 1 := by
  calc
    _ = ∑ D : ↥(probabilityLayers x).sets, (D.val.card : ℝ) * (probabilityLayers x).weight D.val :=
      Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = ∑ᶠ a, (probabilityLayers x).profile a := (probabilityLayers x).total
    _ = 1 := by rw [probabilityLayers_profile]; exact x.property.2.2

theorem pointwise_error_le (x y : EFin X) (a : X) :
    |x.val a - y.val a| ≤ ∑ᶠ b, |x.val b - y.val b| := by
  let D := x.property.2.1.toFinset ∪ y.property.2.1.toFinset ∪ {a}
  have hs : (fun b => |x.val b - y.val b|).support ⊆ (D : Set X) := by
    intro b hb
    by_contra h
    have hx : x.val b = 0 := by
      by_contra hx
      exact h (Finset.mem_union_left _ (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset _).mpr (show b ∈ Function.support x.val from hx))))
    have hy : y.val b = 0 := by
      by_contra hy
      exact h (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr (show b ∈ Function.support y.val from hy))))
    apply hb
    change |x.val b - y.val b| = 0
    rw [hx,hy,sub_zero,abs_zero]
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact Finset.single_le_sum (f := fun b => |x.val b - y.val b|) (fun _ _ => abs_nonneg _) (by simp [D])

end Bost.Proper.Layers
