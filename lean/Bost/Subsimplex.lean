import Bost.Loc.Simplex

/-!
# Extension of simplex coordinates along a subgroup
-/

noncomputable section
namespace Bost.EFin

variable {G : Type*} [Group G] (H : Subgroup G)

open Classical in
def extendFun (f : H → ℝ) : G → ℝ :=
  fun g => if h : g ∈ H then f ⟨g,h⟩ else 0

@[simp] lemma extendFun_coe (f : H → ℝ) (g : H) : extendFun H f g = f g := by
  simp [extendFun, g.property]

@[simp] lemma extendFun_out (f : H → ℝ) {g : G} (hg : g ∉ H) : extendFun H f g = 0 := by
  simp [extendFun,hg]

lemma extendFun_supp (f : H → ℝ) :
    (extendFun H f).support = H.subtype '' f.support := by
  ext g
  by_cases hg : g ∈ H
  · change extendFun H f g ≠ 0 ↔ _
    rw [show extendFun H f g = f ⟨g,hg⟩ from extendFun_coe H f ⟨g,hg⟩]
    exact ⟨fun h => ⟨⟨g,hg⟩, h,rfl⟩, by rintro ⟨x,hx,rfl⟩; exact hx⟩
  · exact ⟨fun h => absurd (extendFun_out H f hg) h, by
      rintro ⟨x,hx,rfl⟩; exact absurd x.property hg⟩

lemma extendFun_sum {f : H → ℝ} (hf : f.support.Finite) :
    ∑ᶠ g, extendFun H f g = ∑ᶠ g, f g := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset.image H.subtype)
        (by rw [extendFun_supp, Finset.coe_image,hf.coe_toFinset]),
      Finset.sum_image H.subtype_injective.injOn, finsum_eq_sum_of_support_subset f
        (s := hf.toFinset) (by rw [hf.coe_toFinset])]
  exact Finset.sum_congr rfl fun g _ => extendFun_coe H f g

def embed (x : EFin H) : EFin G :=
  ⟨extendFun H x.1,by
    intro g
    by_cases hg : g ∈ H
    · exact (extendFun_coe H x.1 ⟨g,hg⟩).symm ▸ x.nonneg ⟨g,hg⟩
    · exact (extendFun_out H x.1 hg).ge,
    by rw [extendFun_supp]; exact x.finite_supp.image _,
    (extendFun_sum H x.finite_supp).trans x.sum_eq⟩

theorem embed_card (x : EFin H) : (embed H x).1.support.ncard = x.1.support.ncard := by
  change (extendFun H x.1).support.ncard = _
  rw [extendFun_supp,Set.ncard_image_of_injective _ H.subtype_injective]

theorem embed_smul (g : H) (x : EFin H) : embed H (g • x) = (g : G) • embed H x := by
  ext h
  change extendFun H _ h = extendFun H x.1 ((g : G)⁻¹ * h)
  by_cases hh : h ∈ H
  · exact (extendFun_coe H _ ⟨h,hh⟩).trans (extendFun_coe H x.1 (g⁻¹ * ⟨h,hh⟩)).symm
  · rw [extendFun_out H _ hh,extendFun_out H _ (by
      intro hn
      exact hh (by simpa using H.mul_mem g.property hn))]

theorem embed_dist (x y : EFin H) : dist1 (embed H x) (embed H y) = dist1 x y := by
  refine Eq.trans (finsum_congr ?_) (extendFun_sum H (x.finite_supp_abs y))
  intro g
  change |extendFun H x.1 g - extendFun H y.1 g| = extendFun H _ g
  by_cases hg : g ∈ H <;> simp [extendFun,hg]

end Bost.EFin
