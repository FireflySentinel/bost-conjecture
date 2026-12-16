import Bost.Loc.Compact

/-! # Fixed points of the infinite simplex -/
open scoped unitInterval
noncomputable section
namespace Bost.EFin
variable {G : Type*} [Group G] (H : Subgroup G)

abbrev Fixed := {x : EFin G // ∀ g ∈ H, g • x = x}

theorem finite_of_fixed (x : Fixed H) : Finite H := by
  obtain ⟨a,ha⟩ := x.1.exists_pos
  have hf : (H : Set G).Finite := by
    apply (x.1.finite_supp.preimage (mul_left_injective a).injOn).subset
    intro g hg
    change x.1.1 (g*a) ≠ 0
    rw [← x.2 g hg, smul_apply,inv_mul_cancel_left]
    exact ha.ne'
  exact hf

theorem empty_fixed [Infinite H] : IsEmpty (Fixed H) :=
  ⟨fun x => by have := finite_of_fixed H x; exact not_finite H⟩

open Classical in
def center [Finite H] : Fixed H := by
  let F : G → ℝ := fun g => if g ∈ H then 1 else 0
  have hs : F.support = (H : Set G) := by ext; simp [F]
  have hf : F.support.Finite := hs ▸ Set.toFinite (H : Set G)
  have hp : 0 < ∑ᶠ g, F g := by
    rw [finsum_eq_sum_of_support_subset _ hf.coe_toFinset.ge]
    exact Finset.sum_pos' (fun g _ => by simp [F]; split <;> norm_num)
      ⟨1, by simp [F],by simp [F]⟩
  refine ⟨nrm F ⟨fun g => by simp [F]; split <;> norm_num,hf,hp⟩,?_⟩
  intro g hg
  ext a
  rw [smul_apply]
  simp only [nrm,F,H.mul_mem_cancel_left (H.inv_mem hg)]

theorem contractible_fixed [Finite H] : ContractibleSpace (Fixed H) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨center H,⟨{
    toFun := fun z => ⟨mix z.1 z.2.1 (center H).1, fun g hg => by
      rw [smul_mix,z.2.2 g hg,(center H).2 g hg]⟩
    continuous_toFun := (continuous_mix continuous_fst
      (continuous_subtype_val.comp continuous_snd) continuous_const).subtype_mk _
    map_zero_left := fun x => Subtype.ext (mix_zero _ _)
    map_one_left := fun x => Subtype.ext (mix_one _ _)
  }⟩⟩

end Bost.EFin
