module

public import Bost.CrossedProduct.Subgroup
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Logic.Equiv.List

@[expose] public section

open scoped Pointwise

namespace Bost.Analytic

variable {G : Type*} [Group G]

theorem countable_subgroup_closure {S : Set G} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  have hS' : (S ∪ S⁻¹).Countable := hS.union (by
    simpa using hS.image (Inv.inv : G → G))
  have := hS'.to_subtype
  change ((Subgroup.closure S : Subgroup G) : Set G).Countable
  rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid,
    Submonoid.closure_eq_mrange, MonoidHom.coe_mrange]
  have : Countable (FreeMonoid (S ∪ S⁻¹ : Set G)) :=
    inferInstanceAs (Countable (List (S ∪ S⁻¹ : Set G)))
  exact Set.countable_range _

variable {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    {α : IsometricAction 𝕜 G A}

theorem crossedSupport_countable (a : CrossedProduct α) : (Function.support a).Countable := by
  simpa only [Function.support, norm_ne_zero_iff] using a.summable_norm.countable_support

theorem exists_countable_crossedStage {I : Type*} [Countable I] (a : I → CrossedProduct α) :
    ∃ H : Subgroup G, Countable H ∧ ∀ i, ∃ b : CrossedProduct (α.restrict H.subtype),
      CrossedProduct.extend H.subtype Subtype.val_injective b = a i := by
  let S := ⋃ i, Function.support (a i)
  let H := Subgroup.closure S
  have hS : S.Countable := Set.countable_iUnion (fun i => crossedSupport_countable (a i))
  refine ⟨H, countable_subgroup_closure hS, fun i => ?_⟩
  let b : CrossedProduct (α.restrict H.subtype) :=
    CrossedProduct.mk (fun h : H => a i h.val)
      ((a i).summable_norm.comp_injective Subtype.val_injective)
  refine ⟨b, CrossedProduct.ext (fun g => ?_)⟩
  by_cases hg : g ∈ H
  · exact (CrossedProduct.extend_apply H.subtype Subtype.val_injective b ⟨g, hg⟩).trans rfl
  · have hz : a i g = 0 := by
      by_contra hn
      exact hg (Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, hn⟩))
    rw [CrossedProduct.extend_apply_of_notMem H.subtype Subtype.val_injective b, hz]
    rintro ⟨h, rfl⟩
    exact hg h.property

theorem exists_countable_crossedStage_continuous {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [CompleteSpace A] (a : X → CrossedProduct α) (ha : Continuous a) :
    ∃ H : Subgroup G, Countable H ∧
      ∃ b : X → CrossedProduct (α.restrict H.subtype), Continuous b ∧
        ∀ x, CrossedProduct.extend H.subtype Subtype.val_injective (b x) = a x := by
  obtain ⟨S, hS, hDense⟩ := TopologicalSpace.exists_countable_dense X
  have := hS.to_subtype
  obtain ⟨H, hH, hStage⟩ := exists_countable_crossedStage (fun x : S => a x.val)
  let f := CrossedProduct.extend (α := α) H.subtype Subtype.val_injective
  have hIso : Isometry f := CrossedProduct.isometry_extend H.subtype Subtype.val_injective
  have hClosed : IsClosed (a ⁻¹' Set.range f) := hIso.isClosedEmbedding.isClosed_range.preimage ha
  have hsub : S ⊆ a ⁻¹' Set.range f := fun x hx => hStage ⟨x, hx⟩
  have hLift (x : X) : ∃ b, f b = a x :=
    hClosed.closure_subset (closure_mono hsub (hDense x))
  choose b hb using hLift
  have he : f ∘ b = a := funext hb
  have hbc : Continuous b := hIso.isEmbedding.continuous_iff.mpr (he.symm ▸ ha)
  exact ⟨H, hH, b, hbc, hb⟩

end Bost.Analytic
