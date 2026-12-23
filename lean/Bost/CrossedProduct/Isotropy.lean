module

public import Bost.CrossedProduct.Subgroup

@[expose] public section

noncomputable section

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  (α : IsometricAction 𝕜 G A)

theorem mem_range_subgroupInclusion_iff (H : Subgroup G) {a : CrossedProduct α} :
    a ∈ Set.range (subgroupInclusion α H) ↔ ∀ g, g ∉ H → a g = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ g hg
    exact mapDomain_apply_of_notMem H.subtype Subtype.val_injective b (by
      rintro ⟨h, rfl⟩
      exact hg h.property)
  · intro ha
    let b : CrossedProduct (α.restrict H.subtype) :=
      mk (fun h : H => a h) (a.summable_norm.comp_injective Subtype.val_injective)
    refine ⟨b, ?_⟩
    ext g
    by_cases hg : g ∈ H
    · exact mapDomain_apply H.subtype Subtype.val_injective b (⟨g, hg⟩ : H)
    · rw [ha g hg]
      exact mapDomain_apply_of_notMem H.subtype Subtype.val_injective b (by
        rintro ⟨h, rfl⟩
        exact hg h.property)

def subgroupSupport (H : Subgroup G) : Subalgebra 𝕜 (CrossedProduct α) :=
  (subgroupInclusion α H).range

theorem mem_subgroupSupport_iff (H : Subgroup G) {a : CrossedProduct α} :
    a ∈ subgroupSupport α H ↔ ∀ g, g ∉ H → a g = 0 :=
  mem_range_subgroupInclusion_iff α H

theorem isClosed_subgroupSupport (H : Subgroup G) :
    IsClosed (subgroupSupport α H : Set (CrossedProduct α)) := by
  have h : (subgroupSupport α H : Set (CrossedProduct α)) =
      ⋂ (g : G) (_ : g ∉ H), {a : CrossedProduct α | a g = 0} := by
    ext a
    exact (mem_subgroupSupport_iff α H).trans (by simp)
  rw [h]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval g) continuous_const

def subgroupSupportEquiv (H : Subgroup G) :
    CrossedProduct (α.restrict H.subtype) ≃ₐ[𝕜] subgroupSupport α H :=
  AlgEquiv.ofInjective (subgroupInclusion α H)
    (isometry_mapDomain (α := α) H.subtype Subtype.val_injective).injective

@[simp] theorem coe_subgroupSupportEquiv (H : Subgroup G)
    (a : CrossedProduct (α.restrict H.subtype)) :
    (subgroupSupportEquiv α H a : CrossedProduct α) = subgroupInclusion α H a :=
  rfl

theorem isometry_subgroupSupportEquiv (H : Subgroup G) :
    Isometry (subgroupSupportEquiv α H) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_mapDomain H.subtype Subtype.val_injective)

@[simp] theorem subgroupSupportEquiv_symm_apply (H : Subgroup G)
    (a : subgroupSupport α H) (h : H) :
    (subgroupSupportEquiv α H).symm a h = a.val h := by
  have he := congrArg (fun x : subgroupSupport α H => x.val h)
    ((subgroupSupportEquiv α H).apply_symm_apply a)
  change subgroupInclusion α H ((subgroupSupportEquiv α H).symm a) h = a.val h at he
  exact (mapDomain_apply H.subtype Subtype.val_injective _ h).symm.trans he

variable {X : Type*} [MulAction G X]

def isotropySubalgebra (x : X) : Subalgebra 𝕜 (CrossedProduct α) :=
  subgroupSupport α (MulAction.stabilizer G x)

theorem mem_isotropySubalgebra_iff (x : X) {a : CrossedProduct α} :
    a ∈ isotropySubalgebra α x ↔ ∀ g : G, a g ≠ 0 → g • x = x := by
  classical
  rw [isotropySubalgebra, mem_subgroupSupport_iff]
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro ha g hg
    by_contra h
    exact hg (ha g h)
  · intro ha g hg
    by_contra h
    exact hg (ha g h)

theorem isClosed_isotropySubalgebra (x : X) :
    IsClosed (isotropySubalgebra α x : Set (CrossedProduct α)) :=
  isClosed_subgroupSupport α (MulAction.stabilizer G x)

def isotropyEquiv (x : X) :
    CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype) ≃ₐ[𝕜]
      isotropySubalgebra α x :=
  subgroupSupportEquiv α (MulAction.stabilizer G x)

theorem isometry_isotropyEquiv (x : X) : Isometry (isotropyEquiv α x) :=
  isometry_subgroupSupportEquiv α (MulAction.stabilizer G x)

@[simp] theorem coe_isotropyEquiv (x : X)
    (a : CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)) :
    (isotropyEquiv α x a : CrossedProduct α) =
      subgroupInclusion α (MulAction.stabilizer G x) a :=
  rfl

def orbitBaseEquiv (H : Subgroup G) :
    CrossedProduct (α.restrict H.subtype) ≃ₐ[𝕜] isotropySubalgebra α ((1 : G) : G ⧸ H) :=
  (subgroupSupportEquiv α H).trans
    (Subalgebra.equivOfEq _ _ (by rw [isotropySubalgebra, MulAction.stabilizer_quotient]))

@[simp] theorem coe_orbitBaseEquiv (H : Subgroup G)
    (a : CrossedProduct (α.restrict H.subtype)) :
    (orbitBaseEquiv α H a : CrossedProduct α) = subgroupInclusion α H a :=
  rfl

theorem isometry_orbitBaseEquiv (H : Subgroup G) : Isometry (orbitBaseEquiv α H) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_mapDomain H.subtype Subtype.val_injective)

end Bost.CrossedProduct
