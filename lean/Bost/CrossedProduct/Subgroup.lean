module

public import Definitions.CrossedProduct.Subgroup

public import Bost.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost

namespace IsometricAction

variable {𝕜 G H A : Type*} [NormedField 𝕜] [Group G] [Group H]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

@[simp] theorem restrict_apply (α : IsometricAction 𝕜 G A) (f : H →* G) (h : H) (a : A) :
    α.restrict f h a = α (f h) a := rfl

end IsometricAction

namespace CrossedProduct

variable {𝕜 G H A : Type*} [NormedField 𝕜] [Group G] [Group H]

section Additive

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}
  (f : H →* G) (hf : Function.Injective f)

def extend : CrossedProduct (α.restrict f) →+ CrossedProduct α where
  toFun a := mk (Function.extend f a 0) (by
    refine (hf.summable_iff fun g hg => ?_).1 ?_
    · rw [Function.extend_apply' _ _ _ hg]
      simp
    · simpa [Function.comp_def, hf.extend_apply] using a.summable_norm)
  map_zero' := by
    ext g
    change Function.extend f (fun _ : H => (0 : A)) 0 g = 0
    by_cases hg : ∃ h, f h = g
    · obtain ⟨h, rfl⟩ := hg
      simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ hg]
  map_add' a b := by
    ext g
    change Function.extend f (fun h => a h + b h) 0 g =
      Function.extend f a 0 g + Function.extend f b 0 g
    by_cases hg : ∃ h, f h = g
    · obtain ⟨h, rfl⟩ := hg
      simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ hg]

@[simp] theorem extend_apply (a : CrossedProduct (α.restrict f)) (h : H) :
    extend f hf a (f h) = a h := hf.extend_apply _ _ _

theorem extend_apply_of_notMem (a : CrossedProduct (α.restrict f)) {g : G}
    (hg : g ∉ f.range) : extend f hf a g = 0 :=
  Function.extend_apply' _ _ _ fun ⟨h, hh⟩ => hg ⟨h, hh⟩

@[simp] theorem norm_extend (a : CrossedProduct (α.restrict f)) : ‖extend f hf a‖ = ‖a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, ← hf.tsum_eq]
  · simp
  · intro g hg
    by_contra hn
    refine hg ?_
    change ‖extend f hf a g‖ = 0
    rw [extend_apply_of_notMem f hf _ (fun ⟨h, hh⟩ => hn ⟨h, hh⟩), norm_zero]

theorem isometry_extend : Isometry (extend (α := α) f hf) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_extend f hf)

theorem extend_smul (c : 𝕜) (a : CrossedProduct (α.restrict f)) :
    extend f hf (c • a) = c • extend f hf a := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨h, rfl⟩ := hg
    simp
  · simp [extend_apply_of_notMem f hf _ hg]

theorem extend_mul (a b : CrossedProduct (α.restrict f)) :
    extend f hf (a * b) = extend f hf a * extend f hf b := by
  ext g
  rw [mul_apply, ← hf.tsum_eq]
  · by_cases hg : g ∈ f.range
    · obtain ⟨h, rfl⟩ := hg
      rw [extend_apply, mul_apply]
      refine tsum_congr fun j => ?_
      rw [extend_apply, ← map_inv, ← map_mul, extend_apply]
      rfl
    · rw [extend_apply_of_notMem f hf _ hg]
      refine Eq.symm ((tsum_congr fun j => ?_).trans tsum_zero)
      rw [extend_apply_of_notMem f hf _ (g := (f j)⁻¹ * g), map_zero, mul_zero]
      rintro ⟨k, hk⟩
      exact hg ⟨j * k, by rw [map_mul, hk, mul_inv_cancel_left]⟩
  · intro j hj
    by_contra hn
    refine hj ?_
    change extend f hf a j * α j (extend f hf b (j⁻¹ * g)) = 0
    rw [extend_apply_of_notMem f hf _ (fun ⟨h, hh⟩ => hn ⟨h, hh⟩), zero_mul]

variable [CompleteSpace A]

def mapDomainNonUnital :
    CrossedProduct (α.restrict f) →ₙ+* CrossedProduct α :=
  { extend f hf with map_mul' := extend_mul f hf }

end Additive

section Unital

variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} (f : H →* G) (hf : Function.Injective f)

omit [CompleteSpace A] in
theorem extend_one : extend (α := α) f hf 1 = 1 := by
  classical
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨h, rfl⟩ := hg
    rw [extend_apply, one_apply, one_apply]
    rw [← map_one f, hf.eq_iff]
  · rw [extend_apply_of_notMem f hf _ hg, one_apply, ite_eq_right]
    rintro rfl
    exact hg ⟨1, map_one f⟩

def mapDomain : CrossedProduct (α.restrict f) →ₐ[𝕜] CrossedProduct α :=
  { mapDomainNonUnital f hf with
    map_one' := extend_one f hf
    commutes' := fun c => by
      simp only [Algebra.algebraMap_eq_smul_one]
      change extend f hf (c • (1 : CrossedProduct (α.restrict f))) = _
      rw [extend_smul, extend_one] }

@[simp] theorem mapDomain_apply (a : CrossedProduct (α.restrict f)) (h : H) :
    mapDomain f hf a (f h) = a h := extend_apply f hf a h

theorem mapDomain_apply_of_notMem (a : CrossedProduct (α.restrict f)) {g : G}
    (hg : g ∉ f.range) : mapDomain f hf a g = 0 := extend_apply_of_notMem f hf a hg

@[simp] theorem norm_mapDomain (a : CrossedProduct (α.restrict f)) : ‖mapDomain f hf a‖ = ‖a‖ :=
  norm_extend f hf a

theorem isometry_mapDomain : Isometry (mapDomain (α := α) f hf) := isometry_extend f hf

@[simp] theorem mapDomain_single (h : H) (a : A) :
    mapDomain (α := α) f hf (single h a) = single (f h) a := by
  classical
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨j, rfl⟩ := hg
    simp [single_apply, hf.eq_iff]
  · rw [mapDomain_apply_of_notMem f hf _ hg, single_apply_of_ne]
    rintro rfl
    exact hg ⟨h, rfl⟩

def subgroupInclusion (α : IsometricAction 𝕜 G A) (H : Subgroup G) :
    CrossedProduct (α.restrict H.subtype) →ₐ[𝕜] CrossedProduct α :=
  mapDomain H.subtype Subtype.val_injective

end Unital

end CrossedProduct

end Bost
