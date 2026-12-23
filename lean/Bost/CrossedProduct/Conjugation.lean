module

public import Bost.CrossedProduct.Isotropy

@[expose] public section

noncomputable section

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  (α : IsometricAction 𝕜 G A)

def conjugate (s : G) : CrossedProduct α ≃ₐ[𝕜] CrossedProduct α := by
  let u := single (α := α) s (1 : A)
  let v := single (α := α) s⁻¹ (1 : A)
  have huv : u * v = 1 := by simp [u, v, one_def]
  have hvu : v * u = 1 := by simp [u, v, one_def]
  exact
    { toFun := fun a => v * a * u
      invFun := fun a => u * a * v
      left_inv := fun a => calc
        u * (v * a * u) * v = (u * v) * a * (u * v) := by simp only [mul_assoc]
        _ = a := by rw [huv, one_mul, mul_one]
      right_inv := fun a => calc
        v * (u * a * v) * u = (v * u) * a * (v * u) := by simp only [mul_assoc]
        _ = a := by rw [hvu, one_mul, mul_one]
      map_add' := fun a b => by rw [mul_add, add_mul]
      map_mul' := fun a b => calc
        v * (a * b) * u = v * a * (u * v) * b * u := by simp [huv, mul_assoc]
        _ = (v * a * u) * (v * b * u) := by simp only [mul_assoc]
      commutes' := fun c => by
        rw [← Algebra.commutes c v, mul_assoc, hvu, mul_one] }

theorem conjugate_def (s : G) (a : CrossedProduct α) :
    conjugate α s a = single s⁻¹ 1 * a * single s 1 := rfl

@[simp] theorem conjugate_apply (s : G) (a : CrossedProduct α) (g : G) :
    conjugate α s a g = α s⁻¹ (a (s * g * s⁻¹)) := by
  rw [conjugate_def, mul_single_apply, single_mul_apply]
  simp [mul_assoc]

@[simp] theorem conjugate_single (s g : G) (a : A) :
    conjugate α s (single g a) = single (s⁻¹ * g * s) (α s⁻¹ a) := by
  rw [conjugate_def, single_mul_single, single_mul_single]
  simp

@[simp] theorem norm_conjugate (s : G) (a : CrossedProduct α) : ‖conjugate α s a‖ = ‖a‖ := by
  simp only [norm_eq_tsum, conjugate_apply, IsometricAction.norm_apply]
  exact ((Equiv.mulLeft s).trans (Equiv.mulRight s⁻¹)).tsum_eq fun g => ‖a g‖

theorem isometry_conjugate (s : G) : Isometry (conjugate α s) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_conjugate α s)

theorem conjugate_mul (s t : G) :
    conjugate α (s * t) = (conjugate α s).trans (conjugate α t) := by
  apply AlgEquiv.ext
  intro a
  apply CrossedProduct.ext
  intro g
  change conjugate α (s * t) a g = conjugate α t (conjugate α s a) g
  simp [mul_inv_rev, mul_assoc]

theorem subgroupInclusion_conjugate (K : Subgroup G) (k : K)
    (a : CrossedProduct (α.restrict K.subtype)) :
    subgroupInclusion α K (conjugate (α.restrict K.subtype) k a) =
      conjugate α k.val (subgroupInclusion α K a) := by
  rw [conjugate_def, conjugate_def, map_mul, map_mul]
  unfold subgroupInclusion
  rw [mapDomain_single (α := α) K.subtype Subtype.val_injective,
    mapDomain_single (α := α) K.subtype Subtype.val_injective]
  rfl

section Subgroups

variable (H K : Subgroup G) (s : G) (hs : ∀ h ∈ H, s⁻¹ * h * s ∈ K)

def conjugateIntoSubgroup :
    CrossedProduct (α.restrict H.subtype) →ₐ[𝕜] subgroupSupport α K :=
  (conjugate α s).toAlgHom.comp (subgroupInclusion α H) |>.codRestrict _ fun b => by
    apply (mem_subgroupSupport_iff α K).mpr
    intro g hg
    change conjugate α s (subgroupInclusion α H b) g = 0
    rw [conjugate_apply,
      (mem_range_subgroupInclusion_iff α H).mp ⟨b, rfl⟩, map_zero]
    intro h
    exact hg (by simpa [mul_assoc] using hs (s * g * s⁻¹) h)

def subgroupConjugate :
    CrossedProduct (α.restrict H.subtype) →ₐ[𝕜] CrossedProduct (α.restrict K.subtype) :=
  (subgroupSupportEquiv α K).symm.toAlgHom.comp (conjugateIntoSubgroup α H K s hs)

theorem subgroupInclusion_subgroupConjugate (a : CrossedProduct (α.restrict H.subtype)) :
    subgroupInclusion α K (subgroupConjugate α H K s hs a) =
      conjugate α s (subgroupInclusion α H a) := by
  exact congrArg Subtype.val
    ((subgroupSupportEquiv α K).apply_symm_apply (conjugateIntoSubgroup α H K s hs a))

@[simp] theorem norm_subgroupConjugate (a : CrossedProduct (α.restrict H.subtype)) :
    ‖subgroupConjugate α H K s hs a‖ = ‖a‖ := by
  calc
    ‖subgroupConjugate α H K s hs a‖ = ‖subgroupInclusion α K (subgroupConjugate α H K s hs a)‖ :=
      (norm_mapDomain K.subtype Subtype.val_injective _).symm
    _ = ‖a‖ := by
      rw [subgroupInclusion_subgroupConjugate, norm_conjugate]
      exact norm_mapDomain H.subtype Subtype.val_injective _

theorem isometry_subgroupConjugate : Isometry (subgroupConjugate α H K s hs) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_subgroupConjugate α H K s hs)

@[simp] theorem subgroupConjugate_single (h : H) (a : A) :
    subgroupConjugate α H K s hs (single h a) =
      single (⟨s⁻¹ * h.val * s, hs h.val h.property⟩ : K) (α s⁻¹ a) := by
  apply (isometry_mapDomain (α := α) K.subtype Subtype.val_injective).injective
  change subgroupInclusion α K (subgroupConjugate α H K s hs (single h a)) =
    subgroupInclusion α K (single (⟨s⁻¹ * h.val * s, hs h.val h.property⟩ : K) (α s⁻¹ a))
  rw [subgroupInclusion_subgroupConjugate]
  unfold subgroupInclusion
  rw [mapDomain_single (α := α) H.subtype Subtype.val_injective,
    mapDomain_single (α := α) K.subtype Subtype.val_injective, conjugate_single]
  rfl

end Subgroups

section Orbits

variable (H K : Subgroup G) (s : G)
  (f : G ⧸ H → G ⧸ K)
  (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (hs : f ((1 : G) : G ⧸ H) = (s : G ⧸ K))

include hf hs in
theorem conjugated_mem_of_orbitMap (h : G) (hh : h ∈ H) : s⁻¹ * h * s ∈ K := by
  have hfix : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    MulAction.mem_stabilizer_iff.mp (by rw [MulAction.stabilizer_quotient]; exact hh)
  have hfix' : h • (s : G ⧸ K) = (s : G ⧸ K) := by
    simpa only [hf, hs] using congrArg f hfix
  have hbase : (s : G ⧸ K) = s • ((1 : G) : G ⧸ K) := by
    change QuotientGroup.mk s = QuotientGroup.mk (s * 1)
    rw [mul_one]
  rw [hbase] at hfix'
  have h' : s⁻¹ * h * s ∈ MulAction.stabilizer G ((1 : G) : G ⧸ K) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hfix', inv_smul_smul]
  rwa [MulAction.stabilizer_quotient] at h'

def orbitMapHom :
    CrossedProduct (α.restrict H.subtype) →ₐ[𝕜] CrossedProduct (α.restrict K.subtype) :=
  subgroupConjugate α H K s (conjugated_mem_of_orbitMap H K s f hf hs)

theorem isometry_orbitMapHom : Isometry (orbitMapHom α H K s f hf hs) :=
  isometry_subgroupConjugate α H K s (conjugated_mem_of_orbitMap H K s f hf hs)

theorem subgroupInclusion_orbitMapHom (a : CrossedProduct (α.restrict H.subtype)) :
    subgroupInclusion α K (orbitMapHom α H K s f hf hs a) =
      conjugate α s (subgroupInclusion α H a) :=
  subgroupInclusion_subgroupConjugate α H K s (conjugated_mem_of_orbitMap H K s f hf hs) a

@[simp] theorem orbitMapHom_single (h : H) (a : A) :
    orbitMapHom α H K s f hf hs (single h a) =
      single (⟨s⁻¹ * h.val * s, conjugated_mem_of_orbitMap H K s f hf hs h.val h.property⟩ : K)
        (α s⁻¹ a) :=
  subgroupConjugate_single α H K s _ h a

theorem orbitMapHom_changeRepresentative (t : G)
    (ht : f ((1 : G) : G ⧸ H) = (t : G ⧸ K)) :
    ∃ k : K, t = s * k.val ∧ orbitMapHom α H K t f hf ht =
      (conjugate (α.restrict K.subtype) k).toAlgHom.comp (orbitMapHom α H K s f hf hs) := by
  have hst : s⁻¹ * t ∈ K := QuotientGroup.eq.mp (hs.symm.trans ht)
  refine ⟨⟨s⁻¹ * t, hst⟩, ?_⟩
  have ht' : t = s * (s⁻¹ * t) := (mul_inv_cancel_left s t).symm
  refine ⟨ht', ?_⟩
  apply AlgHom.ext
  intro a
  apply (isometry_mapDomain (α := α) K.subtype Subtype.val_injective).injective
  change subgroupInclusion α K (orbitMapHom α H K t f hf ht a) =
    subgroupInclusion α K (conjugate (α.restrict K.subtype) ⟨s⁻¹ * t, hst⟩
      (orbitMapHom α H K s f hf hs a))
  rw [subgroupInclusion_conjugate, subgroupInclusion_orbitMapHom, subgroupInclusion_orbitMapHom]
  calc
    conjugate α t (subgroupInclusion α H a) =
        conjugate α (s * (s⁻¹ * t)) (subgroupInclusion α H a) := congrArg
      (fun g => conjugate α g (subgroupInclusion α H a)) ht'
    _ = conjugate α (s⁻¹ * t) (conjugate α s (subgroupInclusion α H a)) := by
      rw [conjugate_mul]
      rfl

end Orbits

end Bost.CrossedProduct
