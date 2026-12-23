module

public import Bost.Analytic.KasparovAnnihilatorIdeal
public import Bost.LocallyCompact.InvariantStarSubalgebraAction

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic

variable {D : Type*} [CStarAlgebra D]
  (J K : ClosedRightIdeal D)

def commonNormalizer : StarSubalgebra ℂ D := J.normalizer ⊓ K.normalizer

theorem commonNormalizer_isClosed : IsClosed (commonNormalizer J K : Set D) :=
  J.isClosed_normalizer.inter K.isClosed_normalizer

instance commonNormalizer_cstar : CStarAlgebra (commonNormalizer J K) :=
  letI : IsClosed (commonNormalizer J K : Set D) := commonNormalizer_isClosed J K
  StarSubalgebra.cstarAlgebra _

def commonNormalizerIdeal : OAI.Pureness.ClosedStarIdeal (commonNormalizer J K) where
  ideal := TwoSidedIdeal.mk' {x : commonNormalizer J K | x.val ∈ J.submodule ∧ star x.val ∈ J.submodule}
    (by simp [J.submodule.zero_mem])
    (by intro x y hx hy; exact ⟨J.submodule.add_mem hx.1 hy.1,by
      change star (x.val+y.val) ∈ J.submodule
      rw [star_add]
      exact J.submodule.add_mem hx.2 hy.2⟩)
    (by intro x hx; exact ⟨J.submodule.neg_mem hx.1,by
      change star (-x.val) ∈ J.submodule
      rw [star_neg]
      exact J.submodule.neg_mem hx.2⟩)
    (by intro x y hy; exact ⟨x.property.1.1 _ hy.1,by
      change star (x.val*y.val) ∈ J.submodule
      rw [star_mul]
      exact J.mul_mem_right hy.2 _⟩)
    (by intro x y hx; exact ⟨J.mul_mem_right hx.1 _,by
      change star (x.val*y.val) ∈ J.submodule
      rw [star_mul]
      exact y.property.1.2 _ hx.2⟩)
  star_mem := by
    intro x hx
    rw [TwoSidedIdeal.mem_mk'] at hx ⊢
    exact ⟨hx.2,by change star (star x.val) ∈ J.submodule; rw [star_star]; exact hx.1⟩
  isClosed := by
    rw [TwoSidedIdeal.coe_mk']
    exact (J.isClosed.preimage continuous_subtype_val).inter
      (J.isClosed.preimage (continuous_star.comp continuous_subtype_val))

theorem mem_commonNormalizerIdeal (x : commonNormalizer J K) :
    x ∈ (commonNormalizerIdeal J K).ideal ↔ x.val ∈ J.submodule ∧ star x.val ∈ J.submodule := by
  simp only [commonNormalizerIdeal,TwoSidedIdeal.mem_mk',Set.mem_ofPred]

variable {G : Type*} [Group G] [TopologicalSpace G] (α : IsometricAction ℂ G D) [α.PreservesStar]

omit [TopologicalSpace G] in
theorem normalizer_invariant
    (hJ : ∀ g (x : D), x ∈ J.submodule → α g x ∈ J.submodule)
    (g : G) (x : D) (hx : x ∈ J.normalizer) : α g x ∈ J.normalizer := by
  have h (u : D) (hu : J.Normalizes u) : J.Normalizes (α g u) := by
    intro y hy
    have hy' := hJ g⁻¹ y hy
    have hh := hJ g _ (hu _ hy')
    rw [map_mul,← α.mul_apply,mul_inv_cancel,α.one_apply] at hh
    exact hh
  exact ⟨h x hx.1,by
    rw [← IsometricAction.PreservesStar.map_star (α := α)]
    exact h (star x) hx.2⟩

omit [TopologicalSpace G] in
theorem commonNormalizer_invariant
    (hJ : ∀ g (x : D), x ∈ J.submodule → α g x ∈ J.submodule)
    (hK : ∀ g (x : D), x ∈ K.submodule → α g x ∈ K.submodule)
    (g : G) (x : D) (hx : x ∈ commonNormalizer J K) : α g x ∈ commonNormalizer J K :=
  ⟨normalizer_invariant J α hJ g x hx.1,normalizer_invariant K α hK g x hx.2⟩

def commonNormalizerAction
    (hJ : ∀ g (x : D), x ∈ J.submodule → α g x ∈ J.submodule)
    (hK : ∀ g (x : D), x ∈ K.submodule → α g x ∈ K.submodule) :
    IsometricAction ℂ G (commonNormalizer J K) :=
  α.onStarSubalgebra _ (commonNormalizer_invariant J K α hJ hK)

instance
    (hJ : ∀ g (x : D), x ∈ J.submodule → α g x ∈ J.submodule)
    (hK : ∀ g (x : D), x ∈ K.submodule → α g x ∈ K.submodule) :
    (commonNormalizerAction J K α hJ hK).PreservesStar := by
  unfold commonNormalizerAction
  infer_instance

instance [α.StronglyContinuous]
    (hJ : ∀ g (x : D), x ∈ J.submodule → α g x ∈ J.submodule)
    (hK : ∀ g (x : D), x ∈ K.submodule → α g x ∈ K.submodule) :
    (commonNormalizerAction J K α hJ hK).StronglyContinuous := by
  unfold commonNormalizerAction
  infer_instance

omit [TopologicalSpace G] in
theorem commonNormalizerIdeal_invariant
    (hJ : ∀ g (x : D), x ∈ J.submodule → α g x ∈ J.submodule)
    (hK : ∀ g (x : D), x ∈ K.submodule → α g x ∈ K.submodule)
    (g : G) (x : commonNormalizer J K) (hx : x ∈ (commonNormalizerIdeal J K).ideal) :
    commonNormalizerAction J K α hJ hK g x ∈ (commonNormalizerIdeal J K).ideal := by
  rw [mem_commonNormalizerIdeal] at hx ⊢
  exact ⟨hJ g _ hx.1,by
    change star (α g x.val) ∈ J.submodule
    rw [← IsometricAction.PreservesStar.map_star (α := α)]
    exact hJ g _ hx.2⟩

end Bost.KK.Associativity
