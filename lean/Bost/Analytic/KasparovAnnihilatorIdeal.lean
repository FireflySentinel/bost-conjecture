module

public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public section

noncomputable section

namespace Bost.Analytic

variable {A : Type*} [CStarAlgebra A]

structure ClosedRightIdeal (A : Type*) [CStarAlgebra A] where
  submodule : Submodule ℂ A
  isClosed : IsClosed (submodule : Set A)
  mul_mem_right {x : A} (hx : x ∈ submodule) (y : A) : x*y ∈ submodule

namespace ClosedRightIdeal

variable (J : ClosedRightIdeal A)

def comap {D : Type*} [CStarAlgebra D] (f : D →⋆ₐ[ℂ] A) : ClosedRightIdeal D where
  submodule := J.submodule.comap f.toAlgHom.toLinearMap
  isClosed := J.isClosed.preimage (f.toAlgHom.toLinearMap.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le f x).trans_eq (one_mul _).symm)).continuous
  mul_mem_right hx y := by
    change f (_*y) ∈ J.submodule
    rw [map_mul]
    exact J.mul_mem_right hx (f y)

def Normalizes (x : A) := ∀ y ∈ J.submodule, x*y ∈ J.submodule

theorem normalizes_of_mem {x : A} (hx : x ∈ J.submodule) : J.Normalizes x := fun y _ => J.mul_mem_right hx y

def normalizer : StarSubalgebra ℂ A where
  carrier := {x | J.Normalizes x ∧ J.Normalizes (star x)}
  add_mem' {_ _} hx hy := by
    refine ⟨fun w hw => ?_,fun w hw => ?_⟩
    · rw [add_mul]; exact J.submodule.add_mem (hx.1 w hw) (hy.1 w hw)
    · rw [star_add,add_mul]; exact J.submodule.add_mem (hx.2 w hw) (hy.2 w hw)
  mul_mem' {_ _} hx hy := by
    refine ⟨fun w hw => ?_,fun w hw => ?_⟩
    · rw [mul_assoc]; exact hx.1 _ (hy.1 _ hw)
    · rw [star_mul,mul_assoc]; exact hy.2 _ (hx.2 _ hw)
  algebraMap_mem' z := by
    refine ⟨fun w hw => ?_,fun w hw => ?_⟩
    · rw [← Algebra.smul_def]; exact J.submodule.smul_mem z hw
    · rw [← algebraMap_star_comm,← Algebra.smul_def]; exact J.submodule.smul_mem _ hw
  star_mem' hx := ⟨hx.2,by simpa only [star_star] using hx.1⟩

theorem mem_normalizer (x : A) : x ∈ J.normalizer ↔ J.Normalizes x ∧ J.Normalizes (star x) := Iff.rfl

theorem isClosed_normalizer : IsClosed (J.normalizer : Set A) := by
  have h : IsClosed {x : A | J.Normalizes x} := by
    have he : {x : A | J.Normalizes x} = ⋂ w : J.submodule, (fun x : A => x*w.val) ⁻¹' (J.submodule : Set A) := by
      ext x
      simp only [Set.mem_ofPred_eq,Normalizes,Set.mem_iInter,Set.mem_preimage,SetLike.mem_coe]
      exact ⟨fun hx w => hx w w.property,fun hx y hy => hx ⟨y,hy⟩⟩
    rw [he]
    exact isClosed_iInter fun w => J.isClosed.preimage (continuous_id.mul continuous_const)
  exact h.inter (h.preimage continuous_star)

instance normalizerCStar : CStarAlgebra J.normalizer :=
  letI : IsClosed (J.normalizer : Set A) := J.isClosed_normalizer
  StarSubalgebra.cstarAlgebra J.normalizer

def normalizerIdeal : OAI.Pureness.ClosedStarIdeal J.normalizer where
  ideal := TwoSidedIdeal.mk' {x : J.normalizer | x.val ∈ J.submodule ∧ star x.val ∈ J.submodule}
    (by simp [J.submodule.zero_mem])
    (by intro x y hx hy; exact ⟨J.submodule.add_mem hx.1 hy.1,
      by change star (x.val+y.val) ∈ J.submodule; rw [star_add]; exact J.submodule.add_mem hx.2 hy.2⟩)
    (by intro x hx; exact ⟨J.submodule.neg_mem hx.1,by
      change star (-x.val) ∈ J.submodule; rw [star_neg]; exact J.submodule.neg_mem hx.2⟩)
    (by intro x y hy; exact ⟨x.property.1 _ hy.1,by
      change star (x.val*y.val) ∈ J.submodule; rw [star_mul]; exact J.mul_mem_right hy.2 _⟩)
    (by intro x y hx; exact ⟨J.mul_mem_right hx.1 _,by
      change star (x.val*y.val) ∈ J.submodule; rw [star_mul]; exact y.property.2 _ hx.2⟩)
  star_mem := by
    intro x hx
    rw [TwoSidedIdeal.mem_mk'] at hx ⊢
    exact ⟨hx.2,by change star (star x.val) ∈ J.submodule; rw [star_star]; exact hx.1⟩
  isClosed := by
    rw [TwoSidedIdeal.coe_mk']
    exact (J.isClosed.preimage continuous_subtype_val).inter
      (J.isClosed.preimage (continuous_star.comp continuous_subtype_val))

theorem mem_normalizerIdeal (x : J.normalizer) :
    x ∈ J.normalizerIdeal.ideal ↔ x.val ∈ J.submodule ∧ star x.val ∈ J.submodule := by
  simp only [normalizerIdeal,TwoSidedIdeal.mem_mk',Set.mem_ofPred_eq]

end ClosedRightIdeal

end Bost.Analytic
