module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Group.Seminorm

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

namespace IsometricLimit

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {A : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)]
  (f : ∀ i j (_ : i ≤ j), A i →⋆ₙₐ[ℂ] A j)
  [DirectedSystem A (fun i j h => f i j h)]
  [Fact (∀ i j (h : i ≤ j) (a : A i), ‖f i j h a‖ = ‖a‖)]

abbrev Carrier := DirectLimit A f

def limitNorm : Carrier f → ℝ :=
  DirectLimit.lift f (fun _ a => ‖a‖)
    (fun i j h a => (Fact.out (p:=∀ i j (h : i ≤ j) (a : A i), ‖f i j h a‖ = ‖a‖) i j h a).symm)

omit [Nonempty I] in
theorem limitNorm_mk (i : I) (a : A i) : limitNorm f (⟦⟨i,a⟩⟧ : Carrier f) = ‖a‖ := rfl

def normData : AddGroupNorm (Carrier f) where
  toFun := limitNorm f
  map_zero' := by
    let i := Classical.arbitrary I
    rw [DirectLimit.zero_def (f:=f) i,limitNorm_mk,norm_zero]
  neg' := by
    apply DirectLimit.induction
    intro i a
    rw [DirectLimit.neg_def,limitNorm_mk,limitNorm_mk,norm_neg]
  add_le' := by
    apply DirectLimit.induction₂
    intro i a b
    rw [DirectLimit.add_def,limitNorm_mk,limitNorm_mk,limitNorm_mk]
    exact norm_add_le _ _
  eq_zero_of_map_eq_zero' := by
    apply DirectLimit.induction
    intro i a h
    rw [limitNorm_mk] at h
    rw [norm_eq_zero.mp h,DirectLimit.zero_def (f:=f) i]

instance limitNormedAddCommGroup : NormedAddCommGroup (Carrier f) :=
  (normData f).toNormedAddCommGroup

theorem norm_mk (i : I) (a : A i) : ‖(⟦⟨i,a⟩⟧ : Carrier f)‖ = ‖a‖ := rfl

instance limitNormedRing : NonUnitalNormedRing (Carrier f) where
  __ : NormedAddCommGroup (Carrier f) := limitNormedAddCommGroup f
  __ : NonUnitalRing (Carrier f) := inferInstance
  norm_mul_le := by
    apply DirectLimit.induction₂
    intro i a b
    rw [DirectLimit.mul_def,norm_mk,norm_mk,norm_mk]
    exact norm_mul_le _ _

instance limitNormedSpace : NormedSpace ℂ (Carrier f) where
  norm_smul_le z := by
    apply DirectLimit.induction
    intro i a
    rw [DirectLimit.smul_def,norm_mk,norm_mk]
    exact norm_smul_le _ _

instance limitStarRing : StarRing (Carrier f) where
  __ : StarMul (Carrier f) := inferInstance
  star_add := DirectLimit.induction₂ f fun i _ _ => by
    simp_rw [DirectLimit.add_def,DirectLimit.star_def,star_add,DirectLimit.add_def]

instance limitCStarRing : CStarRing (Carrier f) where
  norm_mul_self_le := by
    apply DirectLimit.induction
    intro i a
    rw [DirectLimit.star_def,DirectLimit.mul_def,norm_mk,norm_mk]
    exact CStarRing.norm_mul_self_le _

def stageInclude (i : I) : A i →⋆ₙₐ[ℂ] Carrier f where
  __ := DirectLimit.NonUnitalAlgebra.of A f i
  toFun a := ⟦⟨i,a⟩⟧
  map_star' _ := rfl

theorem stageInclude_isometry (i : I) : Isometry (stageInclude f i) :=
  AddMonoidHomClass.isometry_of_norm (stageInclude f i) (norm_mk f i)

variable {B : Type*} [NonUnitalCStarAlgebra B]

def liftStageHom (g : ∀ i, A i →⋆ₙₐ[ℂ] B) (hg : ∀ i j h a, g j (f i j h a) = g i a) :
    Carrier f →⋆ₙₐ[ℂ] B where
  __ := DirectLimit.NonUnitalAlgebra.lift A f B (fun i => (g i).toNonUnitalAlgHom) hg
  map_star' := by
    apply DirectLimit.induction
    intro i a
    exact map_star (g i) a

omit [Fact (∀ i j (h : i ≤ j) (a : A i), ‖f i j h a‖ = ‖a‖)] in
theorem liftStageHom_mk (g : ∀ i, A i →⋆ₙₐ[ℂ] B) (hg : ∀ i j h a, g j (f i j h a) = g i a)
    (i : I) (a : A i) : liftStageHom f g hg (⟦⟨i,a⟩⟧ : Carrier f) = g i a := rfl

theorem norm_liftStageHom_le (g : ∀ i, A i →⋆ₙₐ[ℂ] B) (hg : ∀ i j h a, g j (f i j h a) = g i a)
    (x : Carrier f) : ‖liftStageHom f g hg x‖ ≤ ‖x‖ := by
  induction x using DirectLimit.induction with
  | _ i a =>
    rw [liftStageHom_mk,norm_mk]
    exact NonUnitalStarAlgHom.norm_apply_le (g i) a

end IsometricLimit

end Bost.Amenable.HigsonKasparov
