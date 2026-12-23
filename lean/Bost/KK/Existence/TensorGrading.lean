module

public import Bost.KK.Existence.TensorAction
public import Bost.KK.Existence.TensorAmplification
public import Bost.KK.Uniqueness.SelfAdjoint

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (M : HilbertModule 𝕜 B)


local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert
local notation "T" => c.generalTensorCreation M

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem tensorGrade_pair (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1)
    (x x' : M.V) (y y' : (N).V) :
    (N).inner (c.grading.val y) (c.representation (M.inner (S.val x) (S.val x')) (c.grading.val y')) =
      (N).inner y (c.representation (M.inner x x') y') := by
  have h : M.inner (S.val x) (S.val x')=M.inner x x' := by
    rw [M.isAdjoint_star S,hS]
    exact congrArg (M.inner x) (DFunLike.congr_fun (congrArg Subtype.val hS₂) x')
  rw [h,(N).isAdjoint_star c.grading,c.grading_star]
  have hh : c.grading.val (c.representation (M.inner x x') (c.grading.val y')) =
      c.representation (M.inner x x') y' := by
    have hcomm := DFunLike.congr_fun (c.representation_even (M.inner x x')) (c.grading.val y')
    exact hcomm.trans (congrArg (c.representation (M.inner x x')) (DFunLike.congr_fun (congrArg Subtype.val c.grading_square) y'))
  rw [hh]

def tensorGradeMap (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) : (H).V →L[𝕜] (H).V :=
  c.tensorIsometricMap M S.val.toLinearMap c.grading.val.toLinearMap (AddMonoidHom.id C)
    (c.rawTensorMap_pair M _ _ _ (c.tensorGrade_pair M S hS hS₂)) (fun _ => rfl)

theorem tensorGradeMap_creation (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) (x : M.V) (y : (N).V) :
    c.tensorGradeMap M S hS hS₂ (T x y)=T (S.val x) (c.grading.val y) :=
  c.tensorIsometricMap_creation M _ _ _ _ _ x y

theorem tensorGradeMap_square (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) :
    c.tensorGradeMap M S hS hS₂*c.tensorGradeMap M S hS hS₂=1 := by
  apply c.tensor_ext M
  intro x y
  change c.tensorGradeMap M S hS hS₂ (c.tensorGradeMap M S hS hS₂ (T x y))=T x y
  rw [tensorGradeMap_creation,tensorGradeMap_creation]
  exact congrArg₂ (fun a b => T a b) (DFunLike.congr_fun (congrArg Subtype.val hS₂) x)
    (DFunLike.congr_fun (congrArg Subtype.val c.grading_square) y)

theorem tensorGradeMap_adjoint (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) :
    (H).IsAdjoint (c.tensorGradeMap M S hS hS₂) (c.tensorGradeMap M S hS hS₂) := by
  let U := c.tensorGradeMap M S hS hS₂
  intro p q
  have h : U (U q)=q := DFunLike.congr_fun (c.tensorGradeMap_square M S hS hS₂) q
  calc (H).inner (U p) q = (H).inner (U p) (U (U q)) := congrArg ((H).inner (U p)) h.symm
    _ = (H).inner p (U q) := c.tensorIsometricMap_inner M _ _ (AddMonoidHom.id C) _ _ p (U q)

def tensorGrading (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) : (H).adjointable :=
  ⟨c.tensorGradeMap M S hS hS₂,c.tensorGradeMap M S hS hS₂,c.tensorGradeMap_adjoint M S hS hS₂⟩

theorem tensorGrading_star (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) :
    star (c.tensorGrading M S hS hS₂)=c.tensorGrading M S hS hS₂ :=
  Subtype.ext (((H).isAdjoint_star _).unique (c.tensorGradeMap_adjoint M S hS hS₂))

theorem tensorGrading_square (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) :
    c.tensorGrading M S hS hS₂*c.tensorGrading M S hS hS₂=1 :=
  Subtype.ext (c.tensorGradeMap_square M S hS hS₂)

theorem tensorGrading_creation (S : M.adjointable) (hS : star S=S) (hS₂ : S*S=1) (x : M.V) (y : (N).V) :
    (c.tensorGrading M S hS hS₂).val (T x y)=T (S.val x) (c.grading.val y) :=
  c.tensorGradeMap_creation M S hS hS₂ x y

def tensorAmpHom : M.adjointable →⋆ₐ[𝕜] (H).adjointable where
  toFun := c.tensorAmp M
  map_zero' := by
    apply Subtype.ext
    apply c.tensor_ext M
    intro x y
    rw [tensorAmp_creation]
    change T 0 y=0
    rw [map_zero,zero_apply]
  map_one' := by
    apply Subtype.ext
    apply c.tensor_ext M
    intro x y
    rw [tensorAmp_creation]
    rfl
  map_add' S R := by
    apply Subtype.ext
    apply c.tensor_ext M
    intro x y
    rw [tensorAmp_creation]
    change T (S.val x+R.val x) y=(c.tensorAmp M S).val (T x y)+(c.tensorAmp M R).val (T x y)
    rw [map_add,add_apply,tensorAmp_creation,tensorAmp_creation]
  map_mul' S R := by
    apply Subtype.ext
    apply c.tensor_ext M
    intro x y
    rw [tensorAmp_creation]
    change T (S.val (R.val x)) y=(c.tensorAmp M S).val ((c.tensorAmp M R).val (T x y))
    rw [tensorAmp_creation,tensorAmp_creation]
  commutes' r := by
    apply Subtype.ext
    apply c.tensor_ext M
    intro x y
    rw [tensorAmp_creation]
    change T (r • x) y=r • T x y
    rw [map_smul,smul_apply]
  map_star' S := by
    apply Subtype.ext
    have h : (H).IsAdjoint (c.tensorAmp M S).val (c.tensorAmp M (star S)).val :=
      (P).inner_extend_adjoint (P) (c.rawAmp M S) ‖S‖ (norm_nonneg _) (c.rawAmp_bound M S)
        (c.rawAmp M (star S)) ‖star S‖ (norm_nonneg _) (c.rawAmp_bound M (star S)) (c.rawAmp_pair M S)
    exact (((H).isAdjoint_star (c.tensorAmp M S)).unique h).symm

theorem tensorAmpHom_creation (S : M.adjointable) (x : M.V) (y : (N).V) :
    (c.tensorAmpHom M S).val (T x y)=T (S.val x) y := c.tensorAmp_creation M S x y

theorem tensorAmp_norm_le (S : M.adjointable) : ‖c.tensorAmp M S‖≤‖S‖ :=
  (P).norm_extend_le (P) (c.rawAmp M S) ‖S‖ (norm_nonneg _) (c.rawAmp_bound M S)

end Bost.Analytic.KasparovCycle
