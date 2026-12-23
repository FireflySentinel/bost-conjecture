module

public import Bost.KK.Graded.TensorAction
public import Bost.KK.Graded.TensorAmplification
public import Bost.KK.Uniqueness.SelfAdjoint

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCorrespondence

open Bost.KK.Fiber Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCorrespondence β γ)
  (M : HilbertModule 𝕜 B)


local notation "P" => c.rawTensorPreHilbert M
local notation "H" => c.tensorHilbert M
local notation "N" => c.E.hilbert
local notation "T" => c.generalTensorCreation M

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

end Bost.Analytic.KasparovCorrespondence
