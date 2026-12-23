module

public import Bost.KK.Graded.TensorModule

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

def rawTensorCreationAdjoint (x : M.V) : c.rawTensor M →ₗ[𝕜] (N).V :=
  TensorProduct.lift {
    toFun := fun z => (c.representation (M.inner x z)).toLinearMap
    map_add' a b := by ext y; change c.representation (M.inner x (a+b)) y = _; rw [M.inner_add,map_add]; rfl
    map_smul' r a := by ext y; change c.representation (M.inner x (r • a)) y = _; rw [M.inner_smul,map_smul]; rfl }

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [StarModule 𝕜 C] in
theorem rawTensorCreationAdjoint_tmul (x z : M.V) (y : (N).V) :
    c.rawTensorCreationAdjoint M x (c.rawInternalTmul M z y)=c.representation (M.inner x z) y := rfl

theorem rawTensorCreationAdjoint_pair (x : M.V) (y : (N).V) (p : c.rawTensor M) :
    (N).inner y (c.rawTensorCreationAdjoint M x p)= (H).inner (T x y) ((P).embed p) := by
  have hl : (N).inner y (c.rawTensorCreationAdjoint M x p)=c.rawInternalPairing M (c.rawInternalTmul M x y) p := by
    have he : ((N).innerLinear y).comp (c.rawTensorCreationAdjoint M x) = c.rawPairingRightLin M (c.rawInternalTmul M x y) := by
      apply TensorProduct.ext'
      intro z w
      change (N).inner y (c.rawTensorCreationAdjoint M x (c.rawInternalTmul M z w)) =
        c.rawInternalPairing M (c.rawInternalTmul M x y) (c.rawInternalTmul M z w)
      rw [rawTensorCreationAdjoint_tmul,rawInternalPairing_tmul_left,rawInternalPairingOn_tmul]
    exact DFunLike.congr_fun he p
  exact hl.trans ((P).inner_embed _ _).symm

theorem rawTensorCreationAdjoint_bound (x : M.V) (p : c.rawTensor M) :
    ‖c.rawTensorCreationAdjoint M x p‖ ≤ ‖x‖ * ‖(P).embed p‖ := by
  let y := c.rawTensorCreationAdjoint M x p
  have h : ‖T x y‖≤‖x‖*‖y‖ := by
    have h₁ : ‖T‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖T z v‖≤1*‖z‖*‖v‖
      rw [one_mul]
      apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [← (H).inner_norm,generalTensorCreation_inner]
      calc ‖(N).inner v (c.representation (M.inner z z) v)‖ ≤ ‖v‖*‖c.representation (M.inner z z) v‖ := (N).inner_bound _ _
        _ ≤ ‖v‖*(‖M.inner z z‖*‖v‖) := mul_le_mul_of_nonneg_left ((c.representation _).le_of_opNorm_le (c.representation_bound _) _) (norm_nonneg _)
        _ = (‖z‖*‖v‖)^2 := by rw [M.inner_norm]; ring
    have hh : ‖T x‖ ≤ ‖x‖ := by simpa only [one_mul] using (T).le_of_opNorm_le h₁ x
    exact (T x).le_of_opNorm_le hh y
  have hsq : ‖y‖^2 ≤ ‖x‖ * ‖y‖ * ‖(P).embed p‖ := by
    rw [← (N).inner_norm,show (N).inner y y=(H).inner (T x y) ((P).embed p) from rawTensorCreationAdjoint_pair c M x y p]
    exact ((H).inner_bound _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg y) with hz|hz
  · change ‖y‖≤_ ; rw [← hz]; positivity
  · change ‖y‖≤_
    apply (le_of_mul_le_mul_right _ hz)
    nlinarith only [hsq]

def generalTensorCreationAdjoint (x : M.V) : (H).V →L[𝕜] (N).V :=
  LinearMap.extendOfNorm (c.rawTensorCreationAdjoint M x) (P).embed

theorem generalTensorCreationAdjoint_embed (x : M.V) (p : c.rawTensor M) :
    c.generalTensorCreationAdjoint M x ((P).embed p)=c.rawTensorCreationAdjoint M x p :=
  LinearMap.extendOfNorm_eq (P).denseRange_embed ⟨‖x‖,c.rawTensorCreationAdjoint_bound M x⟩ p

theorem generalTensorCreationAdjoint_creation (x z : M.V) (y : (N).V) :
    c.generalTensorCreationAdjoint M x (T z y)=c.representation (M.inner x z) y := by
  exact (generalTensorCreationAdjoint_embed c M x (c.rawInternalTmul M z y)).trans (rawTensorCreationAdjoint_tmul c M x z y)

theorem generalTensorCreation_isAdjoint (x : M.V) (y : (N).V) (p : (H).V) :
    (H).inner (T x y) p=(N).inner y (c.generalTensorCreationAdjoint M x p) := by
  refine (P).denseRange_embed.induction_on p (isClosed_eq ((H).innerCLM _).continuous
    (((N).innerCLM _).continuous.comp (c.generalTensorCreationAdjoint M x).continuous)) (fun u => ?_)
  exact (rawTensorCreationAdjoint_pair c M x y u).symm.trans
    (congrArg ((N).inner y) (generalTensorCreationAdjoint_embed c M x u).symm)

end Bost.Analytic.KasparovCorrespondence
