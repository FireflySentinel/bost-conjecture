module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    (M : HilbertModule 𝕜 B)

local notation "D" => Unitization 𝕜 B

def unitizedRight (b : D) : M.V →L[𝕜] M.V := b.fst • 1 + M.right b.snd

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [StarModule 𝕜 B] in
theorem unitizedRight_apply (b : D) (x : M.V) : M.unitizedRight b x = b.fst • x + M.right b.snd x := rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [StarModule 𝕜 B] in
theorem unitizedRight_inner (b : D) (x y : M.V) :
    (M.inner x (M.unitizedRight b y) : D) = (M.inner x y : D) * b := by
  apply Unitization.ext
  · simp
  · change M.inner x (b.fst • y + M.right b.snd y) = 0 • b.snd + b.fst • M.inner x y + M.inner x y * b.snd
    rw [M.inner_add, M.inner_smul, M.inner_right, zero_smul, zero_add]

theorem unitizedRight_inner_left (b : D) (x y : M.V) :
    (M.inner (M.unitizedRight b x) y : D) = star b * (M.inner x y : D) := by
  have h := congrArg star (M.unitizedRight_inner b y x)
  simpa only [star_mul, ← Unitization.inr_star, M.inner_star] using h

theorem norm_unitizedRight_apply_le (b : D) (x : M.V) : ‖M.unitizedRight b x‖ ≤ ‖b‖ * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg b) (norm_nonneg x))
  calc
    _ = ‖(M.inner (M.unitizedRight b x) (M.unitizedRight b x) : D)‖ := by
      rw [Unitization.norm_inr, M.inner_norm]
    _ = ‖star b * ((M.inner x x : D) * b)‖ := by rw [M.unitizedRight_inner_left, M.unitizedRight_inner]
    _ ≤ ‖b‖ * (‖x‖ ^ 2 * ‖b‖) := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      apply mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans_eq ?_) (norm_nonneg b)
      rw [Unitization.norm_inr, M.inner_norm]
    _ = (‖b‖ * ‖x‖)^2 := by ring

omit [StarModule 𝕜 B] in
theorem unitizedRight_mul (b d : D) (x : M.V) :
    M.unitizedRight (b*d) x = M.unitizedRight d (M.unitizedRight b x) := by
  apply M.eq_of_inner_eq
  intro y
  apply Unitization.inr_injective (R := 𝕜)
  rw [M.unitizedRight_inner, M.unitizedRight_inner, M.unitizedRight_inner, mul_assoc]

def unitizedHilbertModule : HilbertModule 𝕜 D where
  V := M.V
  right :=
    ({ toFun := M.unitizedRight
       map_add' b d := by
         apply ContinuousLinearMap.ext
         intro x
         simp only [add_apply, M.unitizedRight_apply, Unitization.fst_add, Unitization.snd_add,
           add_smul, map_add]
         abel
       map_smul' r b := by
         apply ContinuousLinearMap.ext
         intro x
         simp only [smul_apply, M.unitizedRight_apply, Unitization.fst_smul,
           Unitization.snd_smul, map_smul, RingHom.id_apply, smul_add, smul_assoc] } :
      D →ₗ[𝕜] (M.V →L[𝕜] M.V)).mkContinuous 1 (fun b => by
           rw [one_mul]
           exact opNorm_le_bound _ (norm_nonneg b) (M.norm_unitizedRight_apply_le b))
  right_mul := M.unitizedRight_mul
  right_bound := M.norm_unitizedRight_apply_le
  inner x y := (M.inner x y : D)
  inner_add x y z := by rw [M.inner_add, Unitization.inr_add]
  inner_smul r x y := by rw [M.inner_smul, Unitization.inr_smul]
  inner_right x y b := M.unitizedRight_inner b x y
  inner_star x y := by
    rw [← Unitization.inr_star, M.inner_star]
  inner_positive x := by
    obtain ⟨a,ha⟩ := M.inner_positive x
    refine ⟨(a : D), ?_⟩
    rw [ha, Unitization.inr_mul, Unitization.inr_star]
  inner_norm x := by rw [Unitization.norm_inr, M.inner_norm]
  inner_bound x y := by rw [Unitization.norm_inr]; exact M.inner_bound x y

def unitizedAdjointable (T : M.adjointable) : M.unitizedHilbertModule.adjointable :=
  ⟨T.val,(star T).val,fun x y => congrArg (fun b : B => (b : D)) (M.isAdjoint_star T x y)⟩

def unitizedAdjointableHom : M.adjointable →⋆ₐ[𝕜] M.unitizedHilbertModule.adjointable where
  toFun := M.unitizedAdjointable
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' T := Subtype.ext (((M.unitizedHilbertModule).isAdjoint_star _).unique
    (fun x y => congrArg (fun b : B => (b : D)) (M.isAdjoint_star T x y))).symm

end Bost.Analytic.HilbertModule
