module

public import Bost.Analytic.HilbertModuleApproximateUnit
public import Bost.Analytic.KasparovCycle
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section
open ContinuousLinearMap Filter
open scoped InnerProductSpace CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M N : HilbertModule ℂ B)

abbrev nonUnitalStandard : HilbertModule ℂ B where
  V := B
  right := (ContinuousLinearMap.mul ℂ B).flip
  right_mul b d x := (mul_assoc x b d).symm
  right_bound b x := (norm_mul_le x b).trans_eq (mul_comm _ _)
  inner x y := star x * y
  inner_add x y z := mul_add _ _ _
  inner_smul r x y := by rw [mul_smul_comm]
  inner_right x y b := (mul_assoc _ _ _).symm
  inner_star x y := by rw [star_mul, star_star]
  inner_positive x := ⟨x, rfl⟩
  inner_norm x := by rw [CStarRing.norm_star_mul_self, pow_two]
  inner_bound x y := (norm_mul_le _ _).trans_eq (congrArg (· * ‖y‖) (norm_star x))

@[instance_reducible] def oppositeAction (M : HilbertModule ℂ B) : SMul Bᵐᵒᵖ M.V := ⟨fun b x => M.right b.unop x⟩

@[instance_reducible] def asCStarModule (M : HilbertModule ℂ B) :
    letI := oppositeAction M
    CStarModule Bᵐᵒᵖ M.V := by
  letI := oppositeAction M
  exact
    { inner := fun x y => MulOpposite.op (M.inner x y)
      inner_add_right := fun {x y z} => congrArg MulOpposite.op (M.inner_add x y z)
      inner_self_nonneg := fun {x} => by
        obtain ⟨b,hb⟩ := M.inner_positive x
        exact MulOpposite.op_nonneg.mpr (hb ▸ star_mul_self_nonneg b)
      inner_self := fun {x} => by
        constructor
        · intro hx
          have h : M.inner x x = 0 := MulOpposite.op_injective hx
          have hx' : ‖x‖ ^ 2 = 0 := (M.inner_norm x).symm.trans (by rw [h,norm_zero])
          exact norm_eq_zero.mp (by nlinarith)
        · rintro rfl
          exact congrArg MulOpposite.op (M.inner_zero_left 0)
      inner_op_smul_right := fun {b x y} => congrArg MulOpposite.op (M.inner_right x y b.unop)
      inner_smul_right_complex := fun {r x y} => congrArg MulOpposite.op (M.inner_smul r x y)
      star_inner := fun {x y} => congrArg MulOpposite.op (M.inner_star x y)
      norm_eq_sqrt_norm_inner_self := fun {x} => by
        change ‖x‖ = Real.sqrt ‖M.inner x x‖
        rw [M.inner_norm, Real.sqrt_sq (norm_nonneg _)] }

local instance : SMul Bᵐᵒᵖ M.V := oppositeAction M
local instance : SMul Bᵐᵒᵖ N.V := oppositeAction N
local instance : CStarModule Bᵐᵒᵖ M.V := asCStarModule M
local instance : CStarModule Bᵐᵒᵖ N.V := asCStarModule N

local notation "W" => WithCStarModule Bᵐᵒᵖ (M.V × N.V)

def directSumRightLinear : B →ₗ[ℂ] W →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun b x => WithCStarModule.equiv Bᵐᵒᵖ _ |>.symm (M.right b x.1, N.right b x.2))
    (fun b d x => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (map_add (M.right.flip x.1) b d) (map_add (N.right.flip x.2) b d)))
    (fun r b x => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (map_smul (M.right.flip x.1) r b) (map_smul (N.right.flip x.2) r b)))
    (fun b x y => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (map_add (M.right b) x.1 y.1) (map_add (N.right b) x.2 y.2)))
    (fun r b x => (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (map_smul (M.right b) r x.1) (map_smul (N.right b) r x.2)))

def directSumInner (x y : W) : B := M.inner x.1 y.1 + N.inner x.2 y.2

theorem directSumRight_bound (b : B) (x : W) : ‖directSumRightLinear M N b x‖ ≤ ‖b‖ * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithCStarModule.prod_norm_sq, mul_pow, WithCStarModule.prod_norm_sq]
  change ‖M.inner (M.right b x.1) (M.right b x.1) + N.inner (N.right b x.2) (N.right b x.2)‖ ≤
    ‖b‖ ^ 2 * ‖M.inner x.1 x.1 + N.inner x.2 x.2‖
  rw [M.inner_right_left, M.inner_right, N.inner_right_left, N.inner_right, ← mul_add, ← add_mul, ← mul_assoc]
  calc
    _ ≤ (‖star b‖ * ‖M.inner x.1 x.1 + N.inner x.2 x.2‖) * ‖b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by rw [norm_star]; ring

def directSum : HilbertModule ℂ B where
  V := W
  right := (directSumRightLinear M N).mkContinuous₂ 1
    (fun b x => (directSumRight_bound M N b x).trans_eq (by rw [one_mul]))
  right_mul b d x := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (M.right_mul b d x.1) (N.right_mul b d x.2))
  right_bound := directSumRight_bound M N
  inner := directSumInner M N
  inner_add x y z := by
    change M.inner x.1 (y.1+z.1) + N.inner x.2 (y.2+z.2) = _
    rw [M.inner_add, N.inner_add]
    unfold directSumInner
    abel
  inner_smul r x y := by
    change M.inner x.1 (r • y.1) + N.inner x.2 (r • y.2) = _
    rw [M.inner_smul, N.inner_smul]
    rw [directSumInner, smul_add]
  inner_right x y b := by
    change M.inner x.1 (M.right b y.1) + N.inner x.2 (N.right b y.2) = _
    rw [M.inner_right, N.inner_right, directSumInner, add_mul]
  inner_star x y := by simp only [directSumInner, star_add, M.inner_star, N.inner_star]
  inner_positive x := by
    have h : 0 ≤ directSumInner M N x x := by
      obtain ⟨a,ha⟩ := M.inner_positive x.1
      obtain ⟨b,hb⟩ := N.inner_positive x.2
      rw [directSumInner, ha,hb]
      exact add_nonneg (star_mul_self_nonneg a) (star_mul_self_nonneg b)
    exact ⟨CFC.sqrt (directSumInner M N x x), by
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h]⟩
  inner_norm x := (WithCStarModule.prod_norm_sq x).symm
  inner_bound x y := CStarModule.norm_inner_le (A := Bᵐᵒᵖ) (x := x) (y := y)

def directSumCoordinates : (M.directSum N).V ≃ₗ[ℂ] (M.V × N.V) :=
  WithCStarModule.linearEquiv ℂ Bᵐᵒᵖ (M.V × N.V)

theorem continuous_directSumCoordinates_symm : Continuous (M.directSumCoordinates N).symm :=
  (WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := M.V × N.V)).symm.continuous

theorem directSum_norm_sq (x : W) :
    ‖x‖ ^ 2 = ‖M.inner x.1 x.1 + N.inner x.2 x.2‖ := WithCStarModule.prod_norm_sq x

theorem inner_self_nonneg (x : M.V) : 0 ≤ M.inner x x := by
  obtain ⟨a, ha⟩ := M.inner_positive x
  exact ha ▸ star_mul_self_nonneg a

theorem norm_directSum_fst_le (x : W) : ‖x.1‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [directSum_norm_sq M N, ← M.inner_norm]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right (inner_self_nonneg N x.2))
    (inner_self_nonneg M x.1)

theorem norm_directSum_snd_le (x : W) : ‖x.2‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [directSum_norm_sq M N, ← N.inner_norm]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_left (inner_self_nonneg M x.1))
    (inner_self_nonneg N x.2)

theorem norm_directSum_mk_left (x : M.V) :
    ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm (x, (0 : N.V))‖ = ‖x‖ := by
  have h : ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm (x, (0 : N.V))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [directSum_norm_sq M N]
    change ‖M.inner x x + N.inner 0 0‖ = ‖x‖ ^ 2
    rw [N.inner_zero_left, add_zero, M.inner_norm]
  nlinarith [norm_nonneg ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (x, (0 : N.V))), norm_nonneg x]

theorem norm_directSum_mk_right (y : N.V) :
    ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm ((0 : M.V), y)‖ = ‖y‖ := by
  have h : ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm ((0 : M.V), y)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [directSum_norm_sq M N]
    change ‖M.inner 0 0 + N.inner y y‖ = ‖y‖ ^ 2
    rw [M.inner_zero_left, zero_add, N.inner_norm]
  nlinarith [norm_nonneg ((WithCStarModule.equiv Bᵐᵒᵖ _).symm ((0 : M.V), y)), norm_nonneg y]

def firstCornerOperatorLinear (T : M.V →L[ℂ] M.V) : W →ₗ[ℂ] W where
  toFun z := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (T z.1, 0)
  map_add' z w := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (map_add T z.1 w.1) (by simp))
  map_smul' r z := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (map_smul T r z.1) (by simp))

def firstCornerOperator (T : M.V →L[ℂ] M.V) : W →L[ℂ] W :=
  (firstCornerOperatorLinear M N T).mkContinuous ‖T‖ (fun z => by
    change ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm (T z.1, (0 : N.V))‖ ≤ ‖T‖ * ‖z‖
    rw [norm_directSum_mk_left M N]
    exact (T.le_opNorm z.1).trans (mul_le_mul_of_nonneg_left (norm_directSum_fst_le M N z) (norm_nonneg _)))

theorem firstCornerOperator_apply (T : M.V →L[ℂ] M.V) (z : W) :
    M.firstCornerOperator N T z = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (T z.1, 0) := rfl

theorem norm_firstCornerOperator_le (T : M.V →L[ℂ] M.V) : ‖M.firstCornerOperator N T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun z => ?_)
  rw [firstCornerOperator_apply, norm_directSum_mk_left M N]
  exact (T.le_opNorm z.1).trans (mul_le_mul_of_nonneg_left (norm_directSum_fst_le M N z) (norm_nonneg _))

def firstCornerOperatorCLM : (M.V →L[ℂ] M.V) →L[ℂ] (W →L[ℂ] W) := by
  let F : (M.V →L[ℂ] M.V) →ₗ[ℂ] (W →L[ℂ] W) :=
    { toFun := M.firstCornerOperator N
      map_add' := fun T S => ContinuousLinearMap.ext fun z =>
       (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext rfl (by
         change (0 : N.V) = 0 + 0
         simp))
      map_smul' := fun r T => ContinuousLinearMap.ext fun z =>
       (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext rfl (by
         change (0 : N.V) = r • 0
         simp)) }
  have hF (T : M.V →L[ℂ] M.V) : ‖F T‖ ≤ 1 * ‖T‖ := by
    change ‖M.firstCornerOperator N T‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact M.norm_firstCornerOperator_le N T
  exact LinearMap.mkContinuous (E := M.V →L[ℂ] M.V) (F := W →L[ℂ] W)
    (σ := RingHom.id ℂ) F 1 hF

theorem firstCornerOperatorCLM_apply (T : M.V →L[ℂ] M.V) :
    M.firstCornerOperatorCLM N T = M.firstCornerOperator N T := rfl

theorem firstCornerOperator_rankOne (x y : M.V) :
    M.firstCornerOperator N (M.rankOne x y) = (M.directSum N).rankOne
      ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (x,0)) ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (y,0)) := by
  apply ContinuousLinearMap.ext
  intro z
  let z₀ : W := z
  apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
  apply Prod.ext
  · change M.right (M.inner y z₀.1) x = M.right (M.inner y z₀.1 + N.inner 0 z₀.2) x
    rw [N.inner_zero_left, add_zero]
  · change (0 : N.V) = N.right (M.inner y z₀.1 + N.inner 0 z₀.2) 0
    rw [map_zero]

theorem firstCornerOperator_mem_compact {T : M.V →L[ℂ] M.V} (hT : T ∈ M.compactOperators) :
    M.firstCornerOperator N T ∈ (M.directSum N).compactOperators := by
  rw [← firstCornerOperatorCLM_apply]
  exact M.mapsTo_compact (M.directSum N) (M.firstCornerOperatorCLM N) (fun x y => by
    change M.firstCornerOperator N (M.rankOne x y) ∈ (M.directSum N).compactOperators
    rw [firstCornerOperator_rankOne]
    exact (M.directSum N).rankOne_mem_compact _ _) hT

theorem firstCornerOperator_isAdjoint {T S : M.V →L[ℂ] M.V} (h : M.IsAdjoint T S) :
    (M.directSum N).IsAdjoint (M.firstCornerOperator N T) (M.firstCornerOperator N S) := by
  intro z w
  let z₀ : W := z
  let w₀ : W := w
  change M.inner (T z₀.1) w₀.1 + N.inner 0 w₀.2 = M.inner z₀.1 (S w₀.1) + N.inner z₀.2 0
  rw [h, N.inner_zero_left, N.inner_zero_right]

def firstCornerAdjointable (T : M.adjointable) : (M.directSum N).adjointable :=
  ⟨M.firstCornerOperator N T.val, M.firstCornerOperator N (star T).val,
    M.firstCornerOperator_isAdjoint N (M.isAdjoint_star T)⟩

def directSumFirstProjection : W →L[ℂ] W :=
  ({ toFun := fun x => (WithCStarModule.equiv Bᵐᵒᵖ _).symm (x.1,0)
     map_add' x y := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext rfl (by simp))
     map_smul' r x := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext rfl (by simp)) } : W →ₗ[ℂ] W).mkContinuous 1
    (fun x => by
      rw [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [WithCStarModule.prod_norm_sq, WithCStarModule.prod_norm_sq]
      change ‖M.inner x.1 x.1 + N.inner 0 0‖ ≤ ‖M.inner x.1 x.1 + N.inner x.2 x.2‖
      obtain ⟨a,ha⟩ := M.inner_positive x.1
      obtain ⟨b,hb⟩ := N.inner_positive x.2
      rw [N.inner_zero_left, add_zero,ha,hb]
      exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right (star_mul_self_nonneg b))
        (star_mul_self_nonneg a))

def directSumFirstAdjointableProjection : (M.directSum N).adjointable :=
  ⟨M.directSumFirstProjection N, M.directSumFirstProjection N, fun x y => by
    let x' : W := x
    let y' : W := y
    change M.inner x'.1 y'.1 + N.inner 0 y'.2 = M.inner x'.1 y'.1 + N.inner x'.2 0
    rw [N.inner_zero_left, N.inner_zero_right]⟩

theorem directSumFirstAdjointableProjection_isSelfAdjoint : IsSelfAdjoint (M.directSumFirstAdjointableProjection N) := by
  apply Subtype.ext
  exact ((M.directSum N).isAdjoint_star (M.directSumFirstAdjointableProjection N)).unique (by
    intro x y
    let x' : W := x
    let y' : W := y
    change M.inner x'.1 y'.1 + N.inner 0 y'.2 = M.inner x'.1 y'.1 + N.inner x'.2 0
    rw [N.inner_zero_left, N.inner_zero_right])

theorem directSumFirstAdjointableProjection_sq : M.directSumFirstAdjointableProjection N * M.directSumFirstAdjointableProjection N =
    M.directSumFirstAdjointableProjection N := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext (fun _ => rfl)

section Linking

local notation "Q" => (nonUnitalStandard (B := B))
local notation "L" => WithCStarModule Bᵐᵒᵖ (M.V × B)

local instance : SMul Bᵐᵒᵖ B := oppositeAction Q
local instance : CStarModule Bᵐᵒᵖ B := asCStarModule Q

def linkingCreationLinear (x : M.V) : L →ₗ[ℂ] L where
  toFun z := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (M.right z.2 x, 0)
  map_add' z w := (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    (Prod.ext (map_add (M.right.flip x) z.2 w.2) (by simp))
  map_smul' r z := (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    (Prod.ext (map_smul (M.right.flip x) r z.2) (by simp))

def linkingCreationCLM (x : M.V) : L →L[ℂ] L :=
  (linkingCreationLinear M x).mkContinuous ‖x‖ (fun z => by
    change ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm (M.right z.2 x, (0 : B))‖ ≤ ‖x‖ * ‖z‖
    rw [norm_directSum_mk_left M Q]
    exact ((M.right_bound z.2 x).trans (mul_le_mul_of_nonneg_right (norm_directSum_snd_le M Q z)
      (norm_nonneg _))).trans_eq (mul_comm _ _))

def linkingAnnihilationLinear (x : M.V) : L →ₗ[ℂ] L where
  toFun z := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, M.inner x z.1)
  map_add' z w := (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    (Prod.ext (by simp) (M.inner_add x z.1 w.1))
  map_smul' r z := (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    (Prod.ext (by simp) (M.inner_smul r x z.1))

def linkingAnnihilationCLM (x : M.V) : L →L[ℂ] L :=
  (linkingAnnihilationLinear M x).mkContinuous ‖x‖ (fun z => by
    change ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm ((0 : M.V), M.inner x z.1)‖ ≤ ‖x‖ * ‖z‖
    rw [norm_directSum_mk_right M Q]
    exact (M.inner_bound x z.1).trans (mul_le_mul_of_nonneg_left (norm_directSum_fst_le M Q z)
      (norm_nonneg _)))

def linkingCreation (x : M.V) : (M.directSum Q).adjointable :=
  ⟨linkingCreationCLM M x, linkingAnnihilationCLM M x, fun z w => by
    let z₀ : L := z
    let w₀ : L := w
    change M.inner (M.right z₀.2 x) w₀.1 + star (0 : B) * w₀.2 =
      M.inner z₀.1 0 + star z₀.2 * M.inner x w₀.1
    rw [star_zero, zero_mul, add_zero, M.inner_zero_right, zero_add, M.inner_right_left]⟩

theorem linkingCreation_apply (x : M.V) (z : L) :
    (M.linkingCreation x).val z = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (M.right z.2 x, 0) := rfl

theorem linkingCreation_star_apply (x : M.V) (z : L) :
    (star (M.linkingCreation x)).val z = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, M.inner x z.1) := by
  have h := ((M.directSum Q).isAdjoint_star (M.linkingCreation x)).unique
    (show (M.directSum Q).IsAdjoint (M.linkingCreation x).val (linkingAnnihilationCLM M x) from fun v w => by
      let v₀ : L := v
      let w₀ : L := w
      change M.inner (M.right v₀.2 x) w₀.1 + star (0 : B) * w₀.2 =
        M.inner v₀.1 0 + star v₀.2 * M.inner x w₀.1
      rw [star_zero, zero_mul, add_zero, M.inner_zero_right, zero_add, M.inner_right_left])
  exact DFunLike.congr_fun h z

def linkingCoefficientLinear (b : B) : L →ₗ[ℂ] L where
  toFun z := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, b*z.2)
  map_add' z w := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp) (mul_add b z.2 w.2))
  map_smul' r z := (WithCStarModule.equiv Bᵐᵒᵖ _).injective (Prod.ext (by simp) (mul_smul_comm r b z.2))

def linkingCoefficientCLM (b : B) : L →L[ℂ] L :=
  (linkingCoefficientLinear M b).mkContinuous ‖b‖ (fun z => by
    change ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm ((0 : M.V), b*z.2)‖ ≤ ‖b‖ * ‖z‖
    rw [norm_directSum_mk_right M Q]
    exact (norm_mul_le b z.2).trans (mul_le_mul_of_nonneg_left (norm_directSum_snd_le M Q z) (norm_nonneg _)))

theorem linkingCoefficient_isAdjoint (b : B) :
    (M.directSum Q).IsAdjoint (linkingCoefficientCLM M b) (linkingCoefficientCLM M (star b)) := by
  intro z w
  let z₀ : L := z
  let w₀ : L := w
  change M.inner 0 w₀.1 + star (b*z₀.2)*w₀.2 = M.inner z₀.1 0 + star z₀.2 * (star b*w₀.2)
  rw [M.inner_zero_left, M.inner_zero_right, zero_add, zero_add, star_mul, mul_assoc]

def linkingCoefficient (b : B) : (M.directSum Q).adjointable :=
  ⟨linkingCoefficientCLM M b, linkingCoefficientCLM M (star b), linkingCoefficient_isAdjoint M b⟩

theorem linkingCoefficient_apply (b : B) (z : L) :
    (M.linkingCoefficient b).val z = (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0, b*z.2) := rfl

theorem norm_linkingCoefficient_le (b : B) : ‖M.linkingCoefficient b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun z => ?_)
  let z₀ : L := z
  change ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm ((0 : M.V), b*z₀.2)‖ ≤ ‖b‖ * ‖z₀‖
  rw [norm_directSum_mk_right M Q]
  exact (norm_mul_le b z₀.2).trans (mul_le_mul_of_nonneg_left (norm_directSum_snd_le M Q z₀) (norm_nonneg _))

theorem norm_linkingCoefficient (b : B) : ‖M.linkingCoefficient b‖ = ‖b‖ := by
  refine le_antisymm (M.norm_linkingCoefficient_le b) ?_
  by_cases hb : b = 0
  · rw [hb,norm_zero]
    exact norm_nonneg _
  let z : L := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0,star b)
  have hz : ‖z‖ = ‖star b‖ := norm_directSum_mk_right M Q (star b)
  have h : ‖b*star b‖ ≤ ‖M.linkingCoefficient b‖ * ‖star b‖ := by
    have h₀ := (M.linkingCoefficient b).val.le_opNorm z
    change ‖(M.linkingCoefficient b).val z‖ ≤ ‖M.linkingCoefficient b‖ * ‖z‖ at h₀
    have h₁ : ‖(M.linkingCoefficient b).val z‖ = ‖b*star b‖ :=
      (congrArg (fun w : L => ‖w‖) (M.linkingCoefficient_apply b z)).trans
        (norm_directSum_mk_right M Q (b*star b))
    rwa [h₁,hz] at h₀
  have hh := CStarRing.norm_star_mul_self (x := star b)
  rw [star_star, norm_star] at hh
  rw [hh, norm_star] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hb)

theorem linkingCreation_star_mul_eq_coefficient (x y : M.V) :
    star (M.linkingCreation x) * M.linkingCreation y = M.linkingCoefficient (M.inner x y) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let z₀ : L := z
  have h : (star (M.linkingCreation x) * M.linkingCreation y).val z =
      (star (M.linkingCreation x)).val ((M.linkingCreation y).val z₀) := rfl
  rw [h, M.linkingCreation_apply, M.linkingCreation_star_apply]
  apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
  exact Prod.ext rfl (M.inner_right x y z₀.2)

theorem linkingCreation_mul_coefficient (x : M.V) (b : B) :
    M.linkingCreation x * M.linkingCoefficient b = M.linkingCreation (M.right b x) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let z₀ : L := z
  apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
  change (M.right (b*z₀.2) x, (0 : B)) = (M.right z₀.2 (M.right b x), 0)
  exact Prod.ext (M.right_mul b z₀.2 x) rfl

def linkingCoefficientHom : B →⋆ₙₐ[ℂ] (M.directSum Q).adjointable where
  toFun := M.linkingCoefficient
  map_zero' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let z₀ : L := z
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    exact Prod.ext rfl (zero_mul z₀.2)
  map_add' b d := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let z₀ : L := z
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    refine Prod.ext (by change (0 : M.V) = 0+0; simp) (add_mul b d z₀.2)
  map_mul' b d := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let z₀ : L := z
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    exact Prod.ext rfl (mul_assoc b d z₀.2)
  map_smul' r b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let z₀ : L := z
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    refine Prod.ext (by change (0 : M.V) = r • 0; simp) (smul_mul_assoc r b z₀.2)
  map_star' b := Subtype.ext (((M.directSum Q).isAdjoint_star (M.linkingCoefficient b)).unique
    (linkingCoefficient_isAdjoint M b)).symm

theorem linkingCoefficient_mem_compact (b : B) : (M.linkingCoefficient b).val ∈ (M.directSum Q).compactOperators := by
  change (M.linkingCoefficient b).val ∈ ((M.directSum Q).compactOperators : Set _)
  rw [← (M.directSum Q).isClosed_compactOperators.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨d,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp ((Q).mem_closure_right_range b) ε hε
  change dist b (b*d) < ε at hd
  let T := M.linkingCoefficient (b*d)
  refine ⟨T.val, ?_, ?_⟩
  · let x : L := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0,b)
    let y : L := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (0,star d)
    have he : T.val = (M.directSum Q).rankOne x y := by
      apply ContinuousLinearMap.ext
      intro z
      let z₀ : L := z
      apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
      apply Prod.ext
      · change (0 : M.V) = M.right (M.inner 0 z₀.1 + star (star d)*z₀.2) 0
        rw [map_zero]
      · change b*d*z₀.2 = b*(M.inner 0 z₀.1 + star (star d)*z₀.2)
        rw [M.inner_zero_left, zero_add, star_star, mul_assoc]
    rw [he]
    exact (M.directSum Q).rankOne_mem_compact _ _
  · rw [dist_eq_norm] at hd ⊢
    have h : (M.linkingCoefficient b).val - T.val = (M.linkingCoefficient (b-b*d)).val :=
      congrArg Subtype.val (map_sub (M.linkingCoefficientHom) b (b*d)).symm
    rw [h]
    exact (M.norm_linkingCoefficient_le _).trans_lt hd

theorem linkingCreation_mul_star_eq_rankOne (x y : M.V) :
    (M.linkingCreation x * star (M.linkingCreation y)).val = M.firstCornerOperator Q (M.rankOne x y) := by
  apply ContinuousLinearMap.ext
  intro z
  let z₀ : L := z
  have h : (M.linkingCreation x * star (M.linkingCreation y)).val z =
      (M.linkingCreation x).val ((star (M.linkingCreation y)).val z₀) := rfl
  rw [h, M.linkingCreation_star_apply, M.linkingCreation_apply]
  rfl

theorem norm_linkingCreation_le (x : M.V) : ‖M.linkingCreation x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun z => ?_)
  let z₀ : L := z
  change ‖(WithCStarModule.equiv Bᵐᵒᵖ _).symm (M.right z₀.2 x, (0 : B))‖ ≤ ‖x‖ * ‖z₀‖
  rw [norm_directSum_mk_left M Q]
  exact ((M.right_bound z₀.2 x).trans (mul_le_mul_of_nonneg_right (norm_directSum_snd_le M Q z₀)
    (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem norm_linkingCreation (x : M.V) : ‖M.linkingCreation x‖ = ‖x‖ := by
  refine le_antisymm (M.norm_linkingCreation_le x) ?_
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact norm_nonneg _
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let z : L := (WithCStarModule.equiv Bᵐᵒᵖ _).symm (x,0)
  have hz : ‖z‖ = ‖x‖ := norm_directSum_mk_left M Q x
  have hu : ‖(star (M.linkingCreation x)).val z‖ = ‖M.inner x x‖ :=
    (congrArg (fun w : L => ‖w‖) (M.linkingCreation_star_apply x z)).trans
      (norm_directSum_mk_right M Q (M.inner x x))
  have h : ‖M.inner x x‖ ≤ ‖star (M.linkingCreation x)‖ * ‖x‖ := by
    rw [← hu, ← hz]
    exact ((star (M.linkingCreation x)).val).le_opNorm z
  rw [M.inner_norm, norm_star, pow_two] at h
  exact le_of_mul_le_mul_right h hp

def linkingCreationIsometry : M.V →ₗᵢ[ℂ] (M.directSum Q).adjointable where
  toFun := M.linkingCreation
  map_add' x y := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let z₀ : L := z
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    apply Prod.ext
    · exact map_add (M.right z₀.2) x y
    · exact (add_zero (0 : B)).symm
  map_smul' r x := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let z₀ : L := z
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    apply Prod.ext
    · exact map_smul (M.right z₀.2) r x
    · exact (smul_zero r : r • (0 : B) = 0).symm
  norm_map' := M.norm_linkingCreation

private theorem linkingCreation_right_eq_rankOne (x : M.V) (b : B) :
    (M.linkingCreation (M.right b x)).val = (M.directSum Q).rankOne
      ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (x,0))
      ((WithCStarModule.equiv Bᵐᵒᵖ _).symm (0,star b)) := by
  apply ContinuousLinearMap.ext
  intro z
  let z₀ : L := z
  apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
  apply Prod.ext
  · change M.right z₀.2 (M.right b x) = M.right (M.inner 0 z₀.1 + star (star b) * z₀.2) x
    rw [M.inner_zero_left, zero_add, star_star, M.right_mul]
  · change (0 : B) = 0 * (M.inner 0 z₀.1 + star (star b) * z₀.2)
    rw [zero_mul]

theorem linkingCreation_mem_compact (x : M.V) : (M.linkingCreation x).val ∈ (M.directSum Q).compactOperators := by
  change (M.linkingCreation x).val ∈ ((M.directSum Q).compactOperators : Set _)
  rw [← (M.directSum Q).isClosed_compactOperators.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (M.mem_closure_right_range x) ε hε
  let T := M.linkingCreation (M.right b x)
  refine ⟨T.val, ?_, ?_⟩
  · rw [linkingCreation_right_eq_rankOne]
    exact (M.directSum Q).rankOne_mem_compact _ _
  · rw [dist_eq_norm]
    rw [dist_eq_norm] at hb
    have hT : (M.linkingCreation x).val - T.val = (M.linkingCreation (x-M.right b x)).val := by
      apply ContinuousLinearMap.ext
      intro z
      let z₀ : L := z
      apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
      apply Prod.ext
      · change M.right z₀.2 x - M.right z₀.2 (M.right b x) = M.right z₀.2 (x-M.right b x)
        exact (map_sub (M.right z₀.2) _ _).symm
      · change (0:B)-0 = 0
        exact sub_zero _
    rw [hT]
    exact (M.norm_linkingCreation_le _).trans_lt hb

end Linking

section DiagonalAction

variable {G : Type*} [Group G] {β : IsometricAction ℂ G B}
    (E F : EquivariantHilbertModule β)

local notation "D" => (E.hilbert.directSum F.hilbert)
local notation "C" => (E.hilbert.directSumCoordinates F.hilbert)

def diagonalAction (g : G) : (D).V ≃ₗᵢ[ℂ] (D).V where
  toLinearEquiv := (C).trans (((E.act g).toLinearEquiv.prodCongr (F.act g).toLinearEquiv).trans (C).symm)
  norm_map' z := by
    let w : (D).V := (C).symm (E.act g ((C) z).1, F.act g ((C) z).2)
    change ‖w‖ = ‖z‖
    have h : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← (D).inner_norm, ← (D).inner_norm]
      change ‖E.hilbert.inner (E.act g ((C) z).1) (E.act g ((C) z).1) +
        F.hilbert.inner (F.act g ((C) z).2) (F.act g ((C) z).2)‖ = _
      rw [E.act_inner, F.act_inner, ← map_add, β.norm_apply]
      rfl
    exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

def directSumEquivariant : EquivariantHilbertModule β where
  hilbert := D
  act := diagonalAction E F
  act_one z := by
    apply (C).injective
    change (E.act 1 ((C) z).1, F.act 1 ((C) z).2) = (C) z
    exact Prod.ext (E.act_one _) (F.act_one _)
  act_mul g h z := by
    apply (C).injective
    change (E.act (g*h) ((C) z).1, F.act (g*h) ((C) z).2) =
      (E.act g (E.act h ((C) z).1), F.act g (F.act h ((C) z).2))
    exact Prod.ext (E.act_mul g h _) (F.act_mul g h _)
  act_right g z b := by
    apply (C).injective
    change (E.act g (E.hilbert.right b ((C) z).1), F.act g (F.hilbert.right b ((C) z).2)) =
      (E.hilbert.right (β g b) (E.act g ((C) z).1), F.hilbert.right (β g b) (F.act g ((C) z).2))
    exact Prod.ext (E.act_right g _ b) (F.act_right g _ b)
  act_inner g z w := by
    change E.hilbert.inner (E.act g ((C) z).1) (E.act g ((C) w).1) +
      F.hilbert.inner (F.act g ((C) z).2) (F.act g ((C) w).2) =
      β g (E.hilbert.inner ((C) z).1 ((C) w).1 + F.hilbert.inner ((C) z).2 ((C) w).2)
    rw [E.act_inner, F.act_inner, map_add]

theorem directSumEquivariant_act (g : G) (z : (D).V) :
    (directSumEquivariant E F).act g z = (C).symm (E.act g ((C) z).1, F.act g ((C) z).2) := rfl

theorem translate_firstCornerAdjointable (g : G) (T : E.hilbert.adjointable) :
    (directSumEquivariant E F).translate g (E.hilbert.firstCornerAdjointable F.hilbert T) =
      E.hilbert.firstCornerAdjointable F.hilbert (E.translate g T) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply (C).injective
  change (E.act g (T.val (E.act g⁻¹ ((C) z).1)), F.act g 0) =
    (E.translateMap g T.val ((C) z).1, 0)
  rw [E.translateMap_apply, map_zero]

theorem directSumFirstProjection_equivariant (g : G) :
    (directSumEquivariant E F).translate g (E.hilbert.directSumFirstAdjointableProjection F.hilbert) =
      E.hilbert.directSumFirstAdjointableProjection F.hilbert := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply (C).injective
  change (E.act g (E.act g⁻¹ ((C) z).1), F.act g 0) = (((C) z).1,0)
  rw [E.act_inv, map_zero]

def standardEquivariant [β.PreservesStar] : EquivariantHilbertModule β where
  hilbert := nonUnitalStandard
  act g :=
    { toFun := β g
      invFun := β g⁻¹
      left_inv b := by rw [← β.mul_apply, inv_mul_cancel, β.one_apply]
      right_inv b := by rw [← β.mul_apply, mul_inv_cancel, β.one_apply]
      map_add' := map_add (β g)
      map_smul' := β.map_smul g
      norm_map' := β.norm_apply g }
  act_one := β.one_apply
  act_mul := β.mul_apply
  act_right g x b := map_mul (β g) x b
  act_inner g x y := by
    change star (β g x) * β g y = β g (star x * y)
    rw [map_mul, IsometricAction.PreservesStar.map_star]

end DiagonalAction

end Bost.Analytic.HilbertModule
