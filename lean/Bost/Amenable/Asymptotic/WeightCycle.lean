module

public import Bost.Amenable.Asymptotic.MatrixFamily
public import Bost.Amenable.Asymptotic.ScalarCycle
public import Bost.Amenable.Asymptotic.RhoCycle
public import Bost.Amenable.HigsonKasparovOddSuspensionWeights

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance weightCycleCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert
local notation "D" => sumModule E.module.hilbert E.module.hilbert

theorem ScalarFredholm.adjoint {F : (M).adjointable} (h : ScalarFredholm E F) :
    ScalarFredholm E (star F) :=
  { isometry := by
      rw [star_star]
      exact h.coisometry
    coisometry := by
      rw [star_star]
      exact h.isometry
    translate := fun g => by
      have e : E.module.translate g (star F) - star F = star (E.module.translate g F - F) := by
        change multiplierAction E.module g (star F) - star F =
          star (multiplierAction E.module g F - F)
        rw [star_sub, IsometricAction.PreservesStar.map_star (α := multiplierAction E.module)]
      rw [e]
      exact KK.Uniqueness.star_val_mem_compact M (h.translate g)
    continuous := by
      refine h.continuous.star.congr fun g => ?_
      exact (IsometricAction.PreservesStar.map_star (α := multiplierAction E.module) g F).symm }

def scaledFamily (f : openCube 1 →ᵇ ℂ) : (M).adjointable →L[ℂ] (openCube 1 →ᵇ (M).adjointable) :=
  LinearMap.mkContinuous (E := (M).adjointable) (F := openCube 1 →ᵇ (M).adjointable)
    { toFun := fun T => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x • T)
        (f.continuous.smul continuous_const) (‖f‖ * ‖T‖) fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg T)
      map_add' := fun T S => BoundedContinuousFunction.ext fun x => smul_add (f x) T S
      map_smul' := fun c T => BoundedContinuousFunction.ext fun x => smul_comm (f x) c T }
    ‖f‖ fun T => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
      change ‖f x • T‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg T)

@[simp] theorem scaledFamily_apply (f : openCube 1 →ᵇ ℂ) (T : (M).adjointable) (x : openCube 1) :
    scaledFamily E f T x = f x • T := rfl

def weightDiagonalFirst : openCube 1 →ᵇ ℂ := (2⁻¹ : ℂ) • (1 + sineWeight)

def weightDiagonalSecond : openCube 1 →ᵇ ℂ := (2⁻¹ : ℂ) • (1 - sineWeight)

def weightOffDiagonal : openCube 1 →ᵇ ℂ := (2⁻¹ : ℂ) • cosineWeight.toBCF

theorem weightDiagonalFirst_apply (x : openCube 1) :
    weightDiagonalFirst x = 2⁻¹ * (1 + sineWeight x) := rfl

theorem weightDiagonalSecond_apply (x : openCube 1) :
    weightDiagonalSecond x = 2⁻¹ * (1 - sineWeight x) := rfl

theorem weightOffDiagonal_apply (x : openCube 1) :
    weightOffDiagonal x = 2⁻¹ * cosineWeight x := rfl

def weightFamily (F : (M).adjointable) : openCube 1 →ᵇ (D).adjointable :=
  matrixFamily E (scaledFamily E weightDiagonalFirst 1) (scaledFamily E weightOffDiagonal (star F))
    (scaledFamily E weightOffDiagonal F) (scaledFamily E weightDiagonalSecond 1)

theorem weightFamily_apply (F : (M).adjointable) (x : openCube 1) :
    weightFamily E F x = matrixOp E (weightDiagonalFirst x • 1) (weightOffDiagonal x • star F)
      (weightOffDiagonal x • F) (weightDiagonalSecond x • 1) := rfl

theorem weightFamily_star (F : (M).adjointable) (x : openCube 1) :
    star (weightFamily E F x) = weightFamily E F x := by
  have h1 : star (weightDiagonalFirst x) = weightDiagonalFirst x := by
    rw [weightDiagonalFirst_apply, star_mul', star_add, star_one, sineWeight_real, star_inv₀,
      star_ofNat]
  have h2 : star (weightDiagonalSecond x) = weightDiagonalSecond x := by
    rw [weightDiagonalSecond_apply, star_mul', star_sub, star_one, sineWeight_real, star_inv₀,
      star_ofNat]
  have h3 : star (weightOffDiagonal x) = weightOffDiagonal x := by
    rw [weightOffDiagonal_apply, star_mul', cosineWeight_real, star_inv₀, star_ofNat]
  rw [weightFamily_apply, matrixOp_star]
  simp only [star_smul, star_star, star_one, h1, h2, h3]

theorem weightFamily_square (F : (M).adjointable) (x : openCube 1) :
    weightFamily E F x * weightFamily E F x - weightFamily E F x =
      matrixOp E (weightOffDiagonal x ^ 2 • (star F * F - 1)) 0 0
        (weightOffDiagonal x ^ 2 • (F * star F - 1)) := by
  have hw : cosineWeight x ^ 2 = 1 - sineWeight x ^ 2 := eq_sub_of_add_eq (weightIdentity x)
  have h1 : weightDiagonalFirst x * weightDiagonalFirst x - weightDiagonalFirst x =
      -weightOffDiagonal x ^ 2 := by
    rw [weightDiagonalFirst_apply, weightOffDiagonal_apply, mul_pow, hw]
    ring
  have h2 : weightDiagonalSecond x * weightDiagonalSecond x - weightDiagonalSecond x =
      -weightOffDiagonal x ^ 2 := by
    rw [weightDiagonalSecond_apply, weightOffDiagonal_apply, mul_pow, hw]
    ring
  have h3 : weightDiagonalFirst x + weightDiagonalSecond x = 1 := by
    rw [weightDiagonalFirst_apply, weightDiagonalSecond_apply]
    ring
  have hd (a b : ℂ) (T : (M).adjointable) (h : a * a - a = -b ^ 2) :
      (a • (1 : (M).adjointable)) * (a • 1) + (b • T) * (b • star T) - a • 1 =
        b ^ 2 • (T * star T - 1) := by
    rw [smul_mul_smul_comm, mul_one, smul_mul_smul_comm, ← pow_two b, add_sub_right_comm,
      ← sub_smul, h, neg_smul, smul_sub, neg_add_eq_sub]
  have ho (T : (M).adjointable) :
      (weightDiagonalFirst x • (1 : (M).adjointable)) * (weightOffDiagonal x • T) +
          (weightOffDiagonal x • T) * (weightDiagonalSecond x • 1) -
        weightOffDiagonal x • T = 0 := by
    rw [smul_mul_smul_comm, one_mul, smul_mul_smul_comm, mul_one,
      mul_comm (weightOffDiagonal x) (weightDiagonalSecond x), ← add_smul, ← add_mul, h3, one_mul,
      sub_self]
  have ho' (T : (M).adjointable) :
      (weightOffDiagonal x • T) * (weightDiagonalFirst x • 1) +
          (weightDiagonalSecond x • (1 : (M).adjointable)) * (weightOffDiagonal x • T) -
        weightOffDiagonal x • T = 0 := by
    rw [smul_mul_smul_comm, mul_one, smul_mul_smul_comm, one_mul,
      mul_comm (weightOffDiagonal x) (weightDiagonalFirst x), ← add_smul, ← add_mul, h3, one_mul,
      sub_self]
  rw [weightFamily_apply, matrixOp_mul, matrixOp_sub, ho, ho']
  refine congrArg₂ (fun a d => matrixOp E a 0 0 d) ?_ ?_
  · have h := hd (weightDiagonalFirst x) (weightOffDiagonal x) (star F) h1
    rwa [star_star] at h
  · rw [add_comm]
    exact hd (weightDiagonalSecond x) (weightOffDiagonal x) F h2

theorem tendsto_weightOffDiagonal :
    Tendsto (fun x => weightOffDiagonal x) (cocompact (openCube 1)) (𝓝 0) := by
  have h : Tendsto (fun x => cosineWeight x) (cocompact (openCube 1)) (𝓝 0) :=
    cosineWeight.zero_at_infty'
  have h' := Filter.Tendsto.const_mul (2⁻¹ : ℂ) h
  rwa [mul_zero] at h'

variable (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

omit h in
theorem weightFamily_translate (g : G) (x : openCube 1) :
    E.double.module.translate g (weightFamily E F x) - weightFamily E F x =
      matrixOp E 0 (weightOffDiagonal x • (E.module.translate g (star F) - star F))
        (weightOffDiagonal x • (E.module.translate g F - F)) 0 := by
  have hs (c : ℂ) (T : (M).adjointable) :
      E.module.translate g (c • T) = c • E.module.translate g T :=
    (multiplierAction E.module).smul_toMonoidHom g c T
  have h1 : E.module.translate g 1 = 1 := map_one (multiplierAction E.module g)
  rw [weightFamily_apply]
  change (sumEquivariant E.module E.module).translate g (matrixOp E _ _ _ _) - _ = _
  rw [matrixOp_translate, matrixOp_sub]
  simp only [hs, h1, sub_self, smul_sub]

include h in
theorem weightFamily_projection : ProjectionFamily E.double (weightFamily E F) := by
  have h0 := (M).compactOperators.zero_mem
  have hc (c : ℂ) {T : (M).adjointable} (hT : T.val ∈ (M).compactOperators) :
      (c • T).val ∈ (M).compactOperators := (M).compactOperators.smul_mem c hT
  have hz (T : (M).adjointable) :
      Tendsto (fun x => weightOffDiagonal x • T) (cocompact (openCube 1)) (𝓝 0) := by
    have hw := tendsto_weightOffDiagonal.smul_const T
    rwa [zero_smul] at hw
  have hz2 (T : (M).adjointable) :
      Tendsto (fun x => weightOffDiagonal x ^ 2 • T) (cocompact (openCube 1)) (𝓝 0) := by
    have hw := (tendsto_weightOffDiagonal.pow 2).smul_const T
    rwa [zero_pow two_ne_zero, zero_smul] at hw
  have hstar : (fun x => star (weightFamily E F x) - weightFamily E F x) = fun _ => 0 :=
    funext fun x => by rw [weightFamily_star, sub_self]
  have htr (g : G) := (h.translate g)
  have hta (g : G) : (E.module.translate g (star F) - star F).val ∈ (M).compactOperators :=
    (h.adjoint E).translate g
  exact
    { adjoint_mem := fun x => by
        rw [weightFamily_star, sub_self]
        exact (sumModule M M).compactOperators.zero_mem
      adjoint_zero := by
        rw [hstar]
        exact tendsto_const_nhds
      square_mem := fun x => by
        rw [weightFamily_square]
        exact matrixOp_mem E (hc _ h.isometry) h0 h0 (hc _ h.coisometry)
      square_zero := by
        refine (tendsto_matrixOp E (hz2 (star F * F - 1)) tendsto_const_nhds tendsto_const_nhds
          (hz2 (F * star F - 1))).congr fun x => ?_
        exact (weightFamily_square E F x).symm
      translate_mem := fun g x => by
        rw [weightFamily_translate E F]
        exact matrixOp_mem E h0 (hc _ (hta g)) (hc _ (htr g)) h0
      translate_zero := fun g => by
        refine (tendsto_matrixOp E tendsto_const_nhds
          (hz (E.module.translate g (star F) - star F))
          (hz (E.module.translate g F - F)) tendsto_const_nhds).congr fun x => ?_
        exact (weightFamily_translate E F g x).symm
      translate_continuous := by
        have hF : Continuous fun g : G => E.module.translate g F := h.continuous
        have hF' : Continuous fun g : G => E.module.translate g (star F) := (h.adjoint E).continuous
        have he : (fun g : G => translateFamily E.double g (weightFamily E F)) = fun g =>
            matrixFamily E (scaledFamily E weightDiagonalFirst 1)
              (scaledFamily E weightOffDiagonal (E.module.translate g (star F)))
              (scaledFamily E weightOffDiagonal (E.module.translate g F))
              (scaledFamily E weightDiagonalSecond 1) := by
          refine funext fun g => BoundedContinuousFunction.ext fun x => ?_
          have hs (c : ℂ) (T : (M).adjointable) :
              E.module.translate g (c • T) = c • E.module.translate g T :=
            (multiplierAction E.module).smul_toMonoidHom g c T
          have h1 : E.module.translate g 1 = 1 := map_one (multiplierAction E.module g)
          change (sumEquivariant E.module E.module).translate g (weightFamily E F x) =
            matrixOp E (weightDiagonalFirst x • 1)
              (weightOffDiagonal x • E.module.translate g (star F))
              (weightOffDiagonal x • E.module.translate g F) (weightDiagonalSecond x • 1)
          rw [weightFamily_apply, matrixOp_translate]
          simp only [hs, h1]
        rw [he]
        exact continuous_matrixFamily E continuous_const
          ((scaledFamily E weightOffDiagonal).continuous.comp hF')
          ((scaledFamily E weightOffDiagonal).continuous.comp hF) continuous_const }

def weightCycle : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) B.susp :=
  (weightFamily_projection E F h).cycle E.double (weightFamily E F)

end Bost.Asymptotic
