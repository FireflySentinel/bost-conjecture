module

public import Bost.KK.RealTensor.Ideal

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {K A : Type u}
  [NonUnitalNormedRing K] [StarRing K] [CStarRing K] [NormedSpace ℝ K] [StarModule ℝ K]
  [IsScalarTower ℝ K K] [SMulCommClass ℝ K K] [CompleteSpace K]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

structure CoefficientProjection (K : Type u) [NonUnitalNormedRing K] [StarRing K]
    [NormedSpace ℝ K] where
  op : K →ₗ[ℝ] K
  idem (k : K) : op (op k) = op k
  mul (k l : K) : op (k * l) = op k * l
  balanced (k l : K) : star (op (star k)) * l = k * op l
  comm (k : K) : op (star (op (star k))) = star (op (star (op k)))
  identity (j k : K) : star (op j) * op k + star (j - op j) * (k - op k) = star j * k

variable (P : CoefficientProjection K)

def productProjection : Carrier K A →L[ℝ] Carrier K A :=
  extendTens (TensorProduct.map P.op LinearMap.id)

theorem productProjection_tens_le (t : K ⊗[ℝ] A) :
    ‖tens _ _ (TensorProduct.map P.op LinearMap.id t)‖ ≤ 1 * ‖tens _ _ t‖ :=
  norm_le_of_star_mul_self_add zero_le_one (tens_map_identity_left P.op (LinearMap.id - P.op)
    (1 ^ 2) (fun j k => by
      rw [one_pow, one_smul]
      exact P.identity j k) t t)

theorem productProjection_tens (t : K ⊗[ℝ] A) :
    productProjection P (tens K A t) = tens _ _ (TensorProduct.map P.op LinearMap.id t) :=
  extendTens_tens _ 1 (productProjection_tens_le P) t

theorem productProjection_tmul (k : K) (a : A) :
    productProjection P (tmul k a) = tmul (P.op k) a :=
  productProjection_tens P (k ⊗ₜ a)

theorem productProjection_norm_le (x : Carrier K A) : ‖productProjection P x‖ ≤ ‖x‖ := by
  refine denseRange_tens.induction_on x
    (isClosed_le (productProjection P).continuous.norm continuous_norm) fun t => ?_
  rw [productProjection_tens]
  exact (productProjection_tens_le P t).trans_eq (one_mul _)

theorem productProjection_idem (x : Carrier K A) :
    productProjection P (productProjection P x) = productProjection P x :=
  operator_ext (f := (productProjection P).comp (productProjection P))
    (g := productProjection P) (fun k a => by
      rw [ContinuousLinearMap.comp_apply, productProjection_tmul, productProjection_tmul,
        P.idem]) x

theorem productProjection_mul (x y : Carrier K A) :
    productProjection P (x * y) = productProjection P x * y := by
  refine bilinear_ext (f := fun x y => productProjection P (x * y))
    (g := fun x y => productProjection P x * y)
    ((productProjection P).continuous.comp continuous_mul)
    (((productProjection P).continuous.comp continuous_fst).mul continuous_snd)
    (fun x y z => by rw [add_mul, map_add]) (fun x y z => by rw [mul_add, map_add])
    (fun x y z => by rw [map_add, add_mul]) (fun x y z => mul_add _ _ _)
    (fun j b k c => ?_) x y
  rw [tmul_mul, productProjection_tmul, productProjection_tmul, tmul_mul, P.mul]

def productProjectionRight : Carrier K A →L[ℝ] Carrier K A :=
  (starL' ℝ : Carrier K A ≃L[ℝ] Carrier K A).toContinuousLinearMap.comp
    ((productProjection P).comp (starL' ℝ : Carrier K A ≃L[ℝ] Carrier K A).toContinuousLinearMap)

theorem productProjectionRight_apply (x : Carrier K A) :
    productProjectionRight P x = star (productProjection P (star x)) := rfl

theorem productProjectionRight_tmul (k : K) (a : A) :
    productProjectionRight P (tmul k a) = tmul (star (P.op (star k))) a := by
  rw [productProjectionRight_apply, star_tmul, productProjection_tmul, star_tmul, star_star]

theorem productProjection_balanced (x y : Carrier K A) :
    productProjectionRight P x * y = x * productProjection P y := by
  refine bilinear_ext (f := fun x y => productProjectionRight P x * y)
    (g := fun x y => x * productProjection P y)
    (((productProjectionRight P).continuous.comp continuous_fst).mul continuous_snd)
    (continuous_fst.mul ((productProjection P).continuous.comp continuous_snd))
    (fun x y z => by rw [map_add, add_mul]) (fun x y z => mul_add _ _ _)
    (fun x y z => by rw [add_mul]) (fun x y z => by rw [map_add, mul_add])
    (fun j b k c => ?_) x y
  rw [productProjectionRight_tmul, productProjection_tmul, tmul_mul, tmul_mul, P.balanced]

theorem productProjection_left_right (x : Carrier K A) :
    productProjection P (productProjectionRight P x) =
      productProjectionRight P (productProjection P x) := by
  refine operator_ext (J := K) (A := A)
    (f := (productProjection P).comp (productProjectionRight P))
    (g := (productProjectionRight P).comp (productProjection P)) (fun k a => ?_) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    productProjectionRight_tmul, productProjection_tmul, productProjection_tmul,
    productProjectionRight_tmul, P.comm]

theorem productProjectionRight_idem (x : Carrier K A) :
    productProjectionRight P (productProjectionRight P x) = productProjectionRight P x := by
  change star (productProjection P (star (star (productProjection P (star x))))) =
    star (productProjection P (star x))
  rw [star_star, productProjection_idem]

theorem productProjectionRight_mul (x y : Carrier K A) :
    productProjectionRight P (x * y) = x * productProjectionRight P y := by
  change star (productProjection P (star (x * y))) = x * star (productProjection P (star y))
  rw [star_mul, productProjection_mul, star_mul, star_star]

theorem productProjection_star_left (x : Carrier K A) :
    star (productProjection P x) = productProjectionRight P (star x) := by
  change star (productProjection P x) = star (productProjection P (star (star x)))
  rw [star_star]

theorem productProjection_star_right (x : Carrier K A) :
    star (productProjectionRight P x) = productProjection P (star x) := star_star _

theorem productProjectionRight_norm_le (x : Carrier K A) :
    ‖productProjectionRight P x‖ ≤ ‖x‖ := by
  have h₁ : ‖star (productProjection P (star x))‖ = ‖productProjection P (star x)‖ :=
    norm_star (productProjection P (star x))
  have h₂ : ‖star x‖ = ‖x‖ := norm_star x
  exact h₁.trans_le ((productProjection_norm_le P (star x)).trans_eq h₂)

section Map

variable {A' : Type u}
  [NonUnitalNormedRing A'] [StarRing A'] [CStarRing A'] [NormedSpace ℝ A'] [StarModule ℝ A']
  [IsScalarTower ℝ A' A'] [SMulCommClass ℝ A' A'] [CompleteSpace A']

theorem productProjection_map (g : A →⋆ₙₐ[ℝ] A') (x : Carrier K A) :
    productProjection P (map (NonUnitalStarAlgHom.id ℝ K) g x) =
      map (NonUnitalStarAlgHom.id ℝ K) g (productProjection P x) := by
  refine denseRange_tens.induction_on x (isClosed_eq
    ((productProjection P).continuous.comp (continuous_map _ _))
    ((continuous_map _ _).comp (productProjection P).continuous)) fun t => ?_
  induction t with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | tmul k a =>
    rw [tens_tmul, map_tmul, productProjection_tmul, productProjection_tmul, map_tmul]
    rfl

theorem productProjectionRight_map (g : A →⋆ₙₐ[ℝ] A') (x : Carrier K A) :
    productProjectionRight P (map (NonUnitalStarAlgHom.id ℝ K) g x) =
      map (NonUnitalStarAlgHom.id ℝ K) g (productProjectionRight P x) := by
  change star (productProjection P (star (map (NonUnitalStarAlgHom.id ℝ K) g x))) =
    map (NonUnitalStarAlgHom.id ℝ K) g (star (productProjection P (star x)))
  have h : star (map (NonUnitalStarAlgHom.id ℝ K) g x) =
      map (NonUnitalStarAlgHom.id ℝ K) g (star x) :=
    (map_star (map (NonUnitalStarAlgHom.id ℝ K) g) x).symm
  rw [h, productProjection_map]
  exact (map_star (map (NonUnitalStarAlgHom.id ℝ K) g) _).symm

end Map

end Bost.KK.RealTensor
