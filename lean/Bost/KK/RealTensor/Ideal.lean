module

public import Bost.KK.RealTensor.Basic
public import Bost.KK.RealTensor.Multiplier

@[expose] public noncomputable section

open Complex
open scoped TensorProduct MultiplierAlgebra

namespace Bost.KK.RealTensor

open Existence

universe u

section Order

variable {D A : Type u}
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℝ D] [StarModule ℝ D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem norm_le_of_star_mul_self_add {x y z : Carrier D A} {c : ℝ} (hc : 0 ≤ c)
    (h : star y * y + star z * z = (c ^ 2) • (star x * x)) : ‖y‖ ≤ c * ‖x‖ := by
  let : PartialOrder (Ambient D A) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (Ambient D A) := CStarAlgebra.spectralOrderedRing _
  have hle : star (y : Ambient D A) * y ≤ ((c ^ 2) • (star x * x) : Carrier D A) := by
    rw [← h]
    exact le_add_of_nonneg_right (star_mul_self_nonneg (z : Ambient D A))
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg (y : Ambient D A))
  rw [CStarRing.norm_star_mul_self] at hn
  change ‖y‖ * ‖y‖ ≤ ‖(c ^ 2) • (star x * x)‖ at hn
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg c)] at hn
  have hx : ‖star x * x‖ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
  rw [hx] at hn
  nlinarith [norm_nonneg y, mul_nonneg hc (norm_nonneg x)]

theorem tens_map_identity_left (m n : D →ₗ[ℝ] D) (c : ℝ)
    (h : ∀ j k, star (m j) * m k + star (n j) * n k = c • (star j * k)) (t s : D ⊗[ℝ] A) :
    star (tens D A (TensorProduct.map m LinearMap.id t)) *
          tens D A (TensorProduct.map m LinearMap.id s) +
        star (tens D A (TensorProduct.map n LinearMap.id t)) *
          tens D A (TensorProduct.map n LinearMap.id s) =
      c • (star (tens D A t) * tens D A s) := by
  induction t with
  | add x y hx hy =>
    simp only [map_add, star_add, add_mul, smul_add]
    rw [← hx, ← hy]
    abel
  | tmul j b =>
    induction s with
    | add x y hx hy =>
      simp only [map_add, mul_add, smul_add]
      rw [← hx, ← hy]
      abel
    | tmul k d =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, tens_tmul, star_tmul, tmul_mul]
      change tens D A ((star (m j) * m k) ⊗ₜ (star b * d)) +
          tens D A ((star (n j) * n k) ⊗ₜ (star b * d)) =
        c • tens D A ((star j * k) ⊗ₜ (star b * d))
      rw [← map_add, ← TensorProduct.add_tmul, h, ← map_smul, TensorProduct.smul_tmul']

theorem tens_map_identity_right (m n : A →ₗ[ℝ] A) (c : ℝ)
    (h : ∀ a b, star (m a) * m b + star (n a) * n b = c • (star a * b)) (t s : D ⊗[ℝ] A) :
    star (tens D A (TensorProduct.map LinearMap.id m t)) *
          tens D A (TensorProduct.map LinearMap.id m s) +
        star (tens D A (TensorProduct.map LinearMap.id n t)) *
          tens D A (TensorProduct.map LinearMap.id n s) =
      c • (star (tens D A t) * tens D A s) := by
  induction t with
  | add x y hx hy =>
    simp only [map_add, star_add, add_mul, smul_add]
    rw [← hx, ← hy]
    abel
  | tmul j b =>
    induction s with
    | add x y hx hy =>
      simp only [map_add, mul_add, smul_add]
      rw [← hx, ← hy]
      abel
    | tmul k d =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, tens_tmul, star_tmul, tmul_mul]
      change tens D A ((star j * k) ⊗ₜ (star (m b) * m d)) +
          tens D A ((star j * k) ⊗ₜ (star (n b) * n d)) =
        c • tens D A ((star j * k) ⊗ₜ (star b * d))
      rw [← map_add, ← TensorProduct.tmul_add, h, ← map_smul, TensorProduct.tmul_smul]

def extendTens (f : D ⊗[ℝ] A →ₗ[ℝ] D ⊗[ℝ] A) : Carrier D A →L[ℝ] Carrier D A :=
  (tens D A ∘ₗ f).extendOfNorm (tens D A)

theorem extendTens_tens (f : D ⊗[ℝ] A →ₗ[ℝ] D ⊗[ℝ] A) (c : ℝ)
    (h : ∀ t, ‖tens D A (f t)‖ ≤ c * ‖tens D A t‖) (t : D ⊗[ℝ] A) :
    extendTens f (tens D A t) = tens D A (f t) :=
  LinearMap.extendOfNorm_eq denseRange_tens ⟨c, h⟩ t

end Order

section Ideal

variable {J E A : Type u}
  [NonUnitalNormedRing J] [StarRing J] [CStarRing J] [NormedSpace ℝ J] [StarModule ℝ J]
  [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [CompleteSpace J]
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E] [Fact (Statement.IsCStar ℝ E)]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  (i : J →⋆ₙₐ[ℝ] E) (hi : Function.Injective i) (hI : ∀ e j, ∃ k, i k = e * i j)

def idealAct (e : E) : J →ₗ[ℝ] J where
  toFun j := (hI e j).choose
  map_add' j k := hi ((hI e (j + k)).choose_spec.trans (by
    rw [map_add, map_add, (hI e j).choose_spec, (hI e k).choose_spec, mul_add]))
  map_smul' r j := hi ((hI e (r • j)).choose_spec.trans (by
    rw [RingHom.id_apply, map_smul, map_smul, (hI e j).choose_spec, mul_smul_comm]))

omit [CStarRing J] [StarModule ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [CompleteSpace J]
  [CStarRing E] [StarModule ℝ E] [IsScalarTower ℝ E E] [CompleteSpace E]
  [Fact (Statement.IsCStar ℝ E)] in
theorem map_idealAct (e : E) (j : J) : i (idealAct i hi hI e j) = e * i j := (hI e j).choose_spec

omit [CStarRing J] [StarModule ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [CompleteSpace J] in
theorem idealAct_defect (e : E) : ∃ n : J →ₗ[ℝ] J, ∀ j k,
    star (idealAct i hi hI e j) * idealAct i hi hI e k + star (n j) * n k =
      (‖e‖ ^ 2) • (star j * k) := by
  obtain ⟨f, hf, h⟩ := exists_defect e
  refine ⟨‖e‖ • LinearMap.id - idealAct i hi hI f, fun j k => hi ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_add, map_mul,
    map_star, map_sub, map_smul, map_idealAct]
  have h' : star e * e = (2 * ‖e‖) • f - f * f := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
    abel
  have he : star (e * i j) * (e * i k) = star (i j) * (star e * e * i k) := by
    rw [star_mul, mul_assoc, mul_assoc]
  have hn : star (‖e‖ • i j - f * i j) * (‖e‖ • i k - f * i k) =
      (‖e‖ ^ 2) • (star (i j) * i k) - (2 * ‖e‖) • (star (i j) * (f * i k)) +
        star (i j) * (f * f * i k) := by
    rw [star_sub, star_smul, star_mul, hf, star_trivial]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  rw [he, hn, h', sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm]
  module

def leftOperator (e : E) : Carrier J A →L[ℝ] Carrier J A :=
  extendTens (TensorProduct.map (idealAct i hi hI e) LinearMap.id)

theorem leftOperator_tens (e : E) (t : J ⊗[ℝ] A) :
    leftOperator i hi hI e (tens J A t) =
      tens J A (TensorProduct.map (idealAct i hi hI e) LinearMap.id t) := by
  obtain ⟨n, hn⟩ := idealAct_defect i hi hI e
  exact extendTens_tens _ ‖e‖ (fun t => norm_le_of_star_mul_self_add (norm_nonneg e)
    (tens_map_identity_left _ n _ hn t t)) t

theorem leftOperator_tmul (e : E) (j : J) (b : A) :
    leftOperator i hi hI e (tmul j b) = tmul (idealAct i hi hI e j) b :=
  leftOperator_tens i hi hI e (j ⊗ₜ b)

def rightAct (a : A) : A →ₗ[ℝ] A where
  toFun b := a * b
  map_add' := mul_add a
  map_smul' r b := mul_smul_comm r a b

variable [Fact (Statement.IsCStar ℝ A)]

theorem rightAct_defect (a : A) : ∃ n : A →ₗ[ℝ] A, ∀ b c,
    star (rightAct a b) * rightAct a c + star (n b) * n c = (‖a‖ ^ 2) • (star b * c) := by
  obtain ⟨f, hf, h⟩ := exists_defect a
  refine ⟨‖a‖ • LinearMap.id - rightAct f, fun b c => ?_⟩
  change star (a * b) * (a * c) + star (‖a‖ • b - f * b) * (‖a‖ • c - f * c) =
    (‖a‖ ^ 2) • (star b * c)
  have h' : star a * a = (2 * ‖a‖) • f - f * f := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
    abel
  have he : star (a * b) * (a * c) = star b * (star a * a * c) := by
    rw [star_mul, mul_assoc, mul_assoc]
  have hn : star (‖a‖ • b - f * b) * (‖a‖ • c - f * c) =
      (‖a‖ ^ 2) • (star b * c) - (2 * ‖a‖) • (star b * (f * c)) + star b * (f * f * c) := by
    rw [star_sub, star_smul, star_mul, hf, star_trivial]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  rw [he, hn, h', sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm]
  module

def rightOperator (a : A) : Carrier J A →L[ℝ] Carrier J A :=
  extendTens (TensorProduct.map LinearMap.id (rightAct a))

theorem rightOperator_tens (a : A) (t : J ⊗[ℝ] A) :
    rightOperator a (tens J A t) = tens J A (TensorProduct.map LinearMap.id (rightAct a) t) := by
  obtain ⟨n, hn⟩ := rightAct_defect a
  exact extendTens_tens _ ‖a‖ (fun t => norm_le_of_star_mul_self_add (norm_nonneg a)
    (tens_map_identity_right _ n _ hn t t)) t

theorem rightOperator_tmul (a : A) (j : J) (b : A) :
    rightOperator a (tmul j b) = tmul j (a * b) :=
  rightOperator_tens a (j ⊗ₜ b)

omit [Fact (Statement.IsCStar ℝ A)] in
theorem operator_ext {f g : Carrier J A →L[ℝ] Carrier J A}
    (h : ∀ j b, f (tmul j b) = g (tmul j b)) (x : Carrier J A) : f x = g x := by
  refine denseRange_tens.induction_on x (isClosed_eq f.continuous g.continuous) fun t => ?_
  induction t with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul j b => exact h j b

omit [Fact (Statement.IsCStar ℝ A)] in
theorem bilinear_ext {F : Type*} [TopologicalSpace F] [T2Space F] [AddCommMonoid F]
    [ContinuousAdd F] {f g : Carrier J A → Carrier J A → F}
    (hf : Continuous fun p : Carrier J A × Carrier J A => f p.1 p.2)
    (hg : Continuous fun p : Carrier J A × Carrier J A => g p.1 p.2)
    (hfl : ∀ x y z, f (x + y) z = f x z + f y z) (hfr : ∀ x y z, f x (y + z) = f x y + f x z)
    (hgl : ∀ x y z, g (x + y) z = g x z + g y z) (hgr : ∀ x y z, g x (y + z) = g x y + g x z)
    (h : ∀ j b k c, f (tmul j b) (tmul k c) = g (tmul j b) (tmul k c)) (x y : Carrier J A) :
    f x y = g x y := by
  refine denseRange_tens.induction_on₂ (isClosed_eq hf hg) (fun t s => ?_) x y
  induction t with
  | add x y hx hy => rw [map_add, hfl, hgl, hx, hy]
  | tmul j b =>
    induction s with
    | add x y hx hy => rw [map_add, hfr, hgr, hx, hy]
    | tmul k c => exact h j b k c

def leftMultiplierAction : MultiplierAction E (Carrier J A) where
  op := leftOperator i hi hI
  op_add e f x := operator_ext (g := leftOperator i hi hI e + leftOperator i hi hI f)
    (fun j b => by
      have h : idealAct i hi hI (e + f) j = idealAct i hi hI e j + idealAct i hi hI f j := hi (by
        rw [map_add, map_idealAct, map_idealAct, map_idealAct, add_mul])
      rw [add_apply, leftOperator_tmul, leftOperator_tmul, leftOperator_tmul,
        h]
      change tens J A (_ ⊗ₜ b) = tens J A (_ ⊗ₜ b) + tens J A (_ ⊗ₜ b)
      rw [TensorProduct.add_tmul, map_add]) x
  op_smul r e x := operator_ext (g := r • leftOperator i hi hI e) (fun j b => by
    have h : idealAct i hi hI (r • e) j = r • idealAct i hi hI e j := hi (by
      rw [map_smul, map_idealAct, map_idealAct, smul_mul_assoc])
    rw [smul_apply, leftOperator_tmul, leftOperator_tmul, h]
    change tens J A (_ ⊗ₜ b) = r • tens J A (_ ⊗ₜ b)
    rw [← TensorProduct.smul_tmul', map_smul]) x
  op_mul e f x := operator_ext (g := (leftOperator i hi hI e).comp (leftOperator i hi hI f))
    (fun j b => by
      have h : idealAct i hi hI (e * f) j = idealAct i hi hI e (idealAct i hi hI f j) := hi (by
        rw [map_idealAct, map_idealAct, map_idealAct, mul_assoc])
      rw [ContinuousLinearMap.comp_apply, leftOperator_tmul, leftOperator_tmul,
        leftOperator_tmul, h]) x
  op_apply_mul e x y := by
    refine bilinear_ext (f := fun x y => leftOperator i hi hI e (x * y))
      (g := fun x y => leftOperator i hi hI e x * y)
      ((leftOperator i hi hI e).continuous.comp continuous_mul)
      (((leftOperator i hi hI e).continuous.comp continuous_fst).mul continuous_snd)
      (fun x y z => by rw [add_mul, map_add]) (fun x y z => by rw [mul_add, map_add])
      (fun x y z => by rw [map_add, add_mul]) (fun x y z => mul_add _ _ _)
      (fun j b k c => ?_) x y
    have h : idealAct i hi hI e (j * k) = idealAct i hi hI e j * k := hi (by
      rw [map_idealAct, map_mul i (idealAct i hi hI e j) k, map_idealAct, map_mul i j k,
        mul_assoc])
    rw [tmul_mul, leftOperator_tmul, leftOperator_tmul, tmul_mul, h]
  op_adjoint e x y := by
    refine bilinear_ext (f := fun x y => star (leftOperator i hi hI e x) * y)
      (g := fun x y => star x * leftOperator i hi hI (star e) y)
      (((leftOperator i hi hI e).continuous.comp continuous_fst).star.mul continuous_snd)
      (continuous_fst.star.mul ((leftOperator i hi hI (star e)).continuous.comp continuous_snd))
      (fun x y z => by rw [map_add, star_add, add_mul]) (fun x y z => mul_add _ _ _)
      (fun x y z => by rw [star_add, add_mul]) (fun x y z => by rw [map_add, mul_add])
      (fun j b k c => ?_) x y
    have h : star (idealAct i hi hI e j) * k = star j * idealAct i hi hI (star e) k := hi (by
      rw [map_mul, map_mul, map_star, map_star, map_idealAct, map_idealAct, star_mul, mul_assoc])
    rw [leftOperator_tmul, leftOperator_tmul, star_tmul, star_tmul, tmul_mul, tmul_mul, h]

def rightMultiplierAction : MultiplierAction A (Carrier J A) where
  op := rightOperator
  op_add a a' x := operator_ext (g := rightOperator a + rightOperator a') (fun j b => by
    rw [add_apply, rightOperator_tmul, rightOperator_tmul,
      rightOperator_tmul, add_mul]
    change tens J A (j ⊗ₜ _) = tens J A (j ⊗ₜ _) + tens J A (j ⊗ₜ _)
    rw [TensorProduct.tmul_add, map_add]) x
  op_smul r a x := operator_ext (g := r • rightOperator a) (fun j b => by
    rw [smul_apply, rightOperator_tmul, rightOperator_tmul, smul_mul_assoc]
    change tens J A (j ⊗ₜ _) = r • tens J A (j ⊗ₜ _)
    rw [TensorProduct.tmul_smul, map_smul]) x
  op_mul a a' x := operator_ext (g := (rightOperator a).comp (rightOperator a')) (fun j b => by
    rw [ContinuousLinearMap.comp_apply, rightOperator_tmul, rightOperator_tmul,
      rightOperator_tmul, mul_assoc]) x
  op_apply_mul a x y := by
    refine bilinear_ext (f := fun x y => rightOperator a (x * y))
      (g := fun x y => rightOperator a x * y)
      ((rightOperator a).continuous.comp continuous_mul)
      (((rightOperator a).continuous.comp continuous_fst).mul continuous_snd)
      (fun x y z => by rw [add_mul, map_add]) (fun x y z => by rw [mul_add, map_add])
      (fun x y z => by rw [map_add, add_mul]) (fun x y z => mul_add _ _ _)
      (fun j b k c => ?_) x y
    rw [tmul_mul, rightOperator_tmul, rightOperator_tmul, tmul_mul, mul_assoc]
  op_adjoint a x y := by
    refine bilinear_ext (f := fun x y => star (rightOperator a x) * y)
      (g := fun x y => star x * rightOperator (star a) y)
      (((rightOperator a).continuous.comp continuous_fst).star.mul continuous_snd)
      (continuous_fst.star.mul ((rightOperator (star a)).continuous.comp continuous_snd))
      (fun x y z => by rw [map_add, star_add, add_mul]) (fun x y z => mul_add _ _ _)
      (fun x y z => by rw [star_add, add_mul]) (fun x y z => by rw [map_add, mul_add])
      (fun j b k c => ?_) x y
    rw [rightOperator_tmul, rightOperator_tmul, star_tmul, star_tmul, tmul_mul, tmul_mul,
      star_mul, mul_assoc]

include hi hI in
theorem norm_le_norm_map_ideal (x : Carrier J A) :
    ‖x‖ ≤ ‖map i (NonUnitalStarAlgHom.id ℝ A) x‖ := by
  have : Fact (Statement.IsCStar ℝ (Carrier J A)) := ⟨isCStar J A⟩
  let R : RealForm (Carrier J A) (Cx (Carrier J A)) := RealComplexification.realForm
  let T := leftMultiplierAction (A := A) i hi hI
  let S := rightMultiplierAction (J := J) (A := A)
  let p : Pair E A :=
    { C := 𝓜(ℂ, Cx (Carrier J A))
      left := T.hom R
      right := S.hom R
      commute := fun e a => by
        have h (e : E) (a : A) (z : Carrier J A) :
            leftOperator i hi hI e (rightOperator a z) =
              rightOperator a (leftOperator i hi hI e z) :=
          operator_ext (f := (leftOperator i hi hI e).comp (rightOperator a))
            (g := (rightOperator a).comp (leftOperator i hi hI e)) (fun j b => by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                rightOperator_tmul, leftOperator_tmul, leftOperator_tmul,
                rightOperator_tmul]) z
        have hc (e : E) (a : A) (z : Cx (Carrier J A)) :
            T.complexOp R e (S.complexOp R a z) = S.complexOp R a (T.complexOp R e z) := by
          rw [← R.decompose z, S.complexOp_mk, T.complexOp_mk, T.complexOp_mk, S.complexOp_mk]
          change R.ι (leftOperator i hi hI e (rightOperator a _)) +
              Complex.I • R.ι (leftOperator i hi hI e (rightOperator a _)) =
            R.ι (rightOperator a (leftOperator i hi hI e _)) +
              Complex.I • R.ι (rightOperator a (leftOperator i hi hI e _))
          rw [h e a, h e a]
        refine DoubleCentralizer.ext ℂ _ _ _ (Prod.ext ?_ ?_)
        · exact ContinuousLinearMap.ext fun z => hc e a z
        · refine ContinuousLinearMap.ext fun z => ?_
          change star (S.complexOp R (star a) (star (star (T.complexOp R (star e) (star z))))) =
            star (T.complexOp R (star e) (star (star (S.complexOp R (star a) (star z)))))
          rw [star_star, star_star, hc (star e) (star a)] }
  have hmul (y : Carrier J A) :
      (lift p (map i (NonUnitalStarAlgHom.id ℝ A) x)).fst (R.ι y) = R.ι (x * y) := by
    refine denseRange_tens.induction_on x (isClosed_eq ?_ ?_) fun t => ?_
    · exact (ContinuousLinearMap.apply ℂ (Cx (Carrier J A)) (R.ι y)).continuous.comp
        ((AddMonoidHomClass.continuous_of_bound
          ({ toFun := fun a : 𝓜(ℂ, Cx (Carrier J A)) => a.fst
             map_zero' := rfl
             map_add' := fun _ _ => rfl } : 𝓜(ℂ, Cx (Carrier J A)) →+ _) 1
          fun a => by
            rw [one_mul]
            exact (DoubleCentralizer.norm_fst a).le).comp
          ((continuous_lift p).comp (continuous_map _ _)))
    · exact (AddMonoidHomClass.continuous_of_bound R.ι 1 fun b => by
        rw [R.norm_ι, one_mul]).comp (continuous_id.mul continuous_const)
    · induction t with
      | add a b ha hb =>
        rw [map_add, map_add, map_add, add_mul, map_add]
        change (lift p (map i _ (tens J A a))).fst (R.ι y) +
          (lift p (map i _ (tens J A b))).fst (R.ι y) = _
        rw [ha, hb]
      | tmul j b =>
        rw [tens_tmul, map_tmul, lift_tmul]
        change T.complexOp R (i j) (S.complexOp R b (R.ι y)) = R.ι (tmul j b * y)
        have h (z : Carrier J A) :
            leftOperator i hi hI (i j) (rightOperator b z) = tmul j b * z :=
          operator_ext (f := (leftOperator i hi hI (i j)).comp (rightOperator b))
            (g := ContinuousLinearMap.mul ℝ (Carrier J A) (tmul j b)) (fun k c => by
              have hk : idealAct i hi hI (i j) k = j * k := hi (by rw [map_idealAct, map_mul])
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
                rightOperator_tmul, leftOperator_tmul, hk, tmul_mul]) z
        have hy : R.ι y = R.ι y + Complex.I • R.ι 0 := by rw [map_zero, smul_zero, add_zero]
        rw [hy, S.complexOp_mk, T.complexOp_mk]
        change R.ι (leftOperator i hi hI (i j) (rightOperator b y)) +
          Complex.I • R.ι (leftOperator i hi hI (i j) (rightOperator b 0)) = _
        rw [h, h, mul_zero, map_zero, smul_zero, add_zero]
  have hb := (lift p (map i (NonUnitalStarAlgHom.id ℝ A) x)).fst.le_opNorm (R.ι (star x))
  rw [hmul, R.norm_ι, R.norm_ι, DoubleCentralizer.norm_fst] at hb
  have h₁ : ‖x * star x‖ = ‖x‖ * ‖x‖ := CStarRing.norm_self_mul_star
  have h₂ : ‖star x‖ = ‖x‖ := norm_star x
  have hb' : ‖x‖ * ‖x‖ ≤ ‖lift p (map i (NonUnitalStarAlgHom.id ℝ A) x)‖ * ‖x‖ :=
    le_of_eq_of_le h₁.symm (hb.trans_eq (congrArg (_ * ·) h₂))
  have hc := norm_hom_le (lift p) (map i (NonUnitalStarAlgHom.id ℝ A) x)
  rcases eq_or_lt_of_le (norm_nonneg x) with h | h
  · rw [← h]
    exact norm_nonneg _
  · exact (le_of_mul_le_mul_right hb' h).trans hc

end Ideal

end Bost.KK.RealTensor
