module

public import Bost.KK.RealTensor.Ideal
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {E A : Type u}
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

def pointMul (g : C(T, ℝ)) : C(T, E) →ₗ[ℝ] C(T, E) where
  toFun f := ⟨fun t => g t • f t, g.continuous.smul f.continuous⟩
  map_add' _ _ := ContinuousMap.ext fun t => smul_add (g t) _ _
  map_smul' r _ := ContinuousMap.ext fun t => smul_comm (g t) r _

omit [CompactSpace T] [T2Space T] [StarRing E] [CStarRing E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E] in
theorem pointMul_apply (g : C(T, ℝ)) (f : C(T, E)) (t : T) : pointMul g f t = g t • f t := rfl

omit [T2Space T] [CompleteSpace E] in
theorem pointMul_identity (g : C(T, ℝ)) : ∃ n : C(T, E) →ₗ[ℝ] C(T, E), ∀ j k,
    star (pointMul g j) * pointMul g k + star (n j) * n k = (‖g‖ ^ 2) • (star j * k) := by
  let h : C(T, ℝ) := ⟨fun t => Real.sqrt (‖g‖ ^ 2 - g t ^ 2),
    (continuous_const.sub (g.continuous.pow 2)).sqrt⟩
  have hh (t : T) : h t * h t = ‖g‖ ^ 2 - g t ^ 2 := by
    refine Real.mul_self_sqrt (sub_nonneg.2 ?_)
    refine sq_le_sq.2 ?_
    rw [abs_norm]
    exact g.norm_coe_le_norm t
  refine ⟨pointMul h, fun j k => ContinuousMap.ext fun t => ?_⟩
  change star (g t • j t) * (g t • k t) + star (h t • j t) * (h t • k t) =
    (‖g‖ ^ 2) • (star (j t) * k t)
  rw [star_smul, star_smul, star_trivial (g t), star_trivial (h t), smul_mul_smul_comm,
    smul_mul_smul_comm, hh, ← add_smul]
  congr 1
  ring

def centralMultiplier (g : C(T, ℝ)) : Carrier C(T, E) A →L[ℝ] Carrier C(T, E) A :=
  extendTens (TensorProduct.map (pointMul g) LinearMap.id)

theorem centralMultiplier_tens (g : C(T, ℝ)) (s : C(T, E) ⊗[ℝ] A) :
    centralMultiplier g (tens C(T, E) A s) =
      tens _ _ (TensorProduct.map (pointMul g) LinearMap.id s) := by
  obtain ⟨n, hn⟩ := pointMul_identity (E := E) g
  exact extendTens_tens _ ‖g‖ (fun t => norm_le_of_star_mul_self_add (norm_nonneg g)
    (tens_map_identity_left _ n _ hn t t)) s

theorem centralMultiplier_tmul (g : C(T, ℝ)) (f : C(T, E)) (a : A) :
    centralMultiplier g (tmul f a) = tmul (pointMul g f) a :=
  centralMultiplier_tens g (f ⊗ₜ a)

theorem centralMultiplier_add (g h : C(T, ℝ)) (x : Carrier C(T, E) A) :
    centralMultiplier (g + h) x = centralMultiplier g x + centralMultiplier h x :=
  operator_ext (f := centralMultiplier (g + h))
    (g := centralMultiplier g + centralMultiplier h) (fun f a => by
      rw [add_apply, centralMultiplier_tmul, centralMultiplier_tmul, centralMultiplier_tmul]
      change tens C(T, E) A (pointMul (g + h) f ⊗ₜ a) =
        tens _ _ (pointMul g f ⊗ₜ a) + tens _ _ (pointMul h f ⊗ₜ a)
      rw [← map_add, ← TensorProduct.add_tmul]
      exact congrArg (fun p => tens C(T, E) A (p ⊗ₜ a))
        (ContinuousMap.ext fun t => add_smul (g t) (h t) (f t))) x

theorem centralMultiplier_one (x : Carrier C(T, E) A) : centralMultiplier 1 x = x :=
  operator_ext (f := centralMultiplier 1) (g := ContinuousLinearMap.id ℝ _) (fun f a => by
    rw [centralMultiplier_tmul]
    exact congrArg (fun p => tmul p a) (ContinuousMap.ext fun t => one_smul ℝ (f t))) x

theorem centralMultiplier_sum {ι : Type*} (s : Finset ι) (g : ι → C(T, ℝ))
    (x : Carrier C(T, E) A) :
    centralMultiplier (∑ i ∈ s, g i) x = ∑ i ∈ s, centralMultiplier (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := centralMultiplier_add (A := A) (E := E) (0 : C(T, ℝ)) 0 x
    rw [add_zero] at h
    exact left_eq_add.1 h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, centralMultiplier_add, ih]

theorem centralMultiplier_comp (g h : C(T, ℝ)) (x : Carrier C(T, E) A) :
    centralMultiplier g (centralMultiplier h x) = centralMultiplier (g * h) x :=
  operator_ext (f := (centralMultiplier g).comp (centralMultiplier h))
    (g := centralMultiplier (g * h)) (fun f a => by
      rw [ContinuousLinearMap.comp_apply, centralMultiplier_tmul, centralMultiplier_tmul,
        centralMultiplier_tmul]
      exact congrArg (fun p => tmul p a)
        (ContinuousMap.ext fun t => (mul_smul (g t) (h t) (f t)).symm)) x

theorem centralMultiplier_left (g : C(T, ℝ)) (x y : Carrier C(T, E) A) :
    centralMultiplier g (x * y) = centralMultiplier g x * y := by
  refine bilinear_ext (f := fun x y => centralMultiplier g (x * y))
    (g := fun x y => centralMultiplier g x * y)
    ((centralMultiplier g).continuous.comp continuous_mul)
    (((centralMultiplier g).continuous.comp continuous_fst).mul continuous_snd)
    (fun x y z => by rw [add_mul, map_add]) (fun x y z => by rw [mul_add, map_add])
    (fun x y z => by rw [map_add, add_mul]) (fun x y z => mul_add _ _ _)
    (fun j b k c => ?_) x y
  rw [tmul_mul, centralMultiplier_tmul, centralMultiplier_tmul, tmul_mul]
  exact congrArg (fun p => tmul p (b * c))
    (ContinuousMap.ext fun t => (smul_mul_assoc (g t) (j t) (k t)).symm)

theorem centralMultiplier_right (g : C(T, ℝ)) (x y : Carrier C(T, E) A) :
    centralMultiplier g (x * y) = x * centralMultiplier g y := by
  refine bilinear_ext (f := fun x y => centralMultiplier g (x * y))
    (g := fun x y => x * centralMultiplier g y)
    ((centralMultiplier g).continuous.comp continuous_mul)
    (continuous_fst.mul ((centralMultiplier g).continuous.comp continuous_snd))
    (fun x y z => by rw [add_mul, map_add]) (fun x y z => by rw [mul_add, map_add])
    (fun x y z => by rw [add_mul]) (fun x y z => by rw [map_add, mul_add])
    (fun j b k c => ?_) x y
  rw [tmul_mul, centralMultiplier_tmul, centralMultiplier_tmul, tmul_mul]
  exact congrArg (fun p => tmul p (b * c))
    (ContinuousMap.ext fun t => (mul_smul_comm (g t) (j t) (k t)).symm)

theorem centralMultiplier_star (g : C(T, ℝ)) (x : Carrier C(T, E) A) :
    star (centralMultiplier g x) = centralMultiplier g (star x) := by
  refine denseRange_tens.induction_on x (isClosed_eq (centralMultiplier g).continuous.star
    ((centralMultiplier g).continuous.comp continuous_star)) fun s => ?_
  induction s with
  | add x y hx hy => rw [map_add, map_add, star_add, hx, hy, star_add, map_add]
  | tmul f a =>
    rw [tens_tmul, centralMultiplier_tmul, star_tmul, star_tmul, centralMultiplier_tmul]
    exact congrArg (fun p => tmul p (star a))
      (ContinuousMap.ext fun t => (star_smul (g t) (f t)).trans
        (congrArg (fun r : ℝ => r • star (f t)) (star_trivial (g t))))

end Bost.KK.RealTensor
