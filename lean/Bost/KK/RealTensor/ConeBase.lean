module

public import Bost.KK.RealTensor.Object

@[expose] public noncomputable section

open scoped TensorProduct unitInterval

namespace Bost.KK.RealTensor

universe u

section Family

variable {T : Type} [TopologicalSpace T] {D D' A : Type u}
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℝ D] [StarModule ℝ D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  [NonUnitalNormedRing D'] [StarRing D'] [CStarRing D'] [NormedSpace ℝ D'] [StarModule ℝ D']
  [IsScalarTower ℝ D' D'] [SMulCommClass ℝ D' D'] [CompleteSpace D']
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem continuous_map_family (f : T → (D →⋆ₙₐ[ℝ] D')) (hf : ∀ d, Continuous fun t => f t d)
    (z : Carrier D A) : Continuous fun t => map (f t) (NonUnitalStarAlgHom.id ℝ A) z := by
  have hc (s : D ⊗[ℝ] A) :
      Continuous fun t => map (f t) (NonUnitalStarAlgHom.id ℝ A) (tens D A s) := by
    induction s with
    | add x y hx hy =>
      refine (hx.add hy).congr fun t => ?_
      rw [Pi.add_apply, map_add, map_add]
    | tmul d a =>
      have h : Continuous fun t => tmul (f t d) a :=
        (continuous_tmul D' A).comp ((hf d).prodMk continuous_const)
      exact h.congr fun t => (map_tmul (f t) (NonUnitalStarAlgHom.id ℝ A) d a).symm
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu'⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.1 (denseRange_tens (D := D) (A := A) z) ε hε
  refine ⟨fun t => map (f t) (NonUnitalStarAlgHom.id ℝ A) (tens D A s), hc s,
    fun t => hu' (lt_of_le_of_lt ?_ hs)⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_eq_of_le (congrArg norm (map_sub (map (f t) (NonUnitalStarAlgHom.id ℝ A)) z
    (tens D A s)).symm) ?_
  exact RealCStar.norm_map_le (𝕜 := ℝ) (isCStar D' A) (map (f t) (NonUnitalStarAlgHom.id ℝ A)) _

end Family

section Flat

variable (W : Type u)
  [NonUnitalNormedRing W] [StarRing W] [CStarRing W] [NormedSpace ℝ W] [StarModule ℝ W]
  [IsScalarTower ℝ W W] [SMulCommClass ℝ W W] [CompleteSpace W]

def flatSubalgebra : NonUnitalStarSubalgebra ℝ C(I, W) where
  carrier := {p | p 0 = 0 ∧ p 1 = 0}
  add_mem' hp hq := ⟨by rw [ContinuousMap.add_apply, hp.1, hq.1, add_zero],
    by rw [ContinuousMap.add_apply, hp.2, hq.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  mul_mem' hp hq := ⟨by rw [ContinuousMap.mul_apply, hp.1, zero_mul],
    by rw [ContinuousMap.mul_apply, hp.2, zero_mul]⟩
  smul_mem' r p hp := ⟨by rw [ContinuousMap.smul_apply, hp.1, smul_zero],
    by rw [ContinuousMap.smul_apply, hp.2, smul_zero]⟩
  star_mem' hp := ⟨by rw [ContinuousMap.star_apply, hp.1, star_zero],
    by rw [ContinuousMap.star_apply, hp.2, star_zero]⟩

abbrev Flat : Type u := flatSubalgebra W

instance : CompleteSpace (Flat W) := by
  have h : IsClosed {p : C(I, W) | p 0 = 0 ∧ p 1 = 0} :=
    (isClosed_eq (ContinuousEvalConst.continuous_eval_const 0) continuous_const).inter
      (isClosed_eq (ContinuousEvalConst.continuous_eval_const 1) continuous_const)
  exact h.completeSpace_coe

instance : IsScalarTower ℝ (Flat W) (Flat W) :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r (x : C(I, W)) (y : C(I, W)))⟩

instance : SMulCommClass ℝ (Flat W) (Flat W) :=
  ⟨fun r x y => Subtype.ext (mul_smul_comm r (x : C(I, W)) (y : C(I, W))).symm⟩

instance : StarModule ℝ (Flat W) := ⟨fun r x => Subtype.ext (star_smul r (x : C(I, W)))⟩

instance : NormedStarGroup (Flat W) := ⟨fun x => (norm_star (x : C(I, W))).le⟩

instance : CStarRing (Flat W) := ⟨fun x => CStarRing.norm_mul_self_le (x : C(I, W))⟩

def flatInclusion : Flat W →⋆ₙₐ[ℝ] C(I, W) where
  toFun p := p.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

end Flat

end Bost.KK.RealTensor
