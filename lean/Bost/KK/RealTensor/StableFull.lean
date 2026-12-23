module

public import Bost.KK.RealTensor.StableData
public import Bost.KK.RealCStar

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.RealTensor

open Analytic Statement Criterion.Universal

universe u

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

theorem module_mem_closure_right {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace ℝ B] [StarModule ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [CompleteSpace B] (hB : IsCStar ℝ B) (M : HilbertModule ℝ B) (x : M.V) :
    x ∈ closure (Set.range fun b : B => M.right b x) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨s, hs⟩ := M.inner_positive x
  obtain ⟨y, hy⟩ := RealCStar.exists_near_mul_star hB s (δ := ε ^ 2) (by positivity)
  refine ⟨M.right (star y) x, ⟨star y, rfl⟩, ?_⟩
  have h₁ : M.inner (x - M.right (star y) x) (x - M.right (star y) x) =
      star (s - s * star y) * (s - s * star y) := by
    rw [sub_eq_add_neg, M.inner_add_left, M.inner_add, M.inner_add, ← neg_one_smul ℝ
      (M.right (star y) x), M.inner_smul, M.inner_smul_left, M.inner_smul_left, M.inner_smul,
      M.inner_right, M.inner_right_left, M.inner_right_left, M.inner_right, hs]
    simp only [star_trivial, neg_smul, one_smul, neg_neg, star_sub, star_mul, star_star, sub_mul,
      mul_sub, mul_assoc]
    abel
  have h₂ : ‖x - M.right (star y) x‖ ^ 2 = ‖s - s * star y‖ ^ 2 := by
    rw [← M.inner_norm, h₁, CStarRing.norm_star_mul_self, pow_two]
  rw [dist_eq_norm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h₂]
  have h₃ : ‖s - s * star y‖ ^ 2 < ε ^ 2 := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp h₃

variable {X : Obj.{u} ℝ PUnit.{1}} (D : CornerData X)

theorem cornerAdj_norm_ge (b : X.alg.carrier) : ‖b‖ ≤ ‖CornerData.cornerAdj D b‖ := by
  have hc (c : X.alg.carrier) : ‖D.create c‖ = ‖c‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h : ‖star c * c‖ = ‖c‖ * ‖c‖ := CStarRing.norm_star_mul_self
    rw [← D.E.hilbert.inner_norm, D.create_inner, h, pow_two]
  have h := (CornerData.cornerOp D b).le_opNorm (D.create (star b))
  have h₁ : CornerData.cornerOp D b (D.create (star b)) = D.create (b * star b) := by
    rw [CornerData.cornerOp_apply, D.annihilate_create]
  have h₂ : ‖b * star b‖ = ‖b‖ * ‖b‖ := CStarRing.norm_self_mul_star
  have h₃ : ‖star b‖ = ‖b‖ := norm_star b
  rw [h₁, hc, hc, h₂, h₃] at h
  rcases eq_or_lt_of_le (norm_nonneg b) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h h0

theorem cornerAdj_isometry : Isometry (CornerData.cornerAdjHom D) := by
  have : Fact (IsCStar ℝ X.alg.carrier) := ⟨X.admissible.2.1⟩
  refine AddMonoidHomClass.isometry_of_norm (CornerData.cornerAdjHom D) fun b => ?_
  exact le_antisymm (RealCStar.norm_map_le (𝕜 := ℝ)
    (RealCStar.adjointable_isCStar D.E.hilbert) (CornerData.cornerAdjHom D) b)
    (cornerAdj_norm_ge D b)

theorem rankOne_compression (u v : D.E.hilbert.V) :
    CornerData.cornerProjection D * D.E.hilbert.adjointableRankOne u v *
        CornerData.cornerProjection D =
      CornerData.cornerAdjHom D (D.annihilate u * star (D.annihilate v)) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun w => ?_)
  change D.create (D.annihilate (D.E.hilbert.rankOne u v (D.create (D.annihilate w)))) =
    D.create (D.annihilate u * star (D.annihilate v) * D.annihilate w)
  have h : D.E.hilbert.inner v (D.create (D.annihilate w)) =
      star (D.annihilate v) * D.annihilate w := by
    rw [← D.E.hilbert.inner_star (D.create (D.annihilate w)) v, D.adjoint, star_mul, star_star]
  rw [D.E.hilbert.rankOne_apply, h, D.annihilate_right, mul_assoc]

theorem compression_mem_corner (T : D.E.hilbert.adjointable)
    (hT : T.val ∈ D.E.hilbert.compactOperators) :
    CornerData.cornerProjection D * T * CornerData.cornerProjection D ∈
      Set.range (CornerData.cornerAdjHom D) := by
  let L : D.E.hilbert.adjointable →L[ℝ] D.E.hilbert.adjointable :=
    ((ContinuousLinearMap.mul ℝ D.E.hilbert.adjointable).flip
      (CornerData.cornerProjection D)).comp
      (ContinuousLinearMap.mul ℝ D.E.hilbert.adjointable (CornerData.cornerProjection D))
  let S : Submodule ℝ D.E.hilbert.adjointable :=
    (LinearMap.range (LinearMap.ofClass (CornerData.cornerAdjHom D))).comap L.toLinearMap
  have hS : IsClosed (S : Set D.E.hilbert.adjointable) :=
    (cornerAdj_isometry D).isClosedEmbedding.isClosed_range.preimage L.continuous
  have h : Submodule.span ℝ (Set.range fun p : D.E.hilbert.V × D.E.hilbert.V =>
      D.E.hilbert.adjointableRankOne p.1 p.2) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨D.annihilate u * star (D.annihilate v), (rankOne_compression D u v).symm⟩
  exact closure_minimal h hS ((D.E.hilbert.mem_closure_adjointableRankOne T).2 hT)

theorem dense_compact_sandwich (Z : Submodule ℝ D.E.hilbert.adjointable)
    (hZ : IsClosed (Z : Set D.E.hilbert.adjointable))
    (h : ∀ (k l : D.E.hilbert.adjointable), k.val ∈ D.E.hilbert.compactOperators →
      l.val ∈ D.E.hilbert.compactOperators → k * CornerData.cornerProjection D * l ∈ Z)
    (T : D.E.hilbert.adjointable) (hT : T.val ∈ D.E.hilbert.compactOperators) : T ∈ Z := by
  have : Fact (IsCStar ℝ X.alg.carrier) := ⟨X.admissible.2.1⟩
  let M := D.E.hilbert
  have hbc (x y : M.V) (b c : X.alg.carrier) :
      M.adjointableRankOne (M.right (star b * c) x) y ∈ Z := by
    have e : M.adjointableRankOne x (D.create b) * CornerData.cornerProjection D *
        M.adjointableRankOne (D.create c) y = M.adjointableRankOne (M.right (star b * c) x) y := by
      refine Subtype.ext (ContinuousLinearMap.ext fun w => ?_)
      change M.rankOne x (D.create b) (D.create (D.annihilate (M.rankOne (D.create c) y w))) =
        M.rankOne (M.right (star b * c) x) y w
      rw [M.rankOne_apply (D.create c), D.create_right, D.annihilate_create, M.rankOne_apply,
        D.create_inner, M.rankOne_apply, ← mul_assoc, M.right_mul]
    rw [← e]
    exact h _ _ (M.rankOne_mem_compact _ _) (M.rankOne_mem_compact _ _)
  have hfirst (y : M.V) : ∀ z : M.V, M.adjointableRankOne z y ∈ Z := by
    let R : M.V →L[ℝ] M.adjointable :=
      LinearMap.mkContinuous
        { toFun := fun z => M.adjointableRankOne z y
          map_add' := fun z w => Subtype.ext (ContinuousLinearMap.ext fun v => by
            change M.rankOne (z + w) y v = M.rankOne z y v + M.rankOne w y v
            rw [M.rankOne_apply, M.rankOne_apply, M.rankOne_apply, map_add])
          map_smul' := fun r z => Subtype.ext (ContinuousLinearMap.ext fun v => by
            change M.rankOne (r • z) y v = r • M.rankOne z y v
            rw [M.rankOne_apply, M.rankOne_apply, map_smul]) } ‖y‖ fun z => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          change ‖M.right (M.inner y v) z‖ ≤ ‖y‖ * ‖z‖ * ‖v‖
          refine (M.right_bound _ _).trans ?_
          rw [mul_comm ‖y‖, mul_assoc, mul_comm ‖z‖]
          exact mul_le_mul_of_nonneg_right (M.inner_bound _ _) (norm_nonneg _)
    have hR : IsClosed {z : M.V | R z ∈ Z} := hZ.preimage R.continuous
    intro z
    have he (e : X.alg.carrier) : M.right e z ∈ {z : M.V | R z ∈ Z} := by
      let T : Submodule ℝ X.alg.carrier := (Z.comap R.toLinearMap).comap (M.right.flip z).toLinearMap
      have hT : IsClosed (T : Set X.alg.carrier) := hR.preimage (M.right.flip z).continuous
      have hs : Submodule.span ℝ (Set.range fun p : X.alg.carrier × X.alg.carrier =>
          p.1 * star p.2) ≤ T := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨b, c⟩, rfl⟩
        have h := hbc z y (star b) (star c)
        rwa [star_star] at h
      exact closure_minimal hs hT
        (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 e)
    have hz := module_mem_closure_right X.admissible.2.1 M z
    exact closure_minimal (s := Set.range fun b : X.alg.carrier => M.right b z)
      (by rintro _ ⟨e, rfl⟩; exact he e) hR hz
  have hs : Submodule.span ℝ (Set.range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2) ≤ Z := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨z, y⟩, rfl⟩
    exact hfirst y z
  exact closure_minimal hs hZ ((M.mem_closure_adjointableRankOne T).2 hT)

end Bost.KK.RealTensor
