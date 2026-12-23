module

public import Bost.KK.Coproduct.PreHilbert
public import Bost.KK.RealCStar.Adjointable

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic RealCStar Statement Fiber

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] {ι : Type} (E : ι → HilbertModule.{0,u,w} 𝕜 B)

variable [Fact (IsCStar 𝕜 B)]

section Bound

variable (M : HilbertModule.{0,u,w} 𝕜 B)

local notation "D" => M.adjointable
local instance : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]

theorem adjointable_bound (T : D) (K : ℝ) (hT : ‖T‖ ≤ K) (x : M.V) :
    IsPos ((((K ^ 2 : ℝ) : 𝕜)) • M.inner x x - M.inner (T.val x) (T.val x)) := by
  have hK := (norm_nonneg T).trans hT
  rcases hK.eq_or_lt with h | h
  · subst K
    have ht := norm_le_zero_iff.mp hT
    subst T
    exact ⟨0, by simp⟩
  let R := algebraMap ℝ D (K^2) - star T * T
  have hR : IsSelfAdjoint R := (IsSelfAdjoint.algebraMap D (IsSelfAdjoint.all _)).sub
    (IsSelfAdjoint.star_mul_self T)
  have hn : ‖algebraMap ℝ D (K^2) - R‖ ≤ K^2 := by
    rw [show R = _ from rfl, sub_sub_cancel, CStarRing.norm_star_mul_self, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg T) hT 2
  obtain ⟨S, hs, hss, -, -⟩ := exists_sqrt_of_norm_sub_le hR (by positivity : 0 < K^2) hn
  have hr : IsPos R := ⟨S, by rw [hs.star_eq, hss]⟩
  have hi := (adjointable_isPos_iff_inner M R hR).mp hr x
  rw [← inner_mul_star_self M T x, ← M.inner_smul, ← M.inner_sub_right]
  exact hi

end Bound

abbrev moduleSum := (pre E (Fact.out : IsCStar 𝕜 B)).toModule

def diagonalLinear (T : ∀ i, (E i).V →L[𝕜] (E i).V) :
    FiniteVectors E →ₗ[𝕜] FiniteVectors E :=
  DFinsupp.mapRange.linearMap fun i => (T i).toLinearMap

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem diagonal_apply (T : ∀ i, (E i).V →L[𝕜] (E i).V) (x : FiniteVectors E) (i : ι) :
    diagonalLinear E T x i = T i (x i) := rfl

theorem diagonal_bound (T : ∀ i, (E i).V →L[𝕜] (E i).V) (K : ℝ)
    (hT : ∀ i (x : (E i).V), IsPos (((K^2 : ℝ) : 𝕜) • (E i).inner x x -
      (E i).inner (T i x) (T i x))) (x : FiniteVectors E) :
    ‖pair E (diagonalLinear E T x) (diagonalLinear E T x)‖ ≤ K^2 * ‖pair E x x‖ := by
  have hc : IsCStar 𝕜 B := Fact.out
  have hm : IsPos (((K^2 : ℝ) : 𝕜) • pair E x x -
      pair E (diagonalLinear E T x) (diagonalLinear E T x)) := by
    let s := x.support ∪ (diagonalLinear E T x).support
    rw [pair_sum E x x s Finset.subset_union_left,
      pair_sum E _ _ s Finset.subset_union_right, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact sum_pos hc _ _ fun i => hT i (x i)
  have h := IsPos.norm_le hc (pair_pos E hc _) hm
  rwa [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg K)] at h

end Bost.KK.Coproduct
