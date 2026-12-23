module

public import Bost.Criterion.Universal.CompactAlgebra
public import Bost.KK.RealCStar.API

@[expose] public noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace Bost.Criterion.Universal

open Analytic Statement KK RealCStar

universe u v w

section Generic
variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B]
  [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  (M : HilbertModule 𝕜 B)

omit [StarModule 𝕜 B] in
private theorem norm_inner_cube (x : M.V) :
    ‖M.inner x x * (M.inner x x * M.inner x x)‖ = ‖M.inner x x‖ ^ 3 := by
  let b := M.inner x x
  have hb : IsSelfAdjoint b := M.inner_star x x
  have hc : ‖b*b‖ = ‖b‖^2 := by
    rw [pow_two, ← CStarRing.norm_self_mul_star, hb.star_eq]
  have hi : ‖b*(b*b)‖ ≤ ‖b‖ ^ 3 :=
    (norm_mul_le _ _).trans_eq (by rw [hc]; ring)
  apply le_antisymm hi
  by_cases hb0 : ‖b‖ = 0
  · simp [hb0]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0))
  have hEnds : ‖b‖ * ‖b‖^3 = ‖(b*b)*(b*b)‖ := by
    rw [show (b*b)*(b*b) = (b*b)*star (b*b) by rw [star_mul,hb.star_eq], CStarRing.norm_self_mul_star, hc]
    ring
  rw [hEnds, show (b*b)*(b*b) = b*(b*(b*b)) by simp only [mul_assoc]]
  exact norm_mul_le _ _

theorem norm_rankOne_self (x : M.V) : ‖M.adjointableRankOne x x‖ = ‖x‖^2 := by
  let R := M.adjointableRankOne x x
  let b := M.inner x x
  have hUpper : ‖R‖ ≤ ‖x‖^2 := by
    change ‖M.rankOne x x‖ ≤ _
    rw [pow_two]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro y
    rw [M.rankOne_apply]
    calc
      _ ≤ ‖M.inner x y‖ * ‖x‖ := M.right_bound _ _
      _ ≤ (‖x‖ * ‖y‖) * ‖x‖ := mul_le_mul_of_nonneg_right (M.inner_bound _ _) (norm_nonneg _)
      _ = _ := by ring
  have hb : IsSelfAdjoint b := M.inner_star x x
  have hAct : ‖R.val x‖ = ‖x‖^3 := by
    have hSq : ‖R.val x‖^2 = (‖x‖^3)^2 := calc
      _ = ‖M.inner (M.right b x) (M.right b x)‖ := (M.inner_norm _).symm
      _ = ‖b*(b*b)‖ := by rw [M.inner_right_left, M.inner_right, hb.star_eq]
      _ = ‖b‖^3 := norm_inner_cube M x
      _ = (‖x‖^3)^2 := by
        rw [M.inner_norm x]
        ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hSq
  apply le_antisymm hUpper
  by_cases hx : x = 0
  · simp [hx]
  have hxpos := norm_pos_iff.mpr hx
  exact le_of_mul_le_mul_left (by
    calc
      ‖x‖ * ‖x‖^2 = ‖R.val x‖ := by rw [hAct]; ring
      _ ≤ ‖R‖ * ‖x‖ := R.val.le_opNorm x
      _ = _ := mul_comm _ _) hxpos

end Generic

section CompactAction
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)

local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local instance : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


def compactRankOne (x y : (M).V) : compact E :=
  ⟨(M).adjointableRankOne x y,(M).rankOne_mem_compact x y⟩

theorem compact_action_dense (x : (M).V) : x ∈ closure (Set.range fun T : compact E => T.val.val x) := by
  by_cases hx : x = 0
  · exact subset_closure ⟨0,by simp [hx]⟩
  let : Nontrivial D := nontrivial_of_ne (1 : D) 0 (fun h => hx (by
    have he := congrArg (fun T : D => T.val x) h
    simpa using he))
  let R : D := (M).adjointableRankOne x x
  have hsa : IsSelfAdjoint R := by
    apply Subtype.ext
    exact ((M).isAdjoint_star R).unique ((M).isAdjoint_rankOne x x)
  have hp : IsPos R := (adjointable_isPos_iff_inner M R hsa).mpr fun y => by
    change IsPos ((M).inner y ((M).rankOne x x y))
    rw [(M).rankOne_apply,(M).inner_right,← (M).inner_star x y]
    exact isPos_star_mul_self _
  have hSpec := adjointable_specReal M
  have hpos : Pos R := by
    obtain ⟨S,hS⟩ := hp
    rw [hS]
    exact pos_of_isUnit (IsSelfAdjoint.star_mul_self S) (fun c hc => adjointable_isUnit_add_star_mul M S c hc)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨u,hu,hRu,hn⟩ := hpos.exists_inv_approx hSpec hδ
  let T : compact E := ⟨R*u,(M).mul_adjointable_mem_compact u ((M).rankOne_mem_compact x x)⟩
  refine ⟨T.val.val x,⟨T,rfl⟩,?_⟩
  have he : x - T.val.val x = (δ:𝕜) • u.val x := by
    change x - (R*u).val x = _
    rw [hRu]
    change x - (x - (δ:𝕜) • u.val x) = _
    abel
  have hRank : (M).adjointableRankOne (u.val x) (u.val x) = u*R*u := by
    apply Subtype.ext
    change (M).rankOne (u.val x) (u.val x) = (u.val*(M).rankOne x x)*u.val
    rw [(M).adjointable_mul_rankOne,(M).rankOne_mul_adjointable,hu.star_eq]
  have hSq : ‖x - T.val.val x‖^2 ≤ δ/4 := by
    rw [he,norm_smul,RCLike.norm_ofReal,abs_of_nonneg hδ.le,mul_pow,← norm_rankOne_self M,hRank]
    calc δ^2 * ‖u*R*u‖ ≤ δ^2 * (1/(4*δ)) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = δ/4 := by field_simp
  rw [dist_eq_norm]
  dsimp [δ] at hSq
  nlinarith [norm_nonneg (x - T.val.val x)]

end CompactAction

end Bost.Criterion.Universal
