module

public import Bost.KK.Gluing.ApproximateUnit
public import Bost.KK.Uniqueness.LocalQuotient

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] (M : HilbertModule.{_,_,w} 𝕜 B)

def Vanishes {ι : Type*} (l : Filter ι) (x : ι → M.V) : Prop :=
  (∀ i, ‖x i‖ ≤ 1) ∧ ∀ y, Tendsto (fun i => M.inner y (x i)) l (𝓝 0)

theorem tendsto_of_compact {ι : Type*} {l : Filter ι} {x : ι → M.V} (hx : Vanishes M l x)
    {T : M.V →L[𝕜] M.V} (hT : T ∈ M.compactOperators) :
    Tendsto (fun i => T (x i)) l (𝓝 0) := by
  let R := Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2)
  have hr (S : M.V →L[𝕜] M.V) (hS : S ∈ R) : Tendsto (fun i => S (x i)) l (𝓝 0) := by
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨⟨y,z⟩,rfl⟩ := hS
      have h := ((M.right.flip y).continuous.tendsto _).comp (hx.2 z)
      rw [map_zero] at h
      exact h
    | zero => simpa using (tendsto_const_nhds (x := (0 : M.V)) (f := l))
    | add _ _ _ _ hu hv => simpa using hu.add hv
    | smul a _ _ hu => simpa using hu.const_smul a
  change T ∈ closure (R : Set (M.V →L[𝕜] M.V)) at hT
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨S,hS,hs⟩ := Metric.mem_closure_iff.mp hT (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hr S hS) (ε/2) (half_pos hε)] with i hi
  refine lt_of_le_of_lt (dist_triangle (T (x i)) (S (x i)) 0) ?_
  rw [dist_eq_norm, ← sub_apply]
  rw [dist_eq_norm] at hs
  exact (add_lt_add ((le_trans ((T-S).le_opNorm _)
    (mul_le_of_le_one_right (norm_nonneg _) (hx.1 i))).trans_lt hs) hi).trans_eq
    (add_halves ε)

variable [StarModule 𝕜 B]

omit [StarModule 𝕜 B] in
theorem inner_vanishes {ι : Type*} {l : Filter ι} (x : ι → M.V) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hk : ∀ K ∈ M.compactOperators, Tendsto (fun i => K (x i)) l (𝓝 0)) :
    Vanishes M l x := by
  refine ⟨hx,fun y => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have h := hk (M.rankOne y y) (M.rankOne_mem_compact y y)
  filter_upwards [Metric.tendsto_nhds.mp h (ε^2) (by positivity)] with i hi
  rw [dist_zero_right] at hi ⊢
  have he : ‖M.inner y (x i)‖^2 = ‖M.inner (x i) (M.rankOne y y (x i))‖ := by
    rw [M.rankOne_apply, M.inner_right, ← M.inner_star y (x i), CStarRing.norm_star_mul_self, pow_two]
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : 2 ≠ 0)).mp
  rw [he]
  exact ((M.inner_bound _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hx i))).trans_lt hi

variable [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local instance gluingRealAlgebra : NormedAlgebra ℝ M.adjointable :=
  NormedAlgebra.restrictScalars ℝ 𝕜 _

local instance gluingRealStar : StarModule ℝ M.adjointable where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


theorem compact_of_vanishes (T : M.adjointable)
    (h : ∀ {ι : Type w} (l : Filter ι) (x : ι → M.V), Vanishes M l x →
      Tendsto (fun i => T.val (x i)) l (𝓝 0)) : T.val ∈ M.compactOperators := by
  classical
  by_contra hT
  have hn : T ≠ 0 := by
    intro he
    exact hT (he.symm ▸ (show (0 : M.adjointable).val ∈ M.compactOperators from
      M.compactOperators.zero_mem))
  let : Nontrivial M.adjointable := ⟨T, 0, hn⟩
  let : Fact (∀ s : M.adjointable, ∀ c : ℝ, 0 < c →
      IsUnit (algebraMap ℝ M.adjointable c + star s*s)) :=
    ⟨RealCStar.adjointable_isUnit_add_star_mul M⟩
  let J := Uniqueness.compactIdealReal M
  obtain ⟨r,hr,hr',hs⟩ := J.exists_approximation
  have hsep : T.val ∉ closure (M.compactOperators : Set (M.V →L[𝕜] M.V)) := by
    rwa [M.isClosed_compactOperators.closure_eq]
  rw [Metric.mem_closure_iff] at hsep
  push Not at hsep
  obtain ⟨ε,hε,hbound⟩ := hsep
  have ht (i) : ε ≤ ‖T.val * (r i).val‖ := by
    have hmem : (1 - r i).val ∈ M.compactOperators := by
      have hh := hr i
      simp only [J,Uniqueness.compactIdealReal,TwoSidedIdeal.mem_mk'] at hh
      exact hh
    have he := hbound _ (M.adjointable_mul_mem_compact T hmem)
    rw [dist_eq_norm] at he
    change ε ≤ ‖T.val - T.val * (1 - (r i).val)‖ at he
    rwa [mul_sub, mul_one, sub_sub_cancel] at he
  have hx (i) : ∃ x : M.V, ‖x‖ = 1 ∧ ε/2 < ‖T.val ((r i).val x)‖ := by
    by_contra! hf
    exact (half_lt_self hε).not_ge (le_trans (ht i)
      (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le hf))
  choose x hx₁ hx₂ using hx
  let y := fun i => (r i).val (x i)
  have hy (i) : ‖y i‖ ≤ 1 := by
    have he := (r i).val.le_opNorm (x i)
    rw [hx₁, mul_one] at he
    exact he.trans (hr' i)
  have hk (K) (hK : K ∈ M.compactOperators) : Tendsto (fun i => K (y i)) atTop (𝓝 0) := by
    let k : M.adjointable := ⟨K, M.compactOperators_le_adjointable hK⟩
    have hkj : k ∈ J.ideal := by
      simp only [J,Uniqueness.compactIdealReal,TwoSidedIdeal.mem_mk']
      exact hK
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (hs k hkj))
    intro i
    have he := (k*r i).val.le_opNorm (x i)
    rw [hx₁, mul_one] at he
    exact he
  have hv := h atTop y (inner_vanishes M y hy hk)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)).exists
  rw [dist_zero_right] at hi
  exact (hx₂ i).not_ge hi.le

end Bost.KK.Gluing
