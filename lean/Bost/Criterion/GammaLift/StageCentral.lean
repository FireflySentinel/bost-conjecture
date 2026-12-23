module

public import Bost.Criterion.GammaLift.CentralAlgebra
public import Bost.Criterion.GammaLift.Push
public import Bost.Criterion.Haar.StageMap

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

theorem exists_one_on_compact {T : Type*} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    (K : Set T) (hK : IsCompact K) :
    ∃ h : C₀(T, ℂ), (∀ t ∈ K, h t = 1) ∧ HasCompactSupport h ∧
      ∀ t, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ h t = r := by
  obtain ⟨c, hc1, -, hc, hcb⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  have hs : HasCompactSupport fun t => (c t : ℂ) :=
    hc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  exact ⟨⟨⟨fun t => (c t : ℂ), Complex.continuous_ofReal.comp c.continuous⟩,
    hs.is_zero_at_infty⟩, fun t ht => by
      change (c t : ℂ) = 1
      rw [hc1 ht, Pi.one_apply, Complex.ofReal_one], hs,
    fun t => ⟨c t, (hcb t).1, (hcb t).2, rfl⟩⟩

section Space

variable {T : Type u} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MulAction G T] [ContinuousSMul G T] [ProperSMul G T]
  {W : CocompactSubspace G T} {L : CocompactSubspace G S} (f : StageMap W L)

def stagePull : C₀(L, ℂ) →⋆ₙₐ[ℂ] C₀(W, ℂ) := (StageMap.pull (G := G) (𝕜 := ℂ) f).toHom

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G T] in
theorem tendsto_pull_mul (k : C₀(W, ℂ)) :
    Tendsto (fun g => stagePull (G := G) f g * k) (unitFilter L) (𝓝 k) := by
  refine tendsto_of_dense (unitFilter L)
    (fun g => ContinuousLinearMap.mul ℂ C₀(W, ℂ) (stagePull (G := G) f g))
    ((unitFilter_norm L).mono fun g hg => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun k => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le (stagePull (G := G) f) g).trans hg)
        (norm_nonneg k)))
    {k : C₀(W, ℂ) | HasCompactSupport k} ?_ k ?_
  · intro k hk
    have : LocallyCompactSpace L := L.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
    obtain ⟨h, h1, -, -⟩ := exists_one_on_compact (f.map '' tsupport k)
      (hk.image f.map.continuous)
    have hh : stagePull (G := G) f h * k = k := by
      refine ZeroAtInftyContinuousMap.ext fun w => ?_
      change h (f.map w) * k w = k w
      by_cases hw : w ∈ tsupport k
      · rw [h1 _ (mem_image_of_mem _ hw), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have hlim : Tendsto (fun g => stagePull (G := G) f (g * h) * k)
        (unitFilter L) (𝓝 (stagePull (G := G) f h * k)) :=
      ((((AddMonoidHomClass.continuous_of_bound (stagePull (G := G) f) 1 fun x =>
        (NonUnitalStarAlgHom.norm_apply_le (stagePull (G := G) f) x).trans_eq (one_mul _).symm).tendsto h)).comp
        (unitFilter_tendsto L h)).mul_const k
    rw [hh] at hlim
    refine hlim.congr fun g => ?_
    change stagePull (G := G) f (g * h) * k =
      stagePull (G := G) f g * k
    rw [map_mul, mul_assoc, hh]
  · have : LocallyCompactSpace W := W.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
    refine closure_mono Submodule.subset_span ?_
    refine Metric.mem_closure_iff.mpr fun e he => ?_
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty k).eventually
      (Metric.ball_mem_nhds (0 : ℂ) (half_pos he))
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
    obtain ⟨c, hc1, hcs, hcr⟩ := exists_one_on_compact K hK
    refine ⟨c * k, hcs.mul_right, ?_⟩
    rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos he).le).mpr fun t => ?_)
      (half_lt_self he)
    change ‖k t - c t * k t‖ ≤ e / 2
    by_cases ht : t ∈ K
    · rw [hc1 t ht, one_mul, sub_self, norm_zero]
      exact (half_pos he).le
    · obtain ⟨r, hr0, hr1, hr⟩ := hcr t
      have h0 : dist (k t) 0 < e / 2 := hsub ht
      rw [dist_zero_right] at h0
      have h2 : k t - c t * k t = ((1 - r : ℝ) : ℂ) * k t := by
        rw [hr, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h0.le

def pullbackData : CentralData (spaceObj (G := G) ℂ W) L where
  op g k := stagePull (G := G) f g * show C₀(W, ℂ) from k
  mul_left g a b := (mul_assoc (stagePull (G := G) f g) (show C₀(W, ℂ) from a)
    (show C₀(W, ℂ) from b)).symm
  mul_right g a b := mul_left_comm (stagePull (G := G) f g) (show C₀(W, ℂ) from a)
    (show C₀(W, ℂ) from b)
  add_right g a b := mul_add (stagePull (G := G) f g) (show C₀(W, ℂ) from a)
    (show C₀(W, ℂ) from b)
  smul_right g r a := mul_smul_comm r (stagePull (G := G) f g)
    (show C₀(W, ℂ) from a)
  bound g a := (norm_mul_le (stagePull (G := G) f g)
    (show C₀(W, ℂ) from a)).trans (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le (stagePull (G := G) f) g) (norm_nonneg _))
  add_left g h a := by
    change stagePull (G := G) f (g + h) * (show C₀(W, ℂ) from a) = _
    rw [map_add]
    exact add_mul _ _ (show C₀(W, ℂ) from a)
  smul_left r g a := by
    change stagePull (G := G) f (r • g) * (show C₀(W, ℂ) from a) = _
    rw [map_smul]
    exact smul_mul_assoc r _ (show C₀(W, ℂ) from a)
  mul_fun g h a := by
    change stagePull (G := G) f (g * h) * (show C₀(W, ℂ) from a) = _
    rw [map_mul]
    exact mul_assoc _ _ (show C₀(W, ℂ) from a)
  star_op g a := by
    change star (stagePull (G := G) f g * (show C₀(W, ℂ) from a)) =
      stagePull (G := G) f (star g) * star (show C₀(W, ℂ) from a)
    rw [star_mul', map_star]
  equivariant γ g g' hg a := by
    have h : g' = (spaceObj (G := G) ℂ L).alg.action γ (show C₀(L, ℂ) from g) :=
      ZeroAtInftyContinuousMap.ext hg
    rw [h]
    change stagePull (G := G) f
        ((spaceObj (G := G) ℂ L).alg.action γ (show C₀(L, ℂ) from g)) *
          (show C₀(W, ℂ) from (spaceObj (G := G) ℂ W).alg.action γ a) =
      (spaceObj (G := G) ℂ W).alg.action γ
        (stagePull (G := G) f g * show C₀(W, ℂ) from a)
    have h2 : stagePull (G := G) f ((spaceObj (G := G) ℂ L).alg.action γ (show C₀(L, ℂ) from g)) =
        (spaceObj (G := G) ℂ W).alg.action γ (stagePull (G := G) f g) :=
      (StageMap.pull (G := G) (𝕜 := ℂ) f).equivariant γ g
    rw [h2]
    exact (map_mul ((spaceObj (G := G) ℂ W).alg.action γ) _ _).symm
  tendsto a := tendsto_pull_mul f (show C₀(W, ℂ) from a)

def pullbackCentral : CentralAction (spaceObj (G := G) ℂ W) L := (pullbackData f).toAction

end Space

end Bost.Criterion.GammaLift
