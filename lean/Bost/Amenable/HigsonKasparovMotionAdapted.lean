module

public import Bost.Amenable.HigsonKasparovMotionData
public import Bost.Amenable.HigsonKasparovWeightContinuity

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]
  [CompleteSpace H] [Group G] [TopologicalSpace G] (A : AffineData H G)
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)
  (K : CompactExhaustion G)

theorem graphLinear_adapted (g : G) (u : H) :
    graphLinear (adapted_adaptedCompactWeight A hlinear hcocycle K) g u=
      A.linear g u+adaptedCommutator A hlinear hcocycle K g
        ((adaptedCompactWeight A hlinear hcocycle K).resolvent u) := by
  refine (adaptedCompactWeight A hlinear hcocycle K).injective ?_
  rw [resolvent_graphLinear]
  exact (adaptedCommutator_resolvent A hlinear hcocycle K g u).symm

theorem continuous_graphLinear_adapted [IsTopologicalGroup G] [LocallyCompactSpace G] :
    Continuous fun p : G × H =>
      graphLinear (adapted_adaptedCompactWeight A hlinear hcocycle K) p.1 p.2 := by
  let h := adaptedCompactWeight A hlinear hcocycle K
  let C := adaptedCommutator A hlinear hcocycle K
  have h₁ : Continuous fun p : G × H => C p.1 (h.resolvent p.2) := by
    refine continuous_iff_continuousAt.mpr fun p₀ => ?_
    obtain ⟨L,hL,hLg⟩ := exists_compact_mem_nhds p₀.1
    obtain ⟨M,-,hM⟩ := norm_adaptedCommutator_on_compact A hlinear hcocycle K hL
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h₂ : Tendsto (fun p : G × H => M*‖h.resolvent p.2-h.resolvent p₀.2‖+
        ‖C p.1 (h.resolvent p₀.2)-C p₀.1 (h.resolvent p₀.2)‖) (𝓝 p₀) (𝓝 0) := by
      have h₃ : Continuous fun p : G × H => M*‖h.resolvent p.2-h.resolvent p₀.2‖+
          ‖C p.1 (h.resolvent p₀.2)-C p₀.1 (h.resolvent p₀.2)‖ :=
        (continuous_const.mul ((h.resolvent.continuous.comp continuous_snd).sub
          continuous_const).norm).add
          (((continuous_adaptedCommutator A hlinear hcocycle K (h.resolvent p₀.2)).comp
            continuous_fst).sub continuous_const).norm
      have h₄ := h₃.tendsto p₀
      rw [sub_self,sub_self,norm_zero,mul_zero,add_zero] at h₄
      exact h₄
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₂
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hLg] with p hp
    refine (norm_sub_le_norm_sub_add_norm_sub _ (C p.1 (h.resolvent p₀.2)) _).trans
      (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact (C p.1).le_of_opNorm_le (hM p.1 hp) _
  exact ((continuous_linearMotion A hlinear).add h₁).congr fun p =>
    (graphLinear_adapted A hlinear hcocycle K p.1 p.2).symm

theorem graphCocycle_adapted (g : G) :
    graphCocycle (adapted_adaptedCompactWeight A hlinear hcocycle K) g=
      ∑' j,finiteTail H (adaptedN A hlinear hcocycle K j) (A.cocycle g) := by
  refine (adaptedCompactWeight A hlinear hcocycle K).injective ?_
  have hs : Summable fun j => finiteTail H (adaptedN A hlinear hcocycle K j) (A.cocycle g) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_adaptedCocycleTail A hlinear hcocycle K g).of_norm
  rw [resolvent_graphCocycle,← adaptedWeight_from_tail_sum H (adaptedN A hlinear hcocycle K)
    (adaptedExhaustion_strictMono A hlinear hcocycle K).monotone rfl
    (adaptedHt A hlinear hcocycle K) (A.cocycle g) hs]
  exact (adaptedResolvent_weight H (adaptedN A hlinear hcocycle K)
    (adaptedHt A hlinear hcocycle K)
    ⟨A.cocycle g,adaptedWeight_cocycle_domain A hlinear hcocycle K g⟩).symm

theorem continuousOn_cocycleTail_sum (hcocycle : Continuous A.cocycle) (J : ℕ) :
    ContinuousOn (fun g => ∑' j,finiteTail H (adaptedN A hlinear hcocycle K j) (A.cocycle g))
      (K J) := by
  obtain ⟨M,hM⟩ := (K.isCompact J).exists_bound_of_continuousOn hcocycle.continuousOn
  let b (j : ℕ) : ℝ := if J+1 ≤ j then adaptiveTolerance (j-1) else M
  have hb : Summable b := by
    rw [← summable_nat_add_iff (J+1)]
    have he (i : ℕ) : b (i+(J+1))=adaptiveTolerance (i+J) := by
      simp only [b,ite_eq_left (by omega : J+1 ≤ i+(J+1)),show i+(J+1)-1=i+J from by omega]
    simp only [he]
    exact (summable_nat_add_iff J).mpr summable_adaptiveTolerance
  refine continuousOn_tsum (fun j =>
    ((finiteTail H (adaptedN A hlinear hcocycle K j)).continuous.comp hcocycle).continuousOn)
    hb fun j g hg => ?_
  simp only [b]
  split_ifs with hj
  · have h := (adaptedExhaustion_succ A hlinear hcocycle K (j-1)).2.1 g
      (K.subset (show J ≤ j-1 by omega) hg)
    rwa [show j-1+1=j by omega] at h
  · exact ((finiteTail H _).le_opNorm _).trans
      ((mul_le_mul (finiteTail_norm_le H _) (hM g hg) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))

theorem continuous_graphCocycle_adapted [LocallyCompactSpace G] :
    Continuous (graphCocycle (adapted_adaptedCompactWeight A hlinear hcocycle K)) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨J,hJ⟩ := K.exists_mem_nhds g
  exact ((continuousOn_cocycleTail_sum A hlinear K hcocycle J).continuousAt hJ).congr
    (Eventually.of_forall fun k => (graphCocycle_adapted A hlinear hcocycle K k).symm)

end Bost.Amenable.HigsonKasparov
