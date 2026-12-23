module

public import Bost.Almost.InducedOperatorAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped BoundedContinuousFunction
open Bost.Analytic

namespace Bost.Lafforgue.Dirac.InducedOperatorField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {K : Subgroup G} {B : Type*} [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ K B} [β.PreservesStar] {E : EquivariantHilbertModule β}


omit [LocallyCompactSpace G] [β.PreservesStar] in
omit [IsTopologicalGroup G] in
theorem toCLM_norm_le_of_forall (T : InducedOperatorField K E) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ g, ‖T.operator g‖ ≤ C) : ‖T.toCLM‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg x))).mpr
  intro g
  change ‖T.operator g (x.val g)‖ ≤ C*‖x‖
  exact ((T.operator g).le_opNorm _).trans
    (mul_le_mul (hT g) (inducedSection_norm_apply_le K E x g) (norm_nonneg _) hC)

omit [β.PreservesStar] in
theorem continuous_toCLM_of_vanishing {Z : Type*} [TopologicalSpace Z]
    (T : Z → InducedOperatorField K E) (hT : Continuous fun p : Z × G => (T p.1).operator p.2)
    (f : G → ℝ) (hf : VanishesModulo K f) (hB : ∀ z g, ‖(T z).operator g‖ ≤ f g) :
    Continuous fun z => (T z).toCLM := by
  rw [continuous_iff_continuousAt]
  intro z₀
  change Tendsto (fun z => (T z).toCLM) (𝓝 z₀) (𝓝 ((T z₀).toCLM))
  apply (Metric.tendsto_nhds (α := InducedSections K E →L[ℂ] InducedSections K E)).2
  intro ε hε
  obtain ⟨C,hC,hsmall⟩ := hf (ε/4) (by positivity)
  obtain ⟨D,hD,hCD⟩ := exists_isCompact_image_superset K hC
  have hc : Continuous fun p : Z × G => ‖(T p.1).operator p.2-(T z₀).operator p.2‖ :=
    (hT.sub (hT.comp (continuous_const.prodMk continuous_snd))).norm
  have he : ∀ᶠ z in 𝓝 z₀, ∀ g ∈ D, ‖(T z).operator g-(T z₀).operator g‖ < ε/2 := by
    apply hD.eventually_forall_of_forall_eventually
    intro g hg
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp only [sub_self,norm_zero]; positivity))
  filter_upwards [he] with z hz
  refine (dist_eq_norm ((T z).toCLM) ((T z₀).toCLM)).trans_lt ?_
  rw [← sub_toCLM]
  refine (toCLM_norm_le_of_forall ((T z).sub (T z₀)) (by positivity) (fun g => ?_)).trans_lt (half_lt_self hε)
  by_cases hg : (g:G ⧸ K) ∈ C
  · obtain ⟨y,hy,hyx⟩ := hCD hg
    obtain ⟨k,rfl⟩ : ∃ k : K, g = y*k := ⟨⟨y⁻¹*g,QuotientGroup.eq.1 hyx⟩,by simp⟩
    rw [inducedOperator_norm_invariant K E (((T z).sub (T z₀)).covariance) y k]
    exact (hz y hy).le
  · change ‖(T z).operator g-(T z₀).operator g‖ ≤ ε/2
    exact (norm_sub_le _ _).trans (by linarith [hB z g,hB z₀ g,hsmall g hg])

end Bost.Lafforgue.Dirac.InducedOperatorField
