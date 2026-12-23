module

public import Bost.LocallyCompact.HaarCrossedProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

noncomputable section
open Filter MeasureTheory Set Topology

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  {α : IsometricAction 𝕜 G A} {μ : Measure G}

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem dense_compactlySupportedHaar : Dense {b : HaarCrossedProduct α μ |
    ∃ (f : G → A) (hf : Integrable f μ), HasCompactSupport f ∧ b = HaarCrossedProduct.ofIntegrable f hf} := by
  intro a
  let K := compactCovering G
  have hK (n : ℕ) : IsCompact (K n) := isCompact_compactCovering G n
  let f (n : ℕ) := (K n).indicator (a : G → A)
  have hf (n : ℕ) : Integrable (f n) μ := a.integrable.integrableOn.integrable_indicator (hK n).measurableSet
  have hfc (n : ℕ) : HasCompactSupport (f n) :=
    (hK n).of_isClosed_subset isClosed_closure <| (hK n).isClosed.closure_subset_iff.mpr <|
      fun g hg => by
        by_contra hgK
        exact hg (indicator_of_notMem hgK _)
  let v (n : ℕ) := HaarCrossedProduct.ofIntegrable (α := α) (f n) (hf n)
  have hv (n : ℕ) : v n ∈ {b : HaarCrossedProduct α μ |
      ∃ (f : G → A) (hf : Integrable f μ), HasCompactSupport f ∧ b = HaarCrossedProduct.ofIntegrable f hf} :=
    ⟨f n, hf n, hfc n, rfl⟩
  have hlim : Tendsto (fun n => ∫ g, ‖f n g - a g‖ ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun n g => ‖f n g - a g‖) (f := fun _ => 0) (fun g => ‖a g‖)
      (Eventually.of_forall fun n => ((hf n).aestronglyMeasurable.sub a.integrable.aestronglyMeasurable).norm)
      (Eventually.of_forall fun n => ae_of_all _ fun g => by
        by_cases hg : g ∈ K n <;> simp [f, hg]) a.integrable.norm
      (ae_of_all _ fun g => by
        obtain ⟨N, hN⟩ := exists_mem_compactCovering g
        have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        refine hzero.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hg : g ∈ K n := compactCovering_subset G hn hN
        change 0 = ‖(K n).indicator (a : G → A) g - a g‖
        rw [indicator_of_mem hg, sub_self, norm_zero])
    simpa only [integral_zero] using h
  have heq (n : ℕ) : dist (v n) a = ∫ g, ‖f n g - a g‖ ∂μ := by
    rw [dist_eq_norm, HaarCrossedProduct.norm_eq]
    apply integral_congr_ae
    have hz : (v n - a : HaarCrossedProduct α μ) =ᵐ[μ] (v n : G → A) - a :=
      Lp.coeFn_sub (show Lp A 1 μ from v n) (show Lp A 1 μ from a)
    filter_upwards [hz, HaarCrossedProduct.coe_ofIntegrable (α := α) (f n) (hf n)] with g hzg hfg
    rw [hzg, Pi.sub_apply, hfg]
  have hvlim : Tendsto v atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr (by simp only [heq]; exact hlim)
  exact mem_closure_of_tendsto hvlim (Eventually.of_forall hv)

end Bost.LocallyCompact
