module

public import Bost.LieQuotient.Gleason.Surj
public import Bost.LieQuotient.Gleason.Chart

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

theorem exists_chart {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (N : GleasonNorm G) : ∃ d, Nonempty (Chart G d) := by
  let _ := OneParam.addCommGroup N
  let _ := OneParam.module N
  have : IsTopologicalAddGroup (OneParam G) :=
    { continuous_add := OneParam.continuous_add' N
      continuous_neg := OneParam.continuous_neg' }
  have : ContinuousSMul ℝ (OneParam G) := ⟨OneParam.continuous_smul'⟩
  obtain ⟨r, hr, hK⟩ := OneParam.exists_isCompact_supN N
  have : LocallyCompactSpace (OneParam G) :=
    (hK r le_rfl).locallyCompactSpace_of_mem_nhds_of_addGroup (OneParam.supN_mem_nhds N hr)
  have : FiniteDimensional ℝ (OneParam G) := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨e⟩ : Nonempty (OneParam G ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (OneParam G)))) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  refine ⟨_, ⟨{ Φ := fun v => (e.symm v).toContinuousMap
                map_add := fun v s t => (e.symm v).map_add' s t
                existsUnique := ?_
                map_smul := ?_
                tendsto_add := ?_
                isEmbedding := ?_
                mem_nhds := ?_ }⟩⟩
  · intro γ hγ
    refine ⟨e ⟨γ, hγ⟩, by simp, fun w hw => ?_⟩
    have : e.symm w = ⟨γ, hγ⟩ := OneParam.toContinuousMap_injective hw
    rw [← this, ContinuousLinearEquiv.apply_symm_apply]
  · intro c v t
    show (e.symm (c • v)) t = (e.symm v) (c * t)
    rw [map_smul]
    rfl
  · intro v w
    show ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun n : ℕ => (e.symm v (t / n) * e.symm w (t / n)) ^ n) atTop
      (𝓝 (e.symm (v + w) t))
    rw [map_add]
    exact OneParam.tendsto_add N (e.symm v) (e.symm w)
  · exact OneParam.isEmbedding_toContinuousMap.comp e.symm.toHomeomorph.isEmbedding
  · intro U hU V hV
    have hV' : e ⁻¹' V ∈ 𝓝 (0 : OneParam G) := by
      apply e.continuous.continuousAt.preimage_mem_nhds
      rwa [map_zero]
    refine Filter.mem_of_superset (OneParam.image_mem_nhdsWithin N U hU hV') ?_
    rintro _ ⟨X, ⟨hXV, hXU⟩, rfl⟩
    refine ⟨e X, ⟨hXV, ?_⟩, ?_⟩
    · intro t
      show e.symm (e X) t ∈ U
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hXU t
    · show e.symm (e X) 1 = X 1
      rw [ContinuousLinearEquiv.symm_apply_apply]

end Bost.LieQuotient.Gleason
