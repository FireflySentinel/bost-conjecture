module

public import Bost.LocallyCompact.HaarCompactDensity

@[expose] public section

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.LocallyCompact

variable {𝕜 X V W : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (μ : Measure X) (L : V →L[𝕜] W)

private theorem compL1_indicatorConst {S : Set X} (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (x : V) :
    L.compLpL 1 μ (indicatorConstLp 1 hS hfin x) = indicatorConstLp 1 hS hfin (L x) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (indicatorConstLp 1 hS hfin x),
    indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hfin) (c := x),
    indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hfin) (c := L x)] with g hg hx hy
  rw [hg]
  rw [hx, hy]
  by_cases h : g ∈ S <;> simp [h]

theorem denseRange_compL1 (hL : DenseRange L) : DenseRange (L.compLpL 1 μ) := by
  let F := L.compLpL 1 μ
  let R := F.toLinearMap.range
  have hDense : Dense (Submodule.span 𝕜 (range L) : Set W) := hL.mono Submodule.subset_span
  intro f
  change f ∈ R.topologicalClosure
  refine map_L1_denseSpan_mem (range L) hDense R.topologicalClosure
    R.isClosed_topologicalClosure (ContinuousLinearMap.id 𝕜 (Lp W 1 μ)) ?_ f
  rintro _ ⟨x, rfl⟩ S hS hfin
  apply R.le_topologicalClosure
  exact ⟨indicatorConstLp 1 hS hfin x, compL1_indicatorConst μ L hS hfin x⟩

end Bost.LocallyCompact
