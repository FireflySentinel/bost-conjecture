module

public import Bost.Amenable.Asymptotic.ContinuousFunctions
public import Bost.Amenable.Asymptotic.Mollification
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction MeasureTheory MeasureTheory.Measure

namespace Bost.Asymptotic

variable {G C M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [NonUnitalCStarAlgebra C] [CStarAlgebra M]
  (γ : IsometricAction ℂ G C) [γ.StronglyContinuous] (γM : IsometricAction ℂ G M)
  [γM.PreservesStar] (ι : C →⋆ₙₐ[ℂ] M) (hι : Function.Injective ι)
  (hγ : ∀ g c, γM g (ι c) = ι (γ g c))

local notation "T" => Set.Ici (1 : ℝ)

include hι hγ in
theorem exists_mollified_representative (Fa : T →ᵇ C)
    (horbit : ∀ ε > (0 : ℝ), ∀ᶠ g in 𝓝 (1 : G), ∀ᶠ t in atTop, ‖γ g (Fa t) - Fa t‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : contFns γM, (∀ t, W.val t ∈ range ι) ∧
      ∀ᶠ t in atTop, ‖W.val t - ι (Fa t)‖ ≤ ε := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hιn (c : C) : ‖ι c‖ = ‖c‖ := NonUnitalStarAlgHom.norm_map ι hι c
  have hιi : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hιn
  let μ : Measure G := Measure.haar
  obtain ⟨h, hhc, hhs, hh0, hhU, hh1⟩ :=
    exists_mollifier μ (horbit (ε / 2) (by positivity))
  obtain ⟨L, hL⟩ := exists_mollifyCLM γ μ h hhc hhs
  let Y : T →ᵇ C := Fa.comp L L.lipschitzWith
  let W : T →ᵇ M := Y.comp ι hιi.lipschitzWith
  have hW : Continuous fun g : G => translateFun γM g W := by
    refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have hm : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀
    filter_upwards [hm.eventually (tendsto_translate_mollify γ μ h hhc hhs (M := ‖Fa‖)
      (half_pos hδ))] with g hg
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_)
      (half_lt_self hδ)
    change ‖γM g (ι (L (Fa t))) - γM g₀ (ι (L (Fa t)))‖ ≤ δ / 2
    rw [hL]
    have h1 : γM g (ι (mollify γ μ h (Fa t))) =
        γM g₀ (γM (g₀⁻¹ * g) (ι (mollify γ μ h (Fa t)))) := by
      have h := DFunLike.congr_fun (map_mul γM.toMonoidHom g₀ (g₀⁻¹ * g))
        (ι (mollify γ μ h (Fa t)))
      rwa [mul_inv_cancel_left] at h
    rw [h1, ← map_sub, γM.norm_toMonoidHom, hγ, ← map_sub, hιn]
    exact (hg _ (Fa.norm_coe_le_norm t)).le
  refine ⟨⟨W, hW⟩, fun t => ⟨_, rfl⟩, ?_⟩
  have hs := tendsto_mollify_sub γ μ (l := atTop) h hhc hhs hh0 hh1 (fun t => Fa t)
    (M := ‖Fa‖) (fun t => Fa.norm_coe_le_norm t) (show 0 < ε / 2 by positivity)
    (fun g hg => hhU hg)
  filter_upwards [hs] with t ht
  change ‖ι (L (Fa t)) - ι (Fa t)‖ ≤ ε
  rw [hL]
  rw [← map_sub, hιn]
  linarith

end Bost.Asymptotic
