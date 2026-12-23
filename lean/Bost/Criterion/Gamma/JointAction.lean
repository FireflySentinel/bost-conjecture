module

public import Bost.Criterion.Gamma.Equivariant

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty Pointwise

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem continuous_action_uncurry : Continuous fun z : G × B => D.alg.action z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun y : G × B => ‖y.2 - z.2‖ +
      ‖D.alg.action y.1 z.2 - D.alg.action z.1 z.2‖) (𝓝 z) (𝓝 0) := by
    have h₂ : Continuous fun y : G × B => ‖y.2 - z.2‖ +
        ‖D.alg.action y.1 z.2 - D.alg.action z.1 z.2‖ :=
      (continuous_snd.sub continuous_const).norm.add
        (((IsometricAction.StronglyContinuous.continuous_orbit z.2 :
          Continuous fun g : G => D.alg.action g z.2).comp continuous_fst).sub continuous_const).norm
    have h := h₂.tendsto z
    simpa only [sub_self, norm_zero, add_zero] using h
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h₁
  rw [dist_eq_norm]
  have h : D.alg.action y.1 y.2 - D.alg.action z.1 z.2 =
      D.alg.action y.1 (y.2 - z.2) + (D.alg.action y.1 z.2 - D.alg.action z.1 z.2) := by
    have hs : D.alg.action y.1 (y.2 - z.2) = D.alg.action y.1 y.2 - D.alg.action y.1 z.2 :=
      map_sub (D.alg.action.toMonoidHom y.1) y.2 z.2
    rw [hs]
    abel
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [D.alg.action.norm_apply])

omit [μ.InnerRegular] [SFinite μ] in
include μ in
theorem continuous_modularScale : Continuous (modularScale : G → ℝ) := by
  have h : Continuous fun k : G => ((modularCharacter k : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (continuous_modularCharacter μ)
  exact (Real.continuous_sqrt.comp h).inv₀ fun k =>
    (Real.sqrt_pos.mpr (modularCharacter_real_pos k)).ne'

end Bost.Criterion.Gamma.Regular
