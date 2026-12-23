module

public import Bost.LocallyCompact.HaarKasparovCompactCommutator

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : ContinuousKasparovCycle α β) [c.E.StronglyContinuous]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "E" => c.E


def haarLeftProductKernel (f : G → A) (x : G → (E).hilbert.V) (z : G × G) : (E).hilbert.V :=
  c.representation (f z.1) ((E).act z.1 (x z.2))

def haarLeftKernel (f : G → A) (x : G → (E).hilbert.V) (z : G × G) : (E).hilbert.V :=
  c.haarLeftProductKernel f x (z.1, z.1⁻¹*z.2)

omit [PartialOrder B] [StarOrderedRing B] [α.PreservesStar] [α.StronglyContinuous]
    [β.PreservesStar] [β.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V]
    [IsScalarTower ℝ ℂ c.E.hilbert.V] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
private theorem integrable_haarLeftProductKernel {f : G → A} {x : G → (E).hilbert.V}
    (hf : Integrable f μ) (hx : Integrable x μ) : Integrable (c.haarLeftProductKernel f x) (μ.prod μ) := by
  have hf₁ := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (μ := μ.prod μ) quasiMeasurePreserving_fst
  have hx₂ := hx.aestronglyMeasurable.comp_quasiMeasurePreserving
    (μ := μ.prod μ) quasiMeasurePreserving_snd
  have hu := (E).continuous_act.comp_aestronglyMeasurable (measurable_fst.aestronglyMeasurable.prodMk hx₂)
  have hrep : Continuous c.representation := AddMonoidHomClass.continuous_of_bound c.representation 1
    (fun a => (c.representation_bound a).trans_eq (one_mul _).symm)
  have hc : Continuous fun z : A × (E).hilbert.V => c.representation z.1 z.2 :=
    (hrep.comp continuous_fst).clm_apply continuous_snd
  refine (hf.norm.mul_prod hx.norm).mono' (hc.comp_aestronglyMeasurable (hf₁.prodMk hu)) (ae_of_all _ ?_)
  intro z
  exact ((c.representation (f z.1)).le_opNorm ((E).act z.1 (x z.2))).trans
    (by rw [((E).act z.1).norm_map]; exact mul_le_mul_of_nonneg_right (c.representation_bound _) (norm_nonneg _))

omit [PartialOrder B] [StarOrderedRing B] [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] [μ.InnerRegular] in
theorem integrable_haarLeftKernel {f : G → A} {x : G → (E).hilbert.V}
    (hf : Integrable f μ) (hx : Integrable x μ) : Integrable (c.haarLeftKernel f x) (μ.prod μ) :=
  (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable (c.integrable_haarLeftProductKernel μ hf hx)

def haarL1Left (f : HaarCrossedProduct α μ) (x : Lp (E).hilbert.V 1 μ) : Lp (E).hilbert.V 1 μ :=
  let F (h : G) := ∫ g, c.haarLeftKernel f x (g,h) ∂μ
  (memLp_one_iff_integrable.mpr
    ((c.integrable_haarLeftKernel μ f.integrable (L1.integrable_coeFn x)).integral_prod_right)).toLp F

theorem haarL1Left_ae (f : HaarCrossedProduct α μ) (x : Lp (E).hilbert.V 1 μ) :
    (c.haarL1Left μ f x : G → (E).hilbert.V) =ᵐ[μ] fun h => ∫ g, c.haarLeftKernel f x (g,h) ∂μ :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
    ((c.integrable_haarLeftKernel μ f.integrable (L1.integrable_coeFn x)).integral_prod_right))

end Bost.Analytic.ContinuousKasparovCycle
