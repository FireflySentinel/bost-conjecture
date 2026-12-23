module

public import Bost.Criterion.Gamma.CornerEssential
public import Bost.Criterion.Gamma.DescentEssential

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ZeroAtInfty ENNReal

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

theorem cornerFirst_essential {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G Y] (θ : CentralAction D Y) (c : Cutoff μ Y)
    (w : Lp (essentialHilbert D) 2 μ) :
    adjoint (cutoffIsometry c (cornerCentral μ D θ))
        (cutoffIsometry c (cornerCentral μ D θ) (cornerFirst μ D w)) = cornerFirst μ D w := by
  let V := cutoffIsometry c (cornerCentral μ D θ)
  let A : Lp (essentialHilbert D) 2 μ →L[ℂ] cornerHilbert μ D :=
    (adjoint V).comp (V.comp (cornerFirst μ D))
  suffices h : ∀ z, A z = cornerFirst μ D z from h w
  refine Regular.lp_two_induction μ (fun z => A z = cornerFirst μ D z)
    (isClosed_eq A.continuous (cornerFirst μ D).continuous)
    (fun a b ha hb => (A.map_add a b).trans
      ((congrArg₂ (· + ·) ha hb).trans ((cornerFirst μ D).map_add a b).symm)) ?_
  intro s hs hμs a
  let e : essentialHilbert D →L[ℂ] Lp (essentialHilbert D) 2 μ :=
    Regular.indicatorCLM μ hs hμs
  have h₁ (f : C₀(Y,ℂ)) (d : D.alg.carrier) (η : essentialHilbert D) :
      A (e (essentialCoefficient D ((θ.hom f).fst d) η)) =
        cornerFirst μ D (e (essentialCoefficient D ((θ.hom f).fst d) η)) := by
    have h₂ : e (essentialCoefficient D ((θ.hom f).fst d) η) =
        columnValue μ D η (Regular.multiply μ D (θ.hom f) (Regular.indicatorCLM μ hs hμs d)) := by
      refine Lp.ext ?_
      filter_upwards [columnValue_ae μ D η
          (Regular.multiply μ D (θ.hom f) (Regular.indicatorCLM μ hs hμs d)),
        Regular.multiply_ae μ D (θ.hom f) (Regular.indicatorCLM μ hs hμs d),
        Regular.indicatorCLM_ae μ hs hμs d,
        Regular.indicatorCLM_ae μ hs hμs (essentialCoefficient D ((θ.hom f).fst d) η)]
        with t k₁ k₂ k₃ k₄
      refine k₄.trans (Eq.trans ?_ k₁.symm)
      rw [k₂, k₃]
      by_cases ht : t ∈ s
      · rw [indicator_of_mem ht, indicator_of_mem ht]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, map_zero, map_zero,
          zero_apply]
    have h₃ := cornerCentral_column μ D θ f (Regular.indicatorCLM μ hs hμs d) η
    refine (congrArg (fun z => A z) h₂).trans (Eq.trans ?_ (congrArg (cornerFirst μ D) h₂).symm)
    refine Eq.trans (congrArg (fun z => adjoint V (V z)) h₃.symm) (Eq.trans ?_ h₃)
    exact cutoff_adjoint_apply_central c (cornerCentral μ D θ) f _
  have h₄ (η : essentialHilbert D) :
      (A.comp e).comp ((ContinuousLinearMap.apply ℂ (essentialHilbert D) η).comp
          (essentialCLM D)) =
        ((cornerFirst μ D).comp e).comp ((ContinuousLinearMap.apply ℂ (essentialHilbert D) η).comp
          (essentialCLM D)) :=
    ContinuousLinearMap.ext_on θ.nondegenerate (by
      rintro _ ⟨f, d, rfl⟩
      exact h₁ f d η)
  have h₅ : A.comp e = (cornerFirst μ D).comp e :=
    ContinuousLinearMap.ext_on (essentialCoefficient_dense D) (by
      rintro _ ⟨d, η, rfl⟩
      exact DFunLike.congr_fun (h₄ η) d)
  exact DFunLike.congr_fun h₅ a

end Bost.Criterion.Gamma
