module

public import Bost.Criterion.Gamma.ColumnPush

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D D' : Obj.{u} ℂ G) (f : EquivHom D D')

local instance denseTargetCStar : NonUnitalCStarAlgebra (reducedCarrier μ D') :=
  universalReducedHaarCStarAlgebra D'.alg.action μ
local instance denseSourceCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

def pushSpan : Submodule ℂ (Space μ D') :=
  (Submodule.span ℂ {v : Space μ D' | ∃ S b, right μ D' b (push μ D D' f S) = v}).topologicalClosure

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem isClosed_pushSpan : IsClosed (pushSpan μ D D' f : Set (Space μ D')) :=
  Submodule.isClosed_topologicalClosure _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem right_push_mem (S : Space μ D) (b : D'.alg.carrier) :
    right μ D' b (push μ D D' f S) ∈ pushSpan μ D D' f :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S, b, rfl⟩)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem columnIn_diagonal_mem (d : D.alg.carrier) (ζ : Lp D'.alg.carrier 2 μ) :
    columnIn μ D' (diagonal μ D' (f.toHom d) ζ) ∈ pushSpan μ D D' f := by
  refine Lp.induction (p := 2) (μ := μ) (E := D'.alg.carrier) (by norm_num)
    (motive := fun ζ => columnIn μ D' (diagonal μ D' (f.toHom d) ζ) ∈ pushSpan μ D D' f)
    ?_ ?_ ?_ ζ
  · intro c s hs hμs
    have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have horb : Continuous fun t : G => D.alg.action t⁻¹ d :=
      (D.continuous.continuous_orbit d).comp continuous_inv
    have hm : MemLp (s.indicator fun t => D.alg.action t⁻¹ d) 2 μ :=
      (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
        (MemLp.of_bound horb.aestronglyMeasurable ‖d‖ (Eventually.of_forall fun t =>
          (D.alg.action.norm_apply t⁻¹ d).le))
    let ξ := hm.toLp _
    have h : diagonal μ D' (f.toHom d) (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp _ 2 μ) =
        rightCoeff μ D' c (pushL2 μ D D' f ξ) := by
      rw [diagonal_apply]
      apply Lp.ext
      filter_upwards [diagonalValue_ae μ D' (f.toHom d)
          (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp _ 2 μ),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs.ne) (c := c),
        rightCoeff_ae μ D' c (pushL2 μ D D' f ξ), pushL2_ae μ D D' f ξ, hm.coeFn_toLp]
        with t h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₃, h₄, h₅, Lp.simpleFunc.coe_indicatorConst, h₂]
      by_cases ht : t ∈ s
      · rw [indicator_of_mem ht, indicator_of_mem ht, f.equivariant]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero, map_zero, zero_mul]
    rw [h, ← right_columnIn, ← push_columnIn]
    exact right_push_mem μ D D' f _ c
  · intro g g' hg hg' _ h₁ h₂
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  · exact (isClosed_pushSpan μ D D' f).preimage
      ((columnIn μ D').continuous.comp (diagonal μ D' (f.toHom d)).continuous)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem columnIn_ext_mem (T : Space μ D' →L[ℂ] Space μ D') {N : Submodule ℂ (Space μ D')}
    (hN : IsClosed (N : Set (Space μ D'))) (h : ∀ ζ, T (columnIn μ D' ζ) ∈ N) (S : Space μ D') :
    T S ∈ N :=
  isClosed_property (denseRange_columnIn μ D') (p := fun S => T S ∈ N)
    (hN.preimage T.continuous) h S

theorem leftOp_reducedPush_mem (x : reducedCarrier μ D) (S : Space μ D') :
    leftOp μ D' (reducedPush μ D D' f x) S ∈ pushSpan μ D D' f := by
  have : D.alg.action.PreservesStar := D.admissible.1
  have : D'.alg.action.PreservesStar := D'.admissible.1
  have : D.alg.action.StronglyContinuous := D.continuous
  have : D'.alg.action.StronglyContinuous := D'.continuous
  let : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  let : PartialOrder D'.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D'.alg.carrier := CStarAlgebra.spectralOrderedRing _
  have hρ : Continuous (reducedPush μ D D' f) :=
    AddMonoidHomClass.continuous_of_bound (reducedPush μ D D' f) 1 fun y => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le _ y
  have hcl := isClosed_pushSpan μ D D' f
  refine isClosed_property (denseRange_universalRegularHaarComparison D.alg.action μ)
    (p := fun x => leftOp μ D' (reducedPush μ D D' f x) S ∈ pushSpan μ D D' f)
    (hcl.preimage ((continuous_leftOp μ D' S).comp hρ)) (fun c => ?_) x
  refine columnIn_ext_mem (μ := μ) (D' := D')
    (leftOp μ D' (reducedPush μ D D' f (universalRegularHaarComparison D.alg.action μ c))) hcl
    (fun ζ => ?_) S
  let c' := HaarCrossedProduct.mapCoefficients (μ := μ) (α := D.alg.action) (β := D'.alg.action)
    f.toHom.toNonUnitalAlgHom (coeffMapCLM D D' f).continuous f.equivariant c
  have hc : reducedPush μ D D' f (universalRegularHaarComparison D.alg.action μ c) =
      universalRegularHaarComparison D'.alg.action μ c' :=
    universalReducedHaarMap_apply (α := D.alg.action) (β := D'.alg.action) μ f.toHom f.equivariant c
  have hi : Integrable (fun g => columnIn μ D' (diagonal μ D'
      ((show Lp D'.alg.carrier 1 μ from c') g) (shift μ D' g ζ))) μ :=
    integrable_columnIn_integrand μ D' (show Lp D'.alg.carrier 1 μ from c') ζ
  rw [hc, leftOp_comparison_columnIn]
  have : IsClosed (pushSpan μ D D' f : Set (Space μ D')) := hcl
  refine (Submodule.Quotient.mk_eq_zero (pushSpan μ D D' f)).mp ?_
  change (pushSpan μ D D' f).mkQL (∫ g, columnIn μ D' (diagonal μ D'
    ((show Lp D'.alg.carrier 1 μ from c') g) (shift μ D' g ζ)) ∂μ) = 0
  rw [← (pushSpan μ D D' f).mkQL.integral_comp_comm hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := D.alg.action)
    (β := D'.alg.action) f.toHom.toNonUnitalAlgHom (coeffMapCLM D D' f).continuous
    f.equivariant c] with g hg
  refine (Submodule.Quotient.mk_eq_zero (pushSpan μ D D' f)).mpr ?_
  rw [show (show Lp D'.alg.carrier 1 μ from c') g =
    f.toHom ((show Lp D.alg.carrier 1 μ from c) g) from hg]
  exact columnIn_diagonal_mem μ D D' f _ _

end Bost.Criterion.Gamma.Regular
