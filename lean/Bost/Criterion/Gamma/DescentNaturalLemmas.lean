module

public import Bost.Criterion.Gamma.DescentEssential
public import Bost.Criterion.Gamma.DescentMap
public import Bost.Criterion.Gamma.ProperCompact

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap Set
open scoped ENNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {D D' : Obj.{max u v} ℂ G} (f : EquivHom D D')
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y) (θ' : CentralAction D' Y)

local instance descentNaturalSourceCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local instance descentNaturalTargetCStar : NonUnitalCStarAlgebra (reducedCarrier μ D') :=
  universalReducedHaarCStarAlgebra D'.alg.action μ

local instance descentNaturalOrder (E : Obj.{max u v} ℂ G) : PartialOrder E.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance descentNaturalStarOrder (E : Obj.{max u v} ℂ G) : StarOrderedRing E.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

theorem leftOp_right (w : reducedCarrier μ D') (b : D'.alg.carrier) (y : Space μ D') :
    leftOp μ D' w (right μ D' b y) = right μ D' b (leftOp μ D' w y) :=
  val_injective μ D' rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_right (m : 𝓜(ℂ, D'.alg.carrier)) (b : D'.alg.carrier) (y : Space μ D') :
    multiplyOp μ D' m (right μ D' b y) = right μ D' b (multiplyOp μ D' m y) := by
  refine columnIn_ext μ D' (f := fun z => multiplyOp μ D' m (right μ D' b z))
    (g := fun z => right μ D' b (multiplyOp μ D' m z))
    ((multiplyOp μ D' m).continuous.comp (right μ D' b).continuous)
    ((right μ D' b).continuous.comp (multiplyOp μ D' m).continuous) (fun ζ => ?_) y
  rw [columnIn_right, multiplyOp_columnIn, multiplyOp_columnIn, columnIn_right]
  refine congrArg (columnIn μ D') (Lp.ext ?_)
  filter_upwards [multiply_ae μ D' m (rightCoeff μ D' b ζ), rightCoeff_ae μ D' b ζ,
    rightCoeff_ae μ D' b (multiply μ D' m ζ), multiply_ae μ D' m ζ] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, multiplier_fst_mul]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem columnIn_diagonal_mem (N : Submodule ℂ (Space μ D'))
    (hN : IsClosed (N : Set (Space μ D')))
    (h : ∀ (x : Space μ D) (b : D'.alg.carrier), right μ D' b (mapSpace μ f x) ∈ N)
    (a : D.alg.carrier) (ξ : Lp D'.alg.carrier 2 μ) :
    columnIn μ D' (diagonal μ D' (f.toHom a) ξ) ∈ N := by
  refine lp_two_induction μ (fun ξ => columnIn μ D' (diagonal μ D' (f.toHom a) ξ) ∈ N)
    (hN.preimage ((columnIn μ D').continuous.comp (diagonal μ D' (f.toHom a)).continuous))
    (fun ξ η hξ hη => ?_) (fun s hs hμs b => ?_) ξ
  · rw [map_add, map_add]
    exact N.add_mem hξ hη
  have hα : Continuous fun t : G => D.alg.action t⁻¹ a :=
    (IsometricAction.StronglyContinuous.continuous_orbit a :
      Continuous fun g : G => D.alg.action g a).comp continuous_inv
  have hm : MemLp (s.indicator fun t => D.alg.action t⁻¹ a) 2 μ := by
    refine (memLp_indicator_const 2 hs.nullMeasurableSet a (Or.inr hμs)).of_le
      (hα.aestronglyMeasurable.indicator hs) (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ s
    · rw [indicator_of_mem ht, indicator_of_mem ht, D.alg.action.norm_apply]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht]
  let x : Lp D.alg.carrier 2 μ := hm.toLp _
  have hx : diagonal μ D' (f.toHom a) (indicatorCLM μ hs hμs b) =
      rightCoeff μ D' b (mapValue μ f x) := by
    refine Lp.ext ?_
    filter_upwards [diagonalValue_ae μ D' (f.toHom a) (indicatorCLM μ hs hμs b),
      indicatorCLM_ae μ hs hμs b, rightCoeff_ae μ D' b (mapValue μ f x), mapValue_ae μ f x,
      hm.coeFn_toLp] with t h₁ h₂ h₃ h₄ h₅
    rw [diagonal_apply, h₁, h₂, h₃, h₄, show x t = _ from h₅]
    by_cases ht : t ∈ s
    · rw [indicator_of_mem ht, indicator_of_mem ht, f.equivariant]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero, map_zero, zero_mul]
  rw [hx, ← columnIn_right, ← mapSpace_columnIn]
  exact h _ _

end Bost.Criterion.Gamma.Regular
