module

public import Bost.Almost.UniverseGroup
public import Bost.Paper.Criterion
public import Bost.Criterion.Haar.AssemblyGroupTransport
public import Bost.Analytic.NonUnitalComparison

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open Bost.Analytic Bost.LocallyCompact Bost.TopK Bost.Criterion.Haar
open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.Paper

open Bost.Almost Bost.Criterion.Universal

universe v

theorem almost_of_smallGroup (h : Almost.{0,0}) : Almost.{0,v} := by
  intro G _ _ _ _ _ _ _ _ μ hμ _ N hN
  let : Small.{0} G := small_secondCountable G
  let e : smallGroup G ≃ₜ* G :=
    { __ := Shrink.mulEquiv (α := G)
      __ := (Shrink.homeomorph G).symm }
  let μ₀ : Measure (smallGroup G) := Measure.map e.symm μ
  let : IsHaarMeasure μ₀ := e.symm.isHaarMeasure_map μ
  have he : MeasurePreserving e μ₀ μ :=
    ⟨e.continuous.measurable, MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv⟩
  let N₀ := smallGroupObject G N
  have hN₀ : WeaklyContractible N₀ := (weaklyContractible_iff N₀).mpr
    (weaklyContractible_smallGroup G N ((weaklyContractible_iff N).mp hN))
  intro j
  have : (N.alg.action.pullbackGroup e.toMonoidHom).StronglyContinuous :=
    IsometricAction.StronglyContinuous.pullbackGroup inferInstance e.toMonoidHom e.continuous
  let f := groupTransportAlgHom N.alg.action e he
  have hf := (groupTransportValue_isometry N.alg.action e he).isEmbedding
  have hsurj := (groupTransportAlgHom_bijective N.alg.action e he).surjective
  have hc := groupTransportAlgHom_continuous N.alg.action e he
  have hi := (nonUnitalKComparisonMap_bijective f hf hsurj hc j).injective
  have hs : Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct N₀.alg.action μ₀) j) :=
    h μ₀ N₀ hN₀ j
  exact @Function.Injective.subsingleton _ _ _ hi hs

end Bost.Paper
