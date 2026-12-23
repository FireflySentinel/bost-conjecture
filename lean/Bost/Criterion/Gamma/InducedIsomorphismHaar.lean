module

public import Bost.Criterion.Gamma.InducedIsomorphism
public import Bost.Criterion.Simplicial.InducedModel
public import Definitions.BottInst

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar Criterion.Gamma

universe u v

attribute [-instance] CompactSpace.sigmaCompact

theorem inducedTop_bijective_of_descent
    (hdesc : ∀ (U : Type v) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U] [MeasurableSpace U]
      [BorelSpace U] (μ : Measure U) [IsHaarMeasure μ] [InnerRegular μ]
      (T : Type (max u v)) [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
      [SecondCountableTopology T] [MulAction U T] [ContinuousSMul U T] [ProperSMul U T],
      IsEGModel U T → ∀ γ : GammaElement.{u,v} U, Nonempty (ProperDescent μ T γ.eta))
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν]
    (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    (γ : GammaElement.{u,v} G)
    (hres : letI : LocallyCompactSpace H := hH.locallyCompactSpace
      (KK.res (𝕜 := ℂ) H).map (γ.eta ≫ γ.dirac) = 𝟙 _)
    (hS : IsEGModel G S) (B : Obj.{max u v} ℂ H) :
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    Function.Bijective (inducedTop.{u,v} H ν B (S := S)) := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : ContinuousSMul H S :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haarMeasure (Classical.choice (PositiveCompacts.nonempty' (α := G)))
  let ν₀ : Measure H := haarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := ⟨haarMeasure_self⟩
  have hHS : IsEGModel H S :=
    isEGModel_of_compact_subgroup.{u,v} H (isCompact_iff_compactSpace.mpr hc) hS
  obtain ⟨α⟩ := hdesc G μ S hS γ
  obtain ⟨αH⟩ := hdesc H ν₀ S hHS (pointGamma.{u,v} H)
  rw [inducedTop_measure.{u,v} H ν ν₀ B]
  exact inducedTop_bijective_of_gamma.{u,v} H μ ν₀ γ hres α αH B

end Bost.Simplicial
