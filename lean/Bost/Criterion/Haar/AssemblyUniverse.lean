module

public import Bost.Criterion.Haar.AssemblyUniverseCutoff
public import Bost.Criterion.Haar.AssemblyUniverseBostAt
public import Bost.Almost.UniverseGroup

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.TopK.map Bost.Analytic.scalarQuotient
  Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.Analytic.RelativeK
  Bost.TopK.K
open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem egModelExists_transport [LocallyCompactSpace G] [LocallyCompactSpace H]
    (e : G ≃ₜ* H) (h : EGModelExists.{u} H) : EGModelExists.{u} G := by
  obtain ⟨X, _, _, hcs, hps, ht, hlc, hsc, hX⟩ := h
  let : MulAction G X := MulAction.compHom X e.toMulEquiv.toMonoidHom
  have hs (g : G) (x : X) : g • x = e g • x := rfl
  have hc : Continuous (fun p : G × X => (e p.1, p.2)) :=
    ((show Continuous e from e.continuous).comp continuous_fst).prodMk continuous_snd
  have : ContinuousSMul G X :=
    ⟨(continuous_smul : Continuous (fun q : H × X => q.1 • q.2)).comp hc⟩
  have : ProperSMul G X :=
    ⟨(ProperSMul.isProperMap_smul_pair (G := H) (X := X)).comp
      (e.toHomeomorph.prodCongr (Homeomorph.refl X)).isProperMap⟩
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, ht, hlc, hsc,
    isEGModel_transport e hs hX⟩

private theorem bostAt_transport (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν] (e : H ≃ₜ* G)
    (he : MeasurePreserving e ν μ) (h : BostAt.{u,0} 𝕜 ν) : BostAt.{u,v} 𝕜 μ :=
  bost_at_of_separable.{u,v} 𝕜 μ
    (separableAssemblyAt_of_continuousMulEquiv μ ν e he (separableAssemblyAt_of_bostAt.{u,0} ν h))

theorem bostTheorem_of_typeZero {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (h : BostTheorem.{u,0} 𝕜) : BostTheorem.{u,v} 𝕜 := by
  intro G _ _ _ _ _ _ _ _
  let : Small.{0} G := Universal.small_secondCountable G
  let e : Almost.smallGroup G ≃ₜ* G :=
    { __ := Shrink.mulEquiv (α := G)
      __ := (Shrink.homeomorph G).symm }
  refine ⟨egModelExists_transport e.symm (h (Almost.smallGroup G)).1, fun μ _ => ?_⟩
  let ν : Measure (Almost.smallGroup G) := Measure.map e.symm μ
  have : IsHaarMeasure ν := e.symm.isHaarMeasure_map μ
  have he : MeasurePreserving e ν μ :=
    ⟨e.continuous.measurable, MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv⟩
  exact bostAt_transport.{u,v} 𝕜 μ ν e he ((h (Almost.smallGroup G)).2 ν)

end Bost.Criterion.Haar
