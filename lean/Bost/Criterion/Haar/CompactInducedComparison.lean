module

public import Bost.Criterion.Haar.CompactInducedData
public import Bost.Criterion.Haar.ComparisonK
public import Bost.Criterion.Haar.ComparisonLocus
public import Bost.Criterion.Haar.ReducedLift
public import Bost.Criterion.Universal.MeyerMoritaBase
public import Bost.KK.Induction
public import Bost.LocallyCompact.CompactInducedUniversalComparisonK

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup

open Set Topology MeasureTheory MeasureTheory.Measure CategoryTheory

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  {L : Subgroup G} (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L)

attribute [local instance] compactInducedUniversalCStar

private abbrev compactInducedObj : Obj.{max u v} ℂ G := by
  let : IsClosed (L : Set G) := hL.isClosed
  let l := (compactInducedEquiv L hL B.alg.action).toLinearIsometryEquiv
  let : TopologicalSpace.SeparableSpace (CompactInducedCoefficients B.alg.action) :=
    l.surjective.denseRange.separableSpace l.continuous
  exact {
    alg := GAlgebra.ofCStar _ (compactInducedCoefficientAction B.alg.action)
    admissible := GAlgebra.ofCStar_admissible _ _
    continuous := compactInducedCoefficientAction_stronglyContinuous B.alg.action }

private abbrev compactInducedObjHom :
    let := hL.isClosed
    EquivHom (B.ind L) (compactInducedObj hL B) := by
  let := hL.isClosed
  let l := compactInducedEquiv L hL B.alg.action
  exact {
    toHom := {
      toFun := l.toLinearIsometryEquiv
      map_zero' := map_zero l.toLinearIsometryEquiv
      map_add' := map_add l.toLinearIsometryEquiv
      map_smul' := map_smul l.toLinearIsometryEquiv
      map_mul' := l.map_mul
      map_star' := l.map_star }
    equivariant := compactInducedEquiv_equivariant L hL B.alg.action }

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem comparisonLocus_compactInduced :
    let := hL.isClosed
    comparisonLocus (reducedComparisonNat μ) (B.ind L) := by
  let := hL.isClosed
  let P := compactInducedObj hL B
  let f := compactInducedObjHom hL B
  have hf : Function.Bijective f.toHom := (compactInducedEquiv L hL B.alg.action).toLinearIsometryEquiv.bijective
  let : IsIso (ofHom f) := Universal.equivHom_map_isIso_of_bijective (F := KK.toKK) f hf
  have hp : comparisonLocus (reducedComparisonNat μ) P := by
    intro j
    apply (ConcreteCategory.isIso_iff_bijective ((reducedComparisonNat μ j).app P)).2
    apply (reducedComparisonStar_bijective_iff μ P j).2
    let : T2Space (G ⧸ L) := inferInstance
    let : LocallyCompactSpace (G ⧸ L) := inferInstance
    have h := universalRegularHaarComparisonK_compactInduced_bijective B.alg.action μ hL j
    exact h
  exact comparisonLocus_iso (reducedComparisonNat μ) (asIso (ofHom f)).symm hp

end Bost.Criterion.Haar
