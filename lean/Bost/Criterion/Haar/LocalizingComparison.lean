module

public import Bost.Criterion.Haar.CompactInducedComparison
public import Bost.Criterion.Haar.CompactInducedObjects
public import Bost.Criterion.Haar.ComparisonDegrees
public import Bost.Criterion.Haar.ComparisonK
public import Bost.Criterion.Haar.ComparisonLocus
public import Bost.Criterion.Haar.Coproduct
public import Bost.Criterion.Haar.ReducedCone
public import Bost.Criterion.Haar.ReducedCoproduct
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

open Set CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]

local instance comparisonPretriangulated :
    Pretriangulated (Stable.Stab (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)) :=
  (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated

def compactInducedComplexLocalizing :
    ObjectProperty (Stable.Stab (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)) :=
  localizingClosure compactInducedComplex.{u,v}

private theorem forall_succ_iff {P Q : ℤ → Prop} (hPQ : ∀ j, P j ↔ Q (j + 1)) :
    (∀ j, P j) ↔ ∀ j, Q j := by
  constructor
  · intro h j
    simpa only [sub_add_cancel] using (hPQ (j - 1)).mp (h (j - 1))
  · intro h j
    exact (hPQ j).mpr (h (j + 1))

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

theorem comparisonLocus_iff (X : Obj.{max u v} ℂ G) :
    comparisonLocus (reducedComparisonNat μ) X ↔
      ∀ j, Function.Bijective (universalRegularHaarComparisonK X.alg.action μ j) := by
  apply forall_congr'
  intro j
  exact (ConcreteCategory.isIso_iff_bijective ((reducedComparisonNat μ j).app X)).trans
    (reducedComparisonStar_bijective_iff μ X j)

theorem comparisonLocus_susp (X : Obj.{max u v} ℂ G) :
    comparisonLocus (reducedComparisonNat μ) X.susp ↔ comparisonLocus (reducedComparisonNat μ) X := by
  have hLeft := comparisonLocus_iff.{u,v} μ X.susp
  have hRight := comparisonLocus_iff.{u,v} μ X
  have hShift := forall_succ_iff
    (P := fun j => Function.Bijective (universalRegularHaarComparisonK X.susp.alg.action μ j))
    (Q := fun j => Function.Bijective (universalRegularHaarComparisonK X.alg.action μ j))
    (reducedComparison_bijective_susp_iff μ X)
  exact hLeft.trans (hShift.trans hRight.symm)

theorem isLocalizing_comparisonLocus :
    IsLocalizing (Stable.liftProperty (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)
      (comparisonLocus (reducedComparisonNat μ))) := by
  apply Stable.isLocalizing_liftProperty (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)
    (comparisonLocus (reducedComparisonNat μ)) (comparisonLocus_susp.{u,v} μ)
    (KKCone.coneClass (𝕜 := ℂ) (G := G))
  · exact comparisonLocus_zero (reducedComparisonNat μ) (isZero_zero (Obj.{max u v} ℂ G))
  · intro I _ X hX
    exact comparisonLocus_sum (reducedComparisonNat μ) X (fun j => lift_preserves μ j X)
      (fun j => reducedLift_preserves μ j X) hX
  · exact comparisonLocus_coneClass (reducedComparisonNat μ) (comparisonLocus_susp.{u,v} μ)
      (fun j _ _ f => lift_cone_exact μ j f) (reducedLift_cone_exact μ)

theorem reducedComparison_isIso_of_compactInducedLocalizing (X : Obj.{max u v} ℂ G)
    (hX : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension X 0)) (j : ℤ) :
    IsIso (reducedComparisonApp μ j X) := by
  let S : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G := KK.suspension
  let P := comparisonLocus (reducedComparisonNat.{max u v,v} μ)
  have hGen : compactInducedComplex.{u,v} ≤ Stable.liftProperty S P := by
    rintro Z ⟨L,hL,B,⟨e⟩⟩
    let : IsClosed (L : Set G) := hL.isClosed
    exact ⟨B.ind L,0,⟨e⟩,comparisonLocus_compactInduced.{u,v} hL B μ⟩
  have h := localizingClosure_le (isLocalizing_comparisonLocus.{u,v} μ) hGen _ hX
  exact ((Stable.liftProperty_mk S P (comparisonLocus_susp.{u,v} μ) X 0).mp h) j

theorem reducedComparison_bijective_of_compactInducedLocalizing (X : Obj.{max u v} ℂ G)
    (hX : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension X 0)) (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK X.alg.action μ j) := by
  apply (reducedComparisonStar_bijective_iff μ X j).mp
  exact (ConcreteCategory.isIso_iff_bijective ((reducedComparisonNat μ j).app X)).mp
    (reducedComparison_isIso_of_compactInducedLocalizing.{u,v} μ X hX j)

end Bost.Criterion.Haar
