module

public import Bost.Criterion.Haar.ReducedCone
public import Bost.Criterion.Haar.ReducedSplitExact
public import Bost.Criterion.Haar.ReducedStability
public import Bost.Criterion.Haar.Lift
public import Bost.Criterion.Naturality

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

noncomputable def reducedLift (j : ℤ) : Obj.{u} ℂ G ⥤ AddCommGrpCat.{max u v} :=
  meyerLift (reducedFunctor μ j) (reducedHomotopyInvariant μ j) (reducedStable μ j) (reducedSplitExact μ j)

instance reducedLift_additive (j : ℤ) : (reducedLift.{u,v} μ j).Additive :=
  meyerLift_additive _ _ _ _

attribute [local irreducible] reducedFunctor in
theorem reducedLift_hom (j : ℤ) {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) :
    (reducedLift μ j).map (ofHom f) = image (reducedFunctor μ j) f :=
  meyerLift_map_ofHom (reducedFunctor.{u,v} μ j) (reducedHomotopyInvariant μ j) (reducedStable μ j)
    (reducedSplitExact μ j) (X := X) (Y := Y) f

theorem reducedLift_cone_exact (j : ℤ) : ConeExact (reducedLift.{u,v} μ j) := by
  intro A B f
  rw [reducedLift_hom,reducedLift_hom]
  exact reduced_cone_exact μ j f

def reducedComparisonApp (j : ℤ) (X : Obj.{u} ℂ G) :
    (lift μ j).obj X ⟶ (reducedLift μ j).obj X :=
  (reducedComparisonStar μ j).app X

def reducedComparisonNat (j : ℤ) : lift.{u,v} (𝕜 := ℂ) μ j ⟶ reducedLift μ j where
  app := reducedComparisonApp μ j
  naturality _ _ x := Criterion.naturality (reducedComparisonApp μ j) (fun {A B} f => by
    rw [lift_hom,reducedLift_hom]
    exact (reducedComparisonStar μ j).naturality (X := A) (Y := B) f) x

end Bost.Criterion.Haar
