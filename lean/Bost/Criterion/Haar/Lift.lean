module

public import Bost.Criterion.Haar.Stability
public import Bost.Criterion.Haar.SplitExact
public import Bost.Criterion.Haar.Cylinder

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  [LocallyCompactSpace G] [T2Space G]


variable [NeZero (BottData.c 𝕜)]

def lift (j : ℤ) : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v} :=
  meyerLift (functor μ j) (homotopyInvariant μ j) (stable μ j) (splitExact μ j)

instance lift_additive (j : ℤ) : (lift.{u,v} (𝕜 := 𝕜) μ j).Additive :=
  meyerLift_additive _ _ _ _

theorem lift_hom (j : ℤ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    (lift μ j).map (ofHom f) = image (functor μ j) f :=
  meyerLift_map_ofHom (functor μ j) (homotopyInvariant μ j) (stable μ j)
    (splitExact μ j) (X := X) (Y := Y) f

theorem lift_cone_exact (j : ℤ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    Exact ((lift μ j).map (ofHom (MeyerNest.KKCone.proj f))) ((lift μ j).map (ofHom f)) := by
  rw [lift_hom,lift_hom]
  exact cone_exact f μ j

end Bost.Criterion.Haar
