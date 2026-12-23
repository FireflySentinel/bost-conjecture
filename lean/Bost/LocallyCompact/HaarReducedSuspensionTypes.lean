module

public import Bost.LocallyCompact.HaarReducedPath
public import Bost.LocallyCompact.HaarSuspension

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped unitInterval Bost.LocallyCompact.HaarCrossedProduct

namespace Bost.LocallyCompact

open Analytic HaarCrossedProduct

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]



local notation "V" => suspensionSectionType (𝕜 := ℂ) (A := A)
local notation "SuspAct" => suspensionAction α
local notation "τ" => sectionAction (J := I) α

instance reducedSuspensionStar : Star V where
  star f := ⟨star f.val, by
    change star (f.val 0) = 0 ∧ star (f.val 1) = 0
    rw [f.property.1,f.property.2,star_zero]
    exact ⟨rfl,rfl⟩⟩

instance reducedSuspensionStarRing : StarRing V where
  star_involutive a := Subtype.ext (star_star a.val)
  star_mul a b := Subtype.ext (star_mul a.val b.val)
  star_add a b := Subtype.ext (star_add a.val b.val)

instance reducedSuspensionCStar : NonUnitalCStarAlgebra V where
  norm_mul_self_le a := CStarRing.norm_mul_self_le a.val
  star_smul r a := Subtype.ext (star_smul r a.val)

instance reducedSuspensionPreservesStar : (SuspAct).PreservesStar where
  map_star g _ := Subtype.ext (ContinuousMap.ext fun _ => IsometricAction.PreservesStar.map_star g _)

instance reducedSuspensionOrder : PartialOrder V := CStarAlgebra.spectralOrder _
instance reducedSuspensionStarOrder : StarOrderedRing V := CStarAlgebra.spectralOrderedRing _

def suspensionStarInclusion : V →⋆ₙₐ[ℂ] C(I,A) where
  toNonUnitalAlgHom := suspensionInclusion
  map_star' _ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [α.PreservesStar] in
theorem suspensionStarInclusion_equivariant (g : G) (a : V) :
    suspensionStarInclusion ((SuspAct) g a) = (τ) g (suspensionStarInclusion a) := rfl

end Bost.LocallyCompact
