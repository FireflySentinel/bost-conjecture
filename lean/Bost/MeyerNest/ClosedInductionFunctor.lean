module

public import Bost.MeyerNest.ClosedInductionCone
public import Bost.KK.InductionClasses
public import Bost.KK.Orbit.InductionWeakMap

@[expose] public noncomputable section

open CategoryTheory Limits MeasureTheory MeasureTheory.Measure

namespace Bost.MeyerNest.ClosedInduction

open KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [hK : IsClosed (K : Set G)]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

variable {X Y Z : Obj.{max u v} ℂ K}

include μ in
theorem isIso_indHom_of_isIso (f : EquivHom X Y) [IsIso (ofHom f)] :
    IsIso (ofHom (indHom K f)) := by
  have hz : IsZero (KKCone.obj f) := (IsZero.iff_id_eq_zero _).mpr (KKCone.cone_id_zero f)
  have hi := Obj.ind_isZero K μ (KKCone.obj f) hz
  exact Orbit.isIso_of_cone_zero (indHom K f) (hi.of_iso (indConeIso K f).symm)

theorem inducedClassMap_comp (x : X ⟶ Y) (y : Y ⟶ Z) :
    inducedClassMap K μ (x ≫ y) = inducedClassMap K μ x ≫ inducedClassMap K μ y := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization x
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  have := isIso_indHom_of_isIso K μ r.θ
  apply (cancel_epi (ofHom (indHom K r.θ))).1
  calc
    ofHom (indHom K r.θ) ≫ inducedClassMap K μ (x ≫ y) =
        inducedClassMap K μ (ofHom r.θ ≫ (x ≫ y)) :=
      (inducedClassMap_left K μ r.θ (x ≫ y)).symm
    _ = inducedClassMap K μ (ofHom r.η ≫ y) := by rw [← Category.assoc,r.fac]
    _ = ofHom (indHom K r.η) ≫ inducedClassMap K μ y :=
      inducedClassMap_left K μ r.η y
    _ = ofHom (indHom K r.θ) ≫ (inducedClassMap K μ x ≫ inducedClassMap K μ y) := by
      rw [← Category.assoc, ← inducedClassMap_left K μ r.θ, r.fac, inducedClassMap_ofHom]

def indFunctor : Obj.{max u v} ℂ K ⥤ Obj.{max u v} ℂ G where
  obj X := X.ind K
  map := inducedClassMap K μ
  map_id := inducedClassMap_id K μ
  map_comp := inducedClassMap_comp K μ

theorem indFunctor_ofHom (f : EquivHom X Y) :
    (indFunctor K μ).map (ofHom f) = ofHom (indHom K f) :=
  inducedClassMap_ofHom K μ _

instance : (indFunctor K μ).PreservesZeroMorphisms where
  map_zero X Y := inducedClassMap_zero K μ X Y

end Bost.MeyerNest.ClosedInduction
