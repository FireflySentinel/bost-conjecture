module

public import Bost.KK.Orbit.ClosedMackeyNaturality
public import Bost.KK.Zero

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] (C : OpenSubgroup G)

local instance inducedOrbitLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedOrbitOpenLocallyCompact : LocallyCompactSpace C.toSubgroup :=
  C.isOpen.locallyCompactSpace

local instance inducedOrbitStabilizerLocallyCompact (i : DoubleCosetIndex H C) :
    LocallyCompactSpace (doubleCosetStabilizer H C i) :=
  (doubleCosetStabilizer_isClosed H C i).locallyCompactSpace

variable (B : Obj.{max u v} ℂ H)

def doubleCosetProjection (i : DoubleCosetIndex H C) :
    (B.ind H).res C.toSubgroup ⟶ doubleCosetBlock H C B i :=
  (doubleCosetIso H C B).hom ≫ ofHom (Coproduct.πHom (doubleCosetBlock H C B) i)

theorem doubleCosetInclusion_projection (i : DoubleCosetIndex H C) :
    doubleCosetInclusion H C B i ≫ doubleCosetProjection H C B i = 𝟙 _ := by
  change (ofHom (Coproduct.ιHom (doubleCosetBlock H C B) i) ≫ (doubleCosetIso H C B).inv) ≫
    (doubleCosetIso H C B).hom ≫ ofHom (Coproduct.πHom (doubleCosetBlock H C B) i) = 𝟙 _
  rw [Category.assoc,Iso.inv_hom_id_assoc,← ofHom_comp]
  refine (congrArg ofHom (EquivHom.ext fun a => ?_)).trans (ofHom_id _)
  change lp.single (E := fun k => (doubleCosetBlock H C B k).alg.carrier) ⊤ i a i = a
  exact lp.single_apply_self _ _ _

theorem doubleCosetInclusion_projection_of_ne {i j : DoubleCosetIndex H C} (h : j ≠ i) :
    doubleCosetInclusion H C B i ≫ doubleCosetProjection H C B j = 0 := by
  change (ofHom (Coproduct.ιHom (doubleCosetBlock H C B) i) ≫ (doubleCosetIso H C B).inv) ≫
    (doubleCosetIso H C B).hom ≫ ofHom (Coproduct.πHom (doubleCosetBlock H C B) j) = 0
  rw [Category.assoc,Iso.inv_hom_id_assoc,← ofHom_comp]
  refine (congrArg ofHom (EquivHom.ext fun a => ?_)).trans (ofHom_zero _ _)
  change lp.single (E := fun k => (doubleCosetBlock H C B k).alg.carrier) ⊤ i a j = 0
  exact lp.single_apply_ne _ _ _ h

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

theorem doubleCosetCompression_induced (i : DoubleCosetIndex H C) {X : Obj.{max u v} ℂ H}
    {D : Obj.{max u v} ℂ (doubleCosetStabilizer H C i)}
    (φ : D ⟶ (KK.pullback (doubleCosetConjugation H C i)
      (continuous_doubleCosetConjugation H C i)).obj X) (α : X ⟶ B) :
    letI : MeasurableSpace (doubleCosetStabilizer H C i) := borel _
    letI : BorelSpace (doubleCosetStabilizer H C i) := ⟨rfl⟩
    ((ClosedInduction.indFunctor (doubleCosetStabilizer H C i) haar).map φ ≫
        doubleCosetInclusion H C X i) ≫
        (KK.res C.toSubgroup).map ((ClosedInduction.indFunctor H μ).map α) =
      (ClosedInduction.indFunctor (doubleCosetStabilizer H C i) haar).map
          (φ ≫ (KK.pullback (doubleCosetConjugation H C i)
            (continuous_doubleCosetConjugation H C i)).map α) ≫
        doubleCosetInclusion H C B i := by
  let : MeasurableSpace (doubleCosetStabilizer H C i) := borel _
  have : BorelSpace (doubleCosetStabilizer H C i) := ⟨rfl⟩
  refine (Category.assoc _ _ _).trans ((congrArg
    ((ClosedInduction.indFunctor (doubleCosetStabilizer H C i) haar).map φ ≫ ·)
    (doubleCosetInclusion_natural H C μ i α)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ doubleCosetInclusion H C B i) (Functor.map_comp _ _ _).symm)))

end Bost.Simplicial
