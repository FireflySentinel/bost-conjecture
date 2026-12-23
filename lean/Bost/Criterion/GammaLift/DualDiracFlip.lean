module

public import Bost.Criterion.Gamma.Element

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion.GammaLift

open KK KK.External Criterion.Gamma

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem dualDirac_eq_flip {A : Obj.{u} ℂ G} (η : Obj.unit ⟶ A) (B : Obj.{u} ℂ G) :
    dualDirac η B = ofHom (Obj.unitTensorIn B) ≫ tensorClassMap B η ≫
      ofHom (tensorFlipHom A B) := by
  have h : (rightUnit B).inv =
      ofHom (Obj.unitTensorIn B) ≫ (tensorFlipIso Obj.unit B).hom := by
    change (tensorRightUnitIso B).inv ≫ (tensorFlipIso B Obj.unit).inv = _
    refine congrArg (ofHom (Obj.unitTensorIn B) ≫ ·) ?_
    rw [← Category.comp_id (tensorFlipIso B Obj.unit).inv, ← tensorFlip_flip B Obj.unit,
      Iso.inv_hom_id_assoc]
  have h2 : (tensorFlipIso Obj.unit B).hom ≫ tensorMor η B =
      tensorClassMap B η ≫ ofHom (tensorFlipHom A B) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ (tensorRight B).map η ≫
      (tensorFlipIso A B).hom) (tensorFlip_flip Obj.unit B)).trans (Category.id_comp _))
  exact (congrArg (fun t => t ≫ tensorMor η B) h).trans
    ((Category.assoc _ _ _).trans (congrArg (ofHom (Obj.unitTensorIn B) ≫ ·) h2))

end Bost.Criterion.GammaLift
