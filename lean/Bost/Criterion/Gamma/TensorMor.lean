module

public import Bost.KK.External
public import Bost.KK.InductionTensorFlip

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion.Gamma

open KK KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {P Q : Obj.{u} ℂ G}

def rightUnit (B : Obj.{u} ℂ G) : B.tensor Obj.unit ≅ B :=
  tensorFlipIso B Obj.unit ≪≫ tensorRightUnitIso B

theorem tensorFlip_flip (A B : Obj.{u} ℂ G) :
    (tensorFlipIso A B).hom ≫ (tensorFlipIso B A).hom = 𝟙 (A.tensor B) := by
  change ofHom (tensorFlipHom A B) ≫ ofHom (tensorFlipHom B A) = _
  rw [← ofHom_comp, ← ofHom_id]
  apply congrArg ofHom
  apply EquivHom.ext
  intro z
  change shrinkEquiv.symm (flipMinimal (shrinkEquiv (shrinkEquiv.symm
    (flipMinimal (shrinkEquiv z))))) = z
  rw [Equiv.apply_symm_apply]
  exact (congrArg shrinkEquiv.symm (DFunLike.congr_fun flipMinimal_comp (shrinkEquiv z))).trans
    (shrinkEquiv.symm_apply_apply z)

def tensorMor (d : P ⟶ Q) (B : Obj.{u} ℂ G) : B.tensor P ⟶ B.tensor Q :=
  (tensorFlipIso B P).hom ≫ (tensorRight B).map d ≫ (tensorFlipIso Q B).hom

theorem comp_cancel_middle {C : Type*} [Category C] {X Y Z W V U : C} (a : X ⟶ Y) (m : Y ⟶ Z)
    (f : Z ⟶ W) (g : W ⟶ Z) (h : f ≫ g = 𝟙 Z) (n : Z ⟶ V) (k : V ⟶ U) :
    (a ≫ m ≫ f) ≫ (g ≫ n ≫ k) = a ≫ (m ≫ n) ≫ k := by
  simp only [Category.assoc]
  rw [← Category.assoc f, h, Category.id_comp]

theorem tensorMor_comp {R : Obj.{u} ℂ G} (d : P ⟶ Q) (e : Q ⟶ R) (B : Obj.{u} ℂ G) :
    tensorMor d B ≫ tensorMor e B = tensorMor (d ≫ e) B :=
  (comp_cancel_middle (tensorFlipIso B P).hom ((tensorRight B).map d) (tensorFlipIso Q B).hom
    (tensorFlipIso B Q).hom (tensorFlip_flip Q B) ((tensorRight B).map e)
    (tensorFlipIso R B).hom).trans
    (congrArg (fun m => (tensorFlipIso B P).hom ≫ m ≫ (tensorFlipIso R B).hom)
      ((tensorRight B).map_comp d e).symm)

end Bost.Criterion.Gamma
