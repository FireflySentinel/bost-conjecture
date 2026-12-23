module

public import Bost.Criterion.Gamma.TensorMor
public import Bost.Criterion.Gamma.TensorLeftMap
public import Bost.KK.Orbit.ProperSourceDirac

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit Haar

universe u v

section Tensor

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem tensorMor_ofHom {P Q : Obj.{u} ℂ G} (g : EquivHom P Q) (B : Obj.{u} ℂ G) :
    tensorMor (ofHom g) B = ofHom (tensorLeftMap B g) := by
  have h : tensorLeftMap B g = tensorLeftHom B g := EquivHom.ext fun _ => rfl
  rw [h]
  exact (congrArg (fun t => (tensorFlipIso B P).hom ≫ t ≫ (tensorFlipIso Q B).hom)
    (tensorRight_map_hom B g)).trans
    ((congrArg ((tensorFlipIso B P).hom ≫ ·) (tensorFlipSquare B g)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ofHom (tensorLeftHom B g)) (tensorFlip_flip B P)).trans
          (Category.id_comp _))))

end Tensor

end Bost.Criterion.Gamma
