module

public import Bost.Criterion.Universal.MeyerNormalizedValue
public import Bost.Criterion.Universal.MeyerIdentity

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {D : Type w'} [Category.{w} D] [Preadditive D] {F : StarObj.{u} 𝕜 G ⥤ D}
  (hH : HomotopyInvariant F) (hM : MoritaStable F) (hE : SplitExact F)
  {X Y Z : Obj.{u} 𝕜 G}

set_option backward.isDefEq.respectTransparency false

include hH in
theorem classValue_id (X : Obj.{u} 𝕜 G) :
    classValue hH hM hE (ofHom (EquivHom.id X))=𝟙 (F.obj X) := by
  rw [ofHom_eq_cls_selfCycle,classValue_cls,normalizedValue_of_SA hM hE _ (selfCycle_SA X)]
  exact cycleValue_identity hH hM hE X

include hH in
theorem classValue_ofHom (f : EquivHom X Y) :
    classValue hH hM hE (ofHom f)=F.map (X:=X) (Y:=Y) f := by
  have hi : ofHom (EquivHom.id Y)=𝟙 Y := ofHom_id Y
  calc
    _ = classValue hH hM hE (ofHom f≫ofHom (EquivHom.id Y)) := by rw [hi,Category.comp_id]
    _ = _ := by rw [classValue_left,classValue_id,Category.comp_id]

end Bost.Criterion.Universal
