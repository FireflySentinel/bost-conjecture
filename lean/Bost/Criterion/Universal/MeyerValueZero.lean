module

public import Bost.Criterion.Universal.Properties
public import Bost.KK.Zero

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.Criterion

open KK Statement

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] [Preadditive D]
  {F : StarObj.{u} 𝕜 G ⥤ D} (hE : SplitExact F)

include hE in
theorem SplitExact.zero_id : 𝟙 (F.obj (Obj.zero : StarObj.{u} 𝕜 G))=0 := by
  let Z : Obj.{u} 𝕜 G := Obj.zero
  let f : EquivHom Z Z := EquivHom.id Z
  have he := hE (I:=Z) (E:=Z) (Q:=Z) f f f
    (fun _ _ h => h) (fun e => ⟨fun _ => ⟨e,rfl⟩,fun _ => Subsingleton.elim _ _⟩) (fun _ => rfl)
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := he
  exact h₁.symm.trans h₂

include hE in
theorem SplitExact.map_zeroHom (X Y : Obj.{u} 𝕜 G) :
    F.map (X:=X) (Y:=Y) (EquivHom.zero X Y)=0 := by
  let a := Obj.toZero X
  let b := Obj.fromZero Y
  have h : EquivHom.zero X Y=a.comp b := EquivHom.zero_eq_comp X Y
  calc
    _ = F.map (X:=X) (Y:=Obj.zero) (Obj.toZero X) ≫ F.map (X:=Obj.zero) (Y:=Y) (Obj.fromZero Y) :=
      (congrArg (fun f : EquivHom X Y => F.map (X:=X) (Y:=Y) f) h).trans
        (F.map_comp (X:=X) (Y:=Obj.zero) (Z:=Y) (Obj.toZero X) (Obj.fromZero Y))
    _ = F.map (X:=X) (Y:=Obj.zero) (Obj.toZero X) ≫
        𝟙 (F.obj (Obj.zero : StarObj.{u} 𝕜 G)) ≫ F.map (X:=Obj.zero) (Y:=Y) (Obj.fromZero Y) := by
      rw [Category.id_comp]
    _ = _ := by rw [hE.zero_id,zero_comp,comp_zero]

end Bost.Criterion
