module

public import Bost.Criterion.Universal.MeyerNormalizedValue
public import Bost.KK.Descent.Factorization.PushMoritaFunctor
public import Bost.Criterion.Universal.MeyerClassIdentity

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
theorem classValue_right (x : X ⟶ Y) (g : EquivHom Y Z) :
    classValue hH hM hE (x≫ofHom g)=classValue hH hM hE x≫F.map (X:=Y) (Y:=Z) g := by
  obtain ⟨c,rfl⟩ := cls_surjective x
  let p := normalizedCycle c
  let s := normalizedEvenStandard c
  have hp : Uniqueness.IsSA p := normalizedCycle_SA c
  obtain ⟨d,hd,⟨w⟩⟩ := exists_push p hp g
  have hds : Uniqueness.IsSA d := by
    change star d.operator=d.operator
    rw [← pushAmp_operator p d g w,← map_star,hp]
  let q := addEvenStandard d
  let s' := addedEvenStandard d
  let H := pushAddedEvenGraphData p d g w
  have : p.E.StronglyContinuous := p.continuous_module
  have : SeparableSpace p.E.hilbert.V := KK.Factorization.moduleSeparable p
  have : q.E.StronglyContinuous := q.continuous_module
  have : SeparableSpace q.E.hilbert.V := KK.Factorization.moduleSeparable q
  let K := compactObj p.E
  let L := compactObj q.E
  have ha := pushMoritaCorner_map_eq p d g w s hH
  have hm : F.map (X:=Y) (Y:=K) s.cornerData.corner≫F.map (X:=K) (Y:=L) (H.compactMap s s') =
      F.map (X:=Y) (Y:=Z) g≫F.map (X:=Z) (Y:=L) s'.cornerData.corner :=
    (F.map_comp (X:=Y) (Y:=K) (Z:=L) s.cornerData.corner (H.compactMap s s')).symm.trans
      (ha.trans (F.map_comp (X:=Y) (Y:=Z) (Z:=L) g s'.cornerData.corner))
  have h := cycleValue_naturality hM hE p hp s q (addEvenStandard_SA d hds) s' (EquivHom.id X) g H hm
  have hid : F.map (X:=X) (Y:=X) (EquivHom.id X) = 𝟙 (F.obj X) := F.map_id X
  rw [hid,Category.id_comp] at h
  have e : cls d=cls c≫ofHom g := by rw [hd,cls_normalizedCycle]
  rw [← e,classValue_cls,classValue_cls,normalizedValue_of_SA hM hE d hds]
  exact h.symm

end Bost.Criterion.Universal
