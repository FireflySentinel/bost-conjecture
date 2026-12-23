module

public import Bost.Criterion.Universal.Properties
public import Bost.Criterion.Universal.ModuleRotation
public import Bost.Criterion.Universal.HilbertTensorCorner

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped unitInterval InnerProductSpace

namespace Bost.Criterion.Universal.ModuleEmbedding

open KK Statement Analytic

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] {F : StarObj.{u} 𝕜 G ⥤ D} (hH : HomotopyInvariant F)
  {X : Obj.{u} 𝕜 G} {E N : EquivariantHilbertModule.{u} X.alg.action}
  [E.StronglyContinuous] [N.StronglyContinuous] [SeparableSpace E.hilbert.V] [SeparableSpace N.hilbert.V]
  (i j : ModuleEmbedding E N)

local instance moduleFunctorCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

include hH in
theorem orthogonal_corner_eq (hij : ∀ x, i.adjoint (j.map x)=0)
    (hji : ∀ x, j.adjoint (i.map x)=0) :
    F.map (X:=compactObj E) (Y:=compactObj N) i.corner = F.map j.corner := by
  have h := hH (X:=compactObj E) (Y:=compactObj N)
    (fun t => (rotation i j hij hji t).corner.toHom)
    (continuous_rotation_corner i j hij hji) (fun t => (rotation i j hij hji t).corner.equivariant)
  change F.map (rotation i j hij hji 0).corner = F.map (rotation i j hij hji 1).corner at h
  exact (congrArg (fun f : _ ⟶ _ => F.map f) (rotation_corner_zero i j hij hji)).symm.trans
    (h.trans (congrArg (fun f : _ ⟶ _ => F.map f) (rotation_corner_one i j hij hji)))

variable (V : GHilbertSpace 𝕜 G) (v w : V.H) (hv : ‖v‖=1) (hw : ‖w‖=1)
  (hvfix : ∀ g, V.U g v=v) (hwfix : ∀ g, V.U g w=w)
  (horth : @Inner.inner 𝕜 V.H _ v w=0)

local notation "L" => HilbertTensor.equivariant V N
local notation "s" => HilbertTensor.scalarEmbedding N V v hv hvfix
local notation "t" => HilbertTensor.scalarEmbedding N V w hw hwfix

include hH horth in
theorem scalar_embeddings_corner_eq :
    F.map (X:=compactObj N) (Y:=compactObj (L)) (s).corner=F.map (t).corner := by
  have horth' : @Inner.inner 𝕜 V.H _ w v=0 := by rw [← inner_conj_symm,horth,map_zero]
  apply orthogonal_corner_eq hH (s) (t)
  · intro x
    change HilbertTensor.annihilate N V v hv (HilbertTensor.tmul N.hilbert V.H w x)=0
    rw [HilbertTensor.annihilate_tmul,horth,zero_smul]
  · intro x
    change HilbertTensor.annihilate N V w hw (HilbertTensor.tmul N.hilbert V.H v x)=0
    rw [HilbertTensor.annihilate_tmul,horth',zero_smul]

include hH horth hw hwfix in
theorem corner_eq_of_stabilized_iso
    (his : IsIso (F.map (X:=compactObj N) (Y:=compactObj (L)) (s).corner)) :
    F.map (X:=compactObj E) (Y:=compactObj N) i.corner=F.map j.corner := by
  let := his
  have horth' : @Inner.inner 𝕜 V.H _ w v=0 := by rw [← inner_conj_symm,horth,map_zero]
  have h := orthogonal_corner_eq hH (i.comp s) (j.comp t) (fun x => by
    change i.adjoint (HilbertTensor.annihilate N V v hv (HilbertTensor.tmul N.hilbert V.H w (j.map x)))=0
    rw [HilbertTensor.annihilate_tmul,horth,zero_smul,map_zero]) (fun x => by
    change j.adjoint (HilbertTensor.annihilate N V w hw (HilbertTensor.tmul N.hilbert V.H v (i.map x)))=0
    rw [HilbertTensor.annihilate_tmul,horth',zero_smul,map_zero])
  rw [corner_comp,corner_comp] at h
  change F.map (X:=compactObj E) (Y:=compactObj (L)) (i.corner ≫ (s).corner) =
    F.map (X:=compactObj E) (Y:=compactObj (L)) (j.corner ≫ (t).corner) at h
  rw [F.map_comp,F.map_comp,← scalar_embeddings_corner_eq hH V v w hv hw hvfix hwfix horth] at h
  exact (cancel_mono (F.map (X:=compactObj N) (Y:=compactObj (L)) (s).corner)).mp h

end Bost.Criterion.Universal.ModuleEmbedding
