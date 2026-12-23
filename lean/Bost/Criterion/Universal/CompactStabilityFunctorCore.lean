module

public import Bost.Criterion.Universal.CompactStabilization
public import Bost.Criterion.Universal.HilbertTensorCorner
public import Bost.Criterion.Universal.HilbertTensorScalar
public import Bost.Criterion.Universal.Properties

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] {F : StarObj.{u} 𝕜 G ⥤ D} (hS : Stable F)
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V]
  (V : GHilbertSpace 𝕜 G)

local instance compactStableFunctorCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

local notation "K" => compactObj E
local notation "L" => compactObj (HilbertTensor.equivariant V E)
local notation "hE" => compactModule_countablyGenerated E
local notation "α" => CompactStabilization.equivariantCompactAmp E hE V

set_option backward.isDefEq.respectTransparency false

include hS in
theorem scalarCorner_map_isIso_of_comm (hv : ∀ g, V.U g V.unit=V.unit)
    (h : (stabilizationCorner V K hv).comp α = (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hv).corner) :
    IsIso (F.map (X:=K) (Y:=L) (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hv).corner) := by
  let Z := stabilization V K
  have : IsIso (F.map (X:=K) (Y:=Z) (stabilizationCorner V K hv)) := hS.1 V K hv
  have : IsIso (F.map (X:=Z) (Y:=L) α) := (F.mapIso (CompactStabilization.iso E hE V)).isIso_hom
  have e : F.map (X:=K) (Y:=L) (HilbertTensor.scalarEmbedding E V V.unit V.norm_unit hv).corner =
      F.map (X:=K) (Y:=Z) (stabilizationCorner V K hv) ≫ F.map (X:=Z) (Y:=L) α :=
    (congrArg (fun a : EquivHom K L => F.map (X:=K) (Y:=L) a) h).symm.trans
      (F.map_comp (X:=K) (Y:=Z) (Z:=L) (stabilizationCorner V K hv) α)
  rw [e]
  infer_instance

include hS in
theorem scalarInclusion_map_isIso_of_corner (W : GHilbertSpace 𝕜 G) (i : V.H →ₗᵢ[𝕜] W.H)
    (hi : ∀ g x, i (V.U g x)=W.U g (i x))
    (d : EquivHom (stabilization V K) (stabilization W K)) (hd : IsCorner V W K d)
    (h : (α).comp ((HilbertTensorScalar.tensorEmbedding E V W i hi).corner.comp
      (CompactStabilization.equivariantCompactAmpInverse E hE W))=d) :
    IsIso (F.map (X:=L) (Y:=compactObj (HilbertTensor.equivariant W E))
      (HilbertTensorScalar.tensorEmbedding E V W i hi).corner) := by
  let Z := stabilization V K
  let Z' := stabilization W K
  let L' := compactObj (HilbertTensor.equivariant W E)
  let a : EquivHom Z L := α
  let b' : EquivHom L' Z' := CompactStabilization.equivariantCompactAmpInverse E hE W
  let c : EquivHom L L' := (HilbertTensorScalar.tensorEmbedding E V W i hi).corner
  have : IsIso (F.map (X:=Z) (Y:=L) a) :=
    (F.mapIso (CompactStabilization.iso E hE V)).isIso_hom
  have : IsIso (F.map (X:=L') (Y:=Z') b') :=
    (F.mapIso (CompactStabilization.iso E hE W).symm).isIso_hom
  have : IsIso (F.map (X:=Z) (Y:=Z') d) :=
    hS.2 V W K d hd
  have hF : F.map (X:=Z) (Y:=L) a≫F.map (X:=L) (Y:=L') c≫F.map (X:=L') (Y:=Z') b' =
      F.map (X:=Z) (Y:=Z') d :=
    (congrArg (fun q => F.map (X:=Z) (Y:=L) a≫q) (F.map_comp (X:=L) (Y:=L') (Z:=Z') c b').symm).trans
      ((F.map_comp (X:=Z) (Y:=L) (Z:=Z') a (c.comp b')).symm.trans
        (congrArg (fun q : EquivHom Z Z' => F.map (X:=Z) (Y:=Z') q) h))
  have e : F.map (X:=L) (Y:=L') c =
      inv (F.map (X:=Z) (Y:=L) a)≫F.map (X:=Z) (Y:=Z') d≫inv (F.map (X:=L') (Y:=Z') b') := by
    rw [← hF]
    simp only [Category.assoc, IsIso.hom_inv_id, IsIso.inv_hom_id_assoc, Category.comp_id]
  rw [e]
  infer_instance

end Bost.Criterion.Universal
