module

public import Bost.Criterion.Universal.Properties
public import Bost.KK.Descent.Factorization.CycleAlgebraFull

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization

universe u v w w'
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type w'} [Category.{w} D] [Preadditive D] (F : StarObj.{u} 𝕜 G ⥤ D)

def MoritaStable : Prop :=
  ∀ (X : Obj.{u} 𝕜 G) (C : CornerData X), IsIso (F.map (X:=X) (Y:=compactObj C.E) C.corner)

variable {F}

omit [Preadditive D] in
theorem equivHom_map_isIso_of_bijective {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (hf : Function.Bijective f.toHom) : IsIso (F.map (X:=X) (Y:=Y) f) := by
  let e : @Iso (StarObj.{u} 𝕜 G) _ X Y :=
    { hom := f
      inv := MeyerNest.KKCone.symmOfBijective f hf
      hom_inv_id := EquivHom.ext fun a => (StarAlgEquiv.ofBijective f.toHom hf).symm_apply_apply a
      inv_hom_id := EquivHom.ext fun b => (StarAlgEquiv.ofBijective f.toHom hf).apply_symm_apply b }
  exact (F.mapIso e).isIso_hom

omit [Preadditive D] in
theorem MoritaStable.fullCorner (hF : MoritaStable F) {X : Obj.{u} 𝕜 G}
    (P : CornerMultiplier X) (hfull : Dense (Submodule.span 𝕜 (Set.range fun q : P.moduleSub × P.moduleSub => q.1.val * star q.2.val) : Set X.alg.carrier)) :
    IsIso (F.map (X:=P.cornerObject) (Y:=X) P.cornerInclusion) := by
  let K := compactObj (X:=P.cornerObject) P.equivModule
  let f : EquivHom X K := P.toCompact hfull
  have : IsIso (F.map (X:=X) (Y:=K) f) :=
    equivHom_map_isIso_of_bijective f ⟨P.toCompact_injective hfull,P.toCompact_surjective hfull⟩
  have : IsIso (F.map (X:=P.cornerObject) (Y:=K) P.cornerData.corner) := hF _ _
  have hcomp : P.cornerInclusion.comp f = P.cornerData.corner := by
    apply EquivHom.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change a.val*x.val = a.val*P.left x.val
    rw [← P.balanced,a.property.2]
  have h' : F.map (X:=P.cornerObject) (Y:=X) P.cornerInclusion ≫ F.map (X:=X) (Y:=K) f =
      F.map (X:=P.cornerObject) (Y:=K) P.cornerData.corner :=
    (F.map_comp (X:=P.cornerObject) (Y:=X) (Z:=K) P.cornerInclusion f).symm.trans
      (congrArg (fun g : EquivHom P.cornerObject K => F.map (X:=P.cornerObject) (Y:=K) g) hcomp)
  have h : F.map (X:=P.cornerObject) (Y:=X) P.cornerInclusion =
      F.map (X:=P.cornerObject) (Y:=K) P.cornerData.corner ≫ inv (F.map (X:=X) (Y:=K) f) := by
    rw [← h',Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [h]
  infer_instance

end Bost.Criterion.Universal
