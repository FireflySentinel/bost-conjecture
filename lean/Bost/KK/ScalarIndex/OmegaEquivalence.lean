module

public import Bost.KK.ScalarIndex.OmegaInjective
public import Bost.KK.ScalarIndex.ZeroAxis

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory TopologicalSpace

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u

theorem omega_bijective (Y : Obj.{u} ℂ singletonGroup) : Function.Bijective (omega Y) := by
  refine ⟨omega_injective Y,?_⟩
  let B := Y.alg.carrier
  let : Fact (IsCStar ℂ B) := ⟨Y.admissible.2.1⟩
  let : SeparableSpace B := Y.admissible.2.2
  let X := trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) B
  let i : EquivHom Y X :=
    ⟨NonUnitalStarAlgHom.id ℂ B,fun g a => by
      have hg : g=1 := Subsingleton.elim _ _
      subst g
      rw [IsometricAction.one_apply,IsometricAction.one_apply]⟩
  let r : EquivHom X Y :=
    ⟨NonUnitalStarAlgHom.id ℂ B,fun g a => by
      have hg : g=1 := Subsingleton.elim _ _
      subst g
      rw [IsometricAction.one_apply,IsometricAction.one_apply]⟩
  have hir : i.comp r=EquivHom.id Y := EquivHom.ext fun _ => rfl
  intro z
  have h0 : Function.Surjective (omega X) := omega_surjective B
  obtain ⟨a,ha⟩ := h0 (scalarKMap (ofHom i) z)
  refine ⟨a ≫ ofHom r,?_⟩
  have h : ofHom i ≫ ofHom r = 𝟙 Y := by
    rw [← ofHom_comp,hir,ofHom_id]
  have hz : scalarKMap (ofHom i ≫ ofHom r) = AddMonoidHom.id _ :=
    (congrArg (fun f : Y ⟶ Y => scalarKMap f) h).trans (scalarKMap_id Y)
  exact (omega_natural (ofHom r) a).trans ((congrArg (scalarKMap (ofHom r)) ha).trans
    ((DFunLike.congr_fun (scalarKMap_comp (ofHom i) (ofHom r)) z).symm.trans (DFunLike.congr_fun hz z)))

end Bost.KK.ScalarIndex
