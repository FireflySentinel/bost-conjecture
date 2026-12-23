module

public import Bost.KK.ScalarIndex.KFunctorNaturality
public import Bost.KK.ScalarIndex.Omega
public import Bost.Criterion.Gamma.DescentFormal
public import Bost.Criterion.Gamma.TensorMorHom

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion.Gamma

open Analytic Statement KK KK.External

universe u v

attribute [local irreducible] HomotopyGroup.commGroup

theorem omega_push {X Y : Obj.{u} ℂ ScalarIndex.singletonGroup} (g : EquivHom X Y)
    (a : ScalarIndex.scalarObj.{u,0} ℂ ScalarIndex.singletonGroup ⟶ X) :
    ScalarIndex.omega Y (a ≫ ofHom g) =
      nonUnitalKComparisonMap g.toHom.toNonUnitalAlgHom (Criterion.Haar.continuous g) 0
        (ScalarIndex.omega X a) :=
  (ScalarIndex.omega_natural (ofHom g) a).trans
    (DFunLike.congr_fun (ScalarIndex.scalarKMap_ofHom g) (ScalarIndex.omega X a))

theorem descentOf_push {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {X P Q D D' : Obj.{u} ℂ G} (c : Obj.unit ⟶ P) (c' : Obj.unit ⟶ Q) (p : EquivHom P Q)
    (hc : c' = c ≫ ofHom p) (K : X.tensor P ⟶ D) (K' : X.tensor Q ⟶ D') (f : D ⟶ D')
    (hK : ofHom (tensorLeftMap X p) ≫ K' = K ≫ f) : descentOf c' K' = descentOf c K ≫ f := by
  have h : tensorMor c' X = tensorMor c X ≫ ofHom (tensorLeftMap X p) := by
    rw [hc, ← tensorMor_comp, tensorMor_ofHom]
  unfold descentOf
  rw [h, Category.assoc, hK]
  simp only [Category.assoc]

end Bost.Criterion.Gamma
