module

public import Bost.Criterion.Simplicial.Functions
public import Bost.KK.Orbit.OpenSubgroupCategoricalAdjunction
public import Bost.KK.Suspension

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Topology
open scoped ZeroAtInfty Classical

namespace Bost.Simplicial

open KK Statement Analytic LocallyCompact KK.Orbit MeyerNest.KKCone

universe u v

section Adjunction

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

theorem adjunction_left {X X' : Obj.{u} 𝕜 U} {A : Obj.{u} 𝕜 G} (h : X ⟶ X')
    (x : indObj U X' ⟶ A) :
    KK.Orbit.adjunction U X A (indKKMap U h ≫ x) = h ≫ KK.Orbit.adjunction U X' A x := by
  change restriction U X A (indKKMap U h ≫ x) = h ≫ restriction U X' A x
  have e := restriction_indKKMap U h
  unfold restriction at e ⊢
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (KK.res U.toSubgroup).map x) e).trans (Category.assoc _ _ _))

theorem adjunction_right {X : Obj.{u} 𝕜 U} {A A' : Obj.{u} 𝕜 G} (x : indObj U X ⟶ A)
    (g : A ⟶ A') :
    KK.Orbit.adjunction U X A' (x ≫ g) =
      KK.Orbit.adjunction U X A x ≫ (KK.res U.toSubgroup).map g := by
  change restriction U X A' (x ≫ g) = restriction U X A x ≫ (KK.res U.toSubgroup).map g
  unfold restriction
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

end Adjunction

section Induced

variable (𝕜 : Type) [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

variable {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction U Y] [ContinuousSMul U Y]
  [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
  [MulAction U Z] [ContinuousSMul U Z]

def cellObjIso (n : ℕ) :
    c0Obj 𝕜 (H := G) (Induce U (CubeProduct n Y)) ≅ indObj U ((c0Obj 𝕜 (H := U) Y).suspN n) :=
  isoOfBijective (inducedFunctions 𝕜 U) (inducedFunctions_bijective 𝕜 U) ≪≫
    (indFunctor U).mapIso (isoOfBijective (cubeFunctions 𝕜 n) (cubeFunctions_bijective 𝕜 n))

theorem cellObjIso_natural (n : ℕ) (j : Y → Z) (hj : IsClosedEmbedding j)
    (he : ∀ (h : U) y, j (h • y) = h • j y) :
    ofHom (c0Pull 𝕜 (induceMap U n j) (isClosedEmbedding_induceMap U n hj)
        (induceMap_smul U n he)) ≫ (cellObjIso 𝕜 U n (Y := Y)).hom =
      (cellObjIso 𝕜 U n (Y := Z)).hom ≫
        indKKMap U ((suspensionN n).map (ofHom (c0Pull 𝕜 j hj he))) := by
  change ofHom (c0Pull 𝕜 (induceMap U n j) (isClosedEmbedding_induceMap U n hj)
        (induceMap_smul U n he)) ≫ ofHom (inducedFunctions 𝕜 U) ≫
        indKKMap U (ofHom (cubeFunctions 𝕜 n)) =
    (ofHom (inducedFunctions 𝕜 U) ≫ indKKMap U (ofHom (cubeFunctions 𝕜 n))) ≫
      indKKMap U (suspClassesN n (ofHom (c0Pull 𝕜 j hj he)))
  rw [suspClassesN_ofHom,indKKMap_ofHom,indKKMap_ofHom,indKKMap_ofHom,← ofHom_comp,
    ← ofHom_comp,← ofHom_comp,← ofHom_comp]
  rfl

end Induced

end Bost.Simplicial
