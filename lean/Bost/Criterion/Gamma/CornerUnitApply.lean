module

public import Bost.Criterion.Gamma.CornerPointBase
public import Bost.KK.InductionTensorFlip

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace OAI.WeakPureInfiniteness

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External KK.Orbit KK.ScalarIndex

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

attribute [-instance] Complex.instNormedField Complex.instDenselyNormedField

theorem cornerUnit_apply {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] (B : Obj.{u} ℂ G)
    (w : EquivHom Obj.unit (scalarObj.{u,v} ℂ G))
    (hw : w.toHom (ULift.up (1 : ℂ)) = ULift.up (1 : ℂ)) (b : B.alg.carrier) :
    ((Obj.unitTensorIn B).comp ((Obj.tensorRightHom B w).comp (tensorFlipHom _ B))).toHom b =
      tensorElement B (scalarObj.{u,v} ℂ G) b (ULift.up (1 : ℂ)) := by
  have h₁ : (Obj.tensorRightHom B w).toHom ((Obj.unitTensorIn B).toHom b) =
      tensorElement (scalarObj.{u,v} ℂ G) B (ULift.up (1 : ℂ)) b := by
    refine (tensorMap_elem w.toHom (NonUnitalStarAlgHom.id ℂ _) (ULift.up (1 : ℂ)) b).trans ?_
    rw [hw]
    rfl
  change (tensorFlipHom _ B).toHom ((Obj.tensorRightHom B w).toHom
    ((Obj.unitTensorIn B).toHom b)) = _
  rw [h₁]
  change shrinkUp (flipMinimal (shrinkEquiv (shrinkEquiv.symm
    (minimalElementary (ULift.up (1 : ℂ) : (scalarObj.{u,v} ℂ G).alg.carrier) b)))) = _
  rw [Equiv.apply_symm_apply, flipMinimal_elementary]
  rfl

end Bost.Criterion.Gamma
