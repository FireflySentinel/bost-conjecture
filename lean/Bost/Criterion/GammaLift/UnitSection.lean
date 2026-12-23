module

public import Bost.Criterion.Gamma.TensorMorHom
public import Bost.KK.Excision.Essential

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Gamma OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def projectionUnit (X : Obj.{u} ℂ G) (p : X.alg.carrier) (hp : p * p = p) (hps : star p = p)
    (hX : ∀ (g : G) (x : X.alg.carrier), X.alg.action g x = x) :
    EquivHom (Obj.unit : Obj.{u} ℂ G) X where
  toHom :=
    { toFun := fun a => (show ULift.{u} ℂ from a).down • p
      map_zero' := by
        change (0 : ℂ) • p = 0
        exact zero_smul _ _
      map_add' := fun a b => add_smul (show ULift.{u} ℂ from a).down
        (show ULift.{u} ℂ from b).down p
      map_mul' := fun a b => by
        change ((show ULift.{u} ℂ from a).down * (show ULift.{u} ℂ from b).down) • p =
          ((show ULift.{u} ℂ from a).down • p) * ((show ULift.{u} ℂ from b).down • p)
        rw [smul_mul_smul_comm, hp]
      map_smul' := fun r a => by
        change (r * (show ULift.{u} ℂ from a).down) • p =
          r • ((show ULift.{u} ℂ from a).down • p)
        exact mul_smul _ _ _
      map_star' := fun a => by
        change star (show ULift.{u} ℂ from a).down • p =
          star ((show ULift.{u} ℂ from a).down • p)
        rw [star_smul, hps] }
  equivariant g _ := (hX g _).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem projectionUnit_one (X : Obj.{u} ℂ G) (p : X.alg.carrier) (hp : p * p = p)
    (hps : star p = p) (hX : ∀ (g : G) (x : X.alg.carrier), X.alg.action g x = x) :
    (projectionUnit X p hp hps hX).toHom
      (ULift.up (1 : ℂ) : (Obj.unit : Obj.{u} ℂ G).alg.carrier) = p :=
  one_smul ℂ p

def elementSection (B : Obj.{u} ℂ G) {X : Obj.{u} ℂ G}
    (r : EquivHom (Obj.unit : Obj.{u} ℂ G) X) : EquivHom B (B.tensor X) :=
  (Obj.unitTensorIn B).comp ((tensorFlipHom Obj.unit B).comp (tensorLeftMap B r))

theorem rightUnit_inv_tensorMor (B : Obj.{u} ℂ G) {X : Obj.{u} ℂ G}
    (r : EquivHom (Obj.unit : Obj.{u} ℂ G) X) :
    (rightUnit B).inv ≫ tensorMor (ofHom r) B = ofHom (elementSection B r) := by
  have h : (rightUnit B).inv =
      ofHom (Obj.unitTensorIn B) ≫ ofHom (tensorFlipHom Obj.unit B) := by
    change (tensorRightUnitIso B).inv ≫ (tensorFlipIso B Obj.unit).inv = _
    refine congrArg (ofHom (Obj.unitTensorIn B) ≫ ·) ?_
    rw [← Category.comp_id (tensorFlipIso B Obj.unit).inv, ← tensorFlip_flip B Obj.unit,
      Iso.inv_hom_id_assoc]
    rfl
  rw [h, tensorMor_ofHom, Category.assoc, elementSection, ofHom_comp, ofHom_comp]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem elementSection_apply (B : Obj.{u} ℂ G) {X : Obj.{u} ℂ G}
    (r : EquivHom (Obj.unit : Obj.{u} ℂ G) X) (d : B.alg.carrier) :
    (elementSection B r).toHom d =
      External.shrinkUp (minimalElementary d
        (r.toHom (ULift.up (1 : ℂ) : (Obj.unit : Obj.{u} ℂ G).alg.carrier))) := by
  have h : (tensorFlipHom Obj.unit B).toHom ((Obj.unitTensorIn B).toHom d) =
      External.shrinkUp (minimalElementary d
        (ULift.up (1 : ℂ) : (Obj.unit : Obj.{u} ℂ G).alg.carrier)) := by
    change External.shrinkUp (flipMinimal (External.shrinkDown
      (External.shrinkUp (External.unitElementary B.alg.carrier d)))) = _
    exact congrArg External.shrinkUp ((congrArg flipMinimal
      (External.shrinkEquiv.apply_symm_apply _)).trans (flipMinimal_elementary _ _))
  exact (congrArg (tensorLeftMap B r).toHom h).trans (tensorLeftMap_elementary B r _ _)

end Bost.Criterion.GammaLift
