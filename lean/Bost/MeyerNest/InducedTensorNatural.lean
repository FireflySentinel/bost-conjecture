module

public import Bost.KK.InductionTensorEquivHomBijective
public import Bost.MeyerNest.ClosedInductionFunctor
public import Bost.KK.External.UnitTensorCollapse

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.Analytic Bost.Statement
open Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [hK : IsClosed (K : Set G)]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

attribute [local irreducible] spatialAmbientCStar minimalAction

theorem tensor_shrinkUp_ext {A D C : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace D] [NonUnitalCStarAlgebra C]
    {f h : External.Tensor A D →⋆ₙₐ[ℂ] C}
    (H : ∀ a d, f (shrinkUp (minimalElementary a d)) = h (shrinkUp (minimalElementary a d))) : f = h := by
  have he : f.comp (shrinkUp : MinimalTensor A D →⋆ₙₐ[ℂ] External.Tensor A D) =
      h.comp (shrinkUp : MinimalTensor A D →⋆ₙₐ[ℂ] External.Tensor A D) :=
    minimalMap_ext fun a d => H a d
  apply NonUnitalStarAlgHom.ext
  intro z
  have := DFunLike.congr_fun he (shrinkDown z)
  change f (shrinkUp (shrinkDown z)) = h (shrinkUp (shrinkDown z)) at this
  rwa [show shrinkUp (shrinkDown z) = z from Equiv.symm_apply_apply _ _] at this

theorem inducedTensor_natural_of_elementary (A A' : Obj.{max u v} ℂ G) (B C C' : Obj.{max u v} ℂ K)
    (F : EquivHom (A.tensor (B.ind K)) (C.ind K)) (F' : EquivHom (A'.tensor (B.ind K)) (C'.ind K))
    (φ : A.alg.carrier → B.alg.carrier → C.alg.carrier)
    (φ' : A'.alg.carrier → B.alg.carrier → C'.alg.carrier)
    (hF : ∀ (a : A.alg.carrier) (f : (B.ind K).alg.carrier) (x : G),
      ((F.toHom (shrinkUp (minimalElementary a f)) :)).val x = φ (A.alg.action x⁻¹ a) (f.val x))
    (hF' : ∀ (a : A'.alg.carrier) (f : (B.ind K).alg.carrier) (x : G),
      ((F'.toHom (shrinkUp (minimalElementary a f)) :)).val x = φ' (A'.alg.action x⁻¹ a) (f.val x))
    (g : EquivHom A A') (h : EquivHom C C')
    (H : ∀ a b, h.toHom (φ a b) = φ' (g.toHom a) b) :
    (Obj.tensorRightHom (B.ind K) g).comp F' = F.comp (ClosedInduction.indHom K h) := by
  have he : F'.toHom.comp (Obj.tensorRightHom (B.ind K) g).toHom =
      (ClosedInduction.indHom K h).toHom.comp F.toHom := by
    refine tensor_shrinkUp_ext fun a f => ?_
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    change ((F'.toHom (External.tensorMap g.toHom (NonUnitalStarAlgHom.id ℂ _)
        (shrinkUp (minimalElementary a f))) :)).val x =
      h.toHom (((F.toHom (shrinkUp (minimalElementary a f)) :)).val x)
    exact (congrArg (fun w => ((F'.toHom w :)).val x)
        (External.tensorMap_elem g.toHom (NonUnitalStarAlgHom.id ℂ _) a f)).trans
      ((hF' (g.toHom a) f x).trans
        ((congrArg (fun t => φ' t (f.val x)) (g.equivariant x⁻¹ a).symm).trans
          ((H (A.alg.action x⁻¹ a) (f.val x)).symm.trans (congrArg h.toHom (hF a f x).symm))))
  apply EquivHom.ext
  intro z
  exact DFunLike.congr_fun he z

theorem inducedTensor_unit_of_elementary (B C : Obj.{max u v} ℂ K)
    (F : EquivHom ((Obj.unit : Obj.{max u v} ℂ G).tensor (B.ind K)) (C.ind K))
    (φ : (Obj.unit : Obj.{max u v} ℂ G).alg.carrier → B.alg.carrier → C.alg.carrier)
    (hF : ∀ (a : (Obj.unit : Obj.{max u v} ℂ G).alg.carrier) (f : (B.ind K).alg.carrier) (x : G),
      ((F.toHom (shrinkUp (minimalElementary a f)) :)).val x =
        φ ((Obj.unit : Obj.{max u v} ℂ G).alg.action x⁻¹ a) (f.val x))
    (h : EquivHom B C) (H : ∀ (a : CUnit.{max u v}) b, φ a b = h.toHom (a.down • b)) :
    F = (Obj.unitTensorOut (B.ind K)).comp (ClosedInduction.indHom K h) := by
  have key : ∀ (a : (Obj.unit : Obj.{max u v} ℂ G).alg.carrier) (f : (B.ind K).alg.carrier),
      F.toHom (shrinkUp (minimalElementary a f)) =
        (ClosedInduction.indHom K h).toHom
          ((Obj.unitTensorOut (B.ind K)).toHom (shrinkUp (minimalElementary a f))) := by
    intro a f
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    have hf : (Obj.unitTensorOut (B.ind K)).toHom (shrinkUp (minimalElementary a f)) = a.down • f :=
      External.unitTensorInverse_elem (B.ind K).alg.carrier a f
    refine (hF a f x).trans ((H a (f.val x)).trans ?_)
    exact congrArg (fun w : (B.ind K).alg.carrier => h.toHom (w.val x)) hf.symm
  have he : F.toHom =
      (ClosedInduction.indHom K h).toHom.comp (Obj.unitTensorOut (B.ind K)).toHom :=
    tensor_shrinkUp_ext key
  apply EquivHom.ext
  intro z
  exact DFunLike.congr_fun he z

end Bost.MeyerNest
