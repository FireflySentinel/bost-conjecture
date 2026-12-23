module

public import Bost.KK.InductionTensorEquivHom

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open Bost.Analytic Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

namespace Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [hClosed : IsClosed (K : Set G)]
  (A : Obj.{max u v} ℂ G) (B C : Obj.{max u v} ℂ K)

local notation "α" => A.alg.action
local notation "β" => B.alg.action
local notation "S" => MinimalTensor A.alg.carrier (Induced K B.alg.action)
local notation "M" => MinimalTensor A.alg.carrier B.alg.carrier

attribute [local instance] inducedTensorRestrictPreservesStar inducedTensorEvaluationCStar
attribute [local irreducible] spatialAmbientCStar inducedTensorRawHom minimalAction

local instance : LocallyCompactSpace K := hClosed.locallyCompactSpace

def inducedTensorEquivHomOf (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z)) :
    EquivHom (A.tensor (B.ind K)) (C.ind K) :=
  ⟨inducedTensorToHom K A B C j hj, fun g z =>
    (congrArg (inducedTensorOuterHom K A B C j hj) (inducedTensorInnerHom_equivariant K A B g z)).trans
      (inducedTensorOuterHom_equivariant K A B C j hj g (inducedTensorInnerHom K A B z))⟩

theorem inducedTensorOuterHom_injective (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z))
    (hj_inj : Function.Injective j) :
    Function.Injective (inducedTensorOuterHom K A B C j hj) :=
  inducedTensorRawHom_injective K α β j C.alg.action hj hj_inj

theorem inducedTensorEquivHomOf_injective (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z))
    (hj_inj : Function.Injective j) :
    Function.Injective (inducedTensorEquivHomOf K A B C j hj).toHom := by
  have h2 : Function.Injective (inducedTensorCarrierHom K A B) := fun _ _ h => h
  have h3 : Function.Injective (inducedTensorShrinkDown K A B) := shrinkEquiv.injective
  intro x y h
  exact h3 (h2 (inducedTensorOuterHom_injective K A B C j hj hj_inj h))

theorem inducedTensorInnerHom_elementary (a : A.alg.carrier) (f : (B.ind K).alg.carrier) :
    inducedTensorInnerHom K A B (shrinkUp (minimalElementary a f)) =
      minimalElementary (A := A.alg.carrier) (C := Induced K B.alg.action) a f :=
  show shrinkEquiv (shrinkEquiv.symm (minimalElementary a f)) = minimalElementary a f from
    Equiv.apply_symm_apply _ _

theorem inducedTensorEquivHomOf_elementary (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z))
    (a : A.alg.carrier) (f : (B.ind K).alg.carrier) (x : G) :
    (((inducedTensorEquivHomOf K A B C j hj).toHom (shrinkUp (minimalElementary a f)) :)).val x =
      j (minimalElementary (A.alg.action x⁻¹ a) (f.val x)) := by
  have h : (((inducedTensorEquivHomOf K A B C j hj).toHom (shrinkUp (minimalElementary a f)) :)).val x =
      j (inducedTensorFiber K A.alg.action B.alg.action x
        (inducedTensorInnerHom K A B (shrinkUp (minimalElementary a f)))) := by
    delta inducedTensorEquivHomOf inducedTensorToHom inducedTensorOuterHom inducedTensorRawHom
    rfl
  rw [h,inducedTensorInnerHom_elementary]
  exact congrArg j (inducedTensorFiber_elementary ..)

variable [MeasurableSpace K] [BorelSpace K] (hK : IsCompact (K : Set G))

include hK in
theorem inducedTensorOuterHom_surjective (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z))
    (hj_surj : Function.Surjective j) :
    Function.Surjective (inducedTensorOuterHom K A B C j hj) :=
  inducedTensorRawHom_surjective K α β j C.alg.action hj hK hj_surj

include hK in
theorem inducedTensorEquivHomOf_surjective (j : M →⋆ₙₐ[ℂ] C.alg.carrier)
    (hj : ∀ (k : K) (z : M),
      j (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) = C.alg.action k (j z))
    (hj_surj : Function.Surjective j) :
    Function.Surjective (inducedTensorEquivHomOf K A B C j hj).toHom := by
  have h2 : Function.Surjective (inducedTensorCarrierHom K A B) := fun y => ⟨y, rfl⟩
  have h3 : Function.Surjective (inducedTensorShrinkDown K A B) := shrinkEquiv.surjective
  exact (inducedTensorOuterHom_surjective K A B C hK j hj hj_surj).comp (h2.comp h3)

end Bost.KK.External
