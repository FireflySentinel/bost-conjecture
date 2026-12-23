module

public import Bost.KK.InductionTensorEquivHomBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open Bost.Analytic Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

namespace Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [hClosed : IsClosed (K : Set G)]
  (A : Obj.{max u v} ℂ G) (B : Obj.{max u v} ℂ K)

local notation "M" => MinimalTensor A.alg.carrier B.alg.carrier

attribute [local instance] inducedTensorRestrictPreservesStar
attribute [local irreducible] spatialAmbientCStar inducedTensorRawHom

local instance : LocallyCompactSpace K := hClosed.locallyCompactSpace

def inducedTensorShrinkUp : M →⋆ₙₐ[ℂ] ((A.res K).tensor B).alg.carrier := shrinkUp

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] hClosed in
theorem inducedTensorShrinkUp_equivariant (k : K) (z : M) :
    inducedTensorShrinkUp K A B (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) =
      ((A.res K).tensor B).alg.action k (inducedTensorShrinkUp K A B z) := by
  change shrinkEquiv.symm (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k z) =
    shrinkEquiv.symm (minimalAction (A.alg.action.restrict K.subtype) B.alg.action k
      (shrinkEquiv (shrinkEquiv.symm z)))
  rw [Equiv.apply_symm_apply]

def inducedTensorEquivHom : EquivHom (A.tensor (B.ind K)) (((A.res K).tensor B).ind K) :=
  inducedTensorEquivHomOf K A B ((A.res K).tensor B) (inducedTensorShrinkUp K A B)
    (inducedTensorShrinkUp_equivariant K A B)

theorem inducedTensorEquivHom_elementary (a : A.alg.carrier) (f : (B.ind K).alg.carrier) (x : G) :
    (((inducedTensorEquivHom K A B).toHom (shrinkUp (minimalElementary a f)) :)).val x =
      inducedTensorShrinkUp K A B (minimalElementary (A.alg.action x⁻¹ a) (f.val x)) := by
  delta inducedTensorEquivHom
  exact inducedTensorEquivHomOf_elementary K A B ((A.res K).tensor B) (inducedTensorShrinkUp K A B)
    (inducedTensorShrinkUp_equivariant K A B) a f x

theorem inducedTensorEquivHom_injective :
    Function.Injective (inducedTensorEquivHom K A B).toHom :=
  inducedTensorEquivHomOf_injective K A B ((A.res K).tensor B) (inducedTensorShrinkUp K A B)
    (inducedTensorShrinkUp_equivariant K A B) shrinkEquiv.symm.injective

variable [MeasurableSpace K] [BorelSpace K] (hK : IsCompact (K : Set G))

include hK in
theorem inducedTensorEquivHom_surjective :
    Function.Surjective (inducedTensorEquivHom K A B).toHom :=
  inducedTensorEquivHomOf_surjective K A B ((A.res K).tensor B) hK (inducedTensorShrinkUp K A B)
    (inducedTensorShrinkUp_equivariant K A B) shrinkEquiv.symm.surjective

include hK in
def inducedTensorIso : A.tensor (B.ind K) ≅ ((A.res K).tensor B).ind K :=
  Bost.MeyerNest.KKCone.isoOfBijective (inducedTensorEquivHom K A B)
    ⟨inducedTensorEquivHom_injective K A B, inducedTensorEquivHom_surjective K A B hK⟩

include hK in
theorem inducedTensor_isZero (μ : Measure K) [IsHaarMeasure μ] (h : IsZero (A.res K)) :
    IsZero (A.tensor (B.ind K)) :=
  (Obj.ind_isZero K μ ((A.res K).tensor B)
    (tensorObj_isZero_left B (A.res K) h)).of_iso (inducedTensorIso K A B hK)

end Bost.KK.External
