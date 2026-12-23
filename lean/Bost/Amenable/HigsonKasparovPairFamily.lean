module

public import Bost.Amenable.HigsonKasparovStagePositive

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Deformation ContinuousField

variable {F A C : Type*} [NonUnitalCStarAlgebra F] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra C]

@[instance_reducible] def closedSubalgebraCStar (S : NonUnitalStarSubalgebra ℂ F)
    [h : IsClosed (S : Set F)] : NonUnitalCStarAlgebra S :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra S (h_closed := h)

attribute [local instance] closedSubalgebraCStar

variable (ψ₀ : F →⋆ₙₐ[ℂ] A) (ψ : Time → F →⋆ₙₐ[ℂ] C) (hψ : ∀ x,Continuous fun a => ψ a x)
  (S : NonUnitalStarSubalgebra ℂ F) [IsClosed (S : Set F)]

def pairFamilyHom : S →⋆ₙₐ[ℂ] Sections A C := pairSection ψ₀ ψ hψ S

omit [IsClosed (S : Set F)] in
theorem pairFamilyHom_apply (x : S) : pairFamilyHom ψ₀ ψ hψ S x=pairSection ψ₀ ψ hψ S x := rfl

end Bost.Amenable.HigsonKasparov
