module

public import Bost.Amenable.HigsonKasparovDiracPath

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathOperatorBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

def extensionOperatorHom : DiracExtension τ hc hτ →⋆ₙₐ[ℂ] (diracHilbert.{u} H).adjointable where
  toFun f := extensionOperator τ hc hτ f
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ =>
    ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star' f := Subtype.ext
    (((diracHilbert.{u} H).isAdjoint_star (extensionOperator τ hc hτ f)).unique
      (show (diracHilbert.{u} H).IsAdjoint (extensionOperator τ hc hτ f).val
          (extensionOperator τ hc hτ (star f)).val from
        Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ) fun y => by
          have he : operatorPath.{u} (star f).val.2 y = adjoint (operatorPath f.val.2 y) := rfl
          rw [he]
          exact Bost.Amenable.isAdjoint_adjoint _)).symm

omit [CompleteSpace H] in
theorem continuous_extensionOperatorHom : Continuous (extensionOperatorHom τ hc hτ) := by
  have h : LipschitzWith 1 (extensionOperatorHom τ hc hτ) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_extensionOperator_le τ hc hτ (a - b)
  exact h.continuous

def extensionOperatorPath (f : C(I, DiracExtension τ hc hτ)) :
    C(I, (diracHilbert.{u} H).adjointable) :=
  ⟨fun s => extensionOperatorHom τ hc hτ (f s),
    (continuous_extensionOperatorHom τ hc hτ).comp f.continuous⟩

end Bost.Amenable.HigsonKasparov
