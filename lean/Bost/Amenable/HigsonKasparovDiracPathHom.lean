module

public import Bost.Amenable.HigsonKasparovDiracPathOperator

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathHomBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

instance diracPathHilbert_starRing : StarRing (diracPathHilbert.{u} H).adjointable :=
  Bost.KK.Suspension.adjointableStarRing (diracPathHilbert.{u} H)

def pathOperatorHom : C(I, DiracExtension τ hc hτ) →⋆ₙₐ[ℂ]
    (diracPathHilbert.{u} H).adjointable where
  toFun f := Bost.KK.Group.sectionAdjointable (diracHilbert.{u} H)
    (extensionOperatorPath τ hc hτ f)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun s =>
    DFunLike.congr_fun (congrArg Subtype.val (map_zero (extensionOperatorHom τ hc hτ)))
      (x s))
  map_add' f g := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun s =>
    DFunLike.congr_fun (congrArg Subtype.val (map_add (extensionOperatorHom τ hc hτ) (f s) (g s)))
      (x s))
  map_mul' f g := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun s =>
    DFunLike.congr_fun (congrArg Subtype.val (map_mul (extensionOperatorHom τ hc hτ) (f s) (g s)))
      (x s))
  map_smul' c f := Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun s =>
    DFunLike.congr_fun (congrArg Subtype.val (map_smul (extensionOperatorHom τ hc hτ) c (f s)))
      (x s))
  map_star' f := Subtype.ext (((diracPathHilbert.{u} H).isAdjoint_star
    (Bost.KK.Group.sectionAdjointable (diracHilbert.{u} H)
      (extensionOperatorPath τ hc hτ f))).unique fun x y => ContinuousMap.ext fun s => by
        have h := (diracHilbert.{u} H).isAdjoint_star
          (extensionOperatorHom τ hc hτ (f s))
        rw [← map_star] at h
        exact h (x s) (y s)).symm

omit [CompleteSpace H] in
theorem pathOperatorHom_apply (f : C(I, DiracExtension τ hc hτ))
    (x : C(I, C₀(DiracBase.{u}, Fock H))) (s : I) :
    (show C(I, C₀(DiracBase.{u}, Fock H)) from (pathOperatorHom τ hc hτ f).val x) s =
      (extensionOperator τ hc hτ (f s)).val (x s) := rfl

end Bost.Amenable.HigsonKasparov
