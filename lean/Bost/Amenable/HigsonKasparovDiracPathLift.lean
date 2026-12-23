module

public import Bost.Amenable.HigsonKasparovDiracPathTranslate
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathLiftBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

def diracPathQuotient : C(I, DiracExtension τ hc hτ) →⋆ₙₐ[ℂ] C(I, HilbertAlgebra H) :=
  compLeftHom (diracQuotient τ hc hτ) (continuous_fst.comp continuous_subtype_val)

omit [CompleteSpace H] in
theorem diracPathQuotient_surjective : Function.Surjective (diracPathQuotient τ hc hτ) :=
  compLeftHom_surjective _ _ (diracQuotient_surjective τ hc hτ)

def diracPathLift : C(I, HilbertAlgebra H) → C(I, DiracExtension τ hc hτ) :=
  Function.surjInv (diracPathQuotient_surjective τ hc hτ)

omit [CompleteSpace H] in
theorem diracQuotient_diracPathLift (a : C(I, HilbertAlgebra H)) (s : I) :
    diracQuotient τ hc hτ (diracPathLift τ hc hτ a s) = a s :=
  DFunLike.congr_fun (Function.surjInv_eq (diracPathQuotient_surjective τ hc hτ) a) s

end Bost.Amenable.HigsonKasparov
