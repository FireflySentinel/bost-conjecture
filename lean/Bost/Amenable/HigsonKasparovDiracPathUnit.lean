module

public import Bost.Amenable.HigsonKasparovDiracPathBott
public import Bost.Amenable.Asymptotic.FiberUnit

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathUnitBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
  (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)

def diracEndpointLift (a : HilbertAlgebra H) : DiracExtension τ hc hτ :=
  diracPathLift τ hc hτ (ContinuousMap.const I a) s

omit [CompleteSpace H] [SeparableSpace H] in
theorem diracQuotient_diracEndpointLift (a : HilbertAlgebra H) :
    diracQuotient τ hc hτ (diracEndpointLift τ hc hτ s a) = a :=
  diracQuotient_diracPathLift τ hc hτ _ s

def diracEndpointUnit
    (w : QuasicentralUnit (diracPathObj D hDl hDc μ hμ).compacts.alg.action
      (diracPathObj D hDl hDc μ hμ).compactsInclusion
      (range (diracPathSection τ hc hτ D hDl hDc μ hμ))) :
    QuasicentralUnit (diracBottTarget S hSl hSc).compacts.alg.action
      (diracBottTarget S hSl hSc).compactsInclusion
      (range fun a => diracBottOperator S hSl hSc τ hc hτ (diracEndpointLift τ hc hτ s a)) :=
  (diracPathFiber D hDl hDc μ hμ s S hSl hSc hl hcc).quasicentralUnit w (by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, mem_range_self (ContinuousMap.const I a),
      operatorHom_diracPathOp τ hc hτ D hDl hDc μ hμ s S hSl hSc hl hcc
        (diracPathLift τ hc hτ (ContinuousMap.const I a))⟩)

end Bost.Amenable.HigsonKasparov
