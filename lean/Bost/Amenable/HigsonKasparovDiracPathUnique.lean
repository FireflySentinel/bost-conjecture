module

public import Bost.Amenable.HigsonKasparovDiracPathLifts
public import Bost.Amenable.HigsonKasparovDiracPathCentralForm

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathUniqueBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
  (s : I) (S : AffineData H G) (hSl : ∀ x, Continuous fun g => S.linear g x)
  (hSc : Continuous S.cocycle) (hl : ∀ g, D.linear (μ s g) = S.linear g)
  (hcc : ∀ g, D.cocycle (μ s g) = S.cocycle g)

include hDl hDc hμ hmotion hl hcc in
theorem IsDiracMorphism.eqvGen
    (α β : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction S) 1)
      (diracBottTarget S hSl hSc).compacts.alg.action)
    (hα : IsDiracMorphism S hSl hSc τ hc hτ α) (hβ : IsDiracMorphism S hSl hSc τ hc hτ β) :
    Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) α β := by
  obtain ⟨q₁, hq₁, w₁, h₁⟩ := hα.exists_isCentralMorphism τ hc hτ S hSl hSc
  obtain ⟨q₂, hq₂, w₂, h₂⟩ := hβ.exists_isCentralMorphism τ hc hτ S hSl hSc
  exact diracBottMorphism_eqvGen_lifts τ hc hτ D hDl hDc μ hμ hmotion s S hSl hSc hl hcc
    q₁ q₂ hq₁ hq₂ w₁ w₂ h₁ h₂

end Bost.Amenable.HigsonKasparov
