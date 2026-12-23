module

public import Bost.Amenable.HigsonKasparovDiracPathMotion

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathActionBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

variable {G : Type v} [Group G] [TopologicalSpace G] {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [BaireSpace Γ] [SeparableSpace H]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))

def pathExtensionAction : Bost.IsometricAction ℂ G C(I, DiracExtension τ hc hτ) :=
  pullbackFamilyAction (diracExtensionAction D hDl hDc τ hc hτ hmotion)
    (diracExtensionAction_stronglyContinuous D hDl hDc τ hc hτ hmotion) μ hμ

theorem pathExtensionAction_apply (g : G) (f : C(I, DiracExtension τ hc hτ)) (r : I) :
    pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion g f r =
      diracExtensionAction D hDl hDc τ hc hτ hmotion (μ r g) (f r) :=
  pullbackFamilyAction_apply (diracExtensionAction D hDl hDc τ hc hτ hmotion)
    (diracExtensionAction_stronglyContinuous D hDl hDc τ hc hτ hmotion) μ hμ g f r

end Bost.Amenable.HigsonKasparov
