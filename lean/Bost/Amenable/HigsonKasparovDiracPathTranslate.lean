module

public import Bost.Amenable.HigsonKasparovDiracPathAction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathTranslateBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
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

include hμ in
theorem translate_pathOperatorHom (g : G) (f : C(I, DiracExtension τ hc hτ)) :
    multiplierAction (diracPathModule D hDl hDc μ hμ) g (pathOperatorHom τ hc hτ f) =
      pathOperatorHom τ hc hτ (pathExtensionAction τ hc hτ D hDl hDc μ hμ hmotion g f) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun (x : C(I, C₀(DiracBase.{u}, Fock H))) =>
    ContinuousMap.ext fun s => ?_)
  have h := DFunLike.congr_fun (congrArg Subtype.val
    (translate_extensionOperator D hDl hDc τ hc hτ hmotion (μ s g) (f s))) (x s)
  change diracAct D hDl hDc (μ s g) ((extensionOperator τ hc hτ (f s)).val
      (diracAct D hDl hDc (μ s g⁻¹) (x s))) =
    (extensionOperator τ hc hτ
      (diracExtensionAction D hDl hDc τ hc hτ hmotion (μ s g) (f s))).val (x s)
  rw [map_inv]
  exact h

end Bost.Amenable.HigsonKasparov
