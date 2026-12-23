module

public import Bost.Amenable.HigsonKasparovDiracPathHom

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathMotionBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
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

include hDl hDc hmotion in
theorem pathOperatorHom_mem_compact (f : C(I, DiracExtension τ hc hτ))
    (hf : ∀ s, diracQuotient τ hc hτ (f s) = 0) :
    (pathOperatorHom τ hc hτ f).val ∈ (diracPathHilbert.{u} H).compactOperators := by
  have hL : LipschitzWith 1
      (fun w : DiracExtension τ hc hτ => (extensionOperator τ hc hτ w).val) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have h : (extensionOperator τ hc hτ a).val - (extensionOperator τ hc hτ b).val =
          (extensionOperator τ hc hτ (a - b)).val :=
        ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      rw [h]
      exact norm_extensionOperator_le τ hc hτ (a - b)
  let T : C(I, C₀(DiracBase.{u}, Fock H) →L[ℂ] C₀(DiracBase.{u}, Fock H)) :=
    ⟨fun s => (extensionOperator τ hc hτ (f s)).val, hL.continuous.comp f.continuous⟩
  exact Bost.KK.Group.sectionOperator_mem_compact (diracHilbert.{u} H) T fun s =>
    (ProperExtension.mem_compactPart _ _).mp
      (extensionRepresentation_compact D hDl hDc τ hc hτ hmotion (f s) (hf s))

end Bost.Amenable.HigsonKasparov
