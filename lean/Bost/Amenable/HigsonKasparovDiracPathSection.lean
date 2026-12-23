module

public import Bost.Amenable.HigsonKasparovDiracPathLift
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local instance diracPathSectionBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)

variable {G : Type v} [Group G] [TopologicalSpace G] [SeparableSpace H]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (hμl : ∀ s g, D.linear (μ s g) = A.linear g)
  (hμc : ∀ s g, D.cocycle (μ s g) = s.val • A.cocycle g)

def diracPathOp : C(I, DiracExtension τ hc hτ) →⋆ₙₐ[ℂ]
    (diracPathObj D hDl hDc μ hμ).module.hilbert.adjointable :=
  pathOperatorHom τ hc hτ

omit [IsTopologicalGroup Γ] [BaireSpace Γ] in
theorem continuous_diracPathOp : Continuous (diracPathOp τ hc hτ D hDl hDc μ hμ) := by
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).path.alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).path.admissible.2.1⟩
  let : CStarAlgebra (diracPathObj D hDl hDc μ hμ).module.hilbert.adjointable :=
    Bost.Analytic.HilbertModule.complexAdjointable _
  exact AddMonoidHomClass.continuous_of_bound (diracPathOp τ hc hτ D hDl hDc μ hμ) 1 fun f =>
    (NonUnitalStarAlgHom.norm_apply_le (diracPathOp τ hc hτ D hDl hDc μ hμ) f).trans_eq
      (one_mul _).symm

include hmotion in
theorem diracPathOp_mem_range (f : C(I, DiracExtension τ hc hτ))
    (hf : ∀ r, diracQuotient τ hc hτ (f r) = 0) :
    diracPathOp τ hc hτ D hDl hDc μ hμ f ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion :=
  ((diracPathObj D hDl hDc μ hμ).mem_range_compactsInclusion _).mpr
    (pathOperatorHom_mem_compact τ hc hτ D hDl hDc hmotion f hf)

include hmotion in
theorem diracPathOp_sub_mem_range (x y : C(I, DiracExtension τ hc hτ))
    (h : ∀ r, diracQuotient τ hc hτ (x r) = diracQuotient τ hc hτ (y r)) :
    diracPathOp τ hc hτ D hDl hDc μ hμ x - diracPathOp τ hc hτ D hDl hDc μ hμ y ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
  rw [← map_sub]
  exact diracPathOp_mem_range τ hc hτ D hDl hDc μ hμ hmotion _ fun r => by
    rw [ContinuousMap.sub_apply, map_sub, h, sub_self]

def diracPathSection (a : C(I, HilbertAlgebra H)) :
    (diracPathObj D hDl hDc μ hμ).module.hilbert.adjointable :=
  diracPathOp τ hc hτ D hDl hDc μ hμ (diracPathLift τ hc hτ a)

include hmotion in
theorem diracPathSection_mul (a b : C(I, HilbertAlgebra H)) :
    diracPathSection τ hc hτ D hDl hDc μ hμ (a * b) -
        diracPathSection τ hc hτ D hDl hDc μ hμ a * diracPathSection τ hc hτ D hDl hDc μ hμ b ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
  unfold diracPathSection
  rw [← map_mul]
  exact diracPathOp_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion _ _ fun r => by
    rw [ContinuousMap.mul_apply, map_mul, diracQuotient_diracPathLift,
      diracQuotient_diracPathLift, diracQuotient_diracPathLift, ContinuousMap.mul_apply]

include hmotion in
theorem diracPathSection_add (a b : C(I, HilbertAlgebra H)) :
    diracPathSection τ hc hτ D hDl hDc μ hμ (a + b) -
        (diracPathSection τ hc hτ D hDl hDc μ hμ a +
          diracPathSection τ hc hτ D hDl hDc μ hμ b) ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
  unfold diracPathSection
  rw [← map_add]
  exact diracPathOp_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion _ _ fun r => by
    rw [ContinuousMap.add_apply, map_add, diracQuotient_diracPathLift,
      diracQuotient_diracPathLift, diracQuotient_diracPathLift, ContinuousMap.add_apply]

include hmotion in
theorem diracPathSection_smul (c : ℂ) (a : C(I, HilbertAlgebra H)) :
    diracPathSection τ hc hτ D hDl hDc μ hμ (c • a) -
        c • diracPathSection τ hc hτ D hDl hDc μ hμ a ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
  unfold diracPathSection
  rw [← map_smul]
  exact diracPathOp_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion _ _ fun r => by
    rw [ContinuousMap.smul_apply, map_smul, diracQuotient_diracPathLift,
      diracQuotient_diracPathLift, ContinuousMap.smul_apply]

include hmotion in
theorem diracPathSection_star (a : C(I, HilbertAlgebra H)) :
    diracPathSection τ hc hτ D hDl hDc μ hμ (star a) -
        star (diracPathSection τ hc hτ D hDl hDc μ hμ a) ∈
      range (diracPathObj D hDl hDc μ hμ).compactsInclusion := by
  unfold diracPathSection
  rw [← map_star]
  exact diracPathOp_sub_mem_range τ hc hτ D hDl hDc μ hμ hmotion _ _ fun r => by
    rw [ContinuousMap.star_apply, map_star, diracQuotient_diracPathLift,
      diracQuotient_diracPathLift, ContinuousMap.star_apply]

omit [IsTopologicalGroup Γ] [BaireSpace Γ] in
theorem isSeparable_range_diracPathSection :
    IsSeparable (range (diracPathSection τ hc hτ D hDl hDc μ hμ)) := by
  have : SeparableSpace (DiracExtension τ hc hτ) := diracExtension_separable τ hc hτ
  have : SecondCountableTopology (DiracExtension τ hc hτ) :=
    UniformSpace.secondCountable_of_separable _
  refine (isSeparable_range (continuous_diracPathOp τ hc hτ D hDl hDc μ hμ)).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rfl⟩

end Bost.Amenable.HigsonKasparov
