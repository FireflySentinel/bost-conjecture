module

public import Definitions.LocallyCompact.HaarCrossedProduct

public import Bost.LocallyCompact.HaarAssociativity

@[expose] public section

noncomputable section
open scoped ENNReal
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

variable {α : IsometricAction 𝕜 G A} {μ : Measure G}

namespace HaarCrossedProduct

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable (a : HaarCrossedProduct α μ) : Integrable a μ :=
  L1.integrable_coeFn (show Lp A 1 μ from a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[ext] theorem ext {a b : HaarCrossedProduct α μ} (h : a =ᵐ[μ] b) : a = b :=
  Lp.ext h

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem norm_eq (a : HaarCrossedProduct α μ) : ‖a‖ = ∫ g, ‖a g‖ ∂μ :=
  L1.norm_eq_integral_norm (show Lp A 1 μ from a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_add (a b : HaarCrossedProduct α μ) : (a + b : HaarCrossedProduct α μ) =ᵐ[μ] a + b :=
  Lp.coeFn_add (show Lp A 1 μ from a) (show Lp A 1 μ from b)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_zero : (0 : HaarCrossedProduct α μ) =ᵐ[μ] (0 : G → A) :=
  Lp.coeFn_zero A 1 μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_smul (c : 𝕜) (a : HaarCrossedProduct α μ) :
    (c • a : HaarCrossedProduct α μ) =ᵐ[μ] c • (a : G → A) :=
  Lp.coeFn_smul c (show Lp A 1 μ from a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_ofIntegrable (f : G → A) (hf : Integrable f μ) :
    ofIntegrable (α := α) f hf =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

variable [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem coe_mul (a b : HaarCrossedProduct α μ) :
    (a * b : HaarCrossedProduct α μ) =ᵐ[μ] twistedConvolution α μ a b :=
  coe_ofIntegrable _ _

end HaarCrossedProduct
end Bost.LocallyCompact
