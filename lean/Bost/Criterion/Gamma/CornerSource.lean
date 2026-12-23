module

public import Bost.Criterion.Gamma.CornerSourceIso
public import Bost.Criterion.Gamma.CornerSourceApply
public import Bost.Criterion.Gamma.CornerRegular
public import Bost.Criterion.Gamma.CornerDiag

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder

local notation "H" => essentialHilbert D

local notation "ρ" => essentialCoefficient D

local notation "K₀" => cornerHilbert μ D

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] [SFinite μ] in
theorem source_homogeneous (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert μ D →L[ℂ] cornerHilbert μ D)) (m : EquivHom D K)
    (hsecond : ∀ (d : D.alg.carrier) (z : essentialHilbert D),
      σ' (m.toHom d) (cornerSecond μ D z) = cornerSecond μ D (essentialCoefficient D d z))
    (hfirst : ∀ (d : D.alg.carrier) (y : Lp (essentialHilbert D) 2 μ),
      σ' (m.toHom d) (cornerFirst μ D y) = 0)
    (g : G) (a : D.alg.carrier) (F : Lp K₀ 2 μ) :
    (haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ')).homogeneous g (m.toHom a) F =
      sourceIsometry μ D ((haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).homogeneous g a
        (sourceCoisometry μ D F)) := by
  change haarRegularDiagonal K.alg.action μ σ'.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ') (m.toHom a) (haarRegularShift (𝕜 := ℂ) μ g F) =
    (cornerSecond μ D).compLpL 2 μ (haarRegularDiagonal D.alg.action μ
      (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)) a
      (haarRegularShift (𝕜 := ℂ) μ g (sourceCoisometry μ D F)))
  have hadj : (sourceCoisometry μ D F : G → H) =ᵐ[μ]
      fun t => adjoint (cornerSecond μ D) (F t) :=
    (adjoint (cornerSecond μ D)).coeFn_compLpL (p := 2) (μ := μ) F
  refine Lp.ext ?_
  filter_upwards [haarRegularDiagonal_ae K.alg.action μ σ'.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le σ') (m.toHom a) (haarRegularShift (𝕜 := ℂ) μ g F),
    haarRegularShift_ae (𝕜 := ℂ) μ g F,
    (cornerSecond μ D).coeFn_compLpL (p := 2) (μ := μ) (haarRegularDiagonal D.alg.action μ
      (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)) a
      (haarRegularShift (𝕜 := ℂ) μ g (sourceCoisometry μ D F))),
    haarRegularDiagonal_ae D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D)) a
      (haarRegularShift (𝕜 := ℂ) μ g (sourceCoisometry μ D F)),
    haarRegularShift_ae (𝕜 := ℂ) μ g (sourceCoisometry μ D F),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae hadj]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  change σ' (K.alg.action t⁻¹ (m.toHom a)) (F (g⁻¹ * t)) =
    cornerSecond μ D (ρ (D.alg.action t⁻¹ a) (adjoint (cornerSecond μ D) (F (g⁻¹ * t))))
  rw [← m.equivariant, sourceCorner_apply μ D K σ' m hsecond hfirst]

end Bost.Criterion.Gamma
