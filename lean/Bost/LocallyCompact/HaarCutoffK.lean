module

public import Bost.LocallyCompact.HaarCutoff
public import Bost.LocallyCompact.HaarInvolution
public import Bost.Analytic.IdempotentKZero

@[expose] public section

noncomputable section
open scoped ZeroAtInfty NNReal
open MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.LocallyCompact

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ProperSMul G X]
variable {μ : Measure G} [IsHaarMeasure μ] [SFinite μ]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modular_mul_halfModular_inv (g : G) :
    (modularCharacter g : ℝ) * halfModular g⁻¹ = halfModular g := by
  have h : halfModular g * halfModular g⁻¹ = 1 := by
    rw [← halfModular_mul, mul_inv_cancel, halfModular, map_one, NNReal.coe_one, Real.sqrt_one]
  have hs : (halfModular g)^2 = (modularCharacter g : ℝ) :=
    Real.sq_sqrt (NNReal.coe_nonneg _)
  calc
    (modularCharacter g : ℝ) * halfModular g⁻¹ = (halfModular g)^2 * halfModular g⁻¹ := by rw [hs]
    _ = halfModular g * (halfModular g * halfModular g⁻¹) := by ring
    _ = _ := by rw [h, mul_one]

namespace HaarCutoff

variable (c : HaarCutoff (X := X) μ) (𝕜 : Type) [RCLike 𝕜]

omit [T2Space X] [μ.IsHaarMeasure] [SFinite μ] in
theorem starRepresentative_coefficient (g : G) :
    starRepresentative (zeroAtInftyAction (𝕜 := 𝕜)) (c.coefficient 𝕜) g = c.coefficient 𝕜 g := by
  ext x
  change (modularCharacter g : ℝ) • star (c.coefficient 𝕜 g⁻¹ (g⁻¹ • x)) =
    c.coefficient 𝕜 g x
  simp only [coefficient_apply, cutoffCoefficient_adjoint]
  have hs (r : ℝ) : star ((algebraMap ℝ 𝕜) r) = (algebraMap ℝ 𝕜) r := RCLike.conj_ofReal r
  rw [hs]
  rw [Algebra.smul_def, ← map_mul, ← mul_assoc, modular_mul_halfModular_inv]

theorem projection_selfAdjoint [InnerRegular μ] : star (c.projection 𝕜) = c.projection 𝕜 := by
  apply HaarCrossedProduct.ext
  let α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)
  have he : (c.projection 𝕜 : G → C₀(X, 𝕜)) =ᵐ[μ] c.coefficient 𝕜 :=
    HaarCrossedProduct.coe_ofIntegrable (α := α) (c.coefficient 𝕜) (c.integrable_coefficient 𝕜)
  have hs : starRepresentative α (c.coefficient 𝕜) =ᵐ[μ] c.coefficient 𝕜 :=
    Filter.Eventually.of_forall (c.starRepresentative_coefficient 𝕜)
  exact (HaarCrossedProduct.coe_star α μ _).trans
    ((starRepresentative_congr α μ he).trans (hs.trans he.symm))

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

end HaarCutoff

def CutoffAlgebra (𝕜 : Type) [RCLike 𝕜] (X : Type*) [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ProperSMul G X] (μ : Measure G) : Type _ :=
  HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)) μ

section CutoffAlgebra

variable (𝕜 : Type) [RCLike 𝕜]
local notation "L" => HaarCrossedProduct (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := X) (A := 𝕜)) μ

instance : NonUnitalNormedRing (CutoffAlgebra 𝕜 X μ) := inferInstanceAs (NonUnitalNormedRing L)
instance : NormedSpace 𝕜 (CutoffAlgebra 𝕜 X μ) := inferInstanceAs (NormedSpace 𝕜 L)
instance : IsScalarTower 𝕜 (CutoffAlgebra 𝕜 X μ) (CutoffAlgebra 𝕜 X μ) :=
  inferInstanceAs (IsScalarTower 𝕜 L L)
instance : SMulCommClass 𝕜 (CutoffAlgebra 𝕜 X μ) (CutoffAlgebra 𝕜 X μ) :=
  inferInstanceAs (SMulCommClass 𝕜 L L)

end CutoffAlgebra

namespace HaarCutoff

variable (c : HaarCutoff (X := X) μ) (𝕜 : Type) [RCLike 𝕜]
variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def cutoffKZero : NonUnitalK 𝕜 (I := CutoffAlgebra 𝕜 X μ) 0 :=
  idealIdempotentKZero (𝕜 := 𝕜) (A := CutoffAlgebra 𝕜 X μ)
    (c.projection 𝕜) (c.projection_idempotent 𝕜)

end HaarCutoff
end Bost.LocallyCompact
