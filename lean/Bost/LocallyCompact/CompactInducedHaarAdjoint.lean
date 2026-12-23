module

public import Bost.LocallyCompact.CompactInducedHaarKernel
public import Bost.LocallyCompact.HaarInvolution

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

def inducedHaarKernelWeight (x y : G) : ℝ := Real.sqrt (modularCharacter (y * x⁻¹) : ℝ)

omit [T2Space G] in
@[simp] theorem inducedHaarKernelWeight_self (x : G) : inducedHaarKernelWeight x x = 1 := by
  simp [inducedHaarKernelWeight]

omit [T2Space G] in
theorem inducedHaarKernelWeight_mul (x y z : G) :
    inducedHaarKernelWeight x y * inducedHaarKernelWeight y z = inducedHaarKernelWeight x z := by
  rw [inducedHaarKernelWeight, inducedHaarKernelWeight, mul_comm, ← Real.sqrt_mul (NNReal.coe_nonneg _),
    ← NNReal.coe_mul, ← map_mul, inducedHaarKernelWeight]
  congr 3
  simp [mul_assoc]

omit [T2Space G] in
theorem inducedHaarKernelWeight_modular (x y : G) :
    inducedHaarKernelWeight x y * (modularCharacter (x * y⁻¹) : ℝ) = inducedHaarKernelWeight y x := by
  have h : inducedHaarKernelWeight y x * inducedHaarKernelWeight y x = (modularCharacter (x * y⁻¹) : ℝ) :=
    Real.mul_self_sqrt (NNReal.coe_nonneg _)
  rw [← h, ← mul_assoc, inducedHaarKernelWeight_mul, inducedHaarKernelWeight_self, one_mul]

variable {𝕜 A : Type*} [RCLike 𝕜] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [StarRing A] [CStarRing A] [StarModule ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]
    [inducedRealSpace : NormedSpace ℝ (CompactInducedCoefficients β)]

local instance : Module ℝ (CompactInducedCoefficients β) := inducedRealSpace.toModule

variable [IsScalarTower ℝ 𝕜 (CompactInducedCoefficients β)]
    [IsScalarTower ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]
    [SMulCommClass ℝ (CompactInducedCoefficients β) (CompactInducedCoefficients β)]

local notation "D" => CompactInducedCoefficients β

def compactInducedHaarHalfDensityKernel (f : G → D) (x y : G) : A :=
  inducedHaarKernelWeight x y • compactInducedHaarKernel β f x y

omit [SecondCountableTopology G] [StarModule ℝ A] [IsScalarTower ℝ 𝕜 D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] in
omit [T2Space G] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem compactInducedHaarHalfDensityKernel_convolution (μ : Measure G) [IsMulLeftInvariant μ]
    (f k : G → D) (x y : G)
    (hf : Integrable (fun h => f h * compactInducedCoefficientAction β h (k (h⁻¹ * (x * y⁻¹)))) μ) :
    compactInducedHaarHalfDensityKernel β (twistedConvolution (compactInducedCoefficientAction β) μ f k) x y =
      ∫ z, compactInducedHaarHalfDensityKernel β f x z * compactInducedHaarHalfDensityKernel β k z y ∂μ.inv := by
  rw [compactInducedHaarHalfDensityKernel, compactInducedHaarKernel_convolution β μ f k x y hf, ← integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change inducedHaarKernelWeight x y • (compactInducedHaarKernel β f x z * compactInducedHaarKernel β k z y) =
    (inducedHaarKernelWeight x z • compactInducedHaarKernel β f x z) *
      (inducedHaarKernelWeight z y • compactInducedHaarKernel β k z y)
  rw [smul_mul_smul_comm, inducedHaarKernelWeight_mul]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [CompleteSpace A] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] in
omit [T2Space G] in
theorem compactInducedHaarHalfDensityKernel_star (f : G → D) (x y : G) :
    compactInducedHaarHalfDensityKernel β (starRepresentative (compactInducedCoefficientAction β) f) x y =
      star (compactInducedHaarHalfDensityKernel β f y x) := by
  have hxy : (x * y⁻¹)⁻¹ = y * x⁻¹ := by rw [mul_inv_rev, inv_inv]
  have hy : (x * y⁻¹)⁻¹ * x = y := by rw [hxy, mul_assoc, inv_mul_cancel, mul_one]
  have hrep (g : G) : starRepresentative (compactInducedCoefficientAction β) f g =
      (algebraMap ℝ 𝕜 (modularCharacter g : ℝ)) • compactInducedCoefficientAction β g (star (f g⁻¹)) := by
    unfold starRepresentative
    exact (algebraMap_smul 𝕜 (modularCharacter g : ℝ) (compactInducedCoefficientAction β g (star (f g⁻¹)))).symm
  have he : compactInducedHaarKernel β (starRepresentative (compactInducedCoefficientAction β) f) x y =
      (modularCharacter (x * y⁻¹) : ℝ) • star (compactInducedHaarKernel β f y x) := by
    let r : ℝ := modularCharacter (x * y⁻¹)
    let a : D := compactInducedCoefficientAction β (x * y⁻¹) (star (f ((x * y⁻¹)⁻¹)))
    have ha : a.val x = star (compactInducedHaarKernel β f y x) := by
      change star (f ((x * y⁻¹)⁻¹)).val ((x * y⁻¹)⁻¹ * x) = _
      rw [hy, hxy]
      rfl
    unfold compactInducedHaarKernel
    rw [hrep]
    calc
      _ = (algebraMap ℝ 𝕜 r) • a.val x := rfl
      _ = r • a.val x := algebraMap_smul 𝕜 r _
      _ = _ := congrArg (r • ·) ha
  change inducedHaarKernelWeight x y •
    compactInducedHaarKernel β (starRepresentative (compactInducedCoefficientAction β) f) x y =
      star (inducedHaarKernelWeight y x • compactInducedHaarKernel β f y x)
  rw [he, smul_smul, inducedHaarKernelWeight_modular,
    star_smul (inducedHaarKernelWeight y x) (compactInducedHaarKernel β f y x)]
  rfl

end Bost.LocallyCompact
