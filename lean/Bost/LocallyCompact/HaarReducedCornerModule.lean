module

public import Bost.LocallyCompact.ReducedCrossedProduct
public import Bost.Analytic.CornerHilbertModule

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set
open scoped CStarAlgebra

namespace Bost.LocallyCompact

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [StarRing A] [CStarRing A] [StarModule ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (ρ : A →ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a))

local notation "V" => HaarL2 (H := H) μ
local notation "L" => V →L[ℂ] V
local notation "P" => haarRegularCovariant α μ ρ hρ
local notation "S" => reducedHaarStarSubalgebra α μ ρ hρ hstar

omit [T2Space G] [LocallyCompactSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A]
    [IsScalarTower ℝ ℂ H] [μ.InnerRegular] [SFinite μ] in
include hstar in
theorem regularProjection_selfAdjoint {q : A} (hq : IsSelfAdjoint q) :
    IsSelfAdjoint ((P).representation q) :=
  (haarRegularCovariant_star_representation α μ ρ hρ hstar q).trans (congrArg ((P).representation) hq.star_eq)

omit [StarModule ℝ A] in
theorem isClosed_regularAlgebra : IsClosed (S : Set L) := isClosed_closure

def regularCornerHilbertModule (p q : A) (hq : IsSelfAdjoint q) :
    Analytic.HilbertModule ℂ (Analytic.restrictedCoefficientCorner ((P).representation q)
      (regularProjection_selfAdjoint α μ ρ hρ hstar hq) S) :=
  Analytic.restrictedRectangularHilbertModule ((P).representation p) ((P).representation q)
    (regularProjection_selfAdjoint α μ ρ hρ hstar hq) S (isClosed_regularAlgebra α μ ρ hρ hstar)

section Compression

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

def compressCLM (p q : A) : A →L[ℂ] A :=
  ((ContinuousLinearMap.mul ℂ A).flip q).comp (ContinuousLinearMap.mul ℂ A p)

omit [T2Space G] [LocallyCompactSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarRing A] [CStarRing A]
    [StarModule ℝ A] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [α.PreservesStar] [μ.InnerRegular]
    [SFinite μ] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private theorem regularCompression_homogeneous (p q : A) (hq : ∀ g, α g q = q) (g : G) (a : A) :
    (P).homogeneous g (p*a*q) = (P).representation p * (P).homogeneous g a * (P).representation q := by
  rw [Analytic.CovariantRepresentation.homogeneous, map_mul, map_mul]
  simp only [Analytic.CovariantRepresentation.homogeneous, mul_assoc]
  rw [(P).covariant g q, hq]

omit [StarRing A] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] [μ.InnerRegular] in
omit [IsScalarTower ℝ ℂ A] in
theorem regularCompression_integrated (p q : A) (hq : ∀ g, α g q = q) (f : HaarCrossedProduct α μ) :
    (P).integratedFunction μ (fun g => p * f g * q) ((compressCLM p q).integrable_comp f.integrable) =
      (P).representation p * (P).integratedHaarAlgHom μ f * (P).representation q := by
  apply ContinuousLinearMap.ext
  intro x
  change (∫ g, (P).homogeneous g (p*f g*q) x ∂μ) =
    (P).representation p (∫ g, (P).homogeneous g (f g) ((P).representation q x) ∂μ)
  rw [← ((P).representation p).integral_comp_comm
    ((P).integrable_homogeneous_apply μ f.integrable ((P).representation q x))]
  exact integral_congr_ae (ae_of_all _ fun g => DFunLike.congr_fun
    (regularCompression_homogeneous α μ ρ hρ p q hq g (f g)) x)

variable (p q : A) (hp : p*p = p) (hq : q*q = q) (hqInv : ∀ g, α g q = q)

local notation "E" => Analytic.restrictedRectangularCorner
  (Analytic.CovariantRepresentation.representation (haarRegularCovariant α μ ρ hρ) p)
  (Analytic.CovariantRepresentation.representation (haarRegularCovariant α μ ρ hρ) q) S

def compressHaarCoefficients (f : HaarCrossedProduct α μ) : HaarCrossedProduct α μ :=
  HaarCrossedProduct.ofIntegrable (fun g => p*f g*q) ((compressCLM p q).integrable_comp f.integrable)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarRing A] [CStarRing A]
    [StarModule ℝ A] [α.StronglyContinuous] [α.PreservesStar] [μ.IsHaarMeasure] [μ.InnerRegular]
    [SFinite μ] in
theorem compressHaarCoefficients_ae (f : HaarCrossedProduct α μ) :
    (compressHaarCoefficients α μ p q f : G → A) =ᵐ[μ] fun g => p*f g*q :=
  HaarCrossedProduct.coe_ofIntegrable _ _

include hqInv in
omit [StarRing A] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] [μ.InnerRegular] in
omit [IsScalarTower ℝ ℂ A] in
theorem regularCompression_onHaar (f : HaarCrossedProduct α μ) :
    (P).integratedHaarAlgHom μ (compressHaarCoefficients α μ p q f) =
      (P).representation p * (P).integratedHaarAlgHom μ f * (P).representation q := by
  let f' := compressHaarCoefficients α μ p q f
  exact ((P).integratedFunction_congr μ f'.integrable ((compressCLM p q).integrable_comp f.integrable)
    (HaarCrossedProduct.coe_ofIntegrable _ _)).trans (regularCompression_integrated α μ ρ hρ p q hqInv f)

def regularCornerOnL1 (f : HaarCrossedProduct α μ) : E := by
  let F := (P).integratedHaarAlgHom μ f
  refine ⟨(P).representation p * F * (P).representation q, ?_, ?_, ?_⟩
  · rw [← regularCompression_onHaar α μ ρ hρ p q hqInv f]
    exact ((regularHaarStarComparison α μ ρ hρ hstar) (compressHaarCoefficients α μ p q f)).property
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, hp]
  · rw [mul_assoc, ← map_mul, hq]

omit [StarModule ℝ A] in
theorem regularCornerOnL1_val (f : HaarCrossedProduct α μ) :
    (regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv f).val =
      (P).representation p * (P).integratedHaarAlgHom μ f * (P).representation q := rfl

omit [StarModule ℝ A] in
theorem denseRange_regularCornerOnL1 : DenseRange (regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv) := by
  intro z
  let F := (P).integratedHaarAlgHom μ
  let C (x : L) := (P).representation p * x * (P).representation q
  have hC : Continuous C := (continuous_const.mul continuous_id).mul continuous_const
  have hz : z.val ∈ closure (range F) := z.property.1
  have hcz : C z.val = z.val := by
    change (P).representation p * z.val * (P).representation q = z.val
    rw [z.property.2.1, z.property.2.2]
  have hd : z.val ∈ closure (C '' range F) := hcz ▸ mem_closure_image hC.continuousAt hz
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hd ε hε
  exact ⟨regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv f, ⟨f, rfl⟩, h⟩

omit [StarModule ℝ A] in
theorem regularCornerOnL1_inner (hqs : IsSelfAdjoint q) (f k : HaarCrossedProduct α μ) :
    (show L from ((regularCornerHilbertModule α μ ρ hρ hstar p q hqs).inner
      (regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv f)
      (regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv k)).val) =
      (P).integratedHaarAlgHom μ (star (compressHaarCoefficients α μ p q f) * compressHaarCoefficients α μ p q k) := by
  change star ((regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv f).val) *
    (regularCornerOnL1 α μ ρ hρ hstar p q hp hq hqInv k).val = _
  rw [regularCornerOnL1_val, regularCornerOnL1_val, ← regularCompression_onHaar α μ ρ hρ p q hqInv f,
    ← regularCompression_onHaar α μ ρ hρ p q hqInv k, map_mul,
    haarRegularIntegrated_star α μ ρ hρ hstar]

end Compression
end Bost.LocallyCompact
