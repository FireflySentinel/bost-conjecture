module

public import Bost.LocallyCompact.HaarRegularCoefficientMap
public import Bost.LocallyCompact.HaarReducedCornerModule

@[expose] public section

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.LocallyCompact

variable {G A B H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.StronglyContinuous] [β.StronglyContinuous] [α.PreservesStar] [β.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
    (φ : A →⋆ₙₐ[ℂ] B) (hφ : ∀ g a, φ (α g a) = β g (φ a))
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local notation "ρA" => ρ.comp φ
local notation "hA" => NonUnitalStarAlgHom.norm_apply_le (ρA)
local notation "hB" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "R" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA)
local notation "S" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB)
local notation "V" => HaarL2 (H := H) μ
local notation "R₀" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρA)) (hA) (map_star (ρA))
local notation "S₀" => reducedHaarStarSubalgebra β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB) (map_star ρ)

local instance regularSourceCStar : NonUnitalCStarAlgebra ↥(R₀) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := isClosed_closure)

local instance regularSourceRing : NonUnitalNormedRing ↥(R₀) :=
  (regularSourceCStar (α := α) (μ := μ) (φ := φ) (ρ := ρ)).toNonUnitalNormedRing

local instance regularSourceAdd : AddCommMonoid ↥(R₀) :=
  (regularSourceRing (α := α) (μ := μ) (φ := φ) (ρ := ρ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance regularSourceModule : Module ℂ ↥(R₀) :=
  (regularSourceCStar (α := α) (μ := μ) (φ := φ) (ρ := ρ)).toNormedSpace.toModule


variable (p : B) (hp : p*p = p) (hps : IsSelfAdjoint p) (hpf : ∀ g, β g p = p)
    (hsup : ∀ a : A, p*φ a*p = φ a)


private def mappedHaarCoefficient : HaarCrossedProduct α μ →ₙₐ[ℂ] HaarCrossedProduct β μ :=
  HaarCrossedProduct.mapCoefficients (α := α) (β := β) (μ := μ) φ.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (A := A) (B := B) φ) hφ

omit [α.PreservesStar] in
include hsup in
omit [T2Space G] [LocallyCompactSpace G] [β.PreservesStar] [μ.InnerRegular] in
private theorem mappedHaarCoefficient_compress (f : HaarCrossedProduct α μ) :
    compressHaarCoefficients β μ p p (mappedHaarCoefficient μ φ hφ f) = mappedHaarCoefficient μ φ hφ f := by
  let a := mappedHaarCoefficient μ φ hφ f
  have ha := HaarCrossedProduct.coe_mapCoefficients (α := α) (β := β) φ.toNonUnitalAlgHom
    (continuous_nonUnitalCStarHom (A := A) (B := B) φ) hφ f
  apply HaarCrossedProduct.ext
  filter_upwards [compressHaarCoefficients_ae β μ p p a,ha] with g hg hg'
  change compressHaarCoefficients β μ p p a g = a g
  rw [hg,show a g = φ (f g) from hg',hsup]

omit [T2Space G] [LocallyCompactSpace G] [IsScalarTower ℝ ℂ H] [μ.InnerRegular] [SFinite μ] in
include hps in
theorem supportedRepresentation_selfAdjoint : IsSelfAdjoint ((S).representation p) :=
  (haarRegularCovariant_star_representation β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ)
    (hB) (map_star ρ) p).trans (congrArg (S).representation hps.star_eq)

include hsup hp hpf hφ in
omit [α.PreservesStar] in
private theorem integratedHaar_compressed_mem (f : HaarCrossedProduct α μ) :
    (R).integratedHaarAlgHom μ f ∈
      Analytic.restrictedCoefficientCorner ((S).representation p) (supportedRepresentation_selfAdjoint (β := β) μ ρ p hps) S₀ := by
  let r := (S).representation p
  let a := mappedHaarCoefficient μ φ hφ f
  let C := (S).integratedHaarAlgHom μ a
  have hc : r*C*r = C := by
    rw [← regularCompression_onHaar β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (hB) p p hpf]
    exact congrArg ((S).integratedHaarAlgHom μ) (mappedHaarCoefficient_compress μ φ hφ p hsup f)
  have hr : r*r = r := by
    change (S).representation p * (S).representation p = (S).representation p
    rw [← map_mul,hp]
  have he : (R).integratedHaarAlgHom μ f = C := regularIntegrated_mapCoefficients μ φ hφ ρ f
  rw [he]
  refine ⟨subset_closure (mem_range_self a), ?_, ?_⟩
  · change r*C = C
    calc
      _ = r*(r*C*r) := congrArg (r*·) hc.symm
      _ = r*C*r := by rw [← mul_assoc,← mul_assoc,hr]
      _ = _ := hc
  · change C*r = C
    calc
      _ = (r*C*r)*r := congrArg (·*r) hc.symm
      _ = r*C*r := by rw [mul_assoc,hr]
      _ = _ := hc

include hsup hp hpf hφ in
theorem compressedClosure_subset :
    (R₀ : Set (V →L[ℂ] V)) ⊆
      Analytic.restrictedCoefficientCorner ((S).representation p) (supportedRepresentation_selfAdjoint (β := β) μ ρ p hps) S₀ :=
  closure_minimal (range_subset_iff.mpr (integratedHaar_compressed_mem μ φ hφ ρ p hp hps hpf hsup))
    (Analytic.isClosed_restrictedCoefficientCorner ((S).representation p) (supportedRepresentation_selfAdjoint (β := β) μ ρ p hps)
      S₀ isClosed_closure)

include hsup hp hpf hφ in
def reducedRegularCoefficientCornerMap :
    ↥(R₀) →⋆ₙₐ[ℂ] ↥(Analytic.restrictedCoefficientCorner ((S).representation p)
      (supportedRepresentation_selfAdjoint (β := β) μ ρ p hps) S₀) where
  toFun T := ⟨T.val, compressedClosure_subset μ φ hφ ρ p hp hps hpf hsup T.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

variable {D : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D]

include hsup hp hpf hφ in
def reducedRegularCoefficientCornerRepresentation
    (ψ : ↥(Analytic.restrictedCoefficientCorner ((S).representation p)
      (supportedRepresentation_selfAdjoint (β := β) μ ρ p hps) S₀) →⋆ₙₐ[ℂ] D) :
    ↥(R₀) →⋆ₙₐ[ℂ] D :=
  ψ.comp (reducedRegularCoefficientCornerMap μ φ hφ ρ p hp hps hpf hsup)

end Bost.LocallyCompact
