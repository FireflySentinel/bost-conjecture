module

public import Bost.Analytic.DenseStarCompletion
public import Bost.Analytic.KasparovCoefficientEquiv
public import Bost.LocallyCompact.HaarRegularNormIndependence
public import Bost.LocallyCompact.ReducedCrossedProduct

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact

open Analytic

def completeDenseStarEquiv {E L R : Type*}
    [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [NonUnitalNormedRing L] [NormedSpace ℂ L] [StarRing L] [ContinuousStar L] [CompleteSpace L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L]
    [NonUnitalNormedRing R] [NormedSpace ℂ R] [StarRing R] [ContinuousStar R] [CompleteSpace R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
    (e : E →⋆ₙₐ[ℂ] L) (f : E →⋆ₙₐ[ℂ] R) (he : DenseRange e) (hf : DenseRange f)
    (hNorm : ∀ x, ‖f x‖ = ‖e x‖) : IsometricStarAlgebraEquiv ℂ L R :=
  let hl (a : E) := le_of_eq (hNorm a)
  let hr (a : E) := le_of_eq (hNorm a).symm
  let l := extendDenseStarHom e f he hl
  let r := extendDenseStarHom f e hf hr
  have hle (a : E) : l (e a) = f a := extendDenseStarHom_apply e f he hl a
  have hrf (a : E) : r (f a) = e a := extendDenseStarHom_apply f e hf hr a
  have hlc : Continuous l := continuous_extendDenseStarHom e f he hl
  have hrc : Continuous r := continuous_extendDenseStarHom f e hf hr
  have hrl : Function.LeftInverse r l := congrFun (he.equalizer
    (hrc.comp hlc) continuous_id (by funext a; change r (l (e a)) = e a; rw [hle, hrf]))
  have hlr : Function.RightInverse r l := congrFun (hf.equalizer
    (hlc.comp hrc) continuous_id (by funext a; change l (r (f a)) = f a; rw [hrf, hle]))
  have hIso (x : L) : ‖l x‖ = ‖x‖ := le_antisymm
    (norm_extendDenseStarHom_le e f he hl x)
    (by
      have hx := norm_extendDenseStarHom_le f e hf hr (l x)
      rw [hrl x] at hx
      exact hx)
  { toLinearIsometryEquiv :=
      { toLinearEquiv :=
          { toFun := l
            invFun := r
            left_inv := hrl
            right_inv := hlr
            map_add' := map_add l
            map_smul' := map_smul l }
        norm_map' := hIso }
    map_mul := map_mul l
    map_star := map_star l }

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K))

local instance continuousStar_starSubalgebra {C : Type*} [NonUnitalCStarAlgebra C]
    (L : NonUnitalStarSubalgebra ℂ C) : ContinuousStar ↥L :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk (fun x : L => L.star_mem' x.property)⟩

scoped instance boundedSMul_starSubalgebra {C : Type*} [NonUnitalCStarAlgebra C]
    (L : NonUnitalStarSubalgebra ℂ C) : IsBoundedSMul ℂ ↥L :=
  .of_norm_smul_le fun c x => show ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖ from norm_smul_le c x.val

local notation "Lᵣ" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ)
  (NonUnitalStarAlgHom.norm_apply_le ρ) (map_star ρ)
local notation "Rᵣ" => reducedHaarStarSubalgebra α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom σ)
  (NonUnitalStarAlgHom.norm_apply_le σ) (map_star σ)

local instance regularSubalgebraCStar (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalCStarAlgebra ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed := isClosed_closure)

local instance regularSubalgebraRing (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalNormedRing ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  (regularSubalgebraCStar α μ φ).toNonUnitalNormedRing

local instance regularSubalgebraAdd (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NormedAddCommGroup ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  (regularSubalgebraRing α μ φ).toNormedAddCommGroup

local instance regularSubalgebraAddCommMonoid (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    AddCommMonoid ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  (regularSubalgebraAdd α μ φ).toAddCommGroup.toAddCommMonoid

local instance regularSubalgebraAddMonoid (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    AddMonoid ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  (regularSubalgebraAddCommMonoid α μ φ).toAddMonoid

local instance regularSubalgebraModule (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NormedSpace ℂ ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  (regularSubalgebraCStar α μ φ).toNormedSpace

abbrev regularComparison (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :=
  regularHaarStarComparison α μ φ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)

omit [PartialOrder A] [StarOrderedRing A] in
theorem denseRegularComparison (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    DenseRange (regularComparison α μ φ) :=
  denseRange_regularHaarStarComparison α μ φ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)


theorem comparison_norm_le (hρ : Function.Injective ρ) (f : HaarCrossedProduct α μ) :
    ‖regularComparison α μ σ f‖ ≤ ‖regularComparison α μ ρ f‖ :=
  norm_haarRegular_le_of_faithful α μ σ ρ hρ (show Lp A 1 μ from f)

def haarReducedRegularComparison (hρ : Function.Injective ρ) : ↥(Lᵣ) →⋆ₙₐ[ℂ] ↥(Rᵣ) :=
  let e : HaarCrossedProduct α μ →⋆ₙₐ[ℂ] ↥(Lᵣ) := regularComparison α μ ρ
  let f : HaarCrossedProduct α μ →⋆ₙₐ[ℂ] ↥(Rᵣ) := regularComparison α μ σ
  have he : DenseRange e := denseRegularComparison α μ ρ
  have hn : ∀ x, ‖f x‖ ≤ ‖e x‖ := comparison_norm_le α μ ρ σ hρ
  extendDenseStarHom e f he hn

theorem haarReducedRegularComparison_onDense (hρ : Function.Injective ρ)
    (a : HaarCrossedProduct α μ) :
    haarReducedRegularComparison α μ ρ σ hρ (regularComparison α μ ρ a) =
      regularComparison α μ σ a :=
  extendDenseStarHom_apply (regularComparison α μ ρ) (regularComparison α μ σ)
    (denseRegularComparison α μ ρ) (comparison_norm_le α μ ρ σ hρ) a

def regularComparisonLinear (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    HaarCrossedProduct α μ →ₗ[ℂ] ↥(reducedHaarStarSubalgebra α μ φ.toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le φ) (map_star φ)) :=
  { toFun := regularComparison α μ φ
    map_add' := map_add (regularComparison α μ φ)
    map_smul' := map_smul (regularComparison α μ φ) }

def regularComparisonExtension : ↥(Lᵣ) →L[ℂ] ↥(Rᵣ) :=
  LinearMap.extendOfNorm (E := HaarCrossedProduct α μ) (Eₗ := ↥(Lᵣ)) (F := ↥(Rᵣ))
    (σ₁₂ := RingHom.id ℂ) (regularComparisonLinear α μ σ) (regularComparisonLinear α μ ρ)

theorem comparisonLinear_norm_le (hρ : Function.Injective ρ) (x : HaarCrossedProduct α μ) :
    ‖regularComparisonLinear α μ σ x‖ ≤ 1 * ‖regularComparisonLinear α μ ρ x‖ := by
  rw [one_mul]
  exact comparison_norm_le α μ ρ σ hρ x

omit [PartialOrder A] [StarOrderedRing A] in
theorem denseRange_regularComparisonLinear : DenseRange (regularComparisonLinear α μ ρ) :=
  denseRegularComparison α μ ρ

theorem continuous_haarReducedRegularComparison (hρ : Function.Injective ρ) :
    Continuous (haarReducedRegularComparison α μ ρ σ hρ) :=
  (regularComparisonExtension α μ ρ σ).continuous

def haarReducedRegularEquiv (hρ : Function.Injective ρ) (hσ : Function.Injective σ) :
    IsometricStarAlgebraEquiv ℂ ↥(Lᵣ) ↥(Rᵣ) :=
  completeDenseStarEquiv (E := HaarCrossedProduct α μ) (L := ↥(Lᵣ)) (R := ↥(Rᵣ))
    (regularComparison α μ ρ) (regularComparison α μ σ)
    (denseRegularComparison α μ ρ) (denseRegularComparison α μ σ)
    (fun f => le_antisymm (comparison_norm_le α μ ρ σ hρ f) (comparison_norm_le α μ σ ρ hσ f))

end Bost.LocallyCompact
