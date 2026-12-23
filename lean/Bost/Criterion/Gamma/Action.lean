module

public import Bost.Criterion.Gamma.Defect

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "H" => faithfulCoefficientHilbert D.alg.carrier
local notation "ρ" => faithfulCoefficientRepresentation D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ


def multiply (m : 𝓜(ℂ, B)) : L2 →L[ℂ] L2 := m.fst.compLpL 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiply_ae (m : 𝓜(ℂ, B)) (ζ : L2) :
    (multiply μ D m ζ : G → B) =ᵐ[μ] fun t => m.fst (ζ t) :=
  m.fst.coeFn_compLpL ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem column_multiply_le (m : 𝓜(ℂ, B)) (ζ : L2) :
    ‖column μ D (multiply μ D m ζ)‖ ≤ ‖m‖ * ‖column μ D ζ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have h₁ : ‖value μ D (multiply μ D m ζ) h‖ ≤ ‖m‖ * ‖value μ D ζ h‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [value_ae μ D (multiply μ D m ζ) h, value_ae μ D ζ h,
      multiply_ae μ D m ζ] with t ha hb hc
    rw [ha, hb, hc]
    exact rho_multiplier_le D m (ζ t) h
  refine h₁.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((column μ D ζ).le_opNorm h) (norm_nonneg m)

def multiplyOp (m : 𝓜(ℂ, B)) : Space μ D →L[ℂ] Space μ D :=
  ((columnIn μ D : L2 →ₗ[ℂ] Space μ D) ∘ₗ (multiply μ D m : L2 →ₗ[ℂ] L2)).extendOfNorm
    (columnIn μ D : L2 →ₗ[ℂ] Space μ D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_columnIn (m : 𝓜(ℂ, B)) (ζ : L2) :
    multiplyOp μ D m (columnIn μ D ζ) = columnIn μ D (multiply μ D m ζ) :=
  LinearMap.extendOfNorm_eq (denseRange_columnIn μ D)
    ⟨‖m‖, fun η => column_multiply_le μ D m η⟩ ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_norm_le (m : 𝓜(ℂ, B)) (x : Space μ D) : ‖multiplyOp μ D m x‖ ≤ ‖m‖ * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_columnIn μ D) ‖m‖
    (fun η => column_multiply_le μ D m η) x

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pair_multiplyOp (m : 𝓜(ℂ, B)) (x y : Space μ D) :
    pair μ D (multiplyOp μ D m x) y = pair μ D x (multiplyOp μ D (star m) y) := by
  refine isClosed_property ((denseRange_columnIn μ D).prodMap (denseRange_columnIn μ D))
    (isClosed_eq ((continuous_pair μ D).comp
        (((multiplyOp μ D m).continuous.comp continuous_fst).prodMk continuous_snd))
      ((continuous_pair μ D).comp
        (continuous_fst.prodMk ((multiplyOp μ D (star m)).continuous.comp continuous_snd))))
    (fun z => ?_) (x,y)
  change pair μ D (multiplyOp μ D m (columnIn μ D z.1)) (columnIn μ D z.2) =
    pair μ D (columnIn μ D z.1) (multiplyOp μ D (star m) (columnIn μ D z.2))
  rw [multiplyOp_columnIn, multiplyOp_columnIn, pair_columnIn, pair_columnIn]
  refine integral_congr_ae ?_
  filter_upwards [multiply_ae μ D m z.1, multiply_ae μ D (star m) z.2] with t h₁ h₂
  rw [h₁, h₂, star_multiplier_mul]

def multiplyAdjointable (m : 𝓜(ℂ, B)) : (coeffModule μ D).adjointable :=
  ⟨multiplyOp μ D m, multiplyOp μ D (star m), pair_multiplyOp μ D m⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_add (m n : 𝓜(ℂ, B)) (x : Space μ D) :
    multiplyOp μ D (m+n) x = multiplyOp μ D m x + multiplyOp μ D n x :=
  columnIn_ext μ D (f := fun y => multiplyOp μ D (m+n) y)
    (g := fun y => multiplyOp μ D m y + multiplyOp μ D n y) (multiplyOp μ D (m+n)).continuous
    ((multiplyOp μ D m).continuous.add (multiplyOp μ D n).continuous) (fun ζ => by
      rw [multiplyOp_columnIn, multiplyOp_columnIn, multiplyOp_columnIn, ← map_add]
      congr 1
      apply Lp.ext
      filter_upwards [multiply_ae μ D (m+n) ζ, multiply_ae μ D m ζ, multiply_ae μ D n ζ,
        Lp.coeFn_add (multiply μ D m ζ) (multiply μ D n ζ)] with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.add_apply, h₂, h₃]
      rfl) x

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_smul (c : ℂ) (m : 𝓜(ℂ, B)) (x : Space μ D) :
    multiplyOp μ D (c • m) x = c • multiplyOp μ D m x :=
  columnIn_ext μ D (f := fun y => multiplyOp μ D (c • m) y)
    (g := fun y => c • multiplyOp μ D m y) (multiplyOp μ D (c • m)).continuous
    ((multiplyOp μ D m).continuous.const_smul c) (fun ζ => by
      rw [multiplyOp_columnIn, multiplyOp_columnIn, ← map_smul]
      congr 1
      apply Lp.ext
      filter_upwards [multiply_ae μ D (c • m) ζ, multiply_ae μ D m ζ,
        Lp.coeFn_smul c (multiply μ D m ζ)] with t h₁ h₂ h₃
      rw [h₁, h₃, Pi.smul_apply, h₂]
      rfl) x

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_mul (m n : 𝓜(ℂ, B)) (x : Space μ D) :
    multiplyOp μ D (m*n) x = multiplyOp μ D m (multiplyOp μ D n x) :=
  columnIn_ext μ D (f := fun y => multiplyOp μ D (m*n) y)
    (g := fun y => multiplyOp μ D m (multiplyOp μ D n y)) (multiplyOp μ D (m*n)).continuous
    ((multiplyOp μ D m).continuous.comp (multiplyOp μ D n).continuous) (fun ζ => by
      rw [multiplyOp_columnIn, multiplyOp_columnIn, multiplyOp_columnIn]
      congr 1
      apply Lp.ext
      filter_upwards [multiply_ae μ D (m*n) ζ, multiply_ae μ D m (multiply μ D n ζ),
        multiply_ae μ D n ζ] with t h₁ h₂ h₃
      rw [h₁, h₂, h₃]
      rfl) x

def multiplyRepresentation : 𝓜(ℂ, B) →⋆ₙₐ[ℂ] (coeffModule μ D).adjointable where
  toFun := multiplyAdjointable μ D
  map_zero' := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    have h := multiplyOp_smul μ D 0 0 x
    rw [zero_smul, zero_smul] at h
    exact h
  map_add' m n := Subtype.ext (ContinuousLinearMap.ext (multiplyOp_add μ D m n))
  map_smul' c m := Subtype.ext (ContinuousLinearMap.ext (multiplyOp_smul μ D c m))
  map_mul' m n := Subtype.ext (ContinuousLinearMap.ext (multiplyOp_mul μ D m n))
  map_star' m := Subtype.ext (((coeffModule μ D).isAdjoint_star
    (multiplyAdjointable μ D m)).unique (pair_multiplyOp μ D m)).symm

end Bost.Criterion.Gamma.Regular
