module

public import Bost.Criterion.Gamma.CornerFirstEssential
public import Bost.Criterion.Gamma.CornerZero
public import Bost.Criterion.Gamma.CornerSourceIso
public import Bost.Criterion.Gamma.CornerLp
public import Bost.Criterion.Gamma.CutoffIsometry

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_sourceIsometry :
    adjoint (sourceIsometry μ D) = sourceCoisometry μ D :=
  adjoint_compLp μ (cornerSecond μ D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem adjoint_cornerFirst_cornerFirst (y : Lp (essentialHilbert D) 2 μ) :
    adjoint (cornerFirst μ D) (cornerFirst μ D y) = y :=
  DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self (cornerFirst μ D)).mp
    (norm_firstIsometry μ D)) y

theorem adjoint_cutoff_source {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G Y] (θ : CentralAction D Y) (c : Cutoff μ Y)
    (z : Lp (essentialHilbert D) 2 μ) :
    adjoint (cutoffIsometry c (cornerCentral μ D θ)) (sourceIsometry μ D z) = 0 := by
  refine ext_inner_left ℂ fun η => ?_
  rw [adjoint_inner_right, inner_zero_right, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [cutoffIsometry_ae c (cornerCentral μ D θ) η,
    (cornerSecond μ D).coeFn_compLpL (p := 2) (μ := μ) z] with x h₁ h₂
  change ⟪cutoffIsometry c (cornerCentral μ D θ) η x,
    (cornerSecond μ D).compLpL 2 μ z x⟫_ℂ = 0
  rw [h₁, h₂, cutoffColumn, inner_smul_left, ← adjoint_inner_right,
    ← star_eq_adjoint, ← map_star (cornerCentral μ D θ), cornerCentral_second,
    inner_zero_right, mul_zero]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem kernelCondition {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
    (θ : CentralAction D Y) (c : Cutoff μ Y) (e : C₀(Y,ℂ)) (d : D.alg.carrier)
    (s : G) (hs : s ∉ {g : G | (g • tsupport c.function ∩ tsupport e).Nonempty}) (a : ℂ) :
    (θ.hom (cutoffRoot c)).fst (D.alg.action s⁻¹ (a • (θ.hom e).fst d)) = 0 := by
  let es : C₀(Y,ℂ) := zeroAtInftyAction (𝕜 := ℂ) s⁻¹ e
  have h₁ : D.alg.action s⁻¹ ((θ.hom e).fst d) = (θ.hom es).fst (D.alg.action s⁻¹ d) :=
    (θ.equivariant s⁻¹ e es (fun _ => rfl) d).symm
  have h₂ : cutoffRoot c * es = 0 := by
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change (Real.sqrt (c.function y) : ℂ) * e ((s⁻¹)⁻¹ • y) = 0
    rw [inv_inv]
    by_cases hy : c.function y = 0
    · rw [hy, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    by_cases he : e (s • y) = 0
    · rw [he, mul_zero]
    exact absurd ⟨s • y, smul_mem_smul_set (subset_tsupport _ hy), subset_tsupport _ he⟩ hs
  have h₃ : D.alg.action s⁻¹ (a • (θ.hom e).fst d) = a • (θ.hom es).fst (D.alg.action s⁻¹ d) :=
    (D.alg.action.smul_toMonoidHom s⁻¹ a _).trans (congrArg (a • ·) h₁)
  rw [h₃, map_smul]
  have h₄ : (θ.hom (cutoffRoot c)).fst ((θ.hom es).fst (D.alg.action s⁻¹ d)) =
      (θ.hom (cutoffRoot c * es)).fst (D.alg.action s⁻¹ d) := by
    rw [map_mul]
    rfl
  rw [h₄, h₂, map_zero]
  exact smul_zero a

end Bost.Criterion.Gamma
