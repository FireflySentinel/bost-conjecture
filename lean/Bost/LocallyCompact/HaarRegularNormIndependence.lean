module

public import Bost.LocallyCompact.HaarRegularCoefficientCompression
public import Bost.LocallyCompact.HaarRegularMatrixAmplification
public import Bost.LocallyCompact.HaarRegularSimplePartition
public import Bost.LocallyCompact.HaarRegularIndicatorIsometry

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap WithLp
open scoped ENNReal InnerProductSpace ComplexOrder

namespace Bost.LocallyCompact

universe v

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

variable {I : Type*} [Fintype I] [DecidableEq I]

def haarRegularCellMatrix (S : I → Set G) (f : Lp A 1 μ) : CStarMatrix I I A :=
  CStarMatrix.ofMatrix fun i j => ((Real.sqrt (μ.real (S i)))⁻¹ * (Real.sqrt (μ.real (S j)))⁻¹) •
    haarRegularCellCoefficient α μ (S i) (S j) f

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H]

local notation "V" => HaarL2 (H := H) μ
local notation "W" => PiLp 2 (fun _ : I => H)
abbrev regularHaarRepresentation (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :=
  haarRegularCovariant α μ (ρ).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le ρ)

omit [μ.InnerRegular] [DecidableEq I] in
private theorem inner_haarRegularFiniteCompression (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (S : I → Set G) (hS : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, μ (S i) ≠ ∞)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (f : Lp A 1 μ) (x y : W) :
    ⟪y,hilbertMatrixRepresentation (I := I) (H := H) (CStarMatrix.mapₙₐ ρ (haarRegularCellMatrix α μ S f)) x⟫_ℂ =
      ⟪haarIndicatorCompression μ S hS hfin hdisj y,
        (regularHaarRepresentation α μ ρ).integratedHaar μ f (haarIndicatorCompression μ S hS hfin hdisj x)⟫_ℂ := by
  rw [PiLp.inner_apply, haarIndicatorCompression_apply, haarIndicatorCompression_apply,
    _root_.map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hilbertMatrixRepresentation_apply, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_haarRegularCellCoefficient α μ ρ (hS i) (hS j) (hfin i) (hfin j)]
  change ⟪y i,ρ ((((Real.sqrt (μ.real (S i)))⁻¹ * (Real.sqrt (μ.real (S j)))⁻¹ : ℝ)) •
    haarRegularCellCoefficient α μ (S i) (S j) f) (x j)⟫_ℂ = _
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, _root_.smul_apply,
    inner_smul_real_left, inner_smul_real_right]
  rw [smul_smul, ← RCLike.ofReal_mul, mul_comm]

omit [μ.InnerRegular] [DecidableEq I] in
private theorem haarRegularFiniteCompression_eq (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (S : I → Set G) (hS : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, μ (S i) ≠ ∞)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (f : Lp A 1 μ) :
    let J := haarIndicatorCompression (H := H) μ S hS hfin hdisj
    hilbertMatrixRepresentation (I := I) (H := H) (CStarMatrix.mapₙₐ ρ (haarRegularCellMatrix α μ S f)) =
      J.adjoint.comp (((regularHaarRepresentation α μ ρ).integratedHaar μ f).comp J) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right]
  exact inner_haarRegularFiniteCompression α μ ρ S hS hfin hdisj f x y

omit [μ.InnerRegular] in
theorem norm_haarRegularFiniteCompression_le (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (S : I → Set G) (hS : ∀ i, MeasurableSet (S i)) (hfin : ∀ i, μ (S i) ≠ ∞)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (f : Lp A 1 μ) :
    ‖CStarMatrix.mapₙₐ ρ (haarRegularCellMatrix α μ S f)‖ ≤ ‖(regularHaarRepresentation α μ ρ).integratedHaar μ f‖ := by
  let J := haarIndicatorCompression (H := H) μ S hS hfin hdisj
  let T := (regularHaarRepresentation α μ ρ).integratedHaar μ f
  have hJ : ‖J‖ ≤ 1 := norm_haarIndicatorCompression_le μ S hS hfin hdisj
  rw [← norm_hilbertMatrixRepresentation, haarRegularFiniteCompression_eq α μ ρ S hS hfin hdisj f]
  change ‖J.adjoint.comp (T.comp J)‖ ≤ ‖T‖
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul hJ (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans
    (by simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_left hJ (norm_nonneg T))

omit [μ.InnerRegular] in
theorem norm_haarRegular_le_of_cellMatrices (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (f : Lp A 1 μ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ (I : Type v) [Fintype I] [DecidableEq I] (S : I → Set G),
      (∀ i, MeasurableSet (S i)) → (∀ i, μ (S i) ≠ ∞) →
      (Pairwise fun i j => Disjoint (S i) (S j)) → ‖haarRegularCellMatrix α μ S f‖ ≤ C) :
    ‖(regularHaarRepresentation α μ ρ).integratedHaar μ f‖ ≤ C := by
  classical
  let T := (regularHaarRepresentation α μ ρ).integratedHaar μ f
  apply opNorm_le_of_inner_on_dense μ (Lp.simpleFunc.dense (E := H) ENNReal.ofNat_ne_top) T hC₀
  intro x hx y hy
  obtain ⟨I, hI, S, hS, hfin, hdisj, u, v, hu, hv⟩ := exists_haarSimplePartition μ ⟨x,hx⟩ ⟨y,hy⟩
  let : Fintype I := hI
  let x₀ := toLp 2 (fun i => Real.sqrt (μ.real (S i)) • u i)
  let y₀ := toLp 2 (fun i => Real.sqrt (μ.real (S i)) • v i)
  let J := haarIndicatorCompression (H := H) μ S hS hfin hdisj
  let M := haarRegularCellMatrix α μ S f
  have hx₀ : J x₀ = x := (haarIndicatorCompression_coordinates μ S hS hfin hdisj u).trans hu.symm
  have hy₀ : J y₀ = y := (haarIndicatorCompression_coordinates μ S hS hfin hdisj v).trans hv.symm
  have nx : ‖x₀‖ = ‖x‖ := (norm_haarIndicatorCoordinates μ S hS hfin hdisj u).trans (congrArg norm hu.symm)
  have ny : ‖y₀‖ = ‖y‖ := (norm_haarIndicatorCoordinates μ S hS hfin hdisj v).trans (congrArg norm hv.symm)
  let F := hilbertMatrixRepresentation (I := I) (H := H) (CStarMatrix.mapₙₐ ρ M)
  have hM : ‖F‖ ≤ C := calc
    _ = ‖CStarMatrix.mapₙₐ ρ M‖ := norm_hilbertMatrixRepresentation _
    _ ≤ ‖M‖ := NonUnitalStarAlgHom.norm_apply_le (CStarMatrix.mapₙₐ ρ) M
    _ ≤ C := hC I S hS hfin hdisj
  have hInner := inner_haarRegularFiniteCompression α μ ρ S hS hfin hdisj f x₀ y₀
  change ⟪y₀,F x₀⟫_ℂ = ⟪J y₀,T (J x₀)⟫_ℂ at hInner
  rw [hx₀,hy₀] at hInner
  rw [norm_inner_symm, ← hInner, ← nx, ← ny]
  exact (norm_inner_le_norm _ _).trans (by
    calc
      _ ≤ ‖y₀‖ * (C * ‖x₀‖) := mul_le_mul_of_nonneg_left
        ((F.le_opNorm x₀).trans
          (mul_le_mul_of_nonneg_right hM (norm_nonneg x₀))) (norm_nonneg y₀)
      _ = C * ‖x₀‖ * ‖y₀‖ := by ring)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]

omit [μ.InnerRegular] in
theorem norm_haarRegular_le_of_faithful (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hσ : Function.Injective σ) (f : Lp A 1 μ) :
    ‖(regularHaarRepresentation α μ ρ).integratedHaar μ f‖ ≤
      ‖(regularHaarRepresentation α μ σ).integratedHaar μ f‖ := by
  apply norm_haarRegular_le_of_cellMatrices α μ ρ f _ (norm_nonneg _)
  intro I hI hDec S hS hfin hdisj
  exact (norm_faithfulCoefficientMatrix σ hσ (haarRegularCellMatrix α μ S f)).symm.trans_le
    (norm_haarRegularFiniteCompression_le α μ σ S hS hfin hdisj f)

omit [μ.InnerRegular] in
theorem norm_haarRegular_eq_of_faithful (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hσ : Function.Injective σ) (f : Lp A 1 μ) :
    ‖(regularHaarRepresentation α μ ρ).integratedHaar μ f‖ =
      ‖(regularHaarRepresentation α μ σ).integratedHaar μ f‖ :=
  le_antisymm (norm_haarRegular_le_of_faithful α μ ρ σ hσ f)
    (norm_haarRegular_le_of_faithful α μ σ ρ hρ f)

end Bost.LocallyCompact
