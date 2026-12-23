module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

noncomputable section
open Filter
open scoped InnerProductSpace Topology ZeroAtInfty

namespace Bost.LocallyCompact

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def negativeEuclideanForm : QuadraticForm ℝ V :=
  -(LinearMap.BilinMap.toQuadraticMap (innerₗ V))

@[simp] theorem negativeEuclideanForm_apply (v : V) : negativeEuclideanForm V v = -‖v‖ ^ 2 := by
  change -⟪v, v⟫_ℝ = -(‖v‖ ^ 2)
  rw [real_inner_self_eq_norm_sq]

abbrev EuclideanClifford := CliffordAlgebra (negativeEuclideanForm V)

local notation "Cl" => EuclideanClifford V

def radialCliffordSymbol (v : V) : Cl :=
  (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • CliffordAlgebra.ι (negativeEuclideanForm V) v

@[simp] theorem radialCliffordSymbol_star (v : V) :
    star (radialCliffordSymbol V v) = -radialCliffordSymbol V v := by
  simp only [radialCliffordSymbol, CliffordAlgebra.star_smul, CliffordAlgebra.star_ι, smul_neg]

@[simp] theorem radialCliffordSymbol_involute (v : V) :
    CliffordAlgebra.involute (radialCliffordSymbol V v) = -radialCliffordSymbol V v := by
  simp only [radialCliffordSymbol, map_smul, CliffordAlgebra.involute_ι, smul_neg]

def orthogonalCliffordMap (u : V ≃ₗᵢ[ℝ] V) : Cl →ₐ[ℝ] Cl :=
  CliffordAlgebra.map ⟨u.toLinearEquiv.toLinearMap, fun x => by simp⟩

theorem orthogonalCliffordMap_star (u : V ≃ₗᵢ[ℝ] V) (x : Cl) :
    orthogonalCliffordMap V u (star x) = star (orthogonalCliffordMap V u x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [orthogonalCliffordMap]
  | mul a b ha hb => rw [star_mul, map_mul, ha, hb, map_mul, star_mul]
  | add a b ha hb => rw [star_add, map_add, ha, hb, map_add, star_add]

@[simp] theorem orthogonalCliffordMap_symbol (u : V ≃ₗᵢ[ℝ] V) (v : V) :
    orthogonalCliffordMap V u (radialCliffordSymbol V v) = radialCliffordSymbol V (u v) := by
  simp only [radialCliffordSymbol, map_smul, u.norm_map, orthogonalCliffordMap, CliffordAlgebra.map_apply_ι]
  rfl

theorem radialCliffordSymbol_defect (v : V) :
    1 - star (radialCliffordSymbol V v) * radialCliffordSymbol V v =
      algebraMap ℝ Cl (1 + ‖v‖ ^ 2)⁻¹ := by
  let r := ‖v‖ ^ 2
  let a := (Real.sqrt (1 + r))⁻¹
  let c := CliffordAlgebra.ι (negativeEuclideanForm V) v
  have hc : c * c = algebraMap ℝ Cl (-r) := by
    rw [CliffordAlgebra.ι_sq_scalar, negativeEuclideanForm_apply]
  have ha : a * a = (1 + r)⁻¹ := by
    change (Real.sqrt (1 + r))⁻¹ * (Real.sqrt (1 + r))⁻¹ = (1 + r)⁻¹
    rw [← mul_inv_rev, ← sq, Real.sq_sqrt (by positivity)]
  rw [radialCliffordSymbol_star, neg_mul, sub_neg_eq_add]
  change 1 + (a • c) * (a • c) = algebraMap ℝ Cl (1 + r)⁻¹
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc, ha, Algebra.smul_def, ← map_mul, ← map_one (algebraMap ℝ Cl),
    ← map_add]
  congr 1
  have hr : 1 + r ≠ 0 := by positivity
  field_simp
  ring

def radialCliffordMatrix (v : V) : Matrix (Fin 2) (Fin 2) Cl :=
  let c := CliffordAlgebra.ι (negativeEuclideanForm V) v
  !![‖v‖ ^ 2 • 1, c; -c, 1]

private theorem radialCliffordMatrix_square (v : V) :
    radialCliffordMatrix V v * radialCliffordMatrix V v =
      (1 + ‖v‖ ^ 2) • radialCliffordMatrix V v := by
  let r := ‖v‖ ^ 2
  let c := CliffordAlgebra.ι (negativeEuclideanForm V) v
  have hc : c * c = -(r • (1 : Cl)) := by
    rw [CliffordAlgebra.ι_sq_scalar, negativeEuclideanForm_apply, map_neg, Algebra.smul_def, mul_one]
  change !![r • (1 : Cl), c; -c, 1] * !![r • (1 : Cl), c; -c, 1] =
    (1 + r) • !![r • (1 : Cl), c; -c, 1]
  rw [Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, smul_smul, mul_one,
      one_mul, mul_neg, neg_mul, hc, neg_neg, add_smul, one_smul, smul_neg, add_comm] ; try rfl)
  · change r • (1 : Cl) + (r * r) • (1 : Cl) = r • (1 : Cl) + r • (r • (1 : Cl))
    rw [smul_smul]
  · change -c + -(r • c) = -c + r • -c
    rw [smul_neg]

def radialCliffordProjection (v : V) : Matrix (Fin 2) (Fin 2) Cl :=
  (1 + ‖v‖ ^ 2)⁻¹ • radialCliffordMatrix V v

theorem radialCliffordProjection_idempotent (v : V) :
    radialCliffordProjection V v * radialCliffordProjection V v = radialCliffordProjection V v := by
  have hp : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  simp only [radialCliffordProjection, smul_mul_assoc, mul_smul_comm, radialCliffordMatrix_square,
    smul_smul, inv_mul_cancel₀ hp, one_smul]

theorem radialCliffordProjection_selfAdjoint (v : V) : IsSelfAdjoint (radialCliffordProjection V v) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [radialCliffordProjection, radialCliffordMatrix, Matrix.star_apply, CliffordAlgebra.star_smul]

theorem radialCliffordProjection_orthogonal (u : V ≃ₗᵢ[ℝ] V) (v : V) :
    (orthogonalCliffordMap V u).toRingHom.mapMatrix (radialCliffordProjection V v) =
      radialCliffordProjection V (u v) := by
  apply Matrix.ext
  intro i j
  change (orthogonalCliffordMap V u) ((radialCliffordProjection V v) i j) =
    (radialCliffordProjection V (u v)) i j
  fin_cases i <;> fin_cases j <;>
    (simp [radialCliffordProjection, radialCliffordMatrix, orthogonalCliffordMap] ; try rfl)

section Continuity

variable [FiniteDimensional ℝ V] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem continuous_radialCliffordSymbol (ρ : Cl →ₐ[ℝ] A) :
    Continuous (fun v => ρ (radialCliffordSymbol V v)) := by
  have hRadius : Continuous (fun v : V => (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      (fun v => (Real.sqrt_pos.2 (show 0 < 1 + ‖v‖ ^ 2 by positivity)).ne')
  have hc : Continuous (fun v => ρ (CliffordAlgebra.ι (negativeEuclideanForm V) v)) :=
    (ρ.toLinearMap.comp (CliffordAlgebra.ι (negativeEuclideanForm V))).continuous_of_finiteDimensional
  exact (hRadius.smul hc).congr (fun v => (map_smul ρ _ _).symm)

theorem orthogonalCliffordMap_continuous_orbit {K : Type*} [TopologicalSpace K]
    (ρ : Cl →ₐ[ℝ] A) (u : K → V ≃ₗᵢ[ℝ] V) (hu : ∀ v, Continuous (fun k => u k v))
    (c : Cl) : Continuous (fun k => ρ (orthogonalCliffordMap V (u k) c)) := by
  induction c using CliffordAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using
      (continuous_const : Continuous fun _ : K => algebraMap ℝ A r)
  | ι v =>
    have h : Continuous (fun x => ρ (CliffordAlgebra.ι (negativeEuclideanForm V) x)) :=
      (ρ.toLinearMap.comp (CliffordAlgebra.ι (negativeEuclideanForm V))).continuous_of_finiteDimensional
    exact (h.comp (hu v)).congr (fun k => by
      rw [orthogonalCliffordMap, CliffordAlgebra.map_apply_ι]
      rfl)
  | mul a b ha hb => exact (ha.mul hb).congr (fun k => by simp only [Pi.mul_apply, map_mul])
  | add a b ha hb => exact (ha.add hb).congr (fun k => by simp only [Pi.add_apply, map_add])

end Continuity

variable [ProperSpace V]

def radialCliffordDefect : C₀(V, ℝ) := by
  have h : Tendsto (fun v : V => ‖v‖ ^ 2) (cocompact V) atTop := by
    simpa only [sq] using
      (tendsto_norm_cocompact_atTop (E := V)).atTop_mul_atTop₀ (tendsto_norm_cocompact_atTop (E := V))
  exact ⟨⟨fun v => (1 + ‖v‖ ^ 2)⁻¹,
    (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun v => by
      exact (show 0 < 1 + ‖v‖ ^ 2 by positivity).ne')⟩,
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 h)⟩

def radialCliffordDefectSection (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : C₀(V, A) :=
  ⟨⟨fun v => radialCliffordDefect V v • (1 : A),
    (radialCliffordDefect V).continuous.smul continuous_const⟩, by
      simpa only [zero_smul] using (zero_at_infty (radialCliffordDefect V)).smul
        (tendsto_const_nhds : Tendsto (fun _ : V => (1 : A)) (cocompact V) (𝓝 1))⟩

theorem radialCliffordDefectSection_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (ρ : Cl →ₐ[ℝ] A) (v : V) :
    radialCliffordDefectSection V A v =
      ρ (1 - star (radialCliffordSymbol V v) * radialCliffordSymbol V v) := by
  rw [radialCliffordSymbol_defect, AlgHom.commutes]
  change (1 + ‖v‖ ^ 2)⁻¹ • (1 : A) = _
  rw [Algebra.smul_def, mul_one]

section ProjectionDefect

variable [FiniteDimensional ℝ V] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def representedCliffordVector (ρ : Cl →ₐ[ℝ] A) : V →L[ℝ] A :=
  (ρ.toLinearMap.comp (CliffordAlgebra.ι (negativeEuclideanForm V))).toContinuousLinearMap

def radialCliffordOffDiagonal (ρ : Cl →ₐ[ℝ] A) : C₀(V, A) := by
  let T := representedCliffordVector V ρ
  let f (v : V) := (1 + ‖v‖ ^ 2)⁻¹ • T v
  refine ⟨⟨f, ((continuous_const.add (continuous_norm.pow 2)).inv₀
    (fun v => (show 0 < 1 + ‖v‖ ^ 2 by positivity).ne')).smul T.continuous⟩, ?_⟩
  have hNorm : Tendsto norm (cocompact V) atTop := tendsto_norm_cocompact_atTop
  have hUpper : Tendsto (fun v : V => ‖T‖ * ‖v‖⁻¹) (cocompact V) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hNorm).const_mul ‖T‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hUpper
  filter_upwards [hNorm.eventually_gt_atTop 0] with v hv
  have hc : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hscalar : (1 + ‖v‖ ^ 2)⁻¹ * ‖v‖ ≤ ‖v‖⁻¹ := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hc).mpr
    apply (mul_le_mul_iff_of_pos_left hv).mp
    rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    nlinarith [sq_nonneg ‖v‖]
  change ‖(1 + ‖v‖ ^ 2)⁻¹ • T v‖ ≤ ‖T‖ * ‖v‖⁻¹
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  calc
    _ ≤ (1 + ‖v‖ ^ 2)⁻¹ * (‖T‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm v) (inv_nonneg.mpr hc.le)
    _ = ‖T‖ * ((1 + ‖v‖ ^ 2)⁻¹ * ‖v‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hscalar (norm_nonneg _)

def radialCliffordProjectionDefect (ρ : Cl →ₐ[ℝ] A) : C₀(V, Matrix (Fin 2) (Fin 2) A) := by
  let d := radialCliffordDefectSection V A
  let e := radialCliffordOffDiagonal V ρ
  let f (v : V) : Matrix (Fin 2) (Fin 2) A := !![-d v, e v; -e v, d v]
  refine ⟨⟨f, continuous_matrix (fun i j => ?_)⟩, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact d.continuous.neg
    · exact e.continuous
    · exact e.continuous.neg
    · exact d.continuous
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · change Tendsto (fun v => -d v) (cocompact V) (𝓝 0)
      simpa only [neg_zero] using (zero_at_infty d).neg
    · exact zero_at_infty e
    · change Tendsto (fun v => -e v) (cocompact V) (𝓝 0)
      simpa only [neg_zero] using (zero_at_infty e).neg
    · exact zero_at_infty d

theorem radialCliffordProjectionDefect_apply (ρ : Cl →ₐ[ℝ] A) (v : V) :
    radialCliffordProjectionDefect V ρ v =
      ρ.toRingHom.mapMatrix (radialCliffordProjection V v) - !![1, 0; 0, 0] := by
  let r := ‖v‖ ^ 2
  let a := (1 + r)⁻¹
  let c := CliffordAlgebra.ι (negativeEuclideanForm V) v
  have ha : a * r - 1 = -a := by
    have hp : 1 + r ≠ 0 := by positivity
    change (1 + r)⁻¹ * r - 1 = -(1 + r)⁻¹
    field_simp
    ring
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change -(a • (1 : A)) = ρ (a • (r • (1 : Cl))) - 1
    rw [map_smul, map_smul, map_one, smul_smul]
    calc
      _ = (a * r - 1) • (1 : A) := by rw [ha, neg_smul]
      _ = _ := by rw [sub_smul, one_smul]
  · change a • ρ c = ρ (a • c) - 0
    rw [map_smul, sub_zero]
  · change -(a • ρ c) = ρ (a • -c) - 0
    rw [map_smul, map_neg, smul_neg, sub_zero]
  · change a • (1 : A) = ρ (a • (1 : Cl)) - 0
    rw [map_smul, map_one, sub_zero]

end ProjectionDefect

end Bost.LocallyCompact
