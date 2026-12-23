module

public import Bost.Criterion.Gamma.Crossed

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

local instance actionCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ
theorem exists_star_mul_self_eq_norm_sq_sub {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (m : A) :
    ∃ a : A, star a * a = algebraMap ℂ A ((‖m‖^2 : ℝ) : ℂ) - star m * m := by
  have hs : 0 ≤ algebraMap ℂ A ((‖m‖^2 : ℝ) : ℂ) - star m * m := by
    have h := (IsSelfAdjoint.star_mul_self m).le_algebraMap_norm_self
    rw [CStarRing.norm_star_mul_self, ← sq, IsScalarTower.algebraMap_apply ℝ ℂ] at h
    exact sub_nonneg.mpr h
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs
  exact ⟨a, ha.symm⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem star_multiplier_mul (m : 𝓜(ℂ, B)) (b c : B) :
    star (m.fst b) * c = star b * (star m).fst c := by
  have h : star (m.fst b) = (star m).snd (star b) := by
    rw [DoubleCentralizer.star_snd, star_star]
  rw [h]
  exact (star m).central (star b) c

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem multiplier_defect (m : 𝓜(ℂ, B)) (b : B) :
    ∃ e : B, ((‖m‖^2 : ℝ) : ℂ) • (star b * b) = star (m.fst b) * m.fst b + star e * e := by
  let : PartialOrder 𝓜(ℂ, B) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing 𝓜(ℂ, B) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨a, ha⟩ := exists_star_mul_self_eq_norm_sq_sub m
  refine ⟨a.fst b, ?_⟩
  have he : star a * a + star m * m = algebraMap ℂ _ ((‖m‖^2 : ℝ) : ℂ) := by
    rw [ha]
    exact sub_add_cancel _ _
  rw [star_multiplier_mul D m, star_multiplier_mul D a, add_comm, ← mul_add]
  change _ = star b * ((star a * a).fst b + (star m * m).fst b)
  have h : (star a * a).fst b + (star m * m).fst b = ((‖m‖^2 : ℝ) : ℂ) • b := by
    have := congrArg (fun x : 𝓜(ℂ, B) => x.fst b) he
    simpa only [DoubleCentralizer.add_fst, _root_.add_apply, Algebra.algebraMap_eq_smul_one,
      DoubleCentralizer.smul_fst, _root_.smul_apply, DoubleCentralizer.one_fst,
      one_apply_eq_self] using this
  rw [h, mul_smul_comm]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem rho_multiplier_le (m : 𝓜(ℂ, B)) (b : B) (h : H) : ‖ρ (m.fst b) h‖ ≤ ‖m‖ * ‖ρ b h‖ := by
  obtain ⟨e, he⟩ := multiplier_defect D m b
  have hq (c : B) : ⟪h, ρ (star c * c) h⟫_ℂ = ((‖ρ c h‖^2 : ℝ) : ℂ) := by
    rw [map_mul, ← rho_adjoint, mul_apply_eq_comp, adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hh := congrArg (fun c => ⟪h, ρ c h⟫_ℂ) he
  simp only [map_smul, map_add, _root_.smul_apply, _root_.add_apply, inner_smul_right,
    inner_add_right, hq] at hh
  have hr : ‖m‖^2 * ‖ρ b h‖^2 = ‖ρ (m.fst b) h‖^2 + ‖ρ e h‖^2 := by
    exact_mod_cast hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, hr]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Bost.Criterion.Gamma.Regular
