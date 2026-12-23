module

public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.RhoPath
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

noncomputable section
open Set Filter Topology Function
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Statement

def circleProfile (f : C₀(openCube 1, ℂ)) (r : ℝ) : ℂ := extendZero cubeCoordinate f (r : ℂ)

theorem continuous_circleProfile (f : C₀(openCube 1, ℂ)) : Continuous (circleProfile f) :=
  (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f).comp
    Complex.continuous_ofReal

theorem circleProfile_zero (f : C₀(openCube 1, ℂ)) : circleProfile f 0 = 0 := by
  change Function.extend cubeCoordinate f 0 ((0 : ℝ) : ℂ).re = 0
  exact extend_eq_zero cubeCoordinate f zero_notMem_range_cubeCoordinate

theorem circleProfile_one (f : C₀(openCube 1, ℂ)) : circleProfile f 1 = 0 := by
  change Function.extend cubeCoordinate f 0 ((1 : ℝ) : ℂ).re = 0
  exact extend_eq_zero cubeCoordinate f one_notMem_range_cubeCoordinate

def circleLift (f : C₀(openCube 1, ℂ)) : Circle → ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (circleProfile f) ∘ (AddCircle.homeomorphCircle one_ne_zero).symm

theorem continuous_circleLift (f : C₀(openCube 1, ℂ)) : Continuous (circleLift f) :=
  (AddCircle.liftIco_zero_continuous ((circleProfile_zero f).trans (circleProfile_one f).symm)
    (continuous_circleProfile f).continuousOn).comp (Homeomorph.continuous _)

def circleFunction (f : C₀(openCube 1, ℂ)) : ℂ → ℂ :=
  Function.extend (fun z : Circle => (z : ℂ)) (circleLift f) 0

theorem circleFunction_coe (f : C₀(openCube 1, ℂ)) (z : Circle) :
    circleFunction f z = circleLift f z :=
  Subtype.val_injective.extend_apply _ _ _

theorem continuousOn_circleFunction (f : C₀(openCube 1, ℂ)) :
    ContinuousOn (circleFunction f) (Metric.sphere 0 1) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine (continuous_circleLift f).congr fun z : Circle => ?_
  exact (circleFunction_coe f z).symm

theorem circleFunction_exp (f : C₀(openCube 1, ℂ)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    circleFunction f (Complex.exp (2 * Real.pi * Complex.I * r)) = circleProfile f r := by
  have h : ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (r : AddCircle (1 : ℝ)) :
      Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * r) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    ring_nf
  rw [← h, circleFunction_coe, circleLift, Function.comp_apply, Homeomorph.symm_apply_apply]
  exact AddCircle.liftIco_zero_coe_apply hr

theorem exists_exp_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ r ∈ Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * r) = z := by
  have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have h : Complex.exp (2 * Real.pi * Complex.I * (z.arg / (2 * Real.pi) : ℝ)) = z := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz', Complex.ofReal_one, one_mul] at h1
    refine (congrArg Complex.exp ?_).trans h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  refine ⟨Int.fract (z.arg / (2 * Real.pi)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  refine Eq.trans ?_ h
  rw [Int.fract]
  push_cast
  rw [mul_sub, Complex.exp_sub]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ⌊z.arg / (2 * Real.pi)⌋) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, div_one]

theorem circleFunction_add (f g : C₀(openCube 1, ℂ)) (z : ℂ) :
    circleFunction (f + g) z = circleFunction f z + circleFunction g z := by
  by_cases hz : ∃ w : Circle, (w : ℂ) = z
  · obtain ⟨w, rfl⟩ := hz
    simp only [circleFunction_coe]
    exact congrFun (extendZero_add cubeCoordinate isOpenEmbedding_cubeCoordinate f g) _
  · simp only [circleFunction, Function.extend_apply' _ _ _ hz, Pi.zero_apply, add_zero]

theorem circleFunction_mul (f g : C₀(openCube 1, ℂ)) (z : ℂ) :
    circleFunction (f * g) z = circleFunction f z * circleFunction g z := by
  by_cases hz : ∃ w : Circle, (w : ℂ) = z
  · obtain ⟨w, rfl⟩ := hz
    simp only [circleFunction_coe]
    exact congrFun (extendZero_mul cubeCoordinate isOpenEmbedding_cubeCoordinate f g) _
  · simp only [circleFunction, Function.extend_apply' _ _ _ hz, Pi.zero_apply, mul_zero]

theorem circleFunction_smul (c : ℂ) (f : C₀(openCube 1, ℂ)) (z : ℂ) :
    circleFunction (c • f) z = c • circleFunction f z := by
  by_cases hz : ∃ w : Circle, (w : ℂ) = z
  · obtain ⟨w, rfl⟩ := hz
    simp only [circleFunction_coe]
    exact congrFun (extendZero_smul cubeCoordinate isOpenEmbedding_cubeCoordinate c f) _
  · simp only [circleFunction, Function.extend_apply' _ _ _ hz, Pi.zero_apply, smul_zero]

theorem circleFunction_star (f : C₀(openCube 1, ℂ)) (z : ℂ) :
    circleFunction (star f) z = star (circleFunction f z) := by
  by_cases hz : ∃ w : Circle, (w : ℂ) = z
  · obtain ⟨w, rfl⟩ := hz
    simp only [circleFunction_coe]
    exact congrFun (extendZero_star cubeCoordinate isOpenEmbedding_cubeCoordinate f) _
  · simp only [circleFunction, Function.extend_apply' _ _ _ hz, Pi.zero_apply, star_zero]

theorem circleFunction_generator {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    circleFunction circleGenerator z = z - 1 := by
  obtain ⟨r, hr, rfl⟩ := exists_exp_of_mem_sphere hz
  rw [circleFunction_exp _ hr]
  rcases eq_or_lt_of_le hr.1 with h | h
  · rw [← h, circleProfile_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  · have hmem : r ∈ range cubeCoordinate := by
      rw [range_cubeCoordinate]
      exact ⟨h, hr.2⟩
    obtain ⟨x, hx⟩ := hmem
    rw [circleProfile, ← hx, extendZero_apply cubeCoordinate isOpenEmbedding_cubeCoordinate,
      circleGenerator_apply]
    rfl

def circleCalculus {D : Type*} [CStarAlgebra D] (u : D) [IsStarNormal u]
    (hu : spectrum ℂ u ⊆ Metric.sphere 0 1) : C₀(openCube 1, ℂ) →⋆ₙₐ[ℂ] D where
  toFun f := cfc (circleFunction f) u
  map_smul' c f := by
    change cfc (circleFunction (c • f)) u = c • cfc (circleFunction f) u
    rw [← cfc_smul c (circleFunction f) u ((continuousOn_circleFunction f).mono hu)]
    exact cfc_congr fun z _ => circleFunction_smul c f z
  map_zero' := by
    refine (cfc_congr (g := fun _ => (0 : ℂ)) fun z _ => ?_).trans (cfc_const_zero ℂ u)
    have h := circleFunction_smul 0 (0 : C₀(openCube 1, ℂ)) z
    rwa [zero_smul, zero_smul] at h
  map_add' f g := by
    change cfc (circleFunction (f + g)) u = cfc (circleFunction f) u + cfc (circleFunction g) u
    rw [← cfc_add u (circleFunction f) (circleFunction g)
      ((continuousOn_circleFunction f).mono hu) ((continuousOn_circleFunction g).mono hu)]
    exact cfc_congr fun z _ => circleFunction_add f g z
  map_mul' f g := by
    change cfc (circleFunction (f * g)) u = cfc (circleFunction f) u * cfc (circleFunction g) u
    rw [← cfc_mul (circleFunction f) (circleFunction g) u
      ((continuousOn_circleFunction f).mono hu) ((continuousOn_circleFunction g).mono hu)]
    exact cfc_congr fun z _ => circleFunction_mul f g z
  map_star' f := by
    rw [← cfc_star (circleFunction f) u]
    exact cfc_congr fun z _ => circleFunction_star f z

theorem circleCalculus_generator {D : Type*} [CStarAlgebra D] (u : D) [IsStarNormal u]
    (hu : spectrum ℂ u ⊆ Metric.sphere 0 1) : circleCalculus u hu circleGenerator = u - 1 := by
  change cfc (circleFunction circleGenerator) u = u - 1
  rw [cfc_congr (g := fun z => z - 1) fun z hz => circleFunction_generator (hu hz),
    cfc_sub (fun z : ℂ => z) (fun _ => (1 : ℂ)) u, cfc_id' ℂ u, cfc_const_one ℂ u]

end Bost.Asymptotic
