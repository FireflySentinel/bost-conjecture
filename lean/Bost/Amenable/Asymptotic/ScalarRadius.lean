module

public import Bost.Amenable.Asymptotic.CircleFamily
public import Bost.Amenable.Asymptotic.Rho
public import Bost.Amenable.Asymptotic.CubeElement

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} {E : HilbertObj B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance : PartialOrder E.module.hilbert.adjointable := CStarAlgebra.spectralOrder _

local instance : StarOrderedRing E.module.hilbert.adjointable :=
  CStarAlgebra.spectralOrderedRing _

theorem spectrum_subset_of_norm {A : Type*} [CStarAlgebra A] {a : A}
    (h1 : ‖a‖ ≤ 1) (h2 : ‖1 - a‖ ≤ 1) : spectrum ℝ a ⊆ Icc 0 1 := by
  intro t ht
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [spectrum.of_subsingleton] at ht
    exact ht
  have ha := (spectrum.norm_le_norm_of_mem ht).trans h1
  have hb : 1 - t ∈ spectrum ℝ (1 - a) := by
    rw [← map_one (algebraMap ℝ A), ← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub rfl ht
  have hb' := (spectrum.norm_le_norm_of_mem hb).trans h2
  rw [Real.norm_eq_abs, abs_le] at ha hb'
  exact ⟨by linarith, ha.2⟩

theorem radiusBounds_of_norm {r : openCube 1 →ᵇ E.module.hilbert.adjointable}
    (hr : IsSelfAdjoint r) (h1 : ‖r‖ ≤ 1) (h2 : ‖1 - r‖ ≤ 1) : RadiusBounds E r :=
  ⟨hr, spectrum_subset_of_norm h1 h2⟩

def scalarRadius (f : openCube 1 → ℝ) (hf : Continuous f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    openCube 1 →ᵇ E.module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (f x : ℂ) • (1 : E.module.hilbert.adjointable))
    ((Complex.continuous_ofReal.comp hf).smul continuous_const)
    ‖(1 : E.module.hilbert.adjointable)‖ fun x => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hb x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x).2

theorem scalarRadius_apply (f : openCube 1 → ℝ) (hf : Continuous f)
    (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : openCube 1) :
    scalarRadius (E := E) f hf hb x = (f x : ℂ) • 1 := rfl

theorem norm_one_adjointable_le : ‖(1 : E.module.hilbert.adjointable)‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

theorem scalarRadius_radius (F : E.module.hilbert.adjointable) (f : openCube 1 → ℝ)
    (hf : Continuous f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h0 : Tendsto (fun x => f x * (1 - f x)) (cocompact (openCube 1)) (𝓝 0)) :
    Radius F (scalarRadius (E := E) f hf hb) := by
  have hs (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      ‖(c : ℂ) • (1 : E.module.hilbert.adjointable)‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    exact (mul_le_mul hc1 norm_one_adjointable_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hsa : IsSelfAdjoint (scalarRadius (E := E) f hf hb) := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change star ((f x : ℂ) • (1 : E.module.hilbert.adjointable)) = (f x : ℂ) • 1
    rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hbounds : RadiusBounds E (scalarRadius (E := E) f hf hb) := by
    refine radiusBounds_of_norm hsa ?_ ?_
    · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => hs _ (hb x).1 (hb x).2
    · refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => ?_
      change ‖(1 : E.module.hilbert.adjointable) - (f x : ℂ) • 1‖ ≤ 1
      have e : (1 : E.module.hilbert.adjointable) - (f x : ℂ) • 1 = ((1 - f x : ℝ) : ℂ) • 1 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [e]
      exact hs _ (sub_nonneg.mpr (hb x).2) (sub_le_self _ (hb x).1)
  have hz (x : openCube 1 →ᵇ E.module.hilbert.adjointable) (hx : x = 0) : Negligible E x := by
    rw [hx]
    exact Negligible.zero
  have ht (g : G) : translateFamily E g (scalarRadius (E := E) f hf hb) =
      scalarRadius (E := E) f hf hb := by
    refine BoundedContinuousFunction.ext fun x => ?_
    change multiplierAction E.module g ((f x : ℂ) • (1 : E.module.hilbert.adjointable)) =
      (f x : ℂ) • 1
    rw [(multiplierAction E.module).smul_toMonoidHom, map_one]
  refine { toRadiusBounds := hbounds, commute := hz _ ?_, absorb := fun k hk => ?_,
           translate := fun g => hz _ (by rw [ht, sub_self]), continuous_translate := ?_ }
  · refine BoundedContinuousFunction.ext fun x => ?_
    change ((f x : ℂ) • (1 : E.module.hilbert.adjointable)) * F - F * ((f x : ℂ) • 1) = 0
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_self]
  · have e (x : openCube 1) : (scalarRadius (E := E) f hf hb *
        (1 - scalarRadius (E := E) f hf hb) *
          BoundedContinuousFunction.const (openCube 1) k) x =
        ((f x * (1 - f x) : ℝ) : ℂ) • k := by
      change ((f x : ℂ) • (1 : E.module.hilbert.adjointable)) * (1 - (f x : ℂ) • 1) * k = _
      have e1 : (1 : E.module.hilbert.adjointable) - (f x : ℂ) • 1 = ((1 - f x : ℝ) : ℂ) • 1 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [e1, smul_mul_smul_comm, one_mul, smul_mul_assoc, one_mul, Complex.ofReal_mul]
    refine ⟨fun x => ?_, ?_⟩
    · rw [e]
      exact E.module.hilbert.compactOperators.smul_mem _ hk
    · have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      rw [Complex.ofReal_zero] at h
      have h' := h.smul_const k
      rw [zero_smul] at h'
      exact h'.congr fun x => (e x).symm
  · simp only [ht]
    exact continuous_const

theorem rhoWeight_mem (x : openCube 1) : rhoWeight x ∈ Icc (0 : ℝ) 1 :=
  ⟨rhoWeight_nonneg x, rhoWeight_le_one x⟩

theorem coordinate_mem (x : openCube 1) : (x.val 0 : ℝ) ∈ Icc (0 : ℝ) 1 := (x.val 0).property

theorem continuous_coordinate : Continuous fun x : openCube 1 => (x.val 0 : ℝ) :=
  continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)

theorem tendsto_coordinate_defect :
    Tendsto (fun x : openCube 1 => (x.val 0 : ℝ) * (1 - x.val 0)) (cocompact (openCube 1))
      (𝓝 0) := by
  have h := tendsto_cube (X := ℝ)
    ⟨fun t : I => (t : ℝ) * (1 - t),
      continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)⟩
    (by simp) (by simp)
  exact h

theorem tendsto_weight_defect :
    Tendsto (fun x : openCube 1 => rhoWeight x * (1 - rhoWeight x)) (cocompact (openCube 1))
      (𝓝 0) := by
  refine tendsto_rhoDefect _ 1 (fun x => ?_) (fun _ => 0) tendsto_const_nhds fun x hx => ?_
  · have h := rhoWeight_mem x
    change _ ≤ rhoWeight x * 1
    rw [Real.norm_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2))]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ h.1) h.1
  · have h : rhoWeight x = 1 := min_eq_left hx
    rw [h, sub_self, mul_zero]

end Bost.Asymptotic
