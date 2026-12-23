module

public import Mathlib.Analysis.CStarAlgebra.Multiplier
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap
open scoped MultiplierAlgebra

namespace Bost.Amenable.HigsonKasparov

namespace StrongLimit

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (T : ℕ → X →L[ℂ] Y) (C : ℝ) (hC : 0 ≤ C) (hT : ∀ n, ‖T n‖ ≤ C)

omit [CompleteSpace Y] in
include hC hT in
theorem cauchy_all_of_dense {D : Set X} (hD : Dense D)
    (h : ∀ x ∈ D, CauchySeq (fun n => T n x)) (x : X) : CauchySeq (fun n => T n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d,hd,hxd⟩ := hD.exists_dist_lt x (show 0 < ε/(4*(C+1)) from by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h d hd) (ε/2) (half_pos hε)
  refine ⟨N,fun i hi j hj => ?_⟩
  have he (n : ℕ) : dist (T n d) (T n x) < ε/4 := by
    rw [dist_eq_norm,← map_sub]
    calc
      _ ≤ C*‖d-x‖ := (T n).le_of_opNorm_le (hT n) _
      _ ≤ (C+1)*‖d-x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ε/4 := by
        rw [← dist_eq_norm,dist_comm d x]
        have hh := (lt_div_iff₀ (by positivity : 0 < 4*(C+1))).mp hxd
        nlinarith
  calc
    _ ≤ dist (T i x) (T i d)+dist (T i d) (T j d)+dist (T j d) (T j x) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (T i x) (T i d)]
      linarith [he i,he j,hN i hi j hj]

variable (h : ∀ x, CauchySeq (fun n => T n x))

def value (x : X) : Y := Classical.choose (cauchySeq_tendsto_of_complete (h x))

theorem tendsto_value (x : X) : Tendsto (fun n => T n x) atTop (𝓝 (value T h x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (h x))

def linear : X →ₗ[ℂ] Y where
  toFun := value T h
  map_add' x y := by
    apply tendsto_nhds_unique (tendsto_value T h (x+y))
    simpa only [map_add] using (tendsto_value T h x).add (tendsto_value T h y)
  map_smul' a x := by
    change value T h (a • x) = a • value T h x
    apply tendsto_nhds_unique (tendsto_value T h (a • x))
    simpa only [map_smul] using (tendsto_value T h x).const_smul a

include hT in
theorem norm_linear_le (x : X) : ‖linear T h x‖ ≤ C*‖x‖ := by
  apply le_of_tendsto (tendsto_value T h x).norm
  exact Eventually.of_forall fun n => (T n).le_of_opNorm_le (hT n) x

def operator : X →L[ℂ] Y := (linear T h).mkContinuous C (norm_linear_le T C hT h)

theorem tendsto_operator (x : X) : Tendsto (fun n => T n x) atTop (𝓝 (operator T C hT h x)) :=
  tendsto_value T h x

include hC in
theorem norm_operator_le : ‖operator T C hT h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC (norm_linear_le T C hT h)

theorem tendsto_apply_of_tendsto {x : X} (u : ℕ → X) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => T n (u n)) atTop (𝓝 (operator T C hT h x)) := by
  have he : Tendsto (fun n => T n (u n-x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun n => C*‖u n-x‖)
    · intro n
      exact (T n).le_of_opNorm_le (hT n) _
    · simpa only [sub_self,norm_zero,mul_zero] using (hu.sub_const x).norm.const_mul C
  simpa only [map_sub,sub_add_cancel,zero_add] using he.add (tendsto_operator T C hT h x)

end StrongLimit

namespace StrictLimit

variable {A : Type*} [NonUnitalCStarAlgebra A]
  (a : ℕ → A) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C)

def left (n : ℕ) : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A (a n)

def right (n : ℕ) : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip (a n)

include hC ha in
theorem norm_left (n : ℕ) : ‖left a n‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _))

include hC ha in
theorem norm_right (n : ℕ) : ‖right a n‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)).trans_eq (mul_comm _ _))

variable (hleft : ∀ x : A, CauchySeq (fun n => a n*x)) (hright : ∀ x : A, CauchySeq (fun n => x*a n))

def multiplier : 𝓜(ℂ,A) where
  fst := StrongLimit.operator (left a) C (norm_left a C hC ha) hleft
  snd := StrongLimit.operator (right a) C (norm_right a C hC ha) hright
  central x y := by
    have hL := (StrongLimit.tendsto_operator (left a) C (norm_left a C hC ha) hleft y).const_mul x
    have hR := (StrongLimit.tendsto_operator (right a) C (norm_right a C hC ha) hright x).mul_const y
    apply tendsto_nhds_unique hR
    change Tendsto (fun n => (x*a n)*y) atTop _
    simp only [mul_assoc]
    exact hL

theorem tendsto_left (x : A) : Tendsto (fun n => a n*x) atTop (𝓝 ((multiplier a C hC ha hleft hright).fst x)) :=
  StrongLimit.tendsto_operator (left a) C (norm_left a C hC ha) hleft x

theorem tendsto_right (x : A) : Tendsto (fun n => x*a n) atTop (𝓝 ((multiplier a C hC ha hleft hright).snd x)) :=
  StrongLimit.tendsto_operator (right a) C (norm_right a C hC ha) hright x

theorem multiplier_selfAdjoint (hstar : ∀ n, star (a n)=a n) :
    IsSelfAdjoint (multiplier a C hC ha hleft hright) := by
  change star (multiplier a C hC ha hleft hright) = multiplier a C hC ha hleft hright
  apply DoubleCentralizer.ext
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro x
    rw [DoubleCentralizer.star_fst]
    have hR := (continuous_star.tendsto _).comp (tendsto_right a C hC ha hleft hright (star x))
    have hL := tendsto_left a C hC ha hleft hright x
    simp only [Function.comp_def,star_mul,hstar,star_star] at hR
    exact tendsto_nhds_unique hR hL
  · apply ContinuousLinearMap.ext
    intro x
    rw [DoubleCentralizer.star_snd]
    have hL := (continuous_star.tendsto _).comp (tendsto_left a C hC ha hleft hright (star x))
    have hR := tendsto_right a C hC ha hleft hright x
    simp only [Function.comp_def,star_mul,hstar,star_star] at hL
    exact tendsto_nhds_unique hL hR

end StrictLimit

end Bost.Amenable.HigsonKasparov
