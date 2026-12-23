module

public import Bost.Analytic.IdempotentKZero
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public noncomputable section

attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure ContinuousLinearMap Set Function
  TopologicalSpace
open scoped CompactlySupported BoundedContinuousFunction ENNReal InnerProductSpace CStarAlgebra
  Topology ZeroAtInfty

namespace Bost.Criterion.Haar.Green

open Analytic

universe u v w

variable (A : Type w) [NonUnitalCStarAlgebra A] [BottData ℂ] [NeZero (BottData.d ℂ)]
  [NeZero (BottData.c ℂ)]

theorem idempotentClass_of_partialIsometry (v p q : A) (hv : v * v = 0) (hp : star v * v = p)
    (hq : v * star v = q) (hpi : p * p = p) (hqi : q * q = q) :
    idealIdempotentKZero (𝕜 := ℂ) p hpi = idealIdempotentKZero (𝕜 := ℂ) q hqi := by
  have hps : star p = p := by rw [← hp, star_mul, star_star]
  have hpv : p * v = 0 := by rw [← hp, mul_assoc, hv, mul_zero]
  have hvp : star v * p = 0 := by
    rw [← hp, ← mul_assoc, ← star_mul, hv, star_zero, zero_mul]
  have hvpv : v * p = v := by
    have h : star (v - v * p) * (v - v * p) = 0 := by
      have h₁ : star (v - v * p) = star v - p * star v := by rw [star_sub, star_mul, hps]
      rw [h₁, sub_mul, mul_sub, mul_sub, mul_assoc p (star v) v, mul_assoc p (star v) (v * p),
        ← mul_assoc (star v) v p, hp, hpi, hpi, sub_self]
    have hn : ‖v - v * p‖ * ‖v - v * p‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h, norm_zero]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))).symm
  let c : Set.Icc (0 : ℝ) 1 → ℂ := fun t => (Real.cos (t.val * (Real.pi / 2)) : ℂ)
  let s : Set.Icc (0 : ℝ) 1 → ℂ := fun t => (Real.sin (t.val * (Real.pi / 2)) : ℂ)
  let x : Set.Icc (0 : ℝ) 1 → A := fun t => c t • p + s t • v
  have hxx (t : Set.Icc (0 : ℝ) 1) : star (x t) * x t = p := by
    have hc : star (c t) = c t := Complex.conj_ofReal _
    have hs : star (s t) = s t := Complex.conj_ofReal _
    have h1 : c t * c t + s t * s t = 1 := by
      change (Real.cos _ : ℂ) * (Real.cos _ : ℂ) + (Real.sin _ : ℂ) * (Real.sin _ : ℂ) = 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← pow_two, ← pow_two,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    change star (c t • p + s t • v) * (c t • p + s t • v) = p
    rw [star_add, star_smul, star_smul, hc, hs, hps, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, hpi, hpv, hvp, hp, smul_zero, add_zero, zero_add]
    rw [← add_smul, h1, one_smul]
  have hxp (t : Set.Icc (0 : ℝ) 1) : x t * p = x t := by
    change (c t • p + s t • v) * p = c t • p + s t • v
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, hpi, hvpv]
  have hidem (t : Set.Icc (0 : ℝ) 1) : x t * star (x t) * (x t * star (x t)) = x t * star (x t) := by
    rw [mul_assoc, ← mul_assoc (star (x t)), hxx, ← mul_assoc, hxp]
  have hcont : Continuous fun t => x t * star (x t) := by
    have hc : Continuous c := Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const))
    have hs : Continuous s := Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const))
    have hx : Continuous x := (hc.smul continuous_const).add (hs.smul continuous_const)
    exact hx.mul hx.star
  have h₀ : x 0 * star (x 0) = p := by
    have h : x 0 = p := by
      change (Real.cos (0 * (Real.pi / 2)) : ℂ) • p + (Real.sin (0 * (Real.pi / 2)) : ℂ) • v = p
      rw [zero_mul, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
        zero_smul, add_zero]
    rw [h, hps, hpi]
  have h₁ : x 1 * star (x 1) = q := by
    have h : x 1 = v := by
      change (Real.cos (1 * (Real.pi / 2)) : ℂ) • p + (Real.sin (1 * (Real.pi / 2)) : ℂ) • v = v
      rw [one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero,
        one_smul, zero_smul, zero_add]
    rw [h, hq]
  have h := idealIdempotentKZero_path (𝕜 := ℂ) (fun t => x t * star (x t)) hcont hidem
  have hA (a b : A) (ha : a * a = a) (hb : b * b = b) (hab : a = b) :
      idealIdempotentKZero (𝕜 := ℂ) a ha = idealIdempotentKZero (𝕜 := ℂ) b hb := by
    subst hab
    rfl
  exact (hA _ _ hpi (hidem 0) h₀.symm).trans (h.trans (hA _ _ (hidem 1) hqi h₁))

omit [NeZero (BottData.c ℂ)] in
theorem K_bijective_of_factorization {X Y X' Y' : Type*}
    [NonUnitalNormedRing X] [NormedSpace ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X]
    [NonUnitalNormedRing Y] [NormedSpace ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y]
    [NonUnitalNormedRing X'] [NormedSpace ℂ X'] [IsScalarTower ℂ X' X'] [SMulCommClass ℂ X' X']
    [NonUnitalNormedRing Y'] [NormedSpace ℂ Y'] [IsScalarTower ℂ Y' Y'] [SMulCommClass ℂ Y' Y']
    (f : X →ₙₐ[ℂ] Y) (σ : X →ₙₐ[ℂ] X') (c : X' →ₙₐ[ℂ] Y') (ε : Y' →ₙₐ[ℂ] Y)
    (hf : Continuous f) (hσ : Continuous σ) (hc : Continuous c) (hε : Continuous ε)
    (he : ε.comp (c.comp σ) = f) (j : ℤ)
    (bσ : Function.Bijective (nonUnitalKComparisonMap σ hσ j))
    (bc : Function.Bijective (nonUnitalKComparisonMap c hc j))
    (bε : Function.Bijective (nonUnitalKComparisonMap ε hε j)) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) := by
  subst he
  have h₁ : Continuous (c.comp σ) := hc.comp hσ
  rw [nonUnitalKComparisonMap_comp j (c.comp σ) ε h₁ hε hf,
    nonUnitalKComparisonMap_comp j σ c hσ hc h₁]
  exact bε.comp (bc.comp bσ)

end Bost.Criterion.Haar.Green
