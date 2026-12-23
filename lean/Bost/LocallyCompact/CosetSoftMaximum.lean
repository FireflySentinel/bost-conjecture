module

public import Bost.LocallyCompact.CosetEntropy
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

noncomputable section
open Set

namespace Bost.LocallyCompact

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem sum_normalized_geometric_le (x y : I → ℝ) (a b : ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    (∑ i, x i ^ a * y i ^ b) ≤ (∑ i, x i)^a * (∑ i, y i)^b := by
  let X := ∑ i, x i
  let Y := ∑ i, y i
  have hX : 0 < X := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hY : 0 < Y := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  have hZ : 0 < X^a * Y^b := mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
  apply (div_le_one hZ).mp
  rw [Finset.sum_div]
  have he (i : I) : (x i ^ a * y i ^ b) / (X^a * Y^b) = (x i / X)^a * (y i/Y)^b := by
    rw [Real.div_rpow (hx i).le hX.le, Real.div_rpow (hy i).le hY.le, div_mul_div_comm]
  simp_rw [he]
  calc
    _ ≤ ∑ i, (a*(x i/X) + b*(y i/Y)) := Finset.sum_le_sum (fun i _ =>
      Real.geom_mean_le_arith_mean2_weighted ha hb (div_nonneg (hx i).le hX.le)
        (div_nonneg (hy i).le hY.le) hab)
    _ = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
      change a * (X/X) + b * (Y/Y) = 1
      rw [div_self hX.ne', div_self hY.ne', mul_one, mul_one, hab]

theorem convexOn_logSumExp : ConvexOn ℝ (univ : Set (I → ℝ)) (fun x => Real.log (∑ i, Real.exp (x i))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  change Real.log (∑ i, Real.exp (a*x i+b*y i)) ≤ a*Real.log (∑ i, Real.exp (x i)) + b*Real.log (∑ i, Real.exp (y i))
  have hX : 0 < ∑ i, Real.exp (x i) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hY : 0 < ∑ i, Real.exp (y i) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hxy : 0 < ∑ i, Real.exp (a*x i+b*y i) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hh := sum_normalized_geometric_le (fun i => Real.exp (x i)) (fun i => Real.exp (y i)) a b
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) ha hb hab
  have he (i : I) : Real.exp (x i) ^ a * Real.exp (y i) ^ b = Real.exp (a*x i+b*y i) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm (x i), mul_comm (y i)]
  simp only [he] at hh
  have hlog := Real.log_le_log hxy hh
  rwa [Real.log_mul (Real.rpow_pos_of_pos hX _).ne' (Real.rpow_pos_of_pos hY _).ne', Real.log_rpow hX, Real.log_rpow hY] at hlog

theorem convexOn_softMaximum {Λ : ℝ} (hΛ : 0 < Λ) :
    ConvexOn ℝ (univ : Set (I → ℝ)) (softMaximum Λ) := by
  let L : (I → ℝ) →ₗ[ℝ] (I × Bool → ℝ) :=
    { toFun := fun u p => if p.2 then Λ*u p.1 else -Λ*u p.1
      map_add' := fun x y => by
        funext p
        rcases p with ⟨i,b⟩
        cases b <;> simp [mul_add]
      map_smul' := fun c x => by
        funext p
        rcases p with ⟨i,b⟩
        cases b <;> simp [mul_left_comm] }
  have hL : ConvexOn ℝ (univ : Set (I → ℝ)) (fun x => Real.log (∑ p, Real.exp (L x p))) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    change Real.log (∑ p, Real.exp (L (a • x+b • y) p)) ≤ _
    rw [map_add, map_smul, map_smul]
    exact (convexOn_logSumExp (I := I × Bool)).2 (mem_univ (L x)) (mem_univ (L y)) ha hb hab
  have hsum (w : I → ℝ) : (∑ p, Real.exp (L w p)) =
      ∑ i, (Real.exp (Λ*w i)+Real.exp (-Λ*w i)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, L, LinearMap.coe_mk, AddHom.coe_mk, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hL.2 hx hy ha hb hab
  simp only [hsum, smul_eq_mul] at h
  simp only [softMaximum, smul_eq_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h hΛ.le

variable {J : Type*} [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem strictConvexOn_negativeEntropy : StrictConvexOn ℝ (probabilityWeights J) (negativeEntropy (J := J)) := by
  classical
  refine ⟨convex_probabilityWeights J, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hn : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  obtain ⟨i, hi⟩ := hn
  unfold negativeEntropy
  change (∑ j, (a*x j+b*y j) * Real.log (a*x j+b*y j)) < _
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · exact Real.strictConvexOn_mul_log.convexOn.2 (hx.1 j) (hy.1 j) ha.le hb.le hab
  · exact Real.strictConvexOn_mul_log.2 (hx.1 i) (hy.1 i) hi ha hb hab

omit [Nonempty J] in
theorem strictConvexOn_entropicObjective {Λ : ℝ} (hΛ : 0 < Λ)
    (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) :
    StrictConvexOn ℝ (probabilityWeights J) (entropicObjective Λ T p) := by
  have h₁ : ConvexOn ℝ (probabilityWeights J) (fun q => softMaximum Λ (T q-p)) := by
    refine ⟨convex_probabilityWeights J, fun x hx y hy a b ha hb hab => ?_⟩
    have he : T (a • x+b • y)-p = a • (T x-p)+b • (T y-p) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      rw [show a • T x-a • p+(b • T y-b • p) = a • T x+b • T y-(a • p+b • p) by abel,
        ← add_smul, hab, one_smul]
    change softMaximum Λ (T (a • x+b • y)-p) ≤ _
    rw [he]
    exact (convexOn_softMaximum hΛ).2 (mem_univ _) (mem_univ _) ha hb hab
  have h₂ : StrictConvexOn ℝ (probabilityWeights J) (fun q => negativeEntropy q / Λ) := by
    refine ⟨convex_probabilityWeights J, fun x hx y hy hxy a b ha hb hab => ?_⟩
    change negativeEntropy (a • x+b • y) / Λ < a*(negativeEntropy x / Λ)+b*(negativeEntropy y / Λ)
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_lt_div_of_pos_right (strictConvexOn_negativeEntropy.2 hx hy hxy ha hb hab) hΛ
  exact h₁.add_strictConvexOn h₂

theorem existsUnique_entropy_fit {Λ : ℝ} (hΛ : 0 < Λ) (T : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : I → ℝ)
    {q₀ : J → ℝ} (hq₀ : q₀ ∈ probabilityWeights J) (hp₀ : T q₀ = p) :
    ∃! q ∈ probabilityWeights J, IsMinOn (entropicObjective Λ T p) (probabilityWeights J) q := by
  obtain ⟨q,hq,hmin,-⟩ := exists_entropy_fit hΛ T p hq₀ hp₀
  exact ⟨q,⟨hq,hmin⟩,fun y hy => (strictConvexOn_entropicObjective hΛ T p).eq_of_isMinOn hy.2 hmin hy.1 hq⟩

end Bost.LocallyCompact
