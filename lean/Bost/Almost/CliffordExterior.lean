module

public import Bost.Lafforgue.Poincare.Fiber
public import Bost.Lafforgue.Poincare.CartanCalc
public import Mathlib.Algebra.Star.BigOperators

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem extMul_extMul_self (v : V) {k : ℕ} (a : Alt V k) : extMul v (extMul v a) = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  let l := (innerSL ℝ v).toLinearMap
  let q : V →ₗ[ℝ] V →ₗ[ℝ] V [⋀^Fin k]→ₗ[ℝ] ℂ := l.smulRight (l.smulRight a.toAlternatingMap)
  have hq : ∀ x y, q x y = q y x := by
    intro x y
    ext z
    simp only [q, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_smul]
    rw [mul_comm (l x) (l y)]
  have he : (ContinuousAlternatingMap.toAlternatingMapLinear ∘ₗ
      (↑((innerSL ℝ v).smulRight (extMul v a)) : V →ₗ[ℝ] Alt V (k+1))) =
      AlternatingMap.alternatizeUncurryFinLM ∘ₗ q := by
    apply LinearMap.ext
    intro x
    apply AlternatingMap.ext
    intro z
    simp only [LinearMap.comp_apply, ContinuousAlternatingMap.toAlternatingMapLinear_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      ContinuousAlternatingMap.coe_toAlternatingMap, ContinuousAlternatingMap.smul_apply,
      AlternatingMap.alternatizeUncurryFinLM_apply, q, LinearMap.smulRight_apply,
      AlternatingMap.alternatizeUncurryFin_apply]
    simp only [extMul, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum,
      ContinuousLinearMap.smulRight_apply, l]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousAlternatingMap.smul_apply]
    exact smul_comm ((innerSL ℝ v) x) ((-1 : ℤ) ^ (i : ℕ)) _
  change (ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ v).smulRight (extMul v a))).toAlternatingMap = 0
  rw [ContinuousAlternatingMap.toAlternatingMap_alternatizeUncurryFin, he]
  exact AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hq

omit [FiniteDimensional ℝ V] in
theorem intMul_extMul_add (v w : V) {k : ℕ} (a : Alt V (k+1)) :
    intMul v (extMul w a) + extMul w (intMul v a) = ⟪w,v⟫_ℝ • a := by
  rw [add_comm (intMul v (extMul w a)) (extMul w (intMul v a))]
  ext x
  simp only [ContinuousAlternatingMap.add_apply, intMul, ContinuousAlternatingMap.curryLeft_apply_apply,
    extMul, ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, innerSL_apply_apply]
  rw [Fin.sum_univ_succ (n := k+1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, pow_zero, one_smul,
    CartanCalc.removeNth_succ_cons, Fin.removeNth_zero]
  exact CartanCalc.sum_alt_aux _ _

local notation "basisV" => stdOrthonormalBasis ℝ V

theorem fib_inner_sum {k : ℕ} (a b : Alt V k) :
    ⟪toFib V k a,toFib V k b⟫_ℂ = (k.factorial : ℂ)⁻¹ *
      ∑ s : Fin k → Fin (Module.finrank ℝ V),
        star (a (basisV ∘ s)) * b (basisV ∘ s) := by
  change ⟪altCoords V k a,altCoords V k b⟫_ℂ = _
  rw [PiLp.inner_apply, Finset.mul_sum]
  have h : ((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ * ((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ =
      (k.factorial : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity)]
    simp only [Complex.ofReal_natCast]
  apply Finset.sum_congr rfl
  intro s _
  rw [RCLike.inner_apply]
  change (((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ * b (basisV ∘ s)) *
    star (((Real.sqrt (k.factorial : ℝ) : ℂ))⁻¹ * a (basisV ∘ s)) = _
  have hs : star (((Real.sqrt (k.factorial : ℝ)) : ℂ)⁻¹) = ((Real.sqrt (k.factorial : ℝ)) : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [star_mul, hs, ← h]
  ring

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem comp_insertNth {I : Type*} (b : I → V) {k : ℕ} (i : Fin (k+1)) (j : I) (t : Fin k → I) :
    b ∘ (i.insertNth j t : Fin (k+1) → I) = i.insertNth (b j) (b ∘ t) := by
  funext l
  by_cases h : l = i
  · subst l
    simp [Function.comp_apply]
  · obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq h
    simp [Function.comp_apply]

theorem extMul_inner_slot (v : V) {k : ℕ} (a : Alt V k) (b : Alt V (k+1)) (i : Fin (k+1)) :
    (∑ s : Fin (k+1) → Fin (Module.finrank ℝ V),
      star (((-1 : ℤ) ^ i.val) • (⟪v,basisV (s i)⟫_ℝ • a (basisV ∘ i.removeNth s))) * b (basisV ∘ s)) =
      ∑ t : Fin k → Fin (Module.finrank ℝ V), star (a (basisV ∘ t)) * intMul v b (basisV ∘ t) := by
  let I := Fin (Module.finrank ℝ V)
  let F (s : Fin (k+1) → I) :=
    star (((-1 : ℤ) ^ i.val) • (⟪v,basisV (s i)⟫_ℝ • a (basisV ∘ i.removeNth s))) * b (basisV ∘ s)
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) => I) i
  change (∑ s, F s) = _
  calc
    _ = ∑ p : I × (Fin k → I), F (e p) := (Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl)).symm
    _ = ∑ p : I × (Fin k → I), star (a (basisV ∘ p.2)) *
        ((⟪v,basisV p.1⟫_ℝ : ℂ) * intMul (basisV p.1) b (basisV ∘ p.2)) := by
      apply Finset.sum_congr rfl
      rintro ⟨j,t⟩ _
      change F (i.insertNth j t) = _
      dsimp only [F]
      rw [Fin.insertNth_apply_same, Fin.removeNth_insertNth, comp_insertNth, b.map_insertNth]
      change star (((-1 : ℤ) ^ i.val) • (⟪v,basisV j⟫_ℝ • a (basisV ∘ t))) *
        (((-1 : ℤ) ^ i.val) • intMul (basisV j) b (basisV ∘ t)) = _
      rw [star_smul, star_trivial, star_smul, star_trivial]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Complex.real_smul]
      have he : ((-1 : ℂ)^i.val) * ((-1 : ℂ)^i.val) = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      calc _ = (((-1 : ℂ)^i.val) * ((-1 : ℂ)^i.val)) *
            (star (a (basisV ∘ t)) * ((⟪v,basisV j⟫_ℝ : ℂ) * intMul (basisV j) b (basisV ∘ t))) := by ring
        _ = _ := by rw [he, one_mul]
    _ = ∑ t : Fin k → I, star (a (basisV ∘ t)) * intMul v b (basisV ∘ t) := by
      rw [Fintype.sum_prod_type' (f := fun j : I => fun t : Fin k → I =>
        star (a (basisV ∘ t)) * ((⟪v,basisV j⟫_ℝ : ℂ) * intMul (basisV j) b (basisV ∘ t))), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      congr 1
      have h := congrArg (fun y : V => (b.curryLeft y) (basisV ∘ t)) ((stdOrthonormalBasis ℝ V).sum_repr' v)
      change (b.curryLeft (∑ j : I, ⟪basisV j,v⟫_ℝ • basisV j)) (basisV ∘ t) = _ at h
      simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, Complex.real_smul] at h
      simpa only [intMul, real_inner_comm v] using h

theorem extMul_inner_intMul (v : V) {k : ℕ} (a : Alt V k) (b : Alt V (k+1)) :
    ⟪toFib V (k+1) (extMul v a), toFib V (k+1) b⟫_ℂ =
      ⟪toFib V k a, toFib V k (intMul v b)⟫_ℂ := by
  rw [fib_inner_sum, fib_inner_sum]
  simp only [extMul, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, Function.comp_apply,
    innerSL_apply_apply, star_sum, Finset.sum_mul]
  have htail (i : Fin (k+1)) (s : Fin (k+1) → Fin (Module.finrank ℝ V)) :
      i.removeNth (basisV ∘ s) = basisV ∘ i.removeNth s := rfl
  simp_rw [htail]
  rw [Finset.sum_comm]
  rw [show (∑ i : Fin (k+1), ∑ s : Fin (k+1) → Fin (Module.finrank ℝ V),
    star (((-1 : ℤ) ^ i.val) • (⟪v,basisV (s i)⟫_ℝ • a (basisV ∘ i.removeNth s))) * b (basisV ∘ s)) =
      ∑ _ : Fin (k+1), ∑ t : Fin k → Fin (Module.finrank ℝ V),
        star (a (basisV ∘ t)) * intMul v b (basisV ∘ t) from Finset.sum_congr rfl fun i _ => extMul_inner_slot v a b i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [mul_right_comm (((k+1 : ℕ) : ℂ)⁻¹), inv_mul_cancel₀ hn, one_mul]

end Bost.Lafforgue
