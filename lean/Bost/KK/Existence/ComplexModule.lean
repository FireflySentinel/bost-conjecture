module

public import Bost.KK.Existence.Cx
public import Bost.KK.External.PreHilbert
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

open Complex Analytic


variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  (R : RealForm B B') (M : HilbertModule ℝ B)

namespace ComplexModule

open Cx

def pairFun (z w : Cx M.V) : B' :=
  R.ι (M.inner (fst z) (fst w) + M.inner (snd z) (snd w)) +
    I • R.ι (M.inner (fst z) (snd w) - M.inner (snd z) (fst w))

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem re_pairFun (z w : Cx M.V) :
    R.re (pairFun R M z w) = M.inner (fst z) (fst w) + M.inner (snd z) (snd w) := R.re_mk _ _

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem im_pairFun (z w : Cx M.V) :
    R.im (pairFun R M z w) = M.inner (fst z) (snd w) - M.inner (snd z) (fst w) := R.im_mk _ _

theorem inner_smul_right' (r : ℝ) (x y : M.V) : M.inner x (r • y) = r • M.inner x y :=
  M.inner_smul r x y

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_add (z w w' : Cx M.V) :
    pairFun R M z (w + w') = pairFun R M z w + pairFun R M z w' := by
  simp only [pairFun, fst_add, snd_add, M.inner_add, map_add, map_sub, smul_add, smul_sub]
  abel

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_smul (c : ℂ) (z w : Cx M.V) : pairFun R M z (c • w) = c • pairFun R M z w := by
  have h₁ : M.inner (fst z) (fst (c • w)) + M.inner (snd z) (snd (c • w)) =
      c.re • (M.inner (fst z) (fst w) + M.inner (snd z) (snd w)) -
        c.im • (M.inner (fst z) (snd w) - M.inner (snd z) (fst w)) := by
    simp only [fst_smul, snd_smul, M.inner_sub_right, M.inner_add, inner_smul_right']
    module
  have h₂ : M.inner (fst z) (snd (c • w)) - M.inner (snd z) (fst (c • w)) =
      c.im • (M.inner (fst z) (fst w) + M.inner (snd z) (snd w)) +
        c.re • (M.inner (fst z) (snd w) - M.inner (snd z) (fst w)) := by
    simp only [fst_smul, snd_smul, M.inner_sub_right, M.inner_add, inner_smul_right']
    module
  rw [pairFun, pairFun, R.smul_mk, h₁, h₂]

def pair (z : Cx M.V) : Cx M.V →ₗ[ℂ] B' where
  toFun := pairFun R M z
  map_add' := pairFun_add R M z
  map_smul' c w := pairFun_smul R M c z w

omit [PartialOrder B'] [StarOrderedRing B'] in
@[simp] theorem pair_apply (z w : Cx M.V) : pair R M z w = pairFun R M z w := rfl

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_star (z w : Cx M.V) : star (pairFun R M z w) = pairFun R M w z := by
  rw [pairFun, R.star_mk, pairFun]
  congr 2
  · rw [star_add, M.inner_star, M.inner_star]
  · rw [star_sub, M.inner_star, M.inner_star, neg_sub]

def rightFun (b : B') (z : Cx M.V) : Cx M.V :=
  mk (M.right (R.re b) (fst z) - M.right (R.im b) (snd z))
    (M.right (R.im b) (fst z) + M.right (R.re b) (snd z))

omit [PartialOrder B'] [StarOrderedRing B'] in
@[simp] theorem fst_rightFun (b : B') (z : Cx M.V) :
    fst (rightFun R M b z) = M.right (R.re b) (fst z) - M.right (R.im b) (snd z) := rfl

omit [PartialOrder B'] [StarOrderedRing B'] in
@[simp] theorem snd_rightFun (b : B') (z : Cx M.V) :
    snd (rightFun R M b z) = M.right (R.im b) (fst z) + M.right (R.re b) (snd z) := rfl

def rightLin (b : B') : Cx M.V →ₗ[ℂ] Cx M.V where
  toFun := rightFun R M b
  map_add' z w := by ext <;> simp <;> abel
  map_smul' c z := by ext <;> simp [map_smul] <;> module

def right : B' →ₗ[ℂ] Cx M.V →ₗ[ℂ] Cx M.V where
  toFun := rightLin R M
  map_add' b d := by
    ext z <;> simp [rightLin] <;> abel
  map_smul' c b := by
    ext z <;> simp [rightLin, R.re_smul, R.im_smul] <;> module

omit [PartialOrder B'] [StarOrderedRing B'] in
@[simp] theorem right_apply (b : B') (z : Cx M.V) : right R M b z = rightFun R M b z := rfl

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem right_mul (b d : B') (z : Cx M.V) :
    right R M (b * d) z = right R M d (right R M b z) := by
  ext <;> simp [R.re_mul, R.im_mul, M.right_mul] <;> abel

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem pair_right (z w : Cx M.V) (b : B') :
    pairFun R M z (rightFun R M b w) = pairFun R M z w * b := by
  conv_rhs => rw [pairFun, ← R.decompose b, R.mul_mk]
  rw [pairFun]
  congr 2
  · simp only [fst_rightFun, snd_rightFun, M.inner_sub_right, M.inner_add, M.inner_right,
      add_mul, sub_mul]
    abel
  · simp only [fst_rightFun, snd_rightFun, M.inner_sub_right, M.inner_add, M.inner_right,
      add_mul, sub_mul]
    abel_nf

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem pair_right_left (z w : Cx M.V) (b : B') :
    pairFun R M (rightFun R M b z) w = star b * pairFun R M z w := by
  rw [← pairFun_star, pair_right, star_mul, pairFun_star]

theorem ι_inner_nonneg (x : M.V) : 0 ≤ R.ι (M.inner x x) := by
  obtain ⟨b, hb⟩ := M.inner_positive x
  rw [hb, map_mul, map_star]
  exact star_mul_self_nonneg _

omit [CStarRing B] [PartialOrder B'] [StarOrderedRing B'] in
theorem ι_re_eq (p : B') : R.ι (R.re p) = (2⁻¹ : ℝ) • (p + R.conj p) := by
  have h : p + R.conj p = R.ι (R.re p) + R.ι (R.re p) := by
    conv_lhs => rw [← R.decompose p]
    rw [RealForm.conj, R.re_mk, R.im_mk, map_neg, smul_neg]
    abel
  rw [h, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem eq_zero_of_pairFun_self_eq_zero_re {z : Cx M.V}
    (h : R.ι (R.re (pairFun R M z z)) = 0) : z = 0 := by
  rw [re_pairFun, map_add] at h
  have h₁ := ι_inner_nonneg R M (fst z)
  have h₂ := ι_inner_nonneg R M (snd z)
  have e₁ : R.ι (M.inner (fst z) (fst z)) = 0 :=
    le_antisymm (h ▸ le_add_of_nonneg_right h₂) h₁
  have e₂ : R.ι (M.inner (snd z) (snd z)) = 0 :=
    le_antisymm (h ▸ le_add_of_nonneg_left h₁) h₂
  have n₁ := M.inner_norm (fst z)
  have n₂ := M.inner_norm (snd z)
  rw [show M.inner (fst z) (fst z) = 0 from R.ι_injective (e₁.trans (map_zero R.ι).symm),
    norm_zero] at n₁
  rw [show M.inner (snd z) (snd z) = 0 from R.ι_injective (e₂.trans (map_zero R.ι).symm),
    norm_zero] at n₂
  ext
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp n₁.symm)
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp n₂.symm)

omit [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_zero_left (w : Cx M.V) : pairFun R M 0 w = 0 := by
  simp [pairFun]

theorem pairFun_self_nonneg (z : Cx M.V) : 0 ≤ pairFun R M z z := by
  set p := pairFun R M z z with hp
  have hsa : IsSelfAdjoint p := pairFun_star R M z z
  set q := p⁻ with hqdef
  have hq : 0 ≤ q := CFC.negPart_nonneg p
  have hqs : star q = q := (IsSelfAdjoint.of_nonneg hq).star_eq
  have ht : q * p * q = -(q * q * q) := calc
    q * p * q = (q * p⁺ - q * q) * q := by
      rw [← mul_sub]
      exact congrArg (fun Y => q * Y * q) (CFC.posPart_sub_negPart p hsa).symm
    _ = -(q * q * q) := by rw [show q * p⁺ = 0 from CFC.negPart_mul_posPart p, zero_sub,
      neg_mul]
  set z' := rightFun R M q z
  have hz' : pairFun R M z' z' = q * p * q := by
    rw [pair_right, pair_right_left, hqs]
  have hqqq : 0 ≤ q * q * q := by
    set r := CFC.sqrt q
    have hr : 0 ≤ r := CFC.sqrt_nonneg q
    have hrs : star r = r := (IsSelfAdjoint.of_nonneg hr).star_eq
    have hrr : r * r = q := CFC.sqrt_mul_sqrt_self q hq
    have : q * q * q = star (r * q) * (r * q) := by
      rw [star_mul, hqs, hrs, mul_assoc q r, ← mul_assoc r r q, hrr, mul_assoc]
    rw [this]
    exact star_mul_self_nonneg _
  have htn : pairFun R M z' z' ≤ 0 := by
    rw [hz', ht]
    exact neg_nonpos.mpr hqqq
  have hcn : R.conj (pairFun R M z' z') ≤ 0 := by
    have := R.conj_nonneg (neg_nonneg.mpr htn)
    rw [show R.conj (-pairFun R M z' z') = -R.conj (pairFun R M z' z') by
      rw [← neg_one_smul ℝ, R.conj_real_smul, neg_one_smul]] at this
    exact neg_nonneg.mp this
  have hre0 : R.ι (R.re (pairFun R M z' z')) = 0 := by
    apply le_antisymm
    · rw [ι_re_eq]
      exact smul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos htn hcn)
    · rw [re_pairFun, map_add]
      exact add_nonneg (ι_inner_nonneg R M _) (ι_inner_nonneg R M _)
  have hz0 : z' = 0 := eq_zero_of_pairFun_self_eq_zero_re R M hre0
  have hq3 : q * q * q = 0 := by
    have : pairFun R M z' z' = 0 := by rw [hz0, pairFun_zero_left]
    rw [hz', ht] at this
    exact neg_eq_zero.mp this
  have hq0 : q = 0 := by
    have hqq : star (q * q) = q * q := by rw [star_mul, hqs]
    have h4 : (q * q) * (q * q) = 0 := by rw [← mul_assoc, hq3, zero_mul]
    have n4 : ‖q * q‖ * ‖q * q‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hqq, h4, norm_zero]
    have n2 : ‖q * q‖ = ‖q‖ * ‖q‖ := by
      rw [← CStarRing.norm_star_mul_self, hqs]
    rw [n2] at n4
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (mul_self_eq_zero.mp n4))
  exact (CFC.negPart_eq_zero_iff p hsa).mp hq0

def preHilbert : External.PreHilbert.{_} B' where
  X := Cx M.V
  pair := pair R M
  pair_star := pairFun_star R M
  pair_nonneg := pairFun_self_nonneg R M
  right := right R M
  pair_right z w b := pair_right R M z w b

end ComplexModule

end Bost.KK.Existence
