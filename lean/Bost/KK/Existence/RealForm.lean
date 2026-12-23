module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

open Complex

structure RealForm (B : Type*) [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
    (B' : Type*) [NonUnitalCStarAlgebra B'] where
  ι : B →⋆ₙₐ[ℝ] B'
  norm_ι (b : B) : ‖ι b‖ = ‖b‖
  re : B' →L[ℝ] B
  im : B' →L[ℝ] B
  re_ι (b : B) : re (ι b) = b
  im_ι (b : B) : im (ι b) = 0
  re_I (b : B) : re (I • ι b) = 0
  im_I (b : B) : im (I • ι b) = b
  decompose (x : B') : ι (re x) + I • ι (im x) = x
  norm_conj (x : B') : ‖ι (re x) + I • ι (-im x)‖ = ‖x‖

namespace RealForm

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] (R : RealForm B B')

theorem ι_injective : Function.Injective R.ι := fun a b h => by
  rw [← R.re_ι a, h, R.re_ι]

theorem re_mk (a b : B) : R.re (R.ι a + I • R.ι b) = a := by
  rw [map_add, R.re_ι, R.re_I, add_zero]

theorem im_mk (a b : B) : R.im (R.ι a + I • R.ι b) = b := by
  rw [map_add, R.im_ι, R.im_I, zero_add]

theorem ext {x y : B'} (h₁ : R.re x = R.re y) (h₂ : R.im x = R.im y) : x = y := by
  rw [← R.decompose x, ← R.decompose y, h₁, h₂]

theorem ι_smul (r : ℝ) (b : B) : R.ι (r • b) = (r : ℂ) • R.ι b := by
  rw [map_smul, Complex.coe_smul]

theorem mul_mk (a₁ a₂ b₁ b₂ : B) :
    (R.ι a₁ + I • R.ι a₂) * (R.ι b₁ + I • R.ι b₂) =
      R.ι (a₁ * b₁ - a₂ * b₂) + I • R.ι (a₁ * b₂ + a₂ * b₁) := by
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, I_mul_I, ← map_mul,
    map_sub, map_add, smul_add, neg_smul, one_smul]
  abel

theorem star_mk (a b : B) : star (R.ι a + I • R.ι b) = R.ι (star a) + I • R.ι (-star b) := by
  rw [star_add, star_smul, ← map_star, ← map_star, map_neg, smul_neg, Complex.star_def,
    conj_I, neg_smul]

theorem smul_mk (c : ℂ) (a b : B) :
    c • (R.ι a + I • R.ι b) = R.ι (c.re • a - c.im • b) + I • R.ι (c.im • a + c.re • b) := by
  conv_lhs => rw [show c = (c.re : ℂ) + (c.im : ℂ) * I from (Complex.re_add_im c).symm]
  simp only [map_sub, map_add, R.ι_smul, smul_add, add_smul, smul_smul]
  match_scalars <;> apply Complex.ext <;> simp

theorem re_mul (x y : B') : R.re (x * y) = R.re x * R.re y - R.im x * R.im y := by
  conv_lhs => rw [← R.decompose x, ← R.decompose y]
  rw [mul_mk, re_mk]

theorem im_mul (x y : B') : R.im (x * y) = R.re x * R.im y + R.im x * R.re y := by
  conv_lhs => rw [← R.decompose x, ← R.decompose y]
  rw [mul_mk, im_mk]

theorem re_star (x : B') : R.re (star x) = star (R.re x) := by
  conv_lhs => rw [← R.decompose x]
  rw [star_mk, re_mk]

theorem im_star (x : B') : R.im (star x) = -star (R.im x) := by
  conv_lhs => rw [← R.decompose x]
  rw [star_mk, im_mk]

theorem re_smul (c : ℂ) (x : B') : R.re (c • x) = c.re • R.re x - c.im • R.im x := by
  conv_lhs => rw [← R.decompose x]
  rw [smul_mk, re_mk]

theorem im_smul (c : ℂ) (x : B') : R.im (c • x) = c.im • R.re x + c.re • R.im x := by
  conv_lhs => rw [← R.decompose x]
  rw [smul_mk, im_mk]

theorem re_ι' (b : B) : R.re (R.ι b) = b := R.re_ι b

def conj (x : B') : B' := R.ι (R.re x) + I • R.ι (-R.im x)

theorem re_conj (x : B') : R.re (R.conj x) = R.re x := R.re_mk _ _

theorem im_conj (x : B') : R.im (R.conj x) = -R.im x := R.im_mk _ _

theorem conj_conj (x : B') : R.conj (R.conj x) = x :=
  R.ext (by rw [re_conj, re_conj]) (by rw [im_conj, im_conj, neg_neg])

theorem conj_add (x y : B') : R.conj (x + y) = R.conj x + R.conj y :=
  R.ext (by simp only [re_conj, map_add]) (by simp only [im_conj, map_add, neg_add])

theorem conj_mul (x y : B') : R.conj (x * y) = R.conj x * R.conj y :=
  R.ext (by simp only [re_conj, re_mul, im_conj, neg_mul_neg])
    (by simp only [im_conj, im_mul, re_conj, mul_neg, neg_mul, neg_add])

theorem conj_star (x : B') : R.conj (star x) = star (R.conj x) :=
  R.ext (by simp only [re_conj, re_star]) (by simp only [im_conj, im_star, star_neg])

theorem conj_smul (c : ℂ) (x : B') : R.conj (c • x) = (starRingEnd ℂ c) • R.conj x :=
  R.ext (by simp only [re_conj, re_smul, im_conj, conj_re, conj_im, neg_smul, smul_neg, 
      sub_eq_add_neg, neg_neg])
    (by simp only [im_conj, im_smul, re_conj, conj_re, conj_im, neg_smul, smul_neg, neg_add])

theorem conj_real_smul (r : ℝ) (x : B') : R.conj (r • x) = r • R.conj x := by
  rw [← Complex.coe_smul, conj_smul, conj_ofReal, Complex.coe_smul]

theorem conj_ι (b : B) : R.conj (R.ι b) = R.ι b :=
  R.ext (by rw [re_conj]) (by rw [im_conj, R.im_ι, neg_zero])

theorem conj_eq_self_iff (x : B') : R.conj x = x ↔ R.ι (R.re x) = x := by
  constructor
  · intro h
    refine R.ext (R.re_ι _) ?_
    rw [R.im_ι]
    have h₂ := congrArg R.im h
    rw [im_conj] at h₂
    have : (2 : ℝ) • R.im x = 0 := by rw [two_smul]; nth_rewrite 1 [← h₂]; exact neg_add_cancel _
    exact ((smul_eq_zero.mp this).resolve_left two_ne_zero).symm
  · intro h
    rw [← h, conj_ι]

theorem norm_conj' (x : B') : ‖R.conj x‖ = ‖x‖ := R.norm_conj x

def conjHom : B' →⋆ₙₐ[ℝ] B' where
  toFun := R.conj
  map_smul' := R.conj_real_smul
  map_zero' := by simpa using R.conj_real_smul 0 0
  map_add' := R.conj_add
  map_mul' := R.conj_mul
  map_star' := R.conj_star

@[simp] theorem conjHom_apply (x : B') : R.conjHom x = R.conj x := rfl

theorem continuous_conj : Continuous R.conj :=
  (AddMonoidHomClass.isometry_of_norm R.conjHom R.norm_conj').continuous

theorem conj_nonneg [PartialOrder B'] [StarOrderedRing B'] {x : B'} (hx : 0 ≤ x) :
    0 ≤ R.conj x := by
  rw [StarOrderedRing.nonneg_iff] at hx ⊢
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact AddSubmonoid.subset_closure ⟨R.conj s, by rw [conj_mul, conj_star]⟩
  | zero =>
    rw [show R.conj 0 = 0 from map_zero R.conjHom]
    exact AddSubmonoid.zero_mem _
  | add y z _ _ hy hz =>
    rw [conj_add]
    exact AddSubmonoid.add_mem _ hy hz

theorem exists_eq_ι_star_mul_self [PartialOrder B'] [StarOrderedRing B'] {p : B'} (hp : 0 ≤ p)
    (hc : R.conj p = p) : ∃ c : B, p = R.ι (star c * c) := by
  let s := cfcₙ Real.sqrt p
  have hs : R.conj s = s := by
    have hcont : Continuous R.conjHom := R.continuous_conj
    have h := NonUnitalStarAlgHom.map_cfcₙ (S := ℝ) R.conjHom Real.sqrt p (hφ := hcont)
    exact h.trans (congrArg (cfcₙ Real.sqrt) hc)
  have hss : s * s = p := by
    change cfcₙ Real.sqrt p * cfcₙ Real.sqrt p = p
    rw [← CFC.sqrt_eq_real_sqrt p hp, CFC.sqrt_mul_sqrt_self p hp]
  have hsa : star s = s := (cfcₙ_predicate Real.sqrt p : IsSelfAdjoint s).star_eq
  refine ⟨R.re s, ?_⟩
  have he : R.ι (R.re s) = s := (R.conj_eq_self_iff s).mp hs
  rw [map_mul, map_star, he, hsa, hss]

end RealForm

end Bost.KK.Existence
