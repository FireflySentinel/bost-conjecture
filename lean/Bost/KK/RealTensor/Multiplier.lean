module

public import Bost.KK.Existence.RealComplexification
public import Mathlib.Analysis.CStarAlgebra.Multiplier
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public noncomputable section

open Complex
open scoped MultiplierAlgebra

namespace Bost.KK.RealTensor

open Existence

universe u v

structure MultiplierAction (E : Type u) (B : Type v) [NonUnitalNormedRing E] [StarRing E]
    [NormedSpace ℝ E] [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B] where
  op : E → B →L[ℝ] B
  op_add (e f : E) (x : B) : op (e + f) x = op e x + op f x
  op_smul (r : ℝ) (e : E) (x : B) : op (r • e) x = r • op e x
  op_mul (e f : E) (x : B) : op (e * f) x = op e (op f x)
  op_apply_mul (e : E) (x y : B) : op e (x * y) = op e x * y
  op_adjoint (e : E) (x y : B) : star (op e x) * y = star x * op (star e) y

namespace MultiplierAction

variable {E : Type u} {B C : Type v} [NonUnitalNormedRing E] [StarRing E] [NormedSpace ℝ E]
  [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B] [NonUnitalCStarAlgebra C]
  (T : MultiplierAction E B) (R : RealForm B C)

def complexOp (e : E) : C →L[ℂ] C where
  toFun z := R.ι (T.op e (R.re z)) + I • R.ι (T.op e (R.im z))
  map_add' z w := by
    simp only [map_add, smul_add]
    abel
  map_smul' c z := by
    simp only [RingHom.id_apply, R.re_smul, R.im_smul, map_sub, map_add, map_smul, R.smul_mk]
  cont := by
    exact ((AddMonoidHomClass.continuous_of_bound R.ι 1 fun b => by rw [R.norm_ι, one_mul]).comp
      ((T.op e).continuous.comp R.re.continuous)).add
      (((AddMonoidHomClass.continuous_of_bound R.ι 1 fun b => by rw [R.norm_ι, one_mul]).comp
        ((T.op e).continuous.comp R.im.continuous)).const_smul I)

theorem complexOp_mk (e : E) (a b : B) :
    T.complexOp R e (R.ι a + I • R.ι b) = R.ι (T.op e a) + I • R.ι (T.op e b) := by
  change R.ι (T.op e (R.re _)) + I • R.ι (T.op e (R.im _)) = _
  rw [R.re_mk, R.im_mk]

theorem complexOp_apply_mul (e : E) (x y : C) :
    T.complexOp R e (x * y) = T.complexOp R e x * y := by
  rw [← R.decompose x, ← R.decompose y, R.mul_mk, T.complexOp_mk, T.complexOp_mk, R.mul_mk]
  simp only [map_sub, map_add, T.op_apply_mul]

theorem complexOp_adjoint (e : E) (x y : C) :
    star (T.complexOp R e x) * y = star x * T.complexOp R (star e) y := by
  rw [← R.decompose x, ← R.decompose y, T.complexOp_mk, T.complexOp_mk, R.star_mk, R.star_mk,
    R.mul_mk, R.mul_mk]
  simp only [neg_mul, T.op_adjoint]

def multiplier (e : E) : 𝓜(ℂ, C) where
  fst := T.complexOp R e
  snd :=
    { toFun := fun z => star (T.complexOp R (star e) (star z))
      map_add' := fun z w => by rw [star_add, map_add, star_add]
      map_smul' := fun c z => by
        change star (T.complexOp R (star e) (star (c • z))) =
          c • star (T.complexOp R (star e) (star z))
        rw [star_smul, map_smul, star_smul, star_star]
      cont := continuous_star.comp ((T.complexOp R (star e)).continuous.comp continuous_star) }
  central x y := by
    change star (T.complexOp R (star e) (star x)) * y = x * T.complexOp R e y
    rw [T.complexOp_adjoint, star_star, star_star]

theorem multiplier_fst (e : E) (z : C) : (T.multiplier R e).fst z = T.complexOp R e z := rfl

theorem multiplier_snd (e : E) (z : C) :
    (T.multiplier R e).snd z = star (T.complexOp R (star e) (star z)) := rfl

def hom [StarModule ℝ E] : E →⋆ₙₐ[ℝ] 𝓜(ℂ, C) where
  toFun := T.multiplier R
  map_smul' r e := by
    have h (f : E) (z : C) : T.complexOp R (r • f) z = (r : ℂ) • T.complexOp R f z := by
      change R.ι (T.op (r • f) (R.re z)) + I • R.ι (T.op (r • f) (R.im z)) =
        (r : ℂ) • (R.ι (T.op f (R.re z)) + I • R.ι (T.op f (R.im z)))
      rw [T.op_smul, T.op_smul, R.ι_smul, R.ι_smul, smul_add, smul_comm I]
    refine DoubleCentralizer.ext ℂ C _ _ (Prod.ext ?_ ?_)
    · refine ContinuousLinearMap.ext fun z => ?_
      change T.complexOp R (r • e) z = (r : ℂ) • T.complexOp R e z
      exact h e z
    · refine ContinuousLinearMap.ext fun z => ?_
      change star (T.complexOp R (star (r • e)) (star z)) =
        (r : ℂ) • star (T.complexOp R (star e) (star z))
      rw [star_smul r e, star_trivial r, h, star_smul, Complex.star_def, Complex.conj_ofReal]
  map_zero' := by
    have h (z : C) (f : E) (hf : f = 0) : T.complexOp R f z = 0 := by
      have h0 (b : B) : T.op 0 b = 0 := by
        rw [← zero_smul ℝ (0 : E), T.op_smul, zero_smul]
      change R.ι (T.op f (R.re z)) + I • R.ι (T.op f (R.im z)) = 0
      rw [hf, h0, h0, map_zero, smul_zero, add_zero]
    refine DoubleCentralizer.ext ℂ C _ _ (Prod.ext ?_ ?_)
    · exact ContinuousLinearMap.ext fun z => h z 0 rfl
    · refine ContinuousLinearMap.ext fun z => ?_
      change star (T.complexOp R (star 0) (star z)) = 0
      rw [h _ _ (star_zero E), star_zero]
  map_add' e f := by
    have h (e f : E) (z : C) :
        T.complexOp R (e + f) z = T.complexOp R e z + T.complexOp R f z := by
      change R.ι (T.op (e + f) (R.re z)) + I • R.ι (T.op (e + f) (R.im z)) =
        (R.ι (T.op e (R.re z)) + I • R.ι (T.op e (R.im z))) +
          (R.ι (T.op f (R.re z)) + I • R.ι (T.op f (R.im z)))
      simp only [T.op_add, map_add, smul_add]
      abel
    refine DoubleCentralizer.ext ℂ C _ _ (Prod.ext ?_ ?_)
    · exact ContinuousLinearMap.ext fun z => h e f z
    · refine ContinuousLinearMap.ext fun z => ?_
      change star (T.complexOp R (star (e + f)) (star z)) =
        star (T.complexOp R (star e) (star z)) + star (T.complexOp R (star f) (star z))
      rw [star_add e, h, star_add]
  map_mul' e f := by
    have h (e f : E) (z : C) :
        T.complexOp R (e * f) z = T.complexOp R e (T.complexOp R f z) := by
      change _ = T.complexOp R e (R.ι (T.op f (R.re z)) + I • R.ι (T.op f (R.im z)))
      rw [T.complexOp_mk]
      change R.ι (T.op (e * f) (R.re z)) + I • R.ι (T.op (e * f) (R.im z)) = _
      rw [T.op_mul, T.op_mul]
    refine DoubleCentralizer.ext ℂ C _ _ (Prod.ext ?_ ?_)
    · exact ContinuousLinearMap.ext fun z => h e f z
    · refine ContinuousLinearMap.ext fun z => ?_
      change star (T.complexOp R (star (e * f)) (star z)) =
        star (T.complexOp R (star f) (star (star (T.complexOp R (star e) (star z)))))
      rw [star_mul e, h, star_star]
  map_star' e := by
    refine DoubleCentralizer.ext ℂ C _ _ (Prod.ext ?_ ?_)
    · refine ContinuousLinearMap.ext fun z => ?_
      change T.complexOp R (star e) z = star (star (T.complexOp R (star e) (star (star z))))
      rw [star_star, star_star]
    · refine ContinuousLinearMap.ext fun z => ?_
      change star (T.complexOp R (star (star e)) (star z)) = star (T.complexOp R e (star z))
      rw [star_star]

theorem hom_apply [StarModule ℝ E] (e : E) : T.hom R e = T.multiplier R e := rfl

end MultiplierAction

theorem exists_defect_of_le {E : Type u} [NonUnitalNormedRing E] [StarRing E] [CStarRing E]
    [NormedSpace ℝ E] [StarModule ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [CompleteSpace E] [Fact (Statement.IsCStar ℝ E)] (e : E) {c : ℝ} (hc : 0 ≤ c) (he : ‖e‖ ≤ c) :
    ∃ f : E, star f = f ∧ f * f - (2 * c) • f + star e * e = 0 := by
  let : PartialOrder (Cx E) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (Cx E) := CStarAlgebra.spectralOrderedRing _
  let R : RealForm E (Cx E) := RealComplexification.realForm
  have hR : Isometry R.ι := AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι
  let b : Cx E := R.ι (star e * e)
  have hb : 0 ≤ b := by
    change 0 ≤ R.ι (star e * e)
    rw [map_mul, map_star]
    exact star_mul_self_nonneg _
  have hsa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg hb
  let g : ℝ → ℝ := fun t => c - Real.sqrt (c ^ 2 - t)
  have hg : ContinuousOn g (quasispectrum ℝ b) :=
    (continuous_const.sub (continuous_const.sub continuous_id).sqrt).continuousOn
  have hg₀ : g 0 = 0 := by simp [g, Real.sqrt_sq hc]
  have hle : ∀ t ∈ quasispectrum ℝ b, t ≤ c ^ 2 := fun t ht => by
    refine (le_abs_self t).trans ((NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum
      (𝕜 := ℝ) b hsa).2 ⟨t, ht, rfl⟩ |>.trans ?_)
    change ‖R.ι (star e * e)‖ ≤ c ^ 2
    rw [R.norm_ι, CStarRing.norm_star_mul_self, pow_two]
    exact mul_le_mul he he (norm_nonneg e) hc
  have hcl : IsClosed (NonUnitalStarAlgHom.range R.ι : Set (Cx E)) := by
    rw [NonUnitalStarAlgHom.coe_range]
    exact hR.isClosedEmbedding.isClosed_range
  have hmem : cfcₙ g b ∈ NonUnitalStarAlgHom.range R.ι :=
    NonUnitalStarAlgebra.elemental.le_of_mem (s := NonUnitalStarAlgHom.range R.ι) hcl
      ((NonUnitalStarAlgHom.mem_range R.ι).2 ⟨star e * e, rfl⟩) (cfcₙ_mem_elemental g b)
  obtain ⟨f, hf₀⟩ := (NonUnitalStarAlgHom.mem_range R.ι).1 hmem
  have hf : R.ι f = cfcₙ g b := hf₀
  have h : cfcₙ g b * cfcₙ g b - (2 * c) • cfcₙ g b + b = 0 := by
    have hz : cfcₙ (fun t => g t * g t - (2 * c) * g t + t) b = 0 := by
      refine (cfcₙ_congr fun t ht => ?_).trans (cfcₙ_const_zero ℝ b)
      have hs : Real.sqrt (c ^ 2 - t) * Real.sqrt (c ^ 2 - t) = c ^ 2 - t :=
        Real.mul_self_sqrt (sub_nonneg.2 (hle t ht))
      simp only [g]
      linear_combination hs
    have hm : ContinuousOn (fun t => g t * g t) (quasispectrum ℝ b) := hg.mul hg
    have hs : ContinuousOn (fun t => (2 * c) * g t) (quasispectrum ℝ b) :=
      continuousOn_const.mul hg
    have hm₀ : g 0 * g 0 = 0 := by rw [hg₀, mul_zero]
    have hs₀ : (2 * c) * g 0 = 0 := by rw [hg₀, mul_zero]
    rwa [cfcₙ_add (a := b) (fun t => g t * g t - (2 * c) * g t) (fun t => t) (hm.sub hs)
        (by rw [hm₀, hs₀, sub_zero]) continuousOn_id rfl,
      cfcₙ_sub (a := b) (fun t => g t * g t) (fun t => (2 * c) * g t) hm hm₀ hs hs₀,
      cfcₙ_mul (a := b) g g hg hg₀ hg hg₀, cfcₙ_const_mul (2 * c) g b hg hg₀,
      cfcₙ_id' ℝ b] at hz
  refine ⟨f, hR.injective ?_, hR.injective ?_⟩
  · rw [map_star, hf]
    exact (cfcₙ_predicate g b : IsSelfAdjoint (cfcₙ g b)).star_eq
  · rw [map_add, map_sub, map_mul, map_smul, map_zero, hf]
    exact h

theorem exists_defect {E : Type u} [NonUnitalNormedRing E] [StarRing E] [CStarRing E]
    [NormedSpace ℝ E] [StarModule ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [CompleteSpace E] [Fact (Statement.IsCStar ℝ E)] (e : E) :
    ∃ f : E, star f = f ∧ f * f - (2 * ‖e‖) • f + star e * e = 0 :=
  exists_defect_of_le e (norm_nonneg e) le_rfl

theorem MultiplierAction.exists_defect_op {E : Type u} {B : Type v}
    [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E] [Fact (Statement.IsCStar ℝ E)]
    [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [StarModule ℝ B] (T : MultiplierAction E B) (b : E) :
    ∃ f : E, ∀ x y, star (T.op b x) * T.op b y +
      star (‖b‖ • x - T.op f x) * (‖b‖ • y - T.op f y) = (‖b‖ ^ 2) • (star x * y) := by
  obtain ⟨f, hf, hd⟩ := exists_defect b
  refine ⟨f, fun x y => ?_⟩
  have hT (e : E) (x y : B) : star (T.op e x) * T.op e y = star x * T.op (star e * e) y := by
    rw [T.op_adjoint, T.op_mul]
  have hs : star b * b = (2 * ‖b‖) • f - f * f := by
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hd]
    abel
  have hneg : T.op (-(f * f)) y = -T.op (f * f) y := by
    rw [← neg_one_smul ℝ (f * f), T.op_smul, neg_one_smul]
  have hn : T.op (star b * b) y = (2 * ‖b‖) • T.op f y - T.op f (T.op f y) := by
    rw [hs, sub_eq_add_neg, T.op_add, hneg, T.op_smul, T.op_mul, ← sub_eq_add_neg]
  have h₁ : star (T.op f x) * y = star x * T.op f y := by rw [T.op_adjoint, hf]
  have h₂ : star (T.op f x) * T.op f y = star x * T.op f (T.op f y) := by
    rw [T.op_adjoint, hf]
  rw [hT, hn, star_sub, star_smul, star_trivial ‖b‖]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h₁, h₂]
  module

end Bost.KK.RealTensor
