module

public import Bost.KK.Bott11.GeneratorInterval

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty Topology NNReal

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Bost.KK.Group Bost.KK.Suspension Bost.Amenable.HigsonKasparov.OddSuspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def symbolClass (g : Symbol) (h : Unimodular g) :
    EvenClasses (cplxUnit.{u} G) (plane2 G) :=
  Quotient.mk (evenHomotopySetoid (cplxUnit.{u} G) (plane2 G))
    (scalarCycle (unitModule G) (symbolOp G g) (symbolFredholm G g h))

omit [IsTopologicalGroup G] in
theorem symbolClass_congr {g g' : Symbol} (h : Unimodular g) (h' : Unimodular g')
    (e : ∀ p, g.toFun p = g'.toFun p) : symbolClass.{u} G g h = symbolClass G g' h' := by
  have he : g = g' := by
    obtain ⟨f, _, _⟩ := g
    obtain ⟨f', _, _⟩ := g'
    have : f = f' := funext e
    subst this
    rfl
  subst he
  rfl

theorem symbolClass_path (Γ : unitInterval → Symbol) (L : ℝ≥0)
    (hL : ∀ s s' p, ‖(Γ s).toFun p - (Γ s').toFun p‖ ≤ L * dist s s')
    (hu : ∀ s, Unimodular (Γ s)) :
    symbolClass.{u} G (Γ 0) (hu 0) = symbolClass G (Γ 1) (hu 1) := by
  have hc : LipschitzWith L fun s => (symbolOp.{u} G (Γ s)).val := by
    refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg L.2 dist_nonneg) fun b => ?_
    refine norm_le_of_squareValue G
      (mul_nonneg (mul_nonneg L.2 dist_nonneg) (norm_nonneg _)) fun p => ?_
    change ‖(Γ s).toFun p * squareValue G b p - (Γ s').toFun p * squareValue G b p‖ ≤ _
    rw [← sub_mul, norm_mul]
    exact mul_le_mul (hL s s' p) (norm_squareValue_le G b p) (norm_nonneg _)
      (mul_nonneg L.2 dist_nonneg)
  have hcont : Continuous fun s => symbolOp.{u} G (Γ s) :=
    Continuous.subtype_mk hc.continuous _
  refine scalarCycle_mk_eq_of_path (unitModule.{u} G) _ _ (symbolFredholm G _ (hu 0))
    (symbolFredholm G _ (hu 1)) ⟨fun s => symbolOp.{u} G (Γ s), hcont⟩ rfl rfl
    (fun s => (symbolFredholm.{u} G _ (hu s)).isometry)
    (fun s => (symbolFredholm.{u} G _ (hu s)).coisometry)
    (fun k s => (symbolFredholm.{u} G _ (hu s)).translate k) ?_
  have e : (fun z : G × unitInterval => multiplierAction (unitModule.{u} G).module z.1
      (symbolOp G (Γ z.2))) = fun z => symbolOp.{u} G (Γ z.2) := by
    funext z
    refine Subtype.ext (ContinuousLinearMap.ext fun b => ?_)
    change (plane2.{u} G).alg.action z.1 (symbolMul G (Γ z.2)
      ((plane2.{u} G).alg.action z.1⁻¹ b)) = symbolMul G (Γ z.2) b
    rw [plane2_action, plane2_action]
  change Continuous fun z : G × unitInterval => multiplierAction (unitModule.{u} G).module z.1
    (symbolOp G (Γ z.2))
  rw [e]
  exact hcont.comp continuous_snd

def Symbol.segment (g h : Symbol) (s : unitInterval) : Symbol where
  toFun p := (1 - (s : ℝ) : ℝ) * g.toFun p + (s : ℝ) * h.toFun p
  continuous := (continuous_const.mul g.continuous).add (continuous_const.mul h.continuous)
  norm_le p := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2),
      Real.norm_of_nonneg s.2.1]
    refine (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr s.2.2) (g.norm_le p))
      (mul_le_of_le_one_right s.2.1 (h.norm_le p))).trans_eq ?_
    ring

theorem symbolClass_close (g h : Symbol) (hg : Unimodular g) (hh : Unimodular h)
    (hd : Tendsto (fun p => g.toFun p - h.toFun p) (cocompact Square) (𝓝 0)) :
    symbolClass.{u} G g hg = symbolClass G h hh := by
  have hu (s : unitInterval) : Unimodular (Symbol.segment g h s) := by
    have hn : Tendsto (fun p => ‖g.toFun p‖) (cocompact Square) (𝓝 1) := by
      have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hg
      rw [sub_zero] at h₁
      have h₂ := h₁.sqrt
      rw [Real.sqrt_one] at h₂
      refine h₂.congr fun p => ?_
      rw [sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
    have hs : Tendsto (fun p => (Symbol.segment g h s).toFun p - g.toFun p)
        (cocompact Square) (𝓝 0) := by
      have h' := hd.const_mul (-((s : ℝ) : ℂ))
      rw [mul_zero] at h'
      refine h'.congr fun p => ?_
      change -((s : ℝ) : ℂ) * (g.toFun p - h.toFun p) =
        ((1 - (s : ℝ) : ℝ) : ℂ) * g.toFun p + ((s : ℝ) : ℂ) * h.toFun p - g.toFun p
      rw [ofReal_sub, ofReal_one]
      ring
    have hm : Tendsto (fun p => ‖(Symbol.segment g h s).toFun p‖) (cocompact Square) (𝓝 1) := by
      have h₀ : Tendsto (fun p => ‖(Symbol.segment g h s).toFun p‖ - ‖g.toFun p‖)
          (cocompact Square) (𝓝 0) :=
        squeeze_zero_norm (fun p => abs_norm_sub_norm_le _ _)
          (tendsto_zero_iff_norm_tendsto_zero.mp hs)
      have h₁ := h₀.add hn
      rw [zero_add] at h₁
      exact h₁.congr fun p => sub_add_cancel _ _
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub (hm.pow 2)
    rw [one_pow, sub_self] at h₁
    exact h₁
  have hpath := symbolClass_path.{u} G (Symbol.segment g h) 2 (fun s s' p => by
    change ‖((1 - (s : ℝ) : ℝ) : ℂ) * g.toFun p + ((s : ℝ) : ℂ) * h.toFun p -
      (((1 - (s' : ℝ) : ℝ) : ℂ) * g.toFun p + ((s' : ℝ) : ℂ) * h.toFun p)‖ ≤ _
    have e : ((1 - (s : ℝ) : ℝ) : ℂ) * g.toFun p + ((s : ℝ) : ℂ) * h.toFun p -
        (((1 - (s' : ℝ) : ℝ) : ℂ) * g.toFun p + ((s' : ℝ) : ℂ) * h.toFun p) =
        (((s : ℝ) - s' : ℝ) : ℂ) * (h.toFun p - g.toFun p) := by
      push_cast
      ring
    rw [e, norm_mul, norm_real, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    change ‖h.toFun p‖ + ‖g.toFun p‖ ≤ 2
    linarith [g.norm_le p, h.norm_le p]) hu
  refine (symbolClass_congr G hg (hu 0) fun p => ?_).trans
    (hpath.trans (symbolClass_congr G (hu 1) hh fun p => ?_))
  · change g.toFun p = ((1 - 0 : ℝ) : ℂ) * g.toFun p + ((0 : ℝ) : ℂ) * h.toFun p
    rw [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero]
  · change ((1 - 1 : ℝ) : ℂ) * g.toFun p + ((1 : ℝ) : ℂ) * h.toFun p = h.toFun p
    rw [sub_self, ofReal_zero, zero_mul, ofReal_one, one_mul, zero_add]

def clampNorm (z : ℂ) : ℂ := ((max ‖z‖ (1 / 4) : ℝ) : ℂ)⁻¹ * z

theorem clampNorm_den (z : ℂ) : (0 : ℝ) < max ‖z‖ (1 / 4) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem norm_clampNorm (z : ℂ) : ‖clampNorm z‖ = ‖z‖ / max ‖z‖ (1 / 4) := by
  rw [clampNorm, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (clampNorm_den z).le,
    inv_mul_eq_div]

theorem norm_clampNorm_le (z : ℂ) : ‖clampNorm z‖ ≤ 1 := by
  rw [norm_clampNorm, div_le_one (clampNorm_den z)]
  exact le_max_left _ _

theorem norm_clampNorm_of_le {z : ℂ} (h : 1 / 4 ≤ ‖z‖) : ‖clampNorm z‖ = 1 := by
  rw [norm_clampNorm, max_eq_left h, div_self (lt_of_lt_of_le (by norm_num) h).ne']

theorem norm_clampNorm_sub_le (z w : ℂ) : ‖clampNorm z - clampNorm w‖ ≤ 8 * ‖z - w‖ := by
  have hz := clampNorm_den z
  have hw := clampNorm_den w
  have e : clampNorm z - clampNorm w = ((max ‖z‖ (1 / 4) : ℝ) : ℂ)⁻¹ * (z - w) +
      ((max ‖z‖ (1 / 4) : ℝ) : ℂ)⁻¹ *
        (((max ‖w‖ (1 / 4) - max ‖z‖ (1 / 4) : ℝ)) : ℂ) * clampNorm w := by
    have h₁ : ((max ‖z‖ (1 / 4) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
    have h₂ : ((max ‖w‖ (1 / 4) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
    unfold clampNorm
    rw [ofReal_sub]
    field_simp
    ring
  have hi : ‖((max ‖z‖ (1 / 4) : ℝ) : ℂ)⁻¹‖ ≤ 4 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg hz.le]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right ‖z‖ (1 / 4))
    exact h.trans_eq (by norm_num)
  have hm : ‖(((max ‖w‖ (1 / 4) - max ‖z‖ (1 / 4) : ℝ)) : ℂ)‖ ≤ ‖z - w‖ := by
    rw [norm_real, Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have h₁ := mul_le_mul_of_nonneg_right hi (norm_nonneg (z - w))
  have h₂ := mul_le_mul (mul_le_mul hi hm (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4))
    (norm_clampNorm_le w) (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  linarith

theorem continuous_clampNorm : Continuous clampNorm :=
  (LipschitzWith.of_dist_le_mul (K := 8) fun z w => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_clampNorm_sub_le z w).continuous

def Symbol.clamped (g h : Symbol) (s : unitInterval) : Symbol where
  toFun p := clampNorm ((Symbol.segment g h s).toFun p)
  continuous := continuous_clampNorm.comp (Symbol.segment g h s).continuous
  norm_le _ := norm_clampNorm_le _

theorem symbolClass_transverse (g h : Symbol) (hg : Unimodular g) (hh : Unimodular h)
    (ht : ∀ᶠ p in cocompact Square, -(1 / 2) ≤ (g.toFun p * star (h.toFun p)).re) :
    symbolClass.{u} G g hg = symbolClass G h hh := by
  have hn (k : Symbol) (hk : Unimodular k) :
      ∀ᶠ p in cocompact Square, 7 / 8 ≤ ‖k.toFun p‖ ^ 2 := by
    filter_upwards [hk.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)] with p hp
    linarith
  have hlow : ∀ᶠ p in cocompact Square, ∀ s : unitInterval,
      1 / 4 ≤ ‖(Symbol.segment g h s).toFun p‖ := by
    filter_upwards [hn g hg, hn h hh, ht] with p h₁ h₂ h₃ s
    have e : ‖(Symbol.segment g h s).toFun p‖ ^ 2 =
        (1 - (s : ℝ)) ^ 2 * ‖g.toFun p‖ ^ 2 + (s : ℝ) ^ 2 * ‖h.toFun p‖ ^ 2 +
          2 * ((1 - (s : ℝ)) * s) * (g.toFun p * star (h.toFun p)).re := by
      change ‖((1 - (s : ℝ) : ℝ) : ℂ) * g.toFun p + ((s : ℝ) : ℂ) * h.toFun p‖ ^ 2 = _
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, Complex.star_def, conj_re,
        conj_im]
      ring
    have hs : 0 ≤ (1 - (s : ℝ)) * s := mul_nonneg (sub_nonneg.mpr s.2.2) s.2.1
    have hlo : (1 / 4 : ℝ) ^ 2 ≤ ‖(Symbol.segment g h s).toFun p‖ ^ 2 := by
      rw [e]
      have a₁ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1 - (s : ℝ)))
      have a₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (s : ℝ))
      have a₃ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
      nlinarith [sq_nonneg (1 - 2 * (s : ℝ))]
    exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp hlo
  have hu (s : unitInterval) : Unimodular (Symbol.clamped g h s) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlow] with p hp
    change (0 : ℝ) = 1 - ‖clampNorm ((Symbol.segment g h s).toFun p)‖ ^ 2
    rw [norm_clampNorm_of_le (hp s), one_pow, sub_self]
  have hend (k : Symbol) (hk : Unimodular k) :
      Tendsto (fun p => k.toFun p - clampNorm (k.toFun p)) (cocompact Square) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ hk
    filter_upwards [hn k hk] with p hp
    have h₁ : 1 / 4 ≤ ‖k.toFun p‖ :=
      (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp
        ((by norm_num : (1 / 4 : ℝ) ^ 2 ≤ 7 / 8).trans hp)
    have h₂ := k.norm_le p
    have hpos : 0 < ‖k.toFun p‖ := lt_of_lt_of_le (by norm_num) h₁
    have e : k.toFun p - clampNorm (k.toFun p) =
        ((1 - ‖k.toFun p‖⁻¹ : ℝ) : ℂ) * k.toFun p := by
      rw [clampNorm, max_eq_left h₁, ofReal_sub, ofReal_one, ofReal_inv]
      ring
    have h₃ : 1 ≤ ‖k.toFun p‖⁻¹ := (one_le_inv₀ hpos).mpr h₂
    rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₃),
      neg_sub, sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h₂)]
  have h₀ := symbolClass_path.{u} G (Symbol.clamped g h) 16 (fun s s' p => by
    refine (norm_clampNorm_sub_le _ _).trans ?_
    have e : (Symbol.segment g h s).toFun p - (Symbol.segment g h s').toFun p =
        (((s : ℝ) - s' : ℝ) : ℂ) * (h.toFun p - g.toFun p) := by
      change ((1 - (s : ℝ) : ℝ) : ℂ) * g.toFun p + ((s : ℝ) : ℂ) * h.toFun p -
        (((1 - (s' : ℝ) : ℝ) : ℂ) * g.toFun p + ((s' : ℝ) : ℂ) * h.toFun p) = _
      push_cast
      ring
    rw [e, norm_mul, norm_real, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs]
    have h₁ : ‖h.toFun p - g.toFun p‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [g.norm_le p, h.norm_le p])
    have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg ((s : ℝ) - s'))
    push_cast
    linarith) hu
  have e₀ (p : Square) : (Symbol.clamped g h 0).toFun p = clampNorm (g.toFun p) := by
    change clampNorm (((1 - 0 : ℝ) : ℂ) * g.toFun p + ((0 : ℝ) : ℂ) * h.toFun p) = _
    rw [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero]
  have e₁ (p : Square) : (Symbol.clamped g h 1).toFun p = clampNorm (h.toFun p) := by
    change clampNorm (((1 - 1 : ℝ) : ℂ) * g.toFun p + ((1 : ℝ) : ℂ) * h.toFun p) = _
    rw [sub_self, ofReal_zero, zero_mul, ofReal_one, one_mul, zero_add]
  refine (symbolClass_close G g (Symbol.clamped g h 0) hg (hu 0) ?_).trans
    (h₀.trans (symbolClass_close G (Symbol.clamped g h 1) h (hu 1) hh ?_))
  · simpa only [e₀] using hend g hg
  · have h' := (hend h hh).neg
    rw [neg_zero] at h'
    refine h'.congr fun p => ?_
    rw [e₁, neg_sub]

def Symbol.rotate (g : Symbol) (θ : ℝ) : Symbol where
  toFun p := Complex.exp (I * θ) * g.toFun p
  continuous := continuous_const.mul g.continuous
  norm_le p := by
    rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
    exact g.norm_le p

theorem Symbol.rotate_unimodular (g : Symbol) (hg : Unimodular g) (θ : ℝ) :
    Unimodular (g.rotate θ) := by
  refine Tendsto.congr (fun p => ?_) hg
  change 1 - ‖g.toFun p‖ ^ 2 = 1 - ‖Complex.exp (I * θ) * g.toFun p‖ ^ 2
  rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]

theorem symbolClass_rotate (g : Symbol) (hg : Unimodular g) (θ : ℝ) :
    symbolClass.{u} G (g.rotate θ) (g.rotate_unimodular hg θ) = symbolClass G g hg := by
  have h := symbolClass_path.{u} G (fun s => g.rotate (θ * s)) ‖θ‖₊ (fun s s' p => by
    change ‖Complex.exp (I * ((θ * s : ℝ) : ℂ)) * g.toFun p -
      Complex.exp (I * ((θ * s' : ℝ) : ℂ)) * g.toFun p‖ ≤ _
    have e : Complex.exp (I * ((θ * s : ℝ) : ℂ)) = Complex.exp (I * ((θ * s' : ℝ) : ℂ)) *
        Complex.exp (I * ((θ * s - θ * s' : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, ← sub_mul, ← mul_sub_one, norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul,
      coe_nnnorm, Subtype.dist_eq, Real.dist_eq]
    refine (mul_le_of_le_one_right (norm_nonneg _) (g.norm_le p)).trans ?_
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (s - s' : ℝ)]) (fun s => g.rotate_unimodular hg _)
  refine (symbolClass_congr G (g.rotate_unimodular hg θ) (g.rotate_unimodular hg _)
    fun p => ?_).trans (h.symm.trans (symbolClass_congr G (g.rotate_unimodular hg _) hg
      fun p => ?_))
  · change Complex.exp (I * θ) * g.toFun p = Complex.exp (I * ((θ * 1 : ℝ) : ℂ)) * g.toFun p
    rw [mul_one]
  · change Complex.exp (I * ((θ * 0 : ℝ) : ℂ)) * g.toFun p = g.toFun p
    rw [mul_zero, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

theorem intervalSymbol_transverse :
    ∀ᶠ p in cocompact Square, -(1 / 2) ≤ (intervalSymbol.toFun p *
      star (((wSymbol squarePlane).rotate (-(Real.pi / 2))).toFun p)).re := by
  have hK : IsCompact ({t : openCube 1 | |bottCoordinate t| ≤ 3} ×ˢ
      {x : openCube 1 | |bottCoordinate x| ≤ 3 / 2}) :=
    (isCompact_abs_bottCoordinate_le 3).prod (isCompact_abs_bottCoordinate_le (3 / 2))
  filter_upwards [hK.compl_mem_cocompact] with p hp
  set a := bottCoordinate p.1 with ha
  set b := bottCoordinate p.2 with hb
  set C := cubeCosine p.1.val with hC
  set h := 2 * rhoWeight p.2 - 1 with hh
  set S := cubeSine p.1.val with hS
  set r := Real.sqrt (1 + a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have e : (intervalSymbol.toFun p *
      star (((wSymbol squarePlane).rotate (-(Real.pi / 2))).toFun p)).re =
        (C * h * b + S * a) / r := by
    have hw : ((wSymbol squarePlane).toFun p) =
        (r : ℂ)⁻¹ * ((a : ℂ) + (b : ℂ) * I) := by
      change star (bottFunction.toFun (a, -b)) = _
      change star ((Real.sqrt (radial (a, -b)) : ℂ) * coordinate (a, -b)) = _
      have h₁ : radial (a, -b) = (1 + a ^ 2 + b ^ 2)⁻¹ := by rw [radial, neg_sq]
      have h₂ : star (coordinate (a, -b)) = (a : ℂ) + (b : ℂ) * I := by simp [coordinate]
      rw [star_mul', h₂, h₁, Real.sqrt_inv, Complex.star_def, conj_ofReal, ofReal_inv]
    have hrot : Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
      rw [mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
        Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hi : intervalSymbol.toFun p = ((C * h : ℝ) : ℂ) - (S : ℂ) * I := by
      change (C : ℂ) * (2 * rhoScalar p.2 - 1) - (S : ℂ) * I = _
      rw [rhoScalar, hh]
      push_cast
      ring
    change (intervalSymbol.toFun p * star (Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) *
      (wSymbol squarePlane).toFun p)).re = _
    rw [hrot, hw, hi, ← ofReal_inv]
    simp only [Complex.star_def, map_mul, map_add, map_neg, conj_I, conj_ofReal, neg_neg,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [e, le_div_iff₀ hr0]
  have ht := openCube_one_coord p.1
  have hx := openCube_one_coord p.2
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hC1 : C ≤ 1 := norm_cubeCosine_le p.1.val |> fun q => by
    rwa [Real.norm_of_nonneg hC0] at q
  have hh1 : |h| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [rhoWeight_nonneg p.2, rhoWeight_le_one p.2]
  have hSa : 0 ≤ S * a := by
    have e' : S * a = (2 * (p.1.val 0 : ℝ) - 1) ^ 2 /
        ((p.1.val 0 : ℝ) * (1 - p.1.val 0)) := by
      rw [hS, ha]
      unfold cubeSine bottCoordinate
      ring
    rw [e']
    exact div_nonneg (sq_nonneg _) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))
  rcases le_or_gt 0 (h * b) with hhb | hhb
  · have : 0 ≤ C * h * b := by
      rw [mul_assoc]
      exact mul_nonneg hC0 hhb
    linarith
  have hb32 : |b| ≤ 3 / 2 := by
    by_contra hc
    have hbneg : b < 0 := by
      by_contra hb0
      have hb0' : 0 ≤ b := not_lt.mp hb0
      have hd : 0 < (p.2.val 0 : ℝ) * (1 - p.2.val 0) := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hnum : 0 ≤ 2 * (p.2.val 0 : ℝ) - 1 := by
        have hb1 := hb0'
        rw [hb] at hb1
        unfold bottCoordinate at hb1
        have := mul_nonneg hb1 hd.le
        rwa [div_mul_cancel₀ _ hd.ne'] at this
      have hρ : 1 ≤ rhoParameter p.2 := by
        unfold rhoParameter
        rw [one_le_div (sub_pos.mpr hx.2)]
        linarith
      have hw : rhoWeight p.2 = 1 := min_eq_left hρ
      have : h = 1 := by rw [hh, hw]; norm_num
      rw [this, one_mul] at hhb
      exact absurd hb0' (not_le.mpr hhb)
    have hb' : b < -(3 / 2) := by
      rw [abs_of_neg hbneg] at hc
      linarith
    have hd : 0 < (p.2.val 0 : ℝ) * (1 - p.2.val 0) := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hx3 : (p.2.val 0 : ℝ) < 1 / 3 := by
      have h₁ : 2 * (p.2.val 0 : ℝ) - 1 < -(3 / 2) * ((p.2.val 0 : ℝ) * (1 - p.2.val 0)) := by
        have h₂ := hb'
        rw [hb] at h₂
        unfold bottCoordinate at h₂
        rwa [div_lt_iff₀ hd] at h₂
      by_contra h3
      have h3' : 1 / 3 ≤ (p.2.val 0 : ℝ) := not_lt.mp h3
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * p.2.val 0 - 1)
        (by linarith [hx.2] : (0 : ℝ) ≤ 2 - p.2.val 0)]
    have hρ : rhoParameter p.2 ≤ 1 / 2 := by
      unfold rhoParameter
      rw [div_le_iff₀ (sub_pos.mpr hx.2)]
      linarith
    have hw : rhoWeight p.2 ≤ 1 / 2 := (min_le_right _ _).trans hρ
    have hh0 : h ≤ 0 := by linarith
    exact absurd (mul_nonneg_of_nonpos_of_nonpos hh0 hbneg.le) (not_le.mpr hhb)
  have ha3 : 3 < |a| := by
    by_contra hc
    exact hp ⟨not_lt.mp hc, hb32⟩
  have har : |a| ≤ r := by
    rw [hr, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have h₁ : -(3 / 2) ≤ C * h * b := by
    have h₂ : |C * h * b| ≤ 3 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hC0]
      have h₃ := mul_le_mul hC1 hh1 (abs_nonneg _) zero_le_one
      have h₄ := mul_le_mul h₃ hb32 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
      linarith
    exact (abs_le.mp h₂).1
  linarith

theorem symbolClass_interval :
    symbolClass.{u} G intervalSymbol intervalSymbol_unimodular =
      symbolClass G (wSymbol squarePlane) (wSymbol_unimodular squarePlane) :=
  (symbolClass_transverse G _ _ _ (Symbol.rotate_unimodular _
    (wSymbol_unimodular squarePlane) _) intervalSymbol_transverse).trans
    (symbolClass_rotate G _ (wSymbol_unimodular squarePlane) _)

end Bost.KK.Bott11
