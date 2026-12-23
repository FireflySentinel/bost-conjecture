module

public import Bost.Amenable.Asymptotic.SymbolPath
public import Bost.Amenable.Asymptotic.WeightSymbols

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

theorem continuous_ringMul {A X : Type*} [CStarAlgebra A] [TopologicalSpace X] (a b : X → A)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => a x * b x := ha.mul hb

theorem continuous_ringAdd {A X : Type*} [CStarAlgebra A] [TopologicalSpace X] (a b : X → A)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => a x + b x := ha.add hb

def symbolNorm (a b : SymbolRing) : SymbolRing := star a * a + star b * b

def clipInverse (t : ℝ) : ℝ := (max (Real.sqrt t) (1 / 8))⁻¹

theorem continuous_clipInverse : Continuous clipInverse :=
  (Real.continuous_sqrt.max continuous_const).inv₀ fun _ =>
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

def normalizer (a b : SymbolRing) : SymbolRing :=
  calculus (A := SymbolRing) clipInverse (symbolNorm a b)

theorem isSelfAdjoint_symbolNorm (a b : SymbolRing) : IsSelfAdjoint (symbolNorm a b) := by
  refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
    BoundedContinuousFunction.ext fun p => ?_
  change star (star (a y x p) * a y x p + star (b y x p) * b y x p) =
    star (a y x p) * a y x p + star (b y x p) * b y x p
  rw [star_add, star_mul, star_mul, star_star, star_star]

def pointSquare (a b : SymbolRing) (y x : openCube 1) (p : Square) : ℝ :=
  ‖a y x p‖ ^ 2 + ‖b y x p‖ ^ 2

theorem symbolNorm_apply (a b : SymbolRing) (y x : openCube 1) (p : Square) :
    symbolNorm a b y x p = (pointSquare a b y x p : ℂ) := by
  change star (a y x p) * a y x p + star (b y x p) * b y x p = _
  rw [pointSquare, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.star_def, Complex.conj_mul', Complex.conj_mul']

theorem normalizer_apply (a b : SymbolRing) (y x : openCube 1) (p : Square) :
    normalizer a b y x p = (clipInverse (pointSquare a b y x p) : ℂ) :=
  calculus_evaluation (A := SymbolRing) (pointEvaluation y x p) (continuous_pointEvaluation y x p)
    (symbolNorm a b) (isSelfAdjoint_symbolNorm a b) _ continuous_clipInverse _
    (symbolNorm_apply a b y x p)

theorem continuous_normalizer {X : Type*} [TopologicalSpace X] (a b : X → SymbolRing)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => normalizer (a x) (b x) :=
  continuous_calculus (A := SymbolRing) clipInverse continuous_clipInverse
    (fun x => symbolNorm (a x) (b x))
    (continuous_ringAdd (A := SymbolRing) _ _
      (continuous_ringMul (A := SymbolRing) _ _ (continuous_symbolStar a ha) ha)
      (continuous_ringMul (A := SymbolRing) _ _ (continuous_symbolStar b hb) hb))
    fun x => isSelfAdjoint_symbolNorm (a x) (b x)

def SymbolUnimodular (a b : SymbolRing) : Prop :=
  SymbolVanishes (star a * a + star b * b - 1)

theorem symbolUnimodular_iff (a b : SymbolRing) :
    SymbolUnimodular a b ↔ Tendsto (fun z : openCube 1 × (openCube 1 × Square) =>
      pointSquare a b z.1 z.2.1 z.2.2) (cocompact _) (𝓝 1) := by
  have e (z : openCube 1 × (openCube 1 × Square)) :
      (star a * a + star b * b - 1 : SymbolRing) z.1 z.2.1 z.2.2 =
        ((pointSquare a b z.1 z.2.1 z.2.2 - 1 : ℝ) : ℂ) := by
    change symbolNorm a b z.1 z.2.1 z.2.2 - 1 = _
    rw [symbolNorm_apply, Complex.ofReal_sub, Complex.ofReal_one]
  unfold SymbolUnimodular SymbolVanishes
  simp only [e]
  constructor
  · intro h
    have h' := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.zero_re] at h'
    have h'' := h'.add_const 1
    rw [zero_add] at h''
    refine h''.congr fun z => ?_
    change ((pointSquare a b z.1 z.2.1 z.2.2 - 1 : ℝ) : ℂ).re + 1 = _
    rw [Complex.ofReal_re, sub_add_cancel]
  · intro h
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.sub_const 1)
    rw [sub_self, Complex.ofReal_zero] at h'
    exact h'

theorem clipInverse_mul_sqrt {t : ℝ} (ht : 1 / 64 ≤ t) :
    clipInverse t * Real.sqrt t = 1 := by
  have h : 1 / 8 ≤ Real.sqrt t := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  rw [clipInverse, max_eq_left h]
  exact inv_mul_cancel₀ (by linarith)

theorem pointSquare_scale (a b c : SymbolRing) (y x : openCube 1) (p : Square) (r : ℝ)
    (h : c y x p = r) : pointSquare (a * c) (b * c) y x p = r ^ 2 * pointSquare a b y x p := by
  have e1 : (a * c) y x p = a y x p * r := by
    change a y x p * c y x p = _
    rw [h]
  have e2 : (b * c) y x p = b y x p * r := by
    change b y x p * c y x p = _
    rw [h]
  rw [pointSquare, pointSquare, e1, e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  ring

theorem normalized_unimodular (a b : SymbolRing)
    (h : ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
      1 / 64 ≤ pointSquare a b z.1 z.2.1 z.2.2) :
    SymbolUnimodular (a * normalizer a b) (b * normalizer a b) := by
  rw [symbolUnimodular_iff]
  refine tendsto_const_nhds.congr' (h.mono fun z hz => ?_)
  change 1 = pointSquare (a * normalizer a b) (b * normalizer a b) z.1 z.2.1 z.2.2
  rw [pointSquare_scale a b _ _ _ _ _ (normalizer_apply a b _ _ _)]
  have h0 : 0 ≤ pointSquare a b z.1 z.2.1 z.2.2 := by
    unfold pointSquare
    positivity
  have h1 := clipInverse_mul_sqrt hz
  have h2 : clipInverse (pointSquare a b z.1 z.2.1 z.2.2) ^ 2 *
      pointSquare a b z.1 z.2.1 z.2.2 = 1 := by
    have e := congrArg (fun t => t ^ 2) h1
    simp only [mul_pow, one_pow] at e
    rwa [Real.sq_sqrt h0] at e
  exact h2.symm

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_symbol_normalize (a b : SymbolRing) (h : SymbolUnimodular a b)
    (hn : SymbolUnimodular (a * normalizer a b) (b * normalizer a b)) :
    cls (symbolCycle.{u} G a b h) =
      cls (symbolCycle G (a * normalizer a b) (b * normalizer a b) hn) := by
  let c : I → SymbolRing := fun s => (((1 - s.val : ℝ)) : ℂ) • 1 + ((s.val : ℝ) : ℂ) •
    normalizer a b
  have hc : Continuous c :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)
  have hval (s : I) (y x : openCube 1) (p : Square) : c s y x p =
      (((1 - s.val) + s.val * clipInverse (pointSquare a b y x p) : ℝ) : ℂ) := by
    change ((1 - s.val : ℝ) : ℂ) * 1 + ((s.val : ℝ) : ℂ) * normalizer a b y x p = _
    rw [normalizer_apply, mul_one]
    push_cast
    ring
  have hu (s : I) : SymbolUnimodular (a * c s) (b * c s) := by
    rw [symbolUnimodular_iff]
    have ht := (symbolUnimodular_iff a b).mp h
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul 3
    rw [mul_zero] at h0
    have hsmall : ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
        ‖pointSquare a b z.1 z.2.1 z.2.2 - 1‖ < 1 / 2 := by
      have h' := Metric.tendsto_nhds.mp ht (1 / 2) (by norm_num)
      exact h'.mono fun z hz => by rwa [dist_eq_norm] at hz
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hsmall.mono fun z hz => ?_)
      h0
    set t := pointSquare a b z.1 z.2.1 z.2.2 with htdef
    have ht0 : 0 ≤ t := by
      rw [htdef]
      unfold pointSquare
      positivity
    rw [Real.norm_eq_abs, abs_lt] at hz
    have ht64 : 1 / 64 ≤ t := by linarith
    rw [pointSquare_scale a b _ _ _ _ _ (hval s _ _ _), ← htdef]
    set n := Real.sqrt t with hn'
    have hn0 : 0 ≤ n := Real.sqrt_nonneg _
    have hn2 : n ^ 2 = t := Real.sq_sqrt ht0
    have hk : clipInverse t * n = 1 := clipInverse_mul_sqrt ht64
    have e : ((1 - s.val) + s.val * clipInverse t) ^ 2 * t = ((1 - s.val) * n + s.val) ^ 2 := by
      have e1 : ((1 - s.val) + s.val * clipInverse t) * n = (1 - s.val) * n + s.val := by
        rw [add_mul, mul_assoc, hk, mul_one]
      rw [← e1, mul_pow, hn2]
    have hs0 := s.property.1
    have hs1 := s.property.2
    have hn32 : n ≤ 3 / 2 := by
      nlinarith
    have hm : |n - 1| ≤ |t - 1| := by
      have e2 : t - 1 = (n - 1) * (n + 1) := by
        rw [← hn2]
        ring
      rw [e2, abs_mul]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs]
    have e3 : ((1 - s.val) * n + s.val) ^ 2 - 1 =
        ((1 - s.val) * (n - 1)) * ((1 - s.val) * n + s.val + 1) := by
      ring
    rw [e3, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1),
      abs_of_nonneg (show 0 ≤ (1 - s.val) * n + s.val + 1 by
        have := mul_nonneg (sub_nonneg.mpr hs1) hn0
        linarith)]
    have h4 : (1 - s.val) * n + s.val + 1 ≤ 3 := by
      have := mul_le_mul_of_nonneg_left hn32 (sub_nonneg.mpr hs1)
      linarith
    have h5 : (1 - s.val) * |n - 1| ≤ |t - 1| :=
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hm
    refine (mul_le_mul h5 h4 ?_ (abs_nonneg _)).trans_eq (mul_comm _ _)
    have := mul_nonneg (sub_nonneg.mpr hs1) hn0
    linarith
  have e0 : c 0 = 1 := by
    refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
      BoundedContinuousFunction.ext fun p => ?_
    rw [hval]
    change (((1 - (0 : ℝ)) + (0 : ℝ) * clipInverse (pointSquare a b y x p) : ℝ) : ℂ) = 1
    rw [sub_zero, zero_mul, add_zero, Complex.ofReal_one]
  have e1 : c 1 = normalizer a b := by
    refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
      BoundedContinuousFunction.ext fun p => ?_
    rw [hval, normalizer_apply]
    change (((1 - (1 : ℝ)) + (1 : ℝ) * clipInverse (pointSquare a b y x p) : ℝ) : ℂ) = _
    rw [sub_self, zero_add, one_mul]
  have key := symbolCycle_cls_eq.{u} G (fun s => a * c s) (fun s => b * c s)
    (continuous_ringMul (A := SymbolRing) _ _ continuous_const hc)
    (continuous_ringMul (A := SymbolRing) _ _ continuous_const hc) hu
  have cg (a' b' a'' b'' : SymbolRing) (ha : a' = a'') (hb : b' = b'')
      (h' : SymbolUnimodular a' b') (h'' : SymbolUnimodular a'' b'') :
      cls (symbolCycle.{u} G a' b' h') = cls (symbolCycle G a'' b'' h'') := by
    subst ha
    subst hb
    rfl
  refine (cg a b (a * c 0) (b * c 0) ?_ ?_ h (hu 0)).trans (key.trans
    (cg (a * c 1) (b * c 1) _ _ ?_ ?_ (hu 1) hn))
  · exact ((congrArg (a * ·) e0).trans (mul_one a)).symm
  · exact ((congrArg (b * ·) e0).trans (mul_one b)).symm
  · exact congrArg (a * ·) e1
  · exact congrArg (b * ·) e1

theorem cls_symbol_linear (a₀ b₀ a₁ b₁ : SymbolRing)
    (h : ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)), ∀ s : I,
      1 / 64 ≤ pointSquare (((1 - s.val : ℝ) : ℂ) • a₀ + ((s.val : ℝ) : ℂ) • a₁)
        (((1 - s.val : ℝ) : ℂ) • b₀ + ((s.val : ℝ) : ℂ) • b₁) z.1 z.2.1 z.2.2)
    (h₀ : SymbolUnimodular (a₀ * normalizer a₀ b₀) (b₀ * normalizer a₀ b₀))
    (h₁ : SymbolUnimodular (a₁ * normalizer a₁ b₁) (b₁ * normalizer a₁ b₁)) :
    cls (symbolCycle.{u} G (a₀ * normalizer a₀ b₀) (b₀ * normalizer a₀ b₀) h₀) =
      cls (symbolCycle G (a₁ * normalizer a₁ b₁) (b₁ * normalizer a₁ b₁) h₁) := by
  let a : I → SymbolRing := fun s => ((1 - s.val : ℝ) : ℂ) • a₀ + ((s.val : ℝ) : ℂ) • a₁
  let b : I → SymbolRing := fun s => ((1 - s.val : ℝ) : ℂ) • b₀ + ((s.val : ℝ) : ℂ) • b₁
  have hl (u w : SymbolRing) :
      Continuous fun s : I => ((1 - s.val : ℝ) : ℂ) • u + ((s.val : ℝ) : ℂ) • w :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)
  have ha : Continuous a := hl a₀ a₁
  have hb : Continuous b := hl b₀ b₁
  have hk := continuous_normalizer a b ha hb
  have hu (s : I) : SymbolUnimodular (a s * normalizer (a s) (b s))
      (b s * normalizer (a s) (b s)) :=
    normalized_unimodular (a s) (b s) (h.mono fun _ hz => hz s)
  have key := symbolCycle_cls_eq.{u} G (fun s => a s * normalizer (a s) (b s))
    (fun s => b s * normalizer (a s) (b s)) (continuous_ringMul (A := SymbolRing) _ _ ha hk)
    (continuous_ringMul (A := SymbolRing) _ _ hb hk) hu
  have cg (a' b' a'' b'' : SymbolRing) (ha : a' = a'') (hb : b' = b'')
      (h' : SymbolUnimodular a' b') (h'' : SymbolUnimodular a'' b'') :
      cls (symbolCycle.{u} G a' b' h') = cls (symbolCycle G a'' b'' h'') := by
    subst ha
    subst hb
    rfl
  have ends (u w : SymbolRing) :
      (((1 - (0 : ℝ) : ℝ) : ℂ) • u + (((0 : ℝ)) : ℂ) • w = u) ∧
        (((1 - (1 : ℝ) : ℝ) : ℂ) • u + (((1 : ℝ)) : ℂ) • w = w) := by
    constructor
    · refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
        BoundedContinuousFunction.ext fun p => ?_
      change ((1 - (0 : ℝ) : ℝ) : ℂ) * u y x p + (((0 : ℝ)) : ℂ) * w y x p = u y x p
      rw [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    · refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
        BoundedContinuousFunction.ext fun p => ?_
      change ((1 - (1 : ℝ) : ℝ) : ℂ) * u y x p + (((1 : ℝ)) : ℂ) * w y x p = w y x p
      rw [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
  have ea0 : a 0 = a₀ := (ends a₀ a₁).1
  have eb0 : b 0 = b₀ := (ends b₀ b₁).1
  have ea1 : a 1 = a₁ := (ends a₀ a₁).2
  have eb1 : b 1 = b₁ := (ends b₀ b₁).2
  refine (cg _ _ _ _ ?_ ?_ h₀ (hu 0)).trans (key.trans (cg _ _ _ _ ?_ ?_ (hu 1) h₁))
  · rw [ea0, eb0]
  · rw [ea0, eb0]
  · rw [ea1, eb1]
  · rw [ea1, eb1]

end Bost.Asymptotic
