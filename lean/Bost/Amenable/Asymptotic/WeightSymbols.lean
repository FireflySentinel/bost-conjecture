module

public import Bost.Amenable.Asymptotic.SymbolLifts
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Amenable.HigsonKasparov.OddSuspension

def calculus {A : Type*} [CStarAlgebra A] (f : ℝ → ℝ) (a : A) : A := cfc f a

theorem calculus_evaluation {A : Type*} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) (hχ : Continuous χ)
    (a : A) (ha : IsSelfAdjoint a) (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : χ a = r) :
    χ (calculus f a) = (f r : ℂ) := by
  have h := χ.map_cfc f a (hf := hf.continuousOn) (hφ := hχ) (ha := ha) (hφa := ha.map χ)
  rw [calculus, h, hr]
  exact cfc_algebraMap (A := ℂ) r f

theorem continuous_calculus {A X : Type*} [CStarAlgebra A] [TopologicalSpace X] (f : ℝ → ℝ)
    (hf : Continuous f) (a : X → A) (ha : Continuous a) (hsa : ∀ x, IsSelfAdjoint (a x)) :
    Continuous fun x => calculus f (a x) := by
  refine Continuous.cfc (s := fun x₀ => Icc (-(‖a x₀‖ + 1)) (‖a x₀‖ + 1)) f ha
    (fun _ => isCompact_Icc) (fun x₀ => ?_) (fun _ => hf.continuousOn) hsa
  have h := ha.norm.tendsto x₀
  refine (h.eventually_lt_const (lt_add_one _)).mono fun x hx t ht => ?_
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [spectrum.of_subsingleton] at ht
    exact ht
  have h' := (spectrum.norm_le_norm_of_mem ht).trans hx.le
  rw [Real.norm_eq_abs, abs_le] at h'
  exact h'

def mixingRatio (b : ℝ) (p : Square) : ℝ := pointWeight p / (pointWeight p + b)

theorem mixingRatio_mem {b : ℝ} (hb : 0 ≤ b) (p : Square) : mixingRatio b p ∈ Icc (0 : ℝ) 1 := by
  have h := pointWeight_pos p
  exact ⟨div_nonneg h.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem dist_mixingRatio {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (p : Square) :
    |mixingRatio b p - mixingRatio c p| ≤ |b - c| / c := by
  have h := pointWeight_pos p
  have h1 : 0 < pointWeight p + b := by linarith
  have h2 : 0 < pointWeight p + c := by linarith
  have e : mixingRatio b p - mixingRatio c p =
      pointWeight p / (pointWeight p + b) * ((c - b) / (pointWeight p + c)) := by
    unfold mixingRatio
    field_simp
    ring
  rw [e, abs_mul, abs_div, abs_div, abs_of_pos h, abs_of_pos h1, abs_of_pos h2, abs_sub_comm c]
  have h3 : pointWeight p / (pointWeight p + b) ≤ 1 := (div_le_one h1).mpr (by linarith)
  refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) h2.le) h3).trans ?_
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc (by linarith)

theorem cubeProduct_pos (y : openCube 1) : 0 < cubeProduct y :=
  mul_pos (openCube_one_coord y).1 (sub_pos.mpr (openCube_one_coord y).2)

theorem continuous_cubeProduct : Continuous cubeProduct := by
  have h : Continuous fun x : openCube 1 => (x.val 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)
  exact h.mul (continuous_const.sub h)

def mixingPoint (b : ℝ) (hb : 0 ≤ b) : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (mixingRatio b p : ℂ))
    (Complex.continuous_ofReal.comp (continuous_pointWeight.div
      (continuous_pointWeight.add continuous_const) fun p =>
        (add_pos_of_pos_of_nonneg (pointWeight_pos p) hb).ne')) 1 fun p => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mixingRatio_mem hb p).1]
      exact (mixingRatio_mem hb p).2

theorem norm_mixingPoint_sub {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ‖mixingPoint b hb - mixingPoint c hc.le‖ ≤ |b - c| / c := by
  refine (BoundedContinuousFunction.norm_le (div_nonneg (abs_nonneg _) hc.le)).mpr fun p => ?_
  change ‖(mixingRatio b p : ℂ) - (mixingRatio c p : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact dist_mixingRatio hb hc p

def mixingMiddle (s : ℝ) (hs : 0 < s) : openCube 1 →ᵇ (Square →ᵇ ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => mixingPoint (s * cubeProduct x) (mul_pos hs (cubeProduct_pos x)).le)
    (by
      refine continuous_iff_continuousAt.mpr fun x₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hc := mul_pos hs (cubeProduct_pos x₀)
      have h : Tendsto (fun x => |s * cubeProduct x - s * cubeProduct x₀| / (s * cubeProduct x₀))
          (𝓝 x₀) (𝓝 0) := by
        have h1 : Continuous fun x =>
            |s * cubeProduct x - s * cubeProduct x₀| / (s * cubeProduct x₀) :=
          (((continuous_const.mul continuous_cubeProduct).sub continuous_const).abs).div_const _
        have h2 := h1.tendsto x₀
        rwa [sub_self, abs_zero, zero_div] at h2
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun x => norm_mixingPoint_sub (mul_pos hs (cubeProduct_pos x)).le hc) h)
    1 fun x => (BoundedContinuousFunction.norm_le zero_le_one).mpr fun p => by
      change ‖(mixingRatio (s * cubeProduct x) p : ℂ)‖ ≤ 1
      have h := mixingRatio_mem (mul_pos hs (cubeProduct_pos x)).le p
      rw [Complex.norm_real, Real.norm_of_nonneg h.1]
      exact h.2

theorem norm_mixingMiddle_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖mixingMiddle s hs - mixingMiddle t ht‖ ≤ |s - t| / t := by
  refine (BoundedContinuousFunction.norm_le (div_nonneg (abs_nonneg _) ht.le)).mpr fun x => ?_
  have hc := cubeProduct_pos x
  refine (norm_mixingPoint_sub (mul_pos hs hc).le (mul_pos ht hc)).trans_eq ?_
  rw [← sub_mul, abs_mul, abs_of_pos hc, mul_div_mul_right _ _ hc.ne']

def mixingSymbol : SymbolRing :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => mixingMiddle (cubeProduct y) (cubeProduct_pos y))
    (by
      refine continuous_iff_continuousAt.mpr fun y₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h : Tendsto (fun y => |cubeProduct y - cubeProduct y₀| / cubeProduct y₀)
          (𝓝 y₀) (𝓝 0) := by
        have h1 : Continuous fun y => |cubeProduct y - cubeProduct y₀| / cubeProduct y₀ :=
          ((continuous_cubeProduct.sub continuous_const).abs).div_const _
        have h2 := h1.tendsto y₀
        rwa [sub_self, abs_zero, zero_div] at h2
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun y => norm_mixingMiddle_sub (cubeProduct_pos y) (cubeProduct_pos y₀)) h)
    1 fun y => (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x =>
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun p => by
        change ‖(mixingRatio (cubeProduct y * cubeProduct x) p : ℂ)‖ ≤ 1
        have h := mixingRatio_mem (mul_pos (cubeProduct_pos y) (cubeProduct_pos x)).le p
        rw [Complex.norm_real, Real.norm_of_nonneg h.1]
        exact h.2

theorem mixingSymbol_apply (y x : openCube 1) (p : Square) :
    mixingSymbol y x p = (mixingRatio (cubeProduct y * cubeProduct x) p : ℂ) := rfl

def pointPhaseSymbol : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (Real.sqrt (pointWeight p) : ℂ) * squarePoint p)
    ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_pointWeight)).mul
      continuous_squarePoint) 1 fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h0 := pointWeight_pos p
      have h := pointWeight_norm_sq p
      have h2 : (Real.sqrt (pointWeight p) * ‖squarePoint p‖) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt h0.le, h]
        linarith
      exact (sq_le_one_iff₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp h2

def intervalFirst : SymbolRing :=
  liftOuter cosineSymbol * (1 - 2 * liftMiddle rhoWeightSymbol) - I • liftOuter sineWeight

theorem intervalFirst_apply (y x : openCube 1) (p : Square) :
    intervalFirst y x p = (cubeCosine y.val : ℂ) * (1 - 2 * (rhoWeight x : ℂ)) -
      I * (cubeSine y.val : ℂ) := by
  change liftOuter cosineSymbol y x p * (1 - 2 * liftMiddle rhoWeightSymbol y x p) -
    I * liftOuter sineWeight y x p = _
  rw [liftOuter_apply, liftMiddle_apply, liftOuter_apply]
  rfl

def pointEvaluation (y x : openCube 1) (p : Square) : SymbolRing →⋆ₐ[ℂ] ℂ where
  toFun a := a y x p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem continuous_pointEvaluation (y x : openCube 1) (p : Square) :
    Continuous (pointEvaluation y x p) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    rw [NNReal.coe_one, one_mul]
    exact ((a y x).dist_coe_le_dist p).trans
      (((a y).dist_coe_le_dist x).trans (a.dist_coe_le_dist y))).continuous

theorem isSelfAdjoint_mixingSymbol : IsSelfAdjoint mixingSymbol := by
  refine BoundedContinuousFunction.ext fun y => BoundedContinuousFunction.ext fun x =>
    BoundedContinuousFunction.ext fun p => ?_
  change star (mixingSymbol y x p) = mixingSymbol y x p
  rw [mixingSymbol_apply]
  exact Complex.conj_ofReal _

def rootSymbol : SymbolRing := calculus (A := SymbolRing) (fun t : ℝ => Real.sqrt t) mixingSymbol

def coRootSymbol : SymbolRing :=
  calculus (A := SymbolRing) (fun t : ℝ => Real.sqrt (1 - t)) mixingSymbol

theorem rootSymbol_apply (y x : openCube 1) (p : Square) :
    rootSymbol y x p =
      (Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) : ℂ) :=
  calculus_evaluation (A := SymbolRing) (pointEvaluation y x p) (continuous_pointEvaluation y x p)
    mixingSymbol isSelfAdjoint_mixingSymbol _ Real.continuous_sqrt _ (mixingSymbol_apply y x p)

theorem coRootSymbol_apply (y x : openCube 1) (p : Square) :
    coRootSymbol y x p =
      (Real.sqrt (1 - mixingRatio (cubeProduct y * cubeProduct x) p) : ℂ) :=
  calculus_evaluation (A := SymbolRing) (pointEvaluation y x p) (continuous_pointEvaluation y x p)
    mixingSymbol isSelfAdjoint_mixingSymbol _
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)) _ (mixingSymbol_apply y x p)

def productAlpha : SymbolRing := rootSymbol * intervalFirst

def productBeta : SymbolRing := coRootSymbol * liftPoint pointPhaseSymbol

theorem productAlpha_apply (y x : openCube 1) (p : Square) :
    productAlpha y x p =
      (Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) : ℂ) * intervalFirst y x p := by
  change rootSymbol y x p * intervalFirst y x p = _
  rw [rootSymbol_apply]

theorem productBeta_apply (y x : openCube 1) (p : Square) :
    productBeta y x p =
      (Real.sqrt (1 - mixingRatio (cubeProduct y * cubeProduct x) p) : ℂ) *
        pointPhaseSymbol p := by
  change coRootSymbol y x p * liftPoint pointPhaseSymbol y x p = _
  rw [coRootSymbol_apply]
  rfl

end Bost.Asymptotic
