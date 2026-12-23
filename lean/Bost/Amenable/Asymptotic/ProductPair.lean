module

public import Bost.Amenable.Asymptotic.WeightPath

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Amenable.HigsonKasparov.OddSuspension

universe u v

def pointRootSymbol : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (Real.sqrt (pointWeight p) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_pointWeight)) 1
    fun p => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (pointWeight_le_one p)

def productFirst : SymbolRing := liftPoint pointRootSymbol * intervalFirst

def productSecond : SymbolRing := middleBeta

theorem productFirst_apply (y x : openCube 1) (p : Square) :
    productFirst y x p = (Real.sqrt (pointWeight p) : ℂ) * intervalFirst y x p := rfl

theorem productSecond_apply (y x : openCube 1) (p : Square) :
    productSecond y x p = pointPhaseSymbol p := rfl

theorem pointSquare_pair (y x : openCube 1) (p : Square) :
    pointSquare productFirst productSecond y x p =
      1 - 4 * cubeCosine y.val ^ 2 * (rhoWeight x * (1 - rhoWeight x)) * pointWeight p := by
  have hu : intervalFirst y x p =
      ((cubeCosine y.val * (1 - 2 * rhoWeight x) : ℝ) : ℂ) -
        Complex.I * (cubeSine y.val : ℂ) := by
    rw [intervalFirst_apply]
    push_cast
    ring
  rw [pointSquare, productFirst_apply, productSecond_apply, hu, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (pointWeight_pos p).le, norm_sq_of_parts, norm_sq_pointPhase]
  have h := cube_parts y
  linear_combination pointWeight p * h

theorem pair_unimodular : SymbolUnimodular productFirst productSecond := by
  refine unimodular_of_bound productFirst productSecond cubeProduct cubeProduct pointWeight 32
    (by norm_num) cubeProduct_mem cubeProduct_mem
    (fun p => ⟨(pointWeight_pos p).le, pointWeight_le_one p⟩)
    tendsto_cubeProduct tendsto_cubeProduct tendsto_pointWeight fun y x p => ?_
  have hm : rhoWeight x ∈ Icc (0 : ℝ) 1 := ⟨rhoWeight_nonneg x, rhoWeight_le_one x⟩
  have h1 := rhoWeight_defect_le x
  have h2 := (cubeProduct_mem y).1
  have h3 := (pointWeight_pos p).le
  have h4 : 0 ≤ rhoWeight x * (1 - rhoWeight x) := mul_nonneg hm.1 (sub_nonneg.mpr hm.2)
  rw [pointSquare_pair, cubeCosine_sq_eq, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (by positivity)]
  have h5 : 4 * (4 * cubeProduct y) * (rhoWeight x * (1 - rhoWeight x)) * pointWeight p ≤
      4 * (4 * cubeProduct y) * (2 * cubeProduct x) * pointWeight p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
  linarith

theorem pointSquare_pair_rho (s : ℝ) (y x : openCube 1) (p : Square) :
    pointSquare (((1 - s : ℝ) : ℂ) • productFirst + ((s : ℝ) : ℂ) • rhoAlpha)
      (((1 - s : ℝ) : ℂ) • productSecond + ((s : ℝ) : ℂ) • rhoBeta) y x p =
      cubeCosine y.val ^ 2 *
        ((1 - s) * Real.sqrt (pointWeight p) * (1 - 2 * rhoWeight x) +
          s * (1 - 2 * rhoWeight x * pointWeight p)) ^ 2 +
      cubeSine y.val ^ 2 * ((1 - s) * Real.sqrt (pointWeight p) + s) ^ 2 +
      (1 - pointWeight p) * ((1 - s) + s * (2 * cubeCosine y.val * rhoWeight x *
        Real.sqrt (pointWeight p))) ^ 2 := by
  set m := Real.sqrt (pointWeight p) with hm
  have e1 : (((1 - s : ℝ) : ℂ) • productFirst + ((s : ℝ) : ℂ) • rhoAlpha : SymbolRing) y x p =
      ((cubeCosine y.val * ((1 - s) * m * (1 - 2 * rhoWeight x) +
        s * (1 - 2 * rhoWeight x * pointWeight p)) : ℝ) : ℂ) -
        Complex.I * ((cubeSine y.val * ((1 - s) * m + s) : ℝ) : ℂ) := by
    rw [linear_apply, productFirst_apply, ← hm, intervalFirst_apply, rhoAlpha_apply]
    push_cast
    ring
  have e2 : (((1 - s : ℝ) : ℂ) • productSecond + ((s : ℝ) : ℂ) • rhoBeta : SymbolRing) y x p =
      (((1 - s) + s * (2 * cubeCosine y.val * rhoWeight x * m) : ℝ) : ℂ) *
        pointPhaseSymbol p := by
    rw [linear_apply, rhoBeta_parts, productSecond_apply, ← hm]
    push_cast
    ring
  rw [pointSquare, e1, e2, norm_sq_of_parts, norm_mul, mul_pow _ ‖pointPhaseSymbol p‖,
    norm_sq_pointPhase, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem pair_bound_small {c sn μ q s : ℝ} (hcs : c ^ 2 + sn ^ 2 = 1) (hc : c ^ 2 ≤ 1 / 8)
    (hq : 1 / 8 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 64 ≤ c ^ 2 * ((1 - s) * Real.sqrt q * (1 - 2 * μ) + s * (1 - 2 * μ * q)) ^ 2 +
      sn ^ 2 * ((1 - s) * Real.sqrt q + s) ^ 2 +
      (1 - q) * ((1 - s) + s * (2 * c * μ * Real.sqrt q)) ^ 2 := by
  have h1 : 0 ≤ c ^ 2 * ((1 - s) * Real.sqrt q * (1 - 2 * μ) + s * (1 - 2 * μ * q)) ^ 2 := by
    positivity
  have h2 : 0 ≤ (1 - q) * ((1 - s) + s * (2 * c * μ * Real.sqrt q)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 7 / 20 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by nlinarith)
  have hB : 7 / 20 ≤ (1 - s) * Real.sqrt q + s := by
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hs1)
    linarith
  have h5 : (7 / 8 : ℝ) * (7 / 20) ^ 2 ≤ sn ^ 2 * ((1 - s) * Real.sqrt q + s) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) hB 2) (by positivity) (sq_nonneg sn)
  linarith

theorem pair_bound_left {c sn μ q s : ℝ} (hcs : c ^ 2 + sn ^ 2 = 1) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / 8) (hq : 1 / 8 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h2' : 0 ≤ (1 - q) * ((1 - s) + s * (2 * c * μ * Real.sqrt q)) ^ 2) :
    1 / 64 ≤ c ^ 2 * ((1 - s) * Real.sqrt q * (1 - 2 * μ) + s * (1 - 2 * μ * q)) ^ 2 +
      sn ^ 2 * ((1 - s) * Real.sqrt q + s) ^ 2 +
      (1 - q) * ((1 - s) + s * (2 * c * μ * Real.sqrt q)) ^ 2 := by
  have h3 : 7 / 20 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by nlinarith)
  have hμq : μ * q ≤ 1 / 8 := (mul_le_of_le_one_right hμ0 hq1).trans hμ
  have hA : 1 / 5 ≤ (1 - s) * Real.sqrt q * (1 - 2 * μ) + s * (1 - 2 * μ * q) := by
    have h4 : (7 / 20 : ℝ) * (3 / 4) ≤ Real.sqrt q * (1 - 2 * μ) :=
      mul_le_mul h3 (by linarith) (by norm_num) (Real.sqrt_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hs1)
    have h6 := mul_le_mul_of_nonneg_left (show 3 / 4 ≤ 1 - 2 * μ * q by nlinarith) hs0
    nlinarith
  have hB : 1 / 5 ≤ (1 - s) * Real.sqrt q + s := by
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hs1)
    linarith
  have h7 : c ^ 2 * (1 / 5) ^ 2 ≤
      c ^ 2 * ((1 - s) * Real.sqrt q * (1 - 2 * μ) + s * (1 - 2 * μ * q)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hA 2) (sq_nonneg c)
  have h8 : sn ^ 2 * (1 / 5) ^ 2 ≤ sn ^ 2 * ((1 - s) * Real.sqrt q + s) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hB 2) (sq_nonneg sn)
  nlinarith

theorem pair_bound_interval {r s : ℝ} (hr : 7 / 20 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    1 / 64 ≤ (-((1 - s) * r) + s * (1 - 2 * r ^ 2)) ^ 2 +
      (1 - r ^ 2) * ((1 - s) + s * (2 * r)) ^ 2 := by
  have h2 : 0 ≤ (1 - r ^ 2) * ((1 - s) + s * (2 * r)) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  rcases le_total r (3 / 4) with h | h
  · have hD : 7 / 10 ≤ (1 - s) + s * (2 * r) := by
      have h3 := mul_le_mul_of_nonneg_left (show 7 / 10 ≤ 2 * r by linarith) hs0
      linarith
    have h4 : (7 / 16 : ℝ) * (7 / 10) ^ 2 ≤ (1 - r ^ 2) * ((1 - s) + s * (2 * r)) ^ 2 :=
      mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by norm_num) hD 2) (by positivity)
        (by nlinarith)
    have h5 := sq_nonneg (-((1 - s) * r) + s * (1 - 2 * r ^ 2))
    linarith
  · have h3 : 1 / 8 ≤ -(-((1 - s) * r) + s * (1 - 2 * r ^ 2)) := by
      have h4 := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ 2 * r ^ 2 - 1 by nlinarith) hs0
      have h5 := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ r by linarith) (sub_nonneg.mpr hs1)
      nlinarith
    have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) h3 2
    rw [neg_sq] at h6
    linarith

theorem pair_bound_right {c sn q s : ℝ} (hcs : c ^ 2 + sn ^ 2 = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hq : 1 / 8 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 64 ≤ c ^ 2 * ((1 - s) * Real.sqrt q * (1 - 2 * 1) + s * (1 - 2 * 1 * q)) ^ 2 +
      sn ^ 2 * ((1 - s) * Real.sqrt q + s) ^ 2 +
      (1 - q) * ((1 - s) + s * (2 * c * 1 * Real.sqrt q)) ^ 2 := by
  have h3 : 7 / 20 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by nlinarith)
  have h4 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have e : (1 - s) * Real.sqrt q * (1 - 2 * 1) + s * (1 - 2 * 1 * q) =
      -((1 - s) * Real.sqrt q) + s * (1 - 2 * Real.sqrt q ^ 2) := by
    rw [hq2]
    ring
  have hB : 7 / 20 ≤ (1 - s) * Real.sqrt q + s := by
    have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hs1)
    linarith
  have hC : c * ((1 - s) + s * (2 * Real.sqrt q)) ≤ (1 - s) + s * (2 * c * 1 * Real.sqrt q) := by
    have h5 := mul_le_of_le_one_left (sub_nonneg.mpr hs1) hc1
    nlinarith
  have hC0 : 0 ≤ c * ((1 - s) + s * (2 * Real.sqrt q)) := by
    have := sub_nonneg.mpr hs1
    positivity
  have h5 : (1 - q) * (c * ((1 - s) + s * (2 * Real.sqrt q))) ^ 2 ≤
      (1 - q) * ((1 - s) + s * (2 * c * 1 * Real.sqrt q)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hC 2) (by linarith)
  have h6 := pair_bound_interval h3 h4 hs0 hs1
  rw [hq2] at h6
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
  have h8 : sn ^ 2 * (7 / 20) ^ 2 ≤ sn ^ 2 * ((1 - s) * Real.sqrt q + s) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hB 2) (sq_nonneg sn)
  rw [e, hq2]
  have h9 : (1 - q) * (c * ((1 - s) + s * (2 * Real.sqrt q))) ^ 2 =
      c ^ 2 * ((1 - q) * ((1 - s) + s * (2 * Real.sqrt q)) ^ 2) := by
    ring
  rw [mul_add] at h7
  nlinarith

theorem pair_rho_bound :
    ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)), ∀ s : I,
      1 / 64 ≤ pointSquare
        (((1 - s.val : ℝ) : ℂ) • productFirst + ((s.val : ℝ) : ℂ) • rhoAlpha)
        (((1 - s.val : ℝ) : ℂ) • productSecond + ((s.val : ℝ) : ℂ) • rhoBeta)
        z.1 z.2.1 z.2.2 := by
  refine eventually_cube_small.mono fun z hz s => ?_
  obtain ⟨y, x, p⟩ := z
  change cubeProduct y < 1 / 1024 ∨ cubeProduct x < 1 / 1024 ∨ pointWeight p < 1 / 8 at hz
  change _ ≤ pointSquare _ _ y x p
  rw [pointSquare_pair_rho]
  have hcs := cube_parts y
  have hc0 : 0 ≤ cubeCosine y.val := cubeCosine_nonneg y.val
  have hc1 : cubeCosine y.val ≤ 1 := by
    have h := norm_cubeCosine_le y.val
    rwa [Real.norm_of_nonneg hc0] at h
  have hμ0 := rhoWeight_nonneg x
  have hμ1 := rhoWeight_le_one x
  have hq0 := (pointWeight_pos p).le
  have hq1 := pointWeight_le_one p
  have ht0 := s.property.1
  have ht1 := s.property.2
  rcases lt_or_ge (pointWeight p) (1 / 8) with hq | hq
  · exact weight_bound_far hcs hμ0 hμ1 hq0 hq.le (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr hq1) ht0 ht1 hc0
  have hsmall : cubeProduct y < 1 / 1024 ∨ cubeProduct x < 1 / 1024 := by
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_lt.mpr hq)
  rcases hsmall with h | h
  · have hc : cubeCosine y.val ^ 2 ≤ 1 / 8 := by
      rw [cubeCosine_sq_eq]
      linarith
    exact pair_bound_small hcs hc hq hq1 ht0 ht1
  have hx0 := (openCube_one_coord x).1
  have hx1 := (openCube_one_coord x).2
  unfold cubeProduct at h
  rcases le_total (x.val 0 : ℝ) (1 / 2) with hx | hx
  · have hx' : (x.val 0 : ℝ) ≤ 1 / 16 := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - (x.val 0 : ℝ) by linarith) hx0.le
      linarith
    have hμ : rhoWeight x ≤ 1 / 8 := by
      refine (min_le_right _ _).trans ?_
      change (x.val 0 : ℝ) / (1 - x.val 0) ≤ 1 / 8
      rw [div_le_iff₀ (sub_pos.mpr hx1)]
      linarith
    exact pair_bound_left hcs hμ0 hμ hq hq1 ht0 ht1
      (mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg _))
  · have hx' : 15 / 16 ≤ (x.val 0 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hx1.le)
      linarith
    have hμ : rhoWeight x = 1 := by
      refine min_eq_left ?_
      change 1 ≤ (x.val 0 : ℝ) / (1 - x.val 0)
      rw [le_div_iff₀ (sub_pos.mpr hx1)]
      linarith
    rw [hμ]
    exact pair_bound_right hcs hc0 hc1 hq hq1 ht0 ht1

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_pair_eq_rho :
    cls (symbolCycle.{u} G productFirst productSecond pair_unimodular) =
      cls (symbolCycle G rhoAlpha rhoBeta rho_unimodular) := by
  have weaken {a b : SymbolRing} (h : SymbolUnimodular a b) :
      ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
        1 / 64 ≤ pointSquare a b z.1 z.2.1 z.2.2 :=
    (eventually_pointSquare h).mono fun _ hz => le_trans (by norm_num) hz
  have hρ := normalized_unimodular rhoAlpha rhoBeta (weaken rho_unimodular)
  have hp := normalized_unimodular productFirst productSecond (weaken pair_unimodular)
  have e1 := cls_symbol_normalize.{u} G rhoAlpha rhoBeta rho_unimodular hρ
  have e2 := cls_symbol_linear.{u} G productFirst productSecond rhoAlpha rhoBeta pair_rho_bound
    hp hρ
  have e3 := cls_symbol_normalize.{u} G productFirst productSecond pair_unimodular hp
  exact e3.trans (e2.trans e1.symm)

end Bost.Asymptotic
