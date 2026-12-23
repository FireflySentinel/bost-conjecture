module

public import Bost.Amenable.Asymptotic.SymbolHomotopy
public import Bost.Amenable.Asymptotic.WeightBounds

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Amenable.HigsonKasparov.OddSuspension

universe u v

theorem unimodular_of_bound (a b : SymbolRing) (f g : openCube 1 → ℝ) (h : Square → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hh : ∀ p, h p ∈ Icc (0 : ℝ) 1) (tf : Tendsto f (cocompact (openCube 1)) (𝓝 0))
    (tg : Tendsto g (cocompact (openCube 1)) (𝓝 0)) (th : Tendsto h (cocompact Square) (𝓝 0))
    (ha : ∀ y x p, |pointSquare a b y x p - 1| ≤ K * (f y * g x * h p)) :
    SymbolUnimodular a b := by
  refine symbolVanishes_of_bound f g h K hK hf hg hh tf tg th fun y x p => ?_
  change ‖symbolNorm a b y x p - 1‖ ≤ _
  rw [symbolNorm_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact ha y x p

theorem norm_sq_of_parts (u v : ℝ) : ‖(u : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, sq]

theorem cube_parts (y : openCube 1) :
    cubeCosine y.val ^ 2 + cubeSine y.val ^ 2 = 1 := cubeWeights_identity y.val

theorem rhoAlpha_parts (y x : openCube 1) (p : Square) :
    rhoAlpha y x p =
      ((cubeCosine y.val * (1 - 2 * rhoWeight x * pointWeight p) : ℝ) : ℂ) -
        Complex.I * (cubeSine y.val : ℂ) := by
  rw [rhoAlpha_apply]
  push_cast
  ring

theorem rhoBeta_parts (y x : openCube 1) (p : Square) :
    rhoBeta y x p = pointPhaseSymbol p *
      ((2 * cubeCosine y.val * rhoWeight x * Real.sqrt (pointWeight p) : ℝ) : ℂ) := by
  rw [rhoBeta_apply]
  have h : (Real.sqrt (pointWeight p) : ℂ) * Real.sqrt (pointWeight p) = pointWeight p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pointWeight_pos p).le]
  change _ = (Real.sqrt (pointWeight p) : ℂ) * squarePoint p * _
  push_cast
  linear_combination (-2 * (cubeCosine y.val : ℂ) * (rhoWeight x : ℂ) * squarePoint p) * h

theorem norm_sq_pointPhase (p : Square) : ‖pointPhaseSymbol p‖ ^ 2 = 1 - pointWeight p := by
  change ‖(Real.sqrt (pointWeight p) : ℂ) * squarePoint p‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (pointWeight_pos p).le, pointWeight_norm_sq]

theorem pointSquare_rho (y x : openCube 1) (p : Square) :
    pointSquare rhoAlpha rhoBeta y x p =
      1 - 4 * cubeCosine y.val ^ 2 * (rhoWeight x * (1 - rhoWeight x)) * pointWeight p := by
  rw [pointSquare, rhoAlpha_parts, rhoBeta_parts, norm_sq_of_parts, norm_mul,
    mul_pow ‖pointPhaseSymbol p‖, norm_sq_pointPhase, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := cube_parts y
  have hq : Real.sqrt (pointWeight p) ^ 2 = pointWeight p := Real.sq_sqrt (pointWeight_pos p).le
  have e : (2 * cubeCosine y.val * rhoWeight x * Real.sqrt (pointWeight p)) ^ 2 =
      4 * cubeCosine y.val ^ 2 * rhoWeight x ^ 2 * pointWeight p := by
    rw [mul_pow, hq]
    ring
  rw [e]
  linear_combination h

theorem rho_unimodular : SymbolUnimodular rhoAlpha rhoBeta := by
  refine unimodular_of_bound rhoAlpha rhoBeta cubeProduct cubeProduct pointWeight 32 (by norm_num)
    cubeProduct_mem cubeProduct_mem (fun p => ⟨(pointWeight_pos p).le, pointWeight_le_one p⟩)
    tendsto_cubeProduct tendsto_cubeProduct tendsto_pointWeight fun y x p => ?_
  have hm : rhoWeight x ∈ Icc (0 : ℝ) 1 := ⟨rhoWeight_nonneg x, rhoWeight_le_one x⟩
  have h1 := rhoWeight_defect_le x
  have h2 := (cubeProduct_mem y).1
  have h3 := (pointWeight_pos p).le
  have h4 : 0 ≤ rhoWeight x * (1 - rhoWeight x) := mul_nonneg hm.1 (sub_nonneg.mpr hm.2)
  rw [pointSquare_rho, cubeCosine_sq_eq, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (by positivity)]
  have h5 : 4 * (4 * cubeProduct y) * (rhoWeight x * (1 - rhoWeight x)) * pointWeight p ≤
      4 * (4 * cubeProduct y) * (2 * cubeProduct x) * pointWeight p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
  linarith

theorem pointSquare_product (y x : openCube 1) (p : Square) :
    pointSquare productAlpha productBeta y x p =
      1 - (mixingRatio (cubeProduct y * cubeProduct x) p *
          (4 * cubeCosine y.val ^ 2 * (rhoWeight x * (1 - rhoWeight x))) +
        (1 - mixingRatio (cubeProduct y * cubeProduct x) p) * pointWeight p) := by
  set M := mixingRatio (cubeProduct y * cubeProduct x) p with hM
  have hb : 0 ≤ cubeProduct y * cubeProduct x :=
    mul_nonneg (cubeProduct_mem y).1 (cubeProduct_mem x).1
  have hMm := mixingRatio_mem hb p
  have hu : intervalFirst y x p =
      ((cubeCosine y.val * (1 - 2 * rhoWeight x) : ℝ) : ℂ) - Complex.I * (cubeSine y.val : ℂ) := by
    rw [intervalFirst_apply]
    push_cast
    ring
  rw [pointSquare, productAlpha_apply, productBeta_apply, ← hM, hu, norm_mul, norm_mul, mul_pow,
    mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hMm.1,
    Real.sq_sqrt (sub_nonneg.mpr hMm.2), norm_sq_of_parts, norm_sq_pointPhase]
  have h := cube_parts y
  linear_combination M * h

theorem mixing_defect_le {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    (1 - q / (q + b)) * q ≤ Real.sqrt b * Real.sqrt q ∧
      q / (q + b) * b ≤ Real.sqrt b * Real.sqrt q := by
  have h : 0 < q + b := by linarith
  have e1 : (1 - q / (q + b)) * q = q * b / (q + b) := by
    field_simp
    ring
  have e2 : q / (q + b) * b = q * b / (q + b) := by
    ring
  have h1 : q * b / (q + b) ≤ b := by
    rw [div_le_iff₀ h]
    nlinarith
  have h2 : q * b / (q + b) ≤ q := by
    rw [div_le_iff₀ h]
    nlinarith
  have h3 : q * b / (q + b) ≤ Real.sqrt b * Real.sqrt q := by
    have h0 : 0 ≤ q * b / (q + b) := div_nonneg (mul_nonneg hq.le hb.le) h.le
    rw [← Real.sqrt_mul hb.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul h1 h2 h0 hb.le
  exact ⟨e1 ▸ h3, e2 ▸ h3⟩

theorem product_unimodular : SymbolUnimodular productAlpha productBeta := by
  have hs (u : openCube 1) : Real.sqrt (cubeProduct u) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (cubeProduct_mem u).2⟩
  have ht : Tendsto (fun u => Real.sqrt (cubeProduct u)) (cocompact (openCube 1)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_cubeProduct
    rwa [Real.sqrt_zero] at h
  have hq : Tendsto (fun p => Real.sqrt (pointWeight p)) (cocompact Square) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_pointWeight
    rwa [Real.sqrt_zero] at h
  refine unimodular_of_bound productAlpha productBeta (fun u => Real.sqrt (cubeProduct u))
    (fun u => Real.sqrt (cubeProduct u)) (fun p => Real.sqrt (pointWeight p)) 33 (by norm_num)
    hs hs (fun p => ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (pointWeight_le_one p)⟩) ht ht hq
    fun y x p => ?_
  have hb : 0 < cubeProduct y * cubeProduct x := mul_pos (cubeProduct_pos y) (cubeProduct_pos x)
  have hMm := mixingRatio_mem hb.le p
  have hmix := mixing_defect_le hb (pointWeight_pos p)
  have hm : rhoWeight x ∈ Icc (0 : ℝ) 1 := ⟨rhoWeight_nonneg x, rhoWeight_le_one x⟩
  have h4 : 0 ≤ rhoWeight x * (1 - rhoWeight x) := mul_nonneg hm.1 (sub_nonneg.mpr hm.2)
  have h5 : 4 * cubeCosine y.val ^ 2 * (rhoWeight x * (1 - rhoWeight x)) ≤
      32 * (cubeProduct y * cubeProduct x) := by
    rw [cubeCosine_sq_eq]
    have h6 := mul_le_mul_of_nonneg_left (rhoWeight_defect_le x)
      (show 0 ≤ 4 * (4 * cubeProduct y) by
        have := (cubeProduct_mem y).1
        positivity)
    linarith
  rw [pointSquare_product, sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (add_nonneg (mul_nonneg hMm.1 (by positivity))
      (mul_nonneg (sub_nonneg.mpr hMm.2) (pointWeight_pos p).le)),
    ← Real.sqrt_mul (cubeProduct_mem y).1]
  have h7 : mixingRatio (cubeProduct y * cubeProduct x) p *
      (4 * cubeCosine y.val ^ 2 * (rhoWeight x * (1 - rhoWeight x))) ≤
      32 * (Real.sqrt (cubeProduct y * cubeProduct x) * Real.sqrt (pointWeight p)) := by
    refine (mul_le_mul_of_nonneg_left h5 hMm.1).trans ?_
    have h8 : mixingRatio (cubeProduct y * cubeProduct x) p * (cubeProduct y * cubeProduct x) ≤
        Real.sqrt (cubeProduct y * cubeProduct x) * Real.sqrt (pointWeight p) := hmix.2
    linarith
  have h9 : (1 - mixingRatio (cubeProduct y * cubeProduct x) p) * pointWeight p ≤
      Real.sqrt (cubeProduct y * cubeProduct x) * Real.sqrt (pointWeight p) := hmix.1
  linarith

end Bost.Asymptotic
