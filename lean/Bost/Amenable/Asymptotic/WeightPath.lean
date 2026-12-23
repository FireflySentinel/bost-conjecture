module

public import Bost.Amenable.Asymptotic.WeightHomotopy

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Amenable.HigsonKasparov.OddSuspension

universe u v

def middleBeta : SymbolRing := liftPoint pointPhaseSymbol

theorem eventually_pointSquare {a b : SymbolRing} (h : SymbolUnimodular a b) :
    ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
      1 / 2 ≤ pointSquare a b z.1 z.2.1 z.2.2 :=
  (((symbolUnimodular_iff a b).mp h).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).mono
    fun _ hz => hz.le

theorem linear_apply (u w : SymbolRing) (s : ℝ) (y x : openCube 1) (p : Square) :
    (((1 - s : ℝ) : ℂ) • u + ((s : ℝ) : ℂ) • w : SymbolRing) y x p =
      ((1 - s : ℝ) : ℂ) * u y x p + (s : ℂ) * w y x p := rfl

theorem product_middle_bound :
    ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)), ∀ s : I,
      1 / 64 ≤ pointSquare
        (((1 - s.val : ℝ) : ℂ) • productAlpha + ((s.val : ℝ) : ℂ) • productAlpha)
        (((1 - s.val : ℝ) : ℂ) • productBeta + ((s.val : ℝ) : ℂ) • middleBeta)
        z.1 z.2.1 z.2.2 := by
  refine (eventually_pointSquare product_unimodular).mono fun z hz s => ?_
  refine le_trans (by norm_num) (hz.trans ?_)
  obtain ⟨y, x, p⟩ := z
  change _ ≤ pointSquare _ _ y x p
  have hb : 0 ≤ cubeProduct y * cubeProduct x :=
    mul_nonneg (cubeProduct_mem y).1 (cubeProduct_mem x).1
  have hM := mixingRatio_mem hb p
  set n := Real.sqrt (1 - mixingRatio (cubeProduct y * cubeProduct x) p) with hn
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hn1 : n ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ hM.1)
  have e1 : (((1 - s.val : ℝ) : ℂ) • productAlpha + ((s.val : ℝ) : ℂ) • productAlpha :
      SymbolRing) y x p = productAlpha y x p := by
    rw [linear_apply]
    push_cast
    ring
  have e2 : (((1 - s.val : ℝ) : ℂ) • productBeta + ((s.val : ℝ) : ℂ) • middleBeta :
      SymbolRing) y x p = (((1 - s.val) * n + s.val : ℝ) : ℂ) * pointPhaseSymbol p := by
    rw [linear_apply, productBeta_apply, ← hn]
    change _ + _ * pointPhaseSymbol p = _
    push_cast
    ring
  have e3 : productBeta y x p = (n : ℂ) * pointPhaseSymbol p := productBeta_apply y x p
  have hs0 := s.property.1
  have hle : n ≤ (1 - s.val) * n + s.val := by
    have := mul_le_mul_of_nonneg_left hn1 hs0
    linarith
  rw [pointSquare, pointSquare, e1, e2, e3, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hn0, Real.norm_of_nonneg (hn0.trans hle)]
  have h := pow_le_pow_left₀ (mul_nonneg hn0 (norm_nonneg (pointPhaseSymbol p)))
    (mul_le_mul_of_nonneg_right hle (norm_nonneg (pointPhaseSymbol p))) 2
  linarith

theorem pointSquare_middle (s : ℝ) (y x : openCube 1) (p : Square) :
    pointSquare (((1 - s : ℝ) : ℂ) • productAlpha + ((s : ℝ) : ℂ) • rhoAlpha)
      (((1 - s : ℝ) : ℂ) • middleBeta + ((s : ℝ) : ℂ) • rhoBeta) y x p =
      cubeCosine y.val ^ 2 *
        ((1 - s) * Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) *
          (1 - 2 * rhoWeight x) + s * (1 - 2 * rhoWeight x * pointWeight p)) ^ 2 +
      cubeSine y.val ^ 2 *
        ((1 - s) * Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) + s) ^ 2 +
      (1 - pointWeight p) * ((1 - s) + s * (2 * cubeCosine y.val * rhoWeight x *
        Real.sqrt (pointWeight p))) ^ 2 := by
  set m := Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) with hm
  have e1 : (((1 - s : ℝ) : ℂ) • productAlpha + ((s : ℝ) : ℂ) • rhoAlpha : SymbolRing) y x p =
      ((cubeCosine y.val * ((1 - s) * m * (1 - 2 * rhoWeight x) +
        s * (1 - 2 * rhoWeight x * pointWeight p)) : ℝ) : ℂ) -
        Complex.I * ((cubeSine y.val * ((1 - s) * m + s) : ℝ) : ℂ) := by
    rw [linear_apply, productAlpha_apply, ← hm, intervalFirst_apply, rhoAlpha_apply]
    push_cast
    ring
  have e2 : (((1 - s : ℝ) : ℂ) • middleBeta + ((s : ℝ) : ℂ) • rhoBeta : SymbolRing) y x p =
      (((1 - s) + s * (2 * cubeCosine y.val * rhoWeight x * Real.sqrt (pointWeight p)) : ℝ) :
        ℂ) * pointPhaseSymbol p := by
    rw [linear_apply, rhoBeta_parts]
    change _ * pointPhaseSymbol p + _ = _
    push_cast
    ring
  rw [pointSquare, e1, e2, norm_sq_of_parts, norm_mul, mul_pow _ ‖pointPhaseSymbol p‖,
    norm_sq_pointPhase,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem eventually_cube_small :
    ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
      cubeProduct z.1 < 1 / 1024 ∨ cubeProduct z.2.1 < 1 / 1024 ∨
        pointWeight z.2.2 < 1 / 8 := by
  obtain ⟨K1, hK1, s1⟩ := mem_cocompact.mp
    (tendsto_cubeProduct.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 1024))
  obtain ⟨K3, hK3, s3⟩ := mem_cocompact.mp
    (tendsto_pointWeight.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [(hK1.prod (hK1.prod hK3)).compl_mem_cocompact] with z hz
  rw [mem_compl_iff, mem_prod, mem_prod, not_and_or, not_and_or] at hz
  rcases hz with h | h | h
  · exact Or.inl (s1 h)
  · exact Or.inr (Or.inl (s1 h))
  · exact Or.inr (Or.inr (s3 h))

theorem middle_rho_bound :
    ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)), ∀ s : I,
      1 / 64 ≤ pointSquare
        (((1 - s.val : ℝ) : ℂ) • productAlpha + ((s.val : ℝ) : ℂ) • rhoAlpha)
        (((1 - s.val : ℝ) : ℂ) • middleBeta + ((s.val : ℝ) : ℂ) • rhoBeta)
        z.1 z.2.1 z.2.2 := by
  refine eventually_cube_small.mono fun z hz s => ?_
  obtain ⟨y, x, p⟩ := z
  change cubeProduct y < 1 / 1024 ∨ cubeProduct x < 1 / 1024 ∨ pointWeight p < 1 / 8 at hz
  change _ ≤ pointSquare _ _ y x p
  rw [pointSquare_middle]
  have hcs := cube_parts y
  have hc0 : 0 ≤ cubeCosine y.val := cubeCosine_nonneg y.val
  have hc1 : cubeCosine y.val ≤ 1 := by
    have h := norm_cubeCosine_le y.val
    rwa [Real.norm_of_nonneg hc0] at h
  have hμ0 := rhoWeight_nonneg x
  have hμ1 := rhoWeight_le_one x
  have hq0 := (pointWeight_pos p).le
  have hq1 := pointWeight_le_one p
  have hb : 0 ≤ cubeProduct y * cubeProduct x :=
    mul_nonneg (cubeProduct_mem y).1 (cubeProduct_mem x).1
  have hM := mixingRatio_mem hb p
  have hm0 : 0 ≤ Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) := Real.sqrt_nonneg _
  have hm1 : Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) ≤ 1 :=
    Real.sqrt_le_one.mpr hM.2
  have ht0 := s.property.1
  have ht1 := s.property.2
  rcases lt_or_ge (pointWeight p) (1 / 8) with hq | hq
  · exact weight_bound_far hcs hμ0 hμ1 hq0 hq.le hm0 hm1 ht0 ht1 hc0
  have hsmall : cubeProduct y < 1 / 1024 ∨ cubeProduct x < 1 / 1024 := by
    rcases hz with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_lt.mpr hq)
  have hbs : cubeProduct y * cubeProduct x ≤ 1 / 1024 := by
    rcases hsmall with h | h
    · exact (mul_le_of_le_one_right (cubeProduct_mem y).1 (cubeProduct_mem x).2).trans h.le
    · exact (mul_le_of_le_one_left (cubeProduct_mem x).1 (cubeProduct_mem y).2).trans h.le
  have hm : 3 / 4 ≤ Real.sqrt (mixingRatio (cubeProduct y * cubeProduct x) p) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold mixingRatio
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg (pointWeight_pos p) hb)]
    linarith
  rcases hsmall with h | h
  · have hc : cubeCosine y.val ^ 2 ≤ 1 / 8 := by
      rw [cubeCosine_sq_eq]
      linarith
    exact weight_bound_outer hcs hc hq1 hm ht0 ht1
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
    exact weight_bound_left hcs hμ0 hμ hq1 hm ht0 ht1
  · have hx' : 15 / 16 ≤ (x.val 0 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hx1.le)
      linarith
    have hμ : rhoWeight x = 1 := by
      refine min_eq_left ?_
      change 1 ≤ (x.val 0 : ℝ) / (1 - x.val 0)
      rw [le_div_iff₀ (sub_pos.mpr hx1)]
      linarith
    rw [hμ]
    exact weight_bound_right hcs hc0 hc1 hq hq1 hm hm1 ht0 ht1

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_rho_eq_product :
    cls (symbolCycle.{u} G rhoAlpha rhoBeta rho_unimodular) =
      cls (symbolCycle G productAlpha productBeta product_unimodular) := by
  have weaken {a b : SymbolRing} (h : SymbolUnimodular a b) :
      ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
        1 / 64 ≤ pointSquare a b z.1 z.2.1 z.2.2 :=
    (eventually_pointSquare h).mono fun _ hz => le_trans (by norm_num) hz
  have hρ := normalized_unimodular rhoAlpha rhoBeta (weaken rho_unimodular)
  have hp := normalized_unimodular productAlpha productBeta (weaken product_unimodular)
  have hm : ∀ᶠ z in cocompact (openCube 1 × (openCube 1 × Square)),
      1 / 64 ≤ pointSquare productAlpha middleBeta z.1 z.2.1 z.2.2 := by
    refine middle_rho_bound.mono fun z hz => ?_
    have h := hz 0
    have e (u w : SymbolRing) : (((1 - (0 : ℝ) : ℝ) : ℂ) • u + (((0 : ℝ)) : ℂ) • w :
        SymbolRing) z.1 z.2.1 z.2.2 = u z.1 z.2.1 z.2.2 := by
      rw [linear_apply]
      push_cast
      ring
    change 1 / 64 ≤ ‖(((1 - (0 : ℝ) : ℝ) : ℂ) • productAlpha + (((0 : ℝ)) : ℂ) • rhoAlpha :
        SymbolRing) z.1 z.2.1 z.2.2‖ ^ 2 +
      ‖(((1 - (0 : ℝ) : ℝ) : ℂ) • middleBeta + (((0 : ℝ)) : ℂ) • rhoBeta :
        SymbolRing) z.1 z.2.1 z.2.2‖ ^ 2 at h
    rwa [e, e] at h
  have hmu := normalized_unimodular productAlpha middleBeta hm
  have e1 := cls_symbol_normalize.{u} G rhoAlpha rhoBeta rho_unimodular hρ
  have e2 := cls_symbol_linear.{u} G productAlpha middleBeta rhoAlpha rhoBeta middle_rho_bound
    hmu hρ
  have e3 := cls_symbol_linear.{u} G productAlpha productBeta productAlpha middleBeta
    product_middle_bound hp hmu
  have e4 := cls_symbol_normalize.{u} G productAlpha productBeta product_unimodular hp
  exact e1.trans (e2.symm.trans (e3.symm.trans e4.symm))

end Bost.Asymptotic
