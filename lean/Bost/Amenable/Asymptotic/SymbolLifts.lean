module

public import Bost.Amenable.Asymptotic.SymbolCompact
public import Bost.Amenable.Asymptotic.Rho
public import Bost.Amenable.Asymptotic.BottElement
public import Bost.Amenable.Asymptotic.CubeElement
public import Bost.Amenable.HigsonKasparovOddSuspensionWeights

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Amenable.HigsonKasparov.OddSuspension

def liftPoint (f : Square →ᵇ ℂ) : SymbolRing :=
  BoundedContinuousFunction.const (openCube 1) (BoundedContinuousFunction.const (openCube 1) f)

def scalarSymbol : ℂ →L[ℂ] (Square →ᵇ ℂ) :=
  ContinuousLinearMap.toSpanSingleton ℂ 1

def liftMiddle (g : openCube 1 →ᵇ ℂ) : SymbolRing :=
  BoundedContinuousFunction.const (openCube 1) (scalarSymbol.compLeftContinuousBounded (openCube 1) g)

def constantSymbol : ℂ →L[ℂ] PlaneSymbol :=
  ContinuousLinearMap.toSpanSingleton ℂ (BoundedContinuousFunction.const (openCube 1) 1)

def liftOuter (g : openCube 1 →ᵇ ℂ) : SymbolRing :=
  constantSymbol.compLeftContinuousBounded (openCube 1) g

theorem liftPoint_apply (f : Square →ᵇ ℂ) (y x : openCube 1) (p : Square) :
    liftPoint f y x p = f p := rfl

theorem liftMiddle_apply (g : openCube 1 →ᵇ ℂ) (y x : openCube 1) (p : Square) :
    liftMiddle g y x p = g x := mul_one (g x)

theorem liftOuter_apply (g : openCube 1 →ᵇ ℂ) (y x : openCube 1) (p : Square) :
    liftOuter g y x p = g y := mul_one (g y)

def squarePoint (p : Square) : ℂ := (bottCoordinate p.1 : ℂ) + (bottCoordinate p.2 : ℂ) * I

theorem continuous_squarePoint : Continuous squarePoint :=
  (Complex.continuous_ofReal.comp (continuous_bottCoordinate.comp continuous_fst)).add
    ((Complex.continuous_ofReal.comp (continuous_bottCoordinate.comp continuous_snd)).mul
      continuous_const)

def pointWeight (p : Square) : ℝ := (1 + ‖squarePoint p‖ ^ 2)⁻¹

theorem pointWeight_pos (p : Square) : 0 < pointWeight p := by
  unfold pointWeight
  positivity

theorem pointWeight_le_one (p : Square) : pointWeight p ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem continuous_pointWeight : Continuous pointWeight :=
  (continuous_const.add (continuous_squarePoint.norm.pow 2)).inv₀ fun _ =>
    ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))

theorem pointWeight_norm_sq (p : Square) :
    pointWeight p * ‖squarePoint p‖ ^ 2 = 1 - pointWeight p := by
  have h : (1 + ‖squarePoint p‖ ^ 2) ≠ 0 := by positivity
  rw [pointWeight]
  field_simp
  ring

theorem tendsto_pointWeight : Tendsto pointWeight (cocompact Square) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hK : IsCompact ({x : openCube 1 | |bottCoordinate x| ≤ ε⁻¹ + 1} ×ˢ
      {x : openCube 1 | |bottCoordinate x| ≤ ε⁻¹ + 1}) :=
    (isCompact_abs_bottCoordinate_le _).prod (isCompact_abs_bottCoordinate_le _)
  filter_upwards [hK.compl_mem_cocompact] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_pos (pointWeight_pos p)]
  have hsq : ‖squarePoint p‖ ^ 2 = bottCoordinate p.1 ^ 2 + bottCoordinate p.2 ^ 2 := by
    rw [Complex.sq_norm]
    simp [squarePoint, Complex.normSq_apply, sq]
  have hR : 0 < ε⁻¹ + 1 := by positivity
  have hbig : (ε⁻¹ + 1) ^ 2 < ‖squarePoint p‖ ^ 2 := by
    rw [hsq]
    rw [mem_compl_iff, mem_prod, not_and_or] at hp
    rcases hp with h | h
    · have h' := sq_lt_sq' (by linarith [abs_nonneg (bottCoordinate p.1)]) (not_le.mp (show ¬|bottCoordinate p.1| ≤ ε⁻¹ + 1 from h))
      rw [sq_abs] at h'
      exact lt_add_of_lt_of_nonneg h' (sq_nonneg _)
    · have h' := sq_lt_sq' (by linarith [abs_nonneg (bottCoordinate p.2)]) (not_le.mp (show ¬|bottCoordinate p.2| ≤ ε⁻¹ + 1 from h))
      rw [sq_abs] at h'
      exact lt_add_of_nonneg_of_lt (sq_nonneg _) h'
  have h1 : ε⁻¹ < 1 + ‖squarePoint p‖ ^ 2 := by
    have h2 : ε⁻¹ ≤ (ε⁻¹ + 1) ^ 2 := by
      have h3 : 0 < ε⁻¹ := inv_pos.mpr hε
      nlinarith
    linarith
  rw [pointWeight]
  exact inv_lt_of_inv_lt₀ hε h1

def pointWeightSymbol : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (pointWeight p : ℂ))
    (Complex.continuous_ofReal.comp continuous_pointWeight) 1 fun p => by
      rw [Complex.norm_real, Real.norm_of_nonneg (pointWeight_pos p).le]
      exact pointWeight_le_one p

theorem norm_weighted_point (p : Square) : ‖(pointWeight p : ℂ) * squarePoint p‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pointWeight_pos p).le]
  have h := pointWeight_norm_sq p
  have h0 := pointWeight_pos p
  have h2 : (pointWeight p * ‖squarePoint p‖) ^ 2 ≤ 1 := by
    have e : (pointWeight p * ‖squarePoint p‖) ^ 2 =
        pointWeight p * (1 - pointWeight p) := by
      rw [← h]
      ring
    rw [e]
    have h1 := pointWeight_le_one p
    exact (mul_le_of_le_one_left (by linarith) h1).trans (by linarith)
  exact (sq_le_one_iff₀ (mul_nonneg h0.le (norm_nonneg _))).mp h2

def weightedPointSymbol : Square →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (pointWeight p : ℂ) * squarePoint p)
    ((Complex.continuous_ofReal.comp continuous_pointWeight).mul continuous_squarePoint) 1
    norm_weighted_point

def rhoWeightSymbol : openCube 1 →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (rhoWeight x : ℂ))
    (Complex.continuous_ofReal.comp continuous_rhoWeight) 1 fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (rhoWeight_nonneg x)]
      exact rhoWeight_le_one x

def cosineSymbol : openCube 1 →ᵇ ℂ := cosineWeight.toBCF

def rhoAlpha : SymbolRing :=
  liftOuter cosineSymbol * (1 - 2 * liftMiddle rhoWeightSymbol * liftPoint pointWeightSymbol) -
    I • liftOuter sineWeight

def rhoBeta : SymbolRing :=
  liftOuter cosineSymbol * (2 * liftMiddle rhoWeightSymbol * liftPoint weightedPointSymbol)

theorem rhoAlpha_apply (y x : openCube 1) (p : Square) :
    rhoAlpha y x p = (cubeCosine y.val : ℂ) * (1 - 2 * (rhoWeight x : ℂ) * (pointWeight p : ℂ)) -
      I * (cubeSine y.val : ℂ) := by
  change liftOuter cosineSymbol y x p *
    (1 - 2 * liftMiddle rhoWeightSymbol y x p * liftPoint pointWeightSymbol y x p) -
      I * liftOuter sineWeight y x p = _
  rw [liftOuter_apply, liftMiddle_apply, liftOuter_apply]
  rfl

theorem rhoBeta_apply (y x : openCube 1) (p : Square) :
    rhoBeta y x p = (cubeCosine y.val : ℂ) *
      (2 * (rhoWeight x : ℂ) * ((pointWeight p : ℂ) * squarePoint p)) := by
  change liftOuter cosineSymbol y x p *
    (2 * liftMiddle rhoWeightSymbol y x p * liftPoint weightedPointSymbol y x p) = _
  rw [liftOuter_apply, liftMiddle_apply]
  rfl

theorem symbolVanishes_of_bound {a : SymbolRing} (f g : openCube 1 → ℝ) (h : Square → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hh : ∀ p, h p ∈ Icc (0 : ℝ) 1) (tf : Tendsto f (cocompact (openCube 1)) (𝓝 0))
    (tg : Tendsto g (cocompact (openCube 1)) (𝓝 0)) (th : Tendsto h (cocompact Square) (𝓝 0))
    (ha : ∀ y x p, ‖a y x p‖ ≤ K * (f y * g x * h p)) : SymbolVanishes a := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / (K + 1) := div_pos hε (by linarith)
  have hs {X : Type} [TopologicalSpace X] (u : X → ℝ) (tu : Tendsto u (cocompact X) (𝓝 0)) :
      ∃ C : Set X, IsCompact C ∧ ∀ x ∉ C, u x < ε / (K + 1) := by
    obtain ⟨C, hC, hsub⟩ := mem_cocompact.mp (tu.eventually_lt_const hδ)
    exact ⟨C, hC, fun x hx => hsub hx⟩
  obtain ⟨C1, hC1, h1⟩ := hs f tf
  obtain ⟨C2, hC2, h2⟩ := hs g tg
  obtain ⟨C3, hC3, h3⟩ := hs h th
  filter_upwards [(hC1.prod (hC2.prod hC3)).compl_mem_cocompact] with z hz
  rw [dist_zero_right]
  have hsmall : f z.1 * g z.2.1 * h z.2.2 ≤ ε / (K + 1) := by
    have a1 := hf z.1
    have a2 := hg z.2.1
    have a3 := hh z.2.2
    have hfg : f z.1 * g z.2.1 ≤ 1 := (mul_le_of_le_one_left a2.1 a1.2).trans a2.2
    rw [mem_compl_iff, mem_prod, mem_prod, not_and_or, not_and_or] at hz
    rcases hz with hz | hz | hz
    · have b := h1 _ hz
      refine le_trans ?_ b.le
      exact (mul_le_of_le_one_right (mul_nonneg a1.1 a2.1) a3.2).trans
        (mul_le_of_le_one_right a1.1 a2.2)
    · have b := h2 _ hz
      refine le_trans ?_ b.le
      exact (mul_le_of_le_one_right (mul_nonneg a1.1 a2.1) a3.2).trans
        (mul_le_of_le_one_left a2.1 a1.2)
    · have b := h3 _ hz
      refine le_trans ?_ b.le
      exact mul_le_of_le_one_left a3.1 hfg
  refine lt_of_le_of_lt ((ha _ _ _).trans (mul_le_mul_of_nonneg_left hsmall hK)) ?_
  rw [mul_div_assoc']
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

def cubeProduct (y : openCube 1) : ℝ := (y.val 0 : ℝ) * (1 - y.val 0)

theorem cubeProduct_mem (y : openCube 1) : cubeProduct y ∈ Icc (0 : ℝ) 1 := by
  have h := (y.val 0).property
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr h.2) h.2).trans (sub_le_self _ h.1)⟩

theorem tendsto_cubeProduct : Tendsto cubeProduct (cocompact (openCube 1)) (𝓝 0) := by
  have h := tendsto_cube (X := ℝ)
    ⟨fun t : unitInterval => (t : ℝ) * (1 - t),
      continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)⟩
    (by simp) (by simp)
  exact h

theorem cubeCosine_sq_eq (y : openCube 1) : cubeCosine y.val ^ 2 = 4 * cubeProduct y := by
  rw [cubeCosine_sq, cubeProduct]
  ring

theorem rhoWeight_defect_le (x : openCube 1) :
    rhoWeight x * (1 - rhoWeight x) ≤ 2 * cubeProduct x := by
  have h0 := (openCube_one_coord x).1
  have h1 := (openCube_one_coord x).2
  have hm := rhoWeight_le_one x
  have hm0 := rhoWeight_nonneg x
  have hlow : (x.val 0 : ℝ) ≤ rhoWeight x := by
    refine le_min h1.le ?_
    change (x.val 0 : ℝ) ≤ (x.val 0 : ℝ) / (1 - x.val 0)
    rw [le_div_iff₀ (sub_pos.mpr h1)]
    exact mul_le_of_le_one_right h0.le (sub_le_self _ h0.le)
  have hm' : rhoWeight x * (1 - x.val 0) ≤ x.val 0 := by
    have h' : rhoWeight x ≤ (x.val 0 : ℝ) / (1 - x.val 0) := min_le_right _ _
    rwa [le_div_iff₀ (sub_pos.mpr h1)] at h'
  have h2 : rhoWeight x * (1 - rhoWeight x) ≤ rhoWeight x * (1 - x.val 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have h3 : rhoWeight x * (1 - x.val 0) ≤ 1 - x.val 0 :=
    mul_le_of_le_one_left (sub_nonneg.mpr h1.le) hm
  unfold cubeProduct
  refine h2.trans ?_
  rcases le_total (x.val 0 : ℝ) (1 / 2) with h | h
  · refine hm'.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - (x.val 0 : ℝ) by linarith) h0.le
    linarith
  · refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h1.le)
    linarith

end Bost.Asymptotic
