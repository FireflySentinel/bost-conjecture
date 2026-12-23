module

public import Bost.Amenable.Asymptotic.ProductModel
public import Bost.Amenable.Asymptotic.WeightPath
public import Bost.Amenable.Asymptotic.EvenKK
public import Bost.KK.Bott11.GeneratorIso
public import Bost.KK.SuspensionCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11 Amenable.HigsonKasparov.OddSuspension

universe u v

def intervalPoint (w : Square) : ℂ :=
  (cubeCosine w.1.val : ℂ) * (1 - 2 * (rhoWeight w.2 : ℂ)) - Complex.I * (cubeSine w.1.val : ℂ)

theorem norm_sq_intervalPoint (w : Square) :
    ‖intervalPoint w‖ ^ 2 =
      1 - 4 * cubeCosine w.1.val ^ 2 * (rhoWeight w.2 * (1 - rhoWeight w.2)) := by
  have e : intervalPoint w =
      ((cubeCosine w.1.val * (1 - 2 * rhoWeight w.2) : ℝ) : ℂ) -
        Complex.I * (cubeSine w.1.val : ℂ) := by
    unfold intervalPoint
    push_cast
    ring
  rw [e, norm_sq_of_parts]
  linear_combination cube_parts w.1

theorem intervalPoint_defect_nonneg (w : Square) :
    0 ≤ 4 * cubeCosine w.1.val ^ 2 * (rhoWeight w.2 * (1 - rhoWeight w.2)) := by
  have h0 := rhoWeight_nonneg w.2
  have h1 := sub_nonneg.mpr (rhoWeight_le_one w.2)
  positivity

def intervalGenerator : Symbol where
  toFun := intervalPoint
  continuous := by
    have hc : Continuous fun w : Square => (cubeCosine w.1.val : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_cubeCosine.comp (continuous_subtype_val.comp continuous_fst))
    have hs : Continuous fun w : Square => (cubeSine w.1.val : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_cubeSine.comp (continuous_subtype_val.comp continuous_fst))
    have hm : Continuous fun w : Square => (rhoWeight w.2 : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_rhoWeight.comp continuous_snd)
    exact (hc.mul (continuous_const.sub (continuous_const.mul hm))).sub
      (continuous_const.mul hs)
  norm_le w := by
    have h := norm_sq_intervalPoint w
    have h' := intervalPoint_defect_nonneg w
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)

theorem intervalGenerator_unimodular : Unimodular intervalGenerator := by
  unfold Unimodular
  change Tendsto (fun w : Square => 1 - ‖intervalPoint w‖ ^ 2) (cocompact Square) (𝓝 0)
  have e (w : Square) : 1 - ‖intervalPoint w‖ ^ 2 =
      4 * cubeCosine w.1.val ^ 2 * (rhoWeight w.2 * (1 - rhoWeight w.2)) := by
    rw [norm_sq_intervalPoint, sub_sub_cancel]
  simp only [e]
  have hb (w : Square) : 4 * cubeCosine w.1.val ^ 2 * (rhoWeight w.2 * (1 - rhoWeight w.2)) ≤
      32 * (cubeProduct w.1 * cubeProduct w.2) := by
    rw [cubeCosine_sq_eq]
    have h := mul_le_mul_of_nonneg_left (rhoWeight_defect_le w.2)
      (show 0 ≤ 4 * (4 * cubeProduct w.1) by
        have := (cubeProduct_mem w.1).1
        positivity)
    linarith
  rw [← Filter.coprod_cocompact]
  refine Tendsto.sup ?_ ?_
  · have t : Tendsto (fun w : Square => cubeProduct w.1)
        (comap Prod.fst (cocompact (openCube 1))) (𝓝 0) := tendsto_cubeProduct.comp tendsto_comap
    have h := t.const_mul 32
    rw [mul_zero] at h
    refine squeeze_zero intervalPoint_defect_nonneg (fun w => (hb w).trans ?_) h
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_of_le_one_right (cubeProduct_mem w.1).1 (cubeProduct_mem w.2).2
  · have t : Tendsto (fun w : Square => cubeProduct w.2)
        (comap Prod.snd (cocompact (openCube 1))) (𝓝 0) := tendsto_cubeProduct.comp tendsto_comap
    have h := t.const_mul 32
    rw [mul_zero] at h
    refine squeeze_zero intervalPoint_defect_nonneg (fun w => (hb w).trans ?_) h
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_of_le_one_left (cubeProduct_mem w.2).1 (cubeProduct_mem w.1).2

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance productCycles1 : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

def planeValue (a : (cplxUnit.{u} G).susp.susp.alg.carrier) (w : Square) : ℂ :=
  squareValue G a w

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem intervalFredholm : ScalarFredholm (unitModule.{u} G) (symbolOp G intervalGenerator) :=
  symbolFredholm G _ intervalGenerator_unimodular

def firstCycle : (cplxUnit.{u} G).Cycle (plane2.{u} G) :=
  (scalarCycle (unitModule G) (symbolOp G intervalGenerator) (intervalFredholm G)).pairCycle

def secondPair : (cplxUnit.{u} G).Cycle (plane2.{u} G) :=
  (scalarCycle (unitModule G) (bottProjectionOp G) (bottProjectionFredholm G)).pairCycle

def secondCycle : (plane2.{u} G).Cycle (plane2.{u} G).susp.susp :=
  Suspension.suspCycle (plane2.{u} G).susp.admissible.2.1 1
    (Suspension.suspCycle (plane2.{u} G).admissible.2.1 1 (secondPair G))

theorem first_operator_value (η : (doubleModule.{u} G).module.hilbert.V) (q : Square) :
    firstValue G ((firstCycle.{u} G).operator.val η) 0 q =
        star (intervalPoint q) * firstValue G η 1 q ∧
      firstValue G ((firstCycle.{u} G).operator.val η) 1 q =
        intervalPoint q * firstValue G η 0 q := by
  refine ⟨?_, rfl⟩
  have h : star (symbolOp.{u} G intervalGenerator) = symbolOp G intervalGenerator.conjugate :=
    symbolOp_star G _
  change squareValue G ((star (symbolOp.{u} G intervalGenerator)).val η.2) q = _
  rw [h]
  rfl

theorem second_operator_value (ζ : (factorModule.{u} G).module.hilbert.V) (w p : Square) :
    factorValue G ((secondCycle.{u} G).operator.val ζ) w 0 p =
        star (pointPhaseSymbol p) * factorValue G ζ w 1 p ∧
      factorValue G ((secondCycle.{u} G).operator.val ζ) w 1 p =
        pointPhaseSymbol p * factorValue G ζ w 0 p := by
  have h (b : PlaneB.{u} G) :
      squareValue G ((bottProjectionOp.{u} G).val b) p = pointPhaseSymbol p * squareValue G b p := by
    rw [squareValue_bottProjectionOp]
    have e : ((Real.sqrt (1 + ‖squareCoordinate p‖ ^ 2) : ℂ))⁻¹ * squareCoordinate p =
        pointPhaseSymbol p := by
      change _ = (Real.sqrt (pointWeight p) : ℂ) * squarePoint p
      rw [pointWeight, Real.sqrt_inv, Complex.ofReal_inv]
      rfl
    rw [e]
  have hs (b c : PlaneB.{u} G) (hbc : (star (bottProjectionOp.{u} G)).val b = c) :
      squareValue G c p = star (pointPhaseSymbol p) * squareValue G b p := by
    have hop : star (bottProjectionOp.{u} G) =
        symbolOp G (wSymbol squarePlane).conjugate := symbolOp_star G _
    rw [hop] at hbc
    rw [← hbc]
    change star ((wSymbol squarePlane).toFun p) * squareValue G b p = _
    have h1 : (wSymbol squarePlane).toFun p = pointPhaseSymbol p := by
      let one : PlaneB.{u} G := ofSquare G
        ⟨⟨fun q => (Real.sqrt (cubeProduct q.1) * Real.sqrt (cubeProduct q.2) : ℝ),
          Complex.continuous_ofReal.comp
            (((Real.continuous_sqrt.comp (continuous_cubeProduct.comp continuous_fst))).mul
              (Real.continuous_sqrt.comp (continuous_cubeProduct.comp continuous_snd)))⟩,
          by
            have hu : Tendsto (fun u => Real.sqrt (cubeProduct u)) (cocompact (openCube 1))
                (𝓝 0) := by
              have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_cubeProduct
              rwa [Real.sqrt_zero] at h
            have hle (u : openCube 1) : Real.sqrt (cubeProduct u) ≤ 1 :=
              Real.sqrt_le_one.mpr (cubeProduct_mem u).2
            have ht : Tendsto (fun q : Square =>
                Real.sqrt (cubeProduct q.1) * Real.sqrt (cubeProduct q.2))
                (cocompact Square) (𝓝 0) := by
              rw [← Filter.coprod_cocompact]
              refine Tendsto.sup ?_ ?_
              · exact squeeze_zero (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                  (fun q => mul_le_of_le_one_right (Real.sqrt_nonneg _) (hle q.2))
                  (hu.comp tendsto_comap)
              · exact squeeze_zero (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                  (fun q => mul_le_of_le_one_left (Real.sqrt_nonneg _) (hle q.1))
                  (hu.comp tendsto_comap)
            have h := (Complex.continuous_ofReal.tendsto _).comp ht
            rwa [Complex.ofReal_zero] at h⟩
      have hne : squareValue G one p ≠ 0 := by
        change ((Real.sqrt (cubeProduct p.1) * Real.sqrt (cubeProduct p.2) : ℝ) : ℂ) ≠ 0
        exact Complex.ofReal_ne_zero.mpr
          (mul_pos (Real.sqrt_pos.mpr (cubeProduct_pos p.1))
            (Real.sqrt_pos.mpr (cubeProduct_pos p.2))).ne'
      have h2 := h one
      exact mul_right_cancel₀ hne h2
    rw [h1]
  exact ⟨hs _ _ rfl, h _⟩

end Bost.Asymptotic
