module

public import Bost.Almost.DeRhamCompatibleGraphRank
public import Bost.Almost.DeRhamPolynomialContinuity

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)

theorem differentialGroupRank_eventually_small (n N : ℕ) {m : ℕ}
    (u : Fin m → testFormSubmodule (V := V)) (b : Fin m → C.testDualCore) {t₀ a₀ : ℝ} {p₀ q₀ : ℝ≥0∞}
    [Fact (1 ≤ p₀)] [Fact (1 ≤ q₀)] [p₀.HolderConjugate q₀] (hp₁ : 1 < p₀) (hp : p₀ ≠ ∞) (g₀ : Q)
    {δ L e ε : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hbox : ∀ x ∈ interpBox (t₀,p₀.toReal⁻¹) δ, allWeightRegion x ∧ |x.1| ≤ L)
    (ho : allWeightRegion (t₀,p₀.toReal⁻¹)) (he : 0 < e) (he' : 8*Real.exp (4*L)*(3*e) < ε/6)
    (hS : ‖(C.differentialGroupFirstPolynomial a₀ n N g₀).op t₀ p₀ hp-
      C.plainRank (s := t₀) (p := p₀) (fun i => C.testFormGraphEmb (u i))
        (fun i => C.testDualGraphEmb (s := t₀) (p := p₀) (q := q₀) (b i))‖ ≤ e+e)
    (hH : ‖(C.differentialGroupSecondPolynomial a₀ n N g₀).op t₀ p₀ hp-
      C.plainRankDefect (s := t₀) (p := p₀) (fun i => C.testFormGraphEmb (u i))
        (fun i => C.testDualGraphEmb (s := t₀) (p := p₀) (q := q₀) (b i))‖ ≤ e+e) :
    ∃ δ' > 0, ∀ᶠ w : ℝ × Q in 𝓝 (a₀,g₀), ∀ x ∈ interpBox (t₀,p₀.toReal⁻¹) δ',
      ((C.differentialGroupFirstPolynomial w.1 n N w.2).sub (C.ambientGraphRank u b)).toAllWeight.normAt C x ≤ ε/6 ∧
      ((C.differentialGroupSecondPolynomial w.1 n N w.2).sub
        (C.ambientGraphRankDefect u b)).toAllWeight.normAt C x ≤ ε/6 := by
  let o : ℝ × ℝ := (t₀,p₀.toReal⁻¹)
  let Sₚ (w : ℝ × Q) := C.differentialGroupFirstPolynomial w.1 n N w.2
  let Hₚ (w : ℝ × Q) := C.differentialGroupSecondPolynomial w.1 n N w.2
  let f (w : ℝ × Q) := ((Sₚ w).sub (C.ambientGraphRank u b)).toAllWeight
  let h (w : ℝ × Q) := ((Hₚ w).sub (C.ambientGraphRankDefect u b)).toAllWeight
  let w₀ := (a₀,g₀)
  have h0 := C.allWeightGraphRank_center_error (q := q₀) (hp := hp) (u := u) (b := b) (Sₚ w₀) (Hₚ w₀) hS hH
  have hfun {P₀ : (ℝ × Q) → C.AmbientFormOperator} {x : ℝ × ℝ}
      (hx : allWeightRegion x)
      (hc : letI : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1 hx.2).le⟩
        Continuous (fun w => (P₀ w).op x.1 (interpExponent x.2) (interpExponent_lt_top _))) :
      Continuous (fun w => (P₀ w).toAllWeight.normAt C x) := by
    let : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1 hx.2).le⟩
    refine hc.norm.congr fun w => ?_
    rw [(P₀ w).toAllWeight.normAt_eq C hx,AmbientFormOperator.norm_toAllWeight_op C]
  have hCf (x : ℝ × ℝ) (hx : allWeightRegion x) : Continuous (fun w => (f w).normAt C x) := by
    let : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1 hx.2).le⟩
    exact hfun hx ((C.differentialGroupFirstPolynomial_continuous (s := x.1) (p := interpExponent x.2)
      (interpExponent_lt_top _) n N).sub continuous_const)
  have hCh (x : ℝ × ℝ) (hx : allWeightRegion x) : Continuous (fun w => (h w).normAt C x) := by
    let : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1 hx.2).le⟩
    exact hfun hx ((C.differentialGroupSecondPolynomial_continuous (s := x.1) (p := interpExponent x.2)
      (interpExponent_lt_top _) n N).sub continuous_const)
  have hf0 : (f w₀).normAt C o < 3*e := by
    rw [AllWeightOperator.normAt_of_weights C hp _ hp₁]
    exact h0.1.trans_lt (by linarith)
  have hh0 : (h w₀).normAt C o < 3*e := by
    rw [AllWeightOperator.normAt_of_weights C hp _ hp₁]
    exact h0.2.trans_lt (by linarith)
  exact C.allWeightGraphRank_eventually_small u b Sₚ Hₚ hδ hL hbox
    (by positivity : 0 < 3*e) he'
    ((hCf o ho).continuousAt.eventually (Iic_mem_nhds hf0))
    ((hCh o ho).continuousAt.eventually (Iic_mem_nhds hh0))
    (fun i j => (hCf _ (hbox _ (interpCorner_mem_box _ hδ.le i j)).1).continuousAt)
    (fun i j => (hCh _ (hbox _ (interpCorner_mem_box _ hδ.le i j)).1).continuousAt)

end Bost.Lafforgue.Chart
