module

public import Bost.Lafforgue.Poincare.EquivariantBoxBound

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def compatibleWeightedResidual (α : ℝ) (g : Q) : C.CompatibleOperator where
  raw := C.weightResidualAmb α g
  op _s _p _ hz := C.weightedResidualOp hz α g
  embed _s _p _ hz x := C.weightedResidual_embed hz α g x

noncomputable def compatibleWeightedDefect (α : ℝ) (g : Q) : C.CompatibleOperator where
  raw := C.weightResidualDefectAmb α g
  op _s _p _ hz := C.weightedResidualDefect hz α g
  embed _s _p _ hz x := C.weightedResidualDefect_embed hz α g x

theorem CompatibleOperator.normAt_box_bound (T : C.CompatibleOperator) {o : ℝ × ℝ} {δ M H : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hbox : ∀ x ∈ interpBox o δ, C.interpRegion x ∧ |x.1| ≤ H)
    (hM : 0 < M) (hCorners : ∀ i j, T.normAt C (interpCorner o δ i j) ≤ M) :
    ∀ x ∈ interpBox o δ, T.normAt C x ≤ (8*Real.exp (4*H))^2*M := by
  apply interpolated_box_bound hδ (by nlinarith [Real.one_le_exp_iff.2 (show 0 ≤ 4*H by positivity)]) hM
  · intro x hx y hy z hz θ hθ hθ' hs hr A B hA hB hAx hBy
    exact T.normAt_interpolate C (hbox x hx).1 (hbox y hy).1 (hbox z hz).1 hθ hθ' hs hr (hbox x hx).2 (hbox y hy).2 (hbox z hz).2 hAx hBy hA hB
  · exact hCorners

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_interpParameter_box (o : ℝ × ℝ) (ho : C.interpRegion o) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 ≤ H ∧ ∀ x ∈ interpBox o δ, C.interpRegion x ∧ |x.1| ≤ H := by
  obtain ⟨δ,hδ,hU⟩ := exists_interpBox_subset C.isOpen_interpRegion ho
  refine ⟨δ,|o.1|+δ,hδ,by positivity,fun x hx => ⟨hU hx,?_⟩⟩
  calc
    _ = |(x.1-o.1)+o.1| := by rw [sub_add_cancel]
    _ ≤ |x.1-o.1|+|o.1| := abs_add_le _ _
    _ ≤ _ := by linarith [hx.1]

theorem CompatibleOperator.normAt_eventually_small_of_bounds {P : Type*} [TopologicalSpace P]
    (F : P → C.CompatibleOperator) {w : P} {o : ℝ × ℝ} {δ H ε A M : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hbox : ∀ x ∈ interpBox o δ, C.interpRegion x ∧ |x.1| ≤ H)
    (hA : 0 < A) (hε : (8*Real.exp (4*H))*A < ε) (hM : 0 < M)
    (hcenter : ∀ᶠ z in 𝓝 w, (F z).normAt C o ≤ A)
    (hM' : ∀ i j, ∀ᶠ z in 𝓝 w, (F z).normAt C (interpCorner o δ i j) ≤ M) :
    ∃ δ' > 0, ∀ᶠ z in 𝓝 w, ∀ x ∈ interpBox o δ', (F z).normAt C x ≤ ε := by
  let K := 8*Real.exp (4*H)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨θ,hθ,hθ1,hθb⟩ := exists_interp_small_theta hK (by positivity : 0 < K^2*M) hA hε
  refine ⟨θ*δ,by positivity,?_⟩
  filter_upwards [hcenter,hM' false false,hM' false true,hM' true false,hM' true true] with z hz h₀ h₁ h₂ h₃ x hx
  have hx' : x ∈ interpBox o δ := by
    have hb : θ*δ ≤ δ := mul_le_of_le_one_left hδ.le hθ1
    exact ⟨hx.1.trans hb,hx.2.trans hb⟩
  obtain ⟨y,hy,hs,hr⟩ := interpBox_radial o hθ hx
  have hM' : (F z).normAt C y ≤ K^2*M := (F z).normAt_box_bound C hδ hH hbox hM (fun i j => by cases i <;> cases j <;> assumption) y hy
  have ho : o ∈ interpBox o δ := by simp [interpBox,hδ.le]
  exact ((F z).normAt_interpolate C (hbox o ho).1 (hbox y hy).1 (hbox x hx').1 hθ.le hθ1 hs hr
    (hbox o ho).2 (hbox y hy).2 (hbox x hx').2 hz hM' hA (by positivity)).trans hθb.le
theorem CompatibleOperator.normAt_eventually_small {P : Type*} [TopologicalSpace P] (F : P → C.CompatibleOperator)
    {w : P} {o : ℝ × ℝ} {δ H ε A : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hbox : ∀ x ∈ interpBox o δ, C.interpRegion x ∧ |x.1| ≤ H)
    (hA : 0 < A) (hε : (8*Real.exp (4*H))*A < ε)
    (hcenter : ∀ᶠ z in 𝓝 w, (F z).normAt C o ≤ A)
    (hcorners : ∀ i j, ContinuousAt (fun z => (F z).normAt C (interpCorner o δ i j)) w) :
    ∃ δ' > 0, ∀ᶠ z in 𝓝 w, ∀ x ∈ interpBox o δ', (F z).normAt C x ≤ ε := by
  have hM : ∃ M > 0, ∀ i j, (F w).normAt C (interpCorner o δ i j) < M := by
    refine ⟨1 + |(F w).normAt C (interpCorner o δ false false)| + |(F w).normAt C (interpCorner o δ false true)| +
      |(F w).normAt C (interpCorner o δ true false)| + |(F w).normAt C (interpCorner o δ true true)|,by positivity,?_⟩
    intro i j
    cases i <;> cases j <;> linarith only [le_abs_self ((F w).normAt C (interpCorner o δ false false)),
      le_abs_self ((F w).normAt C (interpCorner o δ false true)),le_abs_self ((F w).normAt C (interpCorner o δ true false)),
      le_abs_self ((F w).normAt C (interpCorner o δ true true)),abs_nonneg ((F w).normAt C (interpCorner o δ false false)),
      abs_nonneg ((F w).normAt C (interpCorner o δ false true)),abs_nonneg ((F w).normAt C (interpCorner o δ true false)),
      abs_nonneg ((F w).normAt C (interpCorner o δ true true))]
  obtain ⟨M,hM,hMc⟩ := hM
  have hM' (i j : Bool) : ∀ᶠ z in 𝓝 w, (F z).normAt C (interpCorner o δ i j) ≤ M :=
    (hcorners i j).eventually (Iic_mem_nhds (hMc i j))
  exact CompatibleOperator.normAt_eventually_small_of_bounds C F hδ hH hbox hA hε hM hcenter hM'


theorem compatibleWeightedResidual_normAt_continuousAt (T : C.CompatibleOperator) {o : ℝ × ℝ} (ho : C.interpRegion o) (z : ℝ × Q) :
    ContinuousAt (fun z => ((C.compatibleWeightedResidual z.1 z.2).sub T).normAt C o) z := by
  let p := interpExponent o.2
  let : Fact (1 ≤ p) := ⟨(interpExponent_one_lt ho.1.1 ho.1.2).le⟩
  have hz := C.interpRegion_region ho
  have h : ∀ a : ℝ × Q, ((C.compatibleWeightedResidual a.1 a.2).sub T).normAt C o =
      ‖C.weightedResidualOp hz a.1 a.2-T.op o.1 p hz‖ := fun a => ((C.compatibleWeightedResidual a.1 a.2).sub T).normAt_eq C ho
  simp only [h]
  exact ((C.weightedResidual_continuousAt hz z).sub continuousAt_const).norm

theorem compatibleWeightedDefect_normAt_continuousAt (T : C.CompatibleOperator) {o : ℝ × ℝ} (ho : C.interpRegion o) (z : ℝ × Q) :
    ContinuousAt (fun z => ((C.compatibleWeightedDefect z.1 z.2).sub T).normAt C o) z := by
  let p := interpExponent o.2
  let : Fact (1 ≤ p) := ⟨(interpExponent_one_lt ho.1.1 ho.1.2).le⟩
  have hz := C.interpRegion_region ho
  have h : ∀ a : ℝ × Q, ((C.compatibleWeightedDefect a.1 a.2).sub T).normAt C o =
      ‖C.weightedResidualDefect hz a.1 a.2-T.op o.1 p hz‖ := fun a => ((C.compatibleWeightedDefect a.1 a.2).sub T).normAt_eq C ho
  simp only [h]
  exact ((C.weightedResidualDefect_continuousAt hz z).sub continuousAt_const).norm

end Chart

end Bost.Lafforgue
