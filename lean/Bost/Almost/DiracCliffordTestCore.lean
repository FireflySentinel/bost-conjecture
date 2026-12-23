module

public import Bost.Almost.DiracCliffordCoreDefect
public import Bost.Almost.DiracCliffordSmoothingLimit
public import Bost.Almost.DiracCliffordCoreCutoff
public import Bost.Almost.DiracCliffordCoreRange

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "Test" => testFormSubmodule (V := V)
local instance cliffordFinalTestCoreExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordFinalTestCoreInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordFinalTestCoreComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local notation "u" => C.hilbertTestForm
local notation "v" => (fun ω : Test => u (testFormDerivative ω)+u (C.hilbertTestCodifferential ω))
local notation "D" => C.unweightedDirac hs
local notation "K" => Set.range (fun ω : Test => (u ω,v ω))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem scaledBumpSequence (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ n, 0 < r n, (∀ n, 4*r n ≤ δ) ∧
      Tendsto (fun n => (GraphCutoff.scaledBump (V := V) (r n) (hr n)).rOut) atTop (𝓝 0) := by
  let r := fun n : ℕ => min (δ/4) (1/(2*((n:ℝ)+1)))
  have hr (n : ℕ) : 0 < r n := lt_min (by positivity) (by positivity)
  refine ⟨r,hr,fun n => ?_,?_⟩
  · have h : r n ≤ δ/4 := min_le_left _ _
    linarith
  · refine squeeze_zero (fun n => show 0 ≤ 2*r n by positivity) (fun n : ℕ => show 2*r n ≤ 1/((n:ℝ)+1) from ?_) ?_
    · have h := mul_le_mul_of_nonneg_left (min_le_right (δ/4) (1/(2*((n:ℝ)+1)))) (show 0 ≤ (2:ℝ) by norm_num)
      exact h.trans_eq (by field_simp)
    · exact ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr (fun n => by rw [one_div]; rfl)

include hs in
private theorem unweightedDirac_testGraph_core_compact (x y : L2) (hxy : (x,y) ∈ (D).graph)
    (R : ℝ) (hR : 0 < R) (hx : ∀ᵐ z ∂C.vol, R < ‖z‖ → x z=0) :
    (x,y) ∈ closure (K) := by
  let hm := C.coreSmoothingWeight_smooth R
  let hmc := C.coreSmoothingWeight_compact hR
  obtain ⟨δ,hδ,hδ1,hδb⟩ := C.small_frame_density (2*R)
  have hDensity (a b : V) (ha : ‖a‖ ≤ 2*R) (hb : Dist.dist a b < δ) :
      C.volumeDensity a ≤ 2*C.volumeDensity b := (hδb a b ha hb).2
  obtain ⟨r,hr,hrδ,hrlim⟩ := scaledBumpSequence (V := V) δ hδ
  let φ := fun n : ℕ => GraphCutoff.scaledBump (V := V) (r n) (hr n)
  have hφδ (n : ℕ) : (φ n).rOut ≤ δ := by
    change 2*r n ≤ δ
    linarith [hrδ n,hr n]
  obtain ⟨A,hA,hAn⟩ := C.coreSmoothing_uniform_norm hm hmc (2*R) δ hδ hδ1 hDensity
    (C.coreSmoothingWeight_support hR)
  obtain ⟨B,hB,hBn⟩ := C.coreSmoothing_test_defect_bound hR hδ hδ1 hDensity
  let P := fun n (z : L2) => C.coreSmoothing hm hmc (φ n) z
  let ξ := fun n (z : L2) => C.coreSmoothingTest hm hmc (φ n) z
  have hK : K ⊆ (D).graph := by
    rintro z ⟨ω,rfl⟩
    exact C.testDiracGraph hs ω
  have hDense : Dense (Prod.fst '' K) := C.hilbertTestForm_dense.mono (by
    rintro z ⟨ω,rfl⟩
    exact ⟨(u ω,v ω),⟨ω,rfl⟩,rfl⟩)
  have hP (n : ℕ) (z : L2) : ∃ a : L2, (P n z,a) ∈ K :=
    ⟨v (ξ n z),⟨ξ n z,rfl⟩⟩
  have hSymm (n : ℕ) (a b : L2) : ⟪P n a,b⟫_ℂ = ⟪a,P n b⟫_ℂ :=
    C.coreSmoothing_symmetric hm hmc (φ n) a b
  have hlim : Tendsto (fun n => P n x) atTop (𝓝 x) := by
    apply C.coreSmoothing_tendsto_of_support hm hmc hrlim x
    filter_upwards [hx] with z hz hn
    have hzr : ‖z‖ ≤ R := le_of_not_gt fun h => hn (hz h)
    exact C.coreSmoothingWeight_cancel hR hzr
  have hcomm (n : ℕ) (a b : L2) (hab : (a,b) ∈ K) : ‖tot D (P n a)-P n b‖ ≤ B*‖a‖ := by
    obtain ⟨ω,he⟩ := hab
    have ha : a = u ω := (congrArg Prod.fst he).symm
    have hb : b = v ω := (congrArg Prod.snd he).symm
    rw [ha,hb]
    have hT : tot D (P n (u ω)) = v (ξ n (u ω)) :=
      tot_eq_of_graph (C.testDiracGraph hs (ξ n (u ω)))
    rw [hT]
    exact hBn (r n) (hr n) (hrδ n) ω
  have h := graph_mem_closure_of_symmetric_regularizer (C.unweightedDirac_selfAdjoint hs)
    K hK hDense hxy P hP hSymm hlim A B hA hB (fun n z => hAn (φ n) (hφδ n) z) hcomm
  change (x,y) ∈ closure (Submodule.span ℂ K : Set (L2 × L2)) at h
  rwa [C.unweightedTestGraph_span_eq hs] at h

include hs in
theorem unweightedDirac_testGraph_core (p : L2 × L2) (hp : p ∈ (D).graph) :
    p ∈ closure (K) := by
  apply C.unweightedDirac_graph_closure_of_compact hs K _ p hp
  intro x y hxy hx
  obtain ⟨R,hR,hxR⟩ := hx
  exact C.unweightedDirac_testGraph_core_compact hs x y hxy R hR hxR

end Bost.Lafforgue.Chart
