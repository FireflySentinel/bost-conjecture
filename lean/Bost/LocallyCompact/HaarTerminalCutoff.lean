module

public import Bost.LocallyCompact.HaarPositionDistance
public import Bost.LocallyCompact.CosetGraphMetric

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter WithLp Bost.Analytic
open scoped Classical Matrix.Norms.Operator

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

def restrictUnitized {E : Set G} (hE : MeasurableSet E) (a : B) : B := by
  classical
  exact toLp 1 ⟨if (1:G) ∈ E then (ofLp a).fst else 0, restrictSupport hE (ofLp a).snd⟩

@[simp] theorem scalarQuotient_restrictUnitized {E : Set G} (hE : MeasurableSet E) (a : B) :
    scalarQuotient 𝕜 (restrictUnitized hE a) =
      if (1:G) ∈ E then scalarQuotient 𝕜 a else 0 := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
@[simp] theorem snd_restrictUnitized {E : Set G} (hE : MeasurableSet E) (a : B) :
    (ofLp (restrictUnitized hE a)).snd = restrictSupport hE (ofLp a).snd := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem restrictUnitized_supported {E : Set G} (hE : MeasurableSet E) (a : B) :
    Supported E (ofLp (restrictUnitized hE a)).snd := by
  rw [snd_restrictUnitized]
  filter_upwards [coe_restrictSupport hE (ofLp a).snd] with g he hg
  rw [he, indicator_of_notMem hg]

theorem norm_sub_restrictUnitized {E : Set G} (hE : MeasurableSet E) (a : B) :
    ‖a-restrictUnitized hE a‖ =
      (if (1:G) ∈ E then 0 else ‖scalarQuotient 𝕜 a‖) + ∫ g in Eᶜ, ‖(ofLp a).snd g‖ ∂μ := by
  classical
  rw [unitization_norm_def]
  change ‖scalarQuotient 𝕜 (a-restrictUnitized hE a)‖ +
    ‖(ofLp a).snd-(ofLp (restrictUnitized hE a)).snd‖ = _
  rw [map_sub, scalarQuotient_restrictUnitized, snd_restrictUnitized, norm_eq]
  have he : (fun g => ‖((ofLp a).snd-restrictSupport hE (ofLp a).snd : HaarCrossedProduct α μ) g‖)
      =ᵐ[μ] Eᶜ.indicator (fun g => ‖(ofLp a).snd g‖) := by
    filter_upwards [Lp.coeFn_sub (show Lp A 1 μ from (ofLp a).snd)
      (show Lp A 1 μ from restrictSupport hE (ofLp a).snd), coe_restrictSupport hE (ofLp a).snd]
      with g hg hcut
    rw [show ((ofLp a).snd-restrictSupport hE (ofLp a).snd : HaarCrossedProduct α μ) g =
      (ofLp a).snd g - (restrictSupport hE (ofLp a).snd) g from hg,hcut]
    by_cases hg : g ∈ E <;> simp [hg]
  rw [integral_congr_ae he, integral_indicator hE.compl]
  by_cases h : (1:G) ∈ E <;> simp [h]

def terminalCutSet (score : ι → ℝ) (z : ι → ProbabilityPosition X) (ε : ℝ) (i j : ι) : Set G :=
  {g | 0.70 < score i ∧ 0.70 < score j ∧ ProbabilityPosition.squaredDistance (z i) (g • z j) ≤ ε^2}

omit [IsTopologicalGroup G] [SecondCountableTopology G] [Fintype ι] [DecidableEq ι] in
theorem measurableSet_terminalCutSet (score : ι → ℝ) (z : ι → ProbabilityPosition X) (ε : ℝ)
    (i j : ι) : MeasurableSet (terminalCutSet (G := G) score z ε i j) := by
  by_cases hi : 0.70 < score i
  · by_cases hj : 0.70 < score j
    · simpa [terminalCutSet,hi,hj] using (isClosed_le
        (ProbabilityPosition.continuous_squaredDistance_smul (G := G) (z i) (z j))
        (continuous_const (y := ε^2))).measurableSet
    · simp [terminalCutSet,hj]
  · simp [terminalCutSet,hi]

def terminalCut (score : ι → ℝ) (z : ι → ProbabilityPosition X) (ε : ℝ)
    (M : Matrix ι ι B) : Matrix ι ι B :=
  fun i j => restrictUnitized (measurableSet_terminalCutSet score z ε i j) (M i j)

omit [Fintype ι] [DecidableEq ι] in
theorem propagates_terminalCut (score : ι → ℝ) (z : ι → ProbabilityPosition X) {ε : ℝ}
    (hε : 0 ≤ ε) (m : ℕ) (hz : ∀ i, (Function.support (z i)).ncard ≤ m)
    (M : Matrix ι ι B) :
    Propagates z (Real.sqrt (2*m : ℝ)*ε) (terminalCut score z ε M) := by
  classical
  intro i j
  let E := terminalCutSet (G := G) score z ε i j
  have hE : MeasurableSet E := measurableSet_terminalCutSet score z ε i j
  change EntryPropagation (z i) (z j) _ (restrictUnitized hE (M i j))
  have hprop (g : G) (hg : g ∈ E) :
      dist (z i) (g • z j) ≤ Real.sqrt (2*m : ℝ)*ε :=
    ProbabilityPosition.dist_le_of_euclidean (z i) (g • z j) m (hz i)
      (by simpa only [ProbabilityPosition.ncard_support_smul] using hz j) hε hg.2.2
  constructor
  · rw [scalarQuotient_restrictUnitized]
    by_cases h : (1:G) ∈ E
    · exact Or.inr (by simpa only [one_smul] using hprop 1 h)
    · exact Or.inl (ite_eq_right h)
  · exact (restrictUnitized_supported hE (M i j)).mono fun g he hn => he (fun hg => hn (hprop g hg))

theorem norm_sub_terminalCut_le (score : ι → ℝ) (z : ι → ProbabilityPosition X) (ε : ℝ)
    (M : Matrix ι ι B) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ∑ j, ((if (1:G) ∈ terminalCutSet score z ε i j then 0
      else ‖scalarQuotient 𝕜 (M i j)‖) +
      ∫ g in (terminalCutSet score z ε i j)ᶜ, ‖(ofLp (M i j)).snd g‖ ∂μ) ≤ δ) :
    ‖M-terminalCut score z ε M‖ ≤ δ := by
  apply Ell1.matrix_norm_le hδ
  intro i
  simpa only [Matrix.sub_apply, terminalCut, norm_sub_restrictUnitized] using h i

theorem propagates_correctedTerminalIndex (score : ι → ℝ) (z : ι → ProbabilityPosition X)
    {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) (hz : ∀ i, (Function.support (z i)).ncard ≤ m)
    {e f : Matrix ι ι B} (he : Propagates z 0 e) (hf : Propagates z 0 f)
    (R S : Matrix ι ι B) (b : ℕ) :
    Propagates z ((↑(2*b+1 : ℕ):ℝ)*(2*Real.sqrt (2*m : ℝ)*ε))
      (finiteCorrection (relativeIndex e f (terminalCut score z ε R) (terminalCut score z ε S)) b) := by
  have hn : 0 ≤ Real.sqrt (2*m : ℝ)*ε := mul_nonneg (Real.sqrt_nonneg _) hε
  have h := Propagates.relativeIndex hn he hf
    (propagates_terminalCut score z hε m hz R) (propagates_terminalCut score z hε m hz S)
  convert h.finiteCorrection (add_nonneg hn hn) b using 1
  ring

end Bost.LocallyCompact.HaarCrossedProduct

namespace Bost.Analytic.CosetGraph

def terminalMetricPosition {Q : Type*} [TopologicalSpace Q] [Group Q] [IsTopologicalGroup Q]
    (U : OpenSubgroup Q) (C : Set Q) (hgen : Subgroup.closure C = ⊤)
    {r : ℝ} (hr : 0 < r) (P : Vertex U →₀ ℝ) (hn : ∀ x, 0 ≤ P x)
    (hP : P.sum (fun _ p => p) = 1) (hU : IsCompact (U : Set Q)) (hC : IsCompact C)
    (hy : ∃ y, letI := graphMetric U C hgen; 0.69 ≤ LocallyCompact.centreScore r P y) :
    LocallyCompact.ProbabilityPosition (Vertex U) :=
  terminalPosition U C hgen hr P hn hP hU hC hy

end Bost.Analytic.CosetGraph
