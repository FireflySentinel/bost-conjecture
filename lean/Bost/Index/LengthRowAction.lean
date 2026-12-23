module

public import Bost.Index.RowReadout

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open ContinuousLinearMap (lsmul)
open scoped ENNReal NNReal Matrix.Norms.Operator Classical Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Bost.Bounds Bost.Analytic Timeline

section TermRows

variable {G X D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X]
  [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] [MeasurableSingletonClass X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def Admissible.termRows {o : X} {Λ : (m : ℕ) → VectorMeasure (WordLayerDomain G m) D}
    {k : (m : ℕ) → WordMark m → RowIndex o × WordLayerDomain G m → ℝ} {N : ℝ≥0}
    (AR : Admissible o Λ k N) (m : ℕ) : BoundedRows (RowIndex o) D N where
  rows := termRow o Λ k m
  mass y := (AR.variation_termRow_le m y).trans (by
    have h := (AR.summable y).le_tsum m (fun i _ => termMass_nonneg o Λ k i y)
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h.trans (AR.mass y)))
  measurable_eval _ hE := AR.measurable_termRow m hE

end TermRows

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  {K : Type*} [Fintype K] [DecidableEq K]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "M" => Matrix K K B
local instance lengthRowActionRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _


variable {X : Type*} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]
  [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X]

private theorem weighted_layer_integral {Ω Y V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]
    (Λ : VectorMeasure Ω V) (w : Ω → ℝ) (read : Ω → Y) (hr : Measurable read)
    (hw : StronglyMeasurable w) (hwi : Λ.Integrable w)
    (g : Y → V) (hg : StronglyMeasurable g) {C : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ y, ‖g y‖ ≤ C) (a : ℝ) :
    (a • (∫ᵛ y, g y ∂[rowMul; (Λ.withDensity w (lsmul ℝ ℝ)).map read])) =
      ∫ᵛ z, (a*w z) • g (read z) ∂[rowMul; Λ] := by
  let ν := Λ.withDensity w (lsmul ℝ ℝ)
  let : IsFiniteMeasure ν.variation := by
    change IsFiniteMeasure (Λ.withDensity w (lsmul ℝ ℝ)).variation
    rw [variation_withDensity hwi (fun r v => nnnorm_smul r v), variation_transpose_lsmul]
    exact isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_enorm.mp hwi.hasFiniteIntegral).ne
  have hg' : StronglyMeasurable (g ∘ read) := hg.comp_measurable hr
  have hi : Integrable (g ∘ read) ν.variation :=
    Integrable.of_bound hg'.aestronglyMeasurable C (ae_of_all _ fun z => hgb (read z))
  change a • (∫ᵛ y, g y ∂[rowMul; ν.map read]) = _
  rw [VectorMeasure.integral_map hr hg.aestronglyMeasurable hi]
  change a • (∫ᵛ z, (g ∘ read) z ∂[rowMul; Λ.withDensity w (lsmul ℝ ℝ)]) = _
  rw [integral_smul_density rowMul Λ hw hwi hg' hC (fun z => hgb (read z)),
    ← VectorMeasure.integral_fun_smul]
  simp only [smul_smul, Function.comp_apply]

omit [IsIsometricSMul G X] [MeasurableSingletonClass X] in
theorem wact_termRows_read (p : M) {o : X} (σ : X → G) (C : Conn G) (kind : ResidualKind)
    {b : ℝ} (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) {N : ℝ≥0}
    (AR : Admissible o (baseLayer α o p b hm) (rowCoefficient σ C kind n ζ κ b) N)
    (f : RowIndex o → M) (hf : Bounded (fun z => (rowWeight n ζ κ z)⁻¹ • f z)) (y : RowIndex o) (m : ℕ) :
    wact (rowWeight n ζ κ) (AR.termRows m) f y =
      ∑ J : WordMark m, ∫ᵛ z, (Real.exp (-b*totalLength (displacement o) (m+1) z.1) *
        (if z ∈ LongSet m ∧ (readRow o m J.val z).val.2.card = J.val.card then
          residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2 else 0)) •
        f (readRow o m J.val z) ∂[rowMul; baseLayer α o p b hm m] := by
  let Λ := baseLayer α o p b hm
  let k := rowCoefficient (o := o) σ C kind n ζ κ b
  let Z := rowWeight (o := o) n ζ κ
  let g (z : RowIndex o) := (Z z)⁻¹ • f z
  obtain ⟨hg,B₀,hB,hgb⟩ := hf
  change Z y • (∫ᵛ z, g z ∂[rowMul; termRow o Λ k m y]) = _
  have := AR.finite m
  unfold termRow
  rw [VectorMeasure.integral_finsetSum_vectorMeasure,Finset.smul_sum]
  · refine Finset.sum_congr rfl fun J _ => ?_
    let read := readRow (G := G) o m J.val
    let w := fun z => k m J (y,z)
    have hMeas : Measurable read := measurable_readRow (G := G) o m J.val
    have hw : StronglyMeasurable w := ((AR.measurable m J).comp measurable_prodMk_left).stronglyMeasurable
    have hwi : (Λ m).Integrable w :=
      ⟨hw.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr (AR.lintegral m J y).lt_top⟩
    change (Z y • (∫ᵛ x, g x ∂[rowMul; ((Λ m).withDensity w (lsmul ℝ ℝ)).map read])) = _
    rw [weighted_layer_integral (Λ m) w read hMeas hw hwi g hg hB hgb (Z y)]
    apply congrArg (fun a : WordLayerDomain G m → M => ∫ᵛ z, a z ∂[rowMul; Λ m])
    funext z
    have hscalar : (Z y*w z)*(Z (read z))⁻¹ =
        Real.exp (-b*totalLength (displacement o) (m+1) z.1) *
          (if z ∈ LongSet m ∧ (readRow o m J.val z).val.2.card = J.val.card then
            residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2 else 0) := by
      rw [show (Z y*w z)*(Z (read z))⁻¹ = Z y*((Z (read z))⁻¹*w z) by ring]
      exact rowCoefficient_unweight σ C kind (n := n) (ζ := ζ) (κ := κ) (b := b) hζ m J y z
    change (Z y*w z) • ((Z (read z))⁻¹ • f (read z)) = _
    rw [smul_smul,hscalar]
  · intro J _
    have h := variation_layer_le ((measurable_readRow o m J.val).comp measurable_snd) (k := k m J) (Λ := Λ m) y
    have : IsFiniteMeasure (layer (Λ m) (k m J) (fun p => readRow o m J.val p.2) y).variation :=
      ⟨h.trans_lt (AR.lintegral m J y).lt_top⟩
    exact Integrable.of_bound hg.aestronglyMeasurable B₀ (ae_of_all _ hgb)

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem wact_eq_tsum_termRows (p : M) {o : X} (σ : X → G) (C : Conn G) (kind : ResidualKind)
    {b : ℝ} (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {n ζ κ : ℝ} {N : ℝ≥0}
    (AR : Admissible o (baseLayer α o p b hm) (rowCoefficient σ C kind n ζ κ b) N)
    (f : RowIndex o → M) (hf : Bounded (fun z => (rowWeight n ζ κ z)⁻¹ • f z)) (y : RowIndex o) :
    wact (rowWeight n ζ κ) AR.rows f y = ∑' m, wact (rowWeight n ζ κ) (AR.termRows m) f y := by
  let Λ := baseLayer α o p b hm
  let k := rowCoefficient (o := o) σ C kind n ζ κ b
  let Z := rowWeight (o := o) n ζ κ
  let g (z : RowIndex o) := (Z z)⁻¹ • f z
  obtain ⟨hg,B₀,hB,hgb⟩ := hf
  change Z y • (∫ᵛ z, g z ∂[rowMul; AR.rows.rows y]) =
    ∑' m, Z y • (∫ᵛ z, g z ∂[rowMul; termRow o Λ k m y])
  have hseries : AR.rows.rows y = rowSeries (fun m => termRow o Λ k m y) (fun m => termMass o Λ k m y)
      (fun m => termMass_nonneg o Λ k m y) (fun m => AR.variation_termRow_le m y) (AR.summable y) := rfl
  rw [hseries,integral_rowSeries _ _ _ _ _ _ hg hB hgb,← tsum_const_smul'']
  rfl


omit [MeasurableSingletonClass X] in
omit [IsIsometricSMul G X] in
theorem form_residual_term_wact (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (kind : ResidualKind) (y : RowIndex o) (m : ℕ)
    (f : Setting.Form X M) (hSmooth : ∀ L, FiniteJumps L → GCD 0 (f L))
    (hPast : ∀ L v I, (∃ j ∈ I, 0 < j) → f L v I = 0)
    (hRecent : Setting.RecentOnOpenCuts f) (hBasic : Setting.HorizontalOnOpenCuts f)
    (g : RowIndex o → M) (hg : StronglyMeasurable g) (hRead : TerminalReadout α p hp σ hσ C f g)
    {b : ℝ} (hb : 0 ≤ b) (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) {N : ℝ≥0}
    (AR : Admissible o (baseLayer α o p b hm) (rowCoefficient σ C kind n ζ κ b) N)
    (hg' : Bounded (fun z => (rowWeight n ζ κ z)⁻¹ • g z))
    {B₀ : ℝ} (hBound : ∀ (J : WordMark m) z, ‖rawReadoutV α σ C kind y m J g z‖ ≤ B₀) :
    (haarSetting α p hp σ hσ C).T m 9 (residualCoeffForm (haarSetting α p hp σ hσ C) kind m) f (rowLabel y) (rowEvalClock y) (rowMarks y) =
      wact (rowWeight n ζ κ) (AR.termRows m) g y := by
  rw [form_residual_term_read α p hp σ hσ C hC kind y m f hSmooth hPast hRecent hBasic g hg hRead hb hm hBound,
    wact_termRows_read α p σ C kind hm hζ AR g hg' y m]
  refine Finset.sum_congr rfl fun J _ => ?_
  apply congrArg (fun h : WordLayerDomain G m → M => ∫ᵛ z, h z ∂[rowMul; baseLayer α o p b hm m])
  funext z
  unfold rawReadoutV
  split_ifs <;> simp [smul_smul]

end Bost.Index
