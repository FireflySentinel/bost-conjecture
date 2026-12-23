module

public import Bost.Index.GlobalCells
public import Bost.Paper.Measure
public import Bost.Index.JointJetBounds
public import Bost.Index.TransportPatterns
public import Bost.Index.Cuts
public import Bost.Index.FlatImage
public import Bost.Finite.Theorem

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Cn Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.Bounds
  Bost.Analytic Bost.LocallyCompact.VectorKernelSampling Bost.Finite Timeline Bost.Statement

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] {o : X}
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {d : ℕ}

local notation "B" => BanachUnitization ℂ (HaarCrossedProduct α μ)
local notation "D" => Matrix (Fin d) (Fin d) B
local instance supplyRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ _
local notation "I" => Icc (0:ℝ) 1

private def TerminalDiscardBound {M : ℝ≥0} (R : BoundedRows (RowIndex o) D M)
    (q : RowIndex o → ℝ) (π : RowIndex o → ProbabilityPosition X) (s ρD : ℝ) : Prop :=
  ∀ y {k : ℕ} (E : Fin k → Set (RowIndex o)) (F : Fin k → Set G) (hF : ∀ j, MeasurableSet (F j)),
    (∀ j, MeasurableSet (E j)) → Pairwise (Disjoint on E) →
    (∀ j, ∀ y' ∈ E j, ∀ g ∉ F j, Discard q π s y (g • y')) →
    ∑ j, ‖R.rows y (E j)-blockCut (hF j) (R.rows y (E j))‖ ≤ ρD

omit [IsIsometricSMul G X] in
private theorem flatKernelEndpoint (p : D) (hp : p*p = p) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) {C : Conn G} (hC : C.RespectsCosetLabels o) (hFlat : Flat C)
    (n ζ κ : ℝ) (hκ : 0 ≤ κ) {M : ℝ≥0}
    (R : Admissible o (baseLayer α o p b hb) (rowCoefficient σ C .even n ζ κ b) M)
    (K : ℕ → ℝ) (hK : ∀ m J (y : RowIndex o) z, |rowCoefficient σ C .even n ζ κ b m J (y,z)| ≤ K m) :
    (∀ E, p * R.rows.rows (initialRow o) E = R.rows.rows (initialRow o) E) ∧
      (∫ᵛ y, flatWeight κ y • (1:D) ∂[rowMul; R.rows.rows (initialRow o)]) = p := by
  exact ⟨flat_rows_image α p hp hb0 hb σ hFlat hC n ζ κ R K hK,
    integral_flat_rows α p hp hb0 hb σ hFlat n ζ κ hκ R K hK⟩

private def kernelData_from_rows (p : D) {r ρ ρD s κ : ℝ} {m N : ℕ} (δ : ℕ → ℝ) (l : ℕ)
    (hκ : 0 ≤ κ) {M ε : ℝ≥0} (R S : I → BoundedRows (RowIndex o) D M)
    (hGradedR : ∀ t y E, MeasurableSet E → (∀ y' ∈ E, rowParity y' ≠ rowParity y) → (R t).rows y E = 0)
    (hGradedS : ∀ t y E, MeasurableSet E → (∀ y' ∈ E, rowParity y' = rowParity y) → (S t).rows y E = 0)
    (hcomm : ∀ t y, ((R t).comp (S t)).rows y = ((S t).comp (R t)).rows y)
    (hsq : ∀ t y, ((S t).comp (S t)).rows y = ((R t).comp (R t)).rows y - (((R t).comp (R t)).comp (R t)).rows y)
    (hTailR : ∀ t y, ((R t).rows y).variation (retainedRows o N)ᶜ ≤ ε)
    (hTailS : ∀ t y, ((S t).rows y).variation (retainedRows o N)ᶜ ≤ ε)
    (hContR : ∀ y, Continuous fun t => (R t).toFiniteVariation y)
    (hContS : ∀ y, Continuous fun t => (S t).toFiniteVariation y)
    (hStartR : ∀ y, (R ⟨0, by norm_num⟩).rows y = flatWeight κ y • (R ⟨0, by norm_num⟩).rows (initialRow o))
    (hStartS : ∀ y, (S ⟨0, by norm_num⟩).rows y = 0)
    (hImage : ∀ E, p*(R ⟨0, by norm_num⟩).rows (initialRow o) E = (R ⟨0, by norm_num⟩).rows (initialRow o) E)
    (hIntegral : (∫ᵛ y, flatWeight κ y • (1:D) ∂[rowMul; (R ⟨0, by norm_num⟩).rows (initialRow o)]) = p)
    (hSupport : ∀ y : RowIndex o, 0.70 < rowScore r δ l y → (Function.support (rowPosition r δ l ρ y)).ncard ≤ m)
    (hCells : ∀ η : ℝ≥0, 0 < η → ∃ (k : ℕ) (P : CellPartition (RowIndex o) (retainedRows o N) (Fin k)),
      (∀ j, ∀ y ∈ P.C j, rowParity y = rowParity (P.x j)) ∧
      (∀ j, ∀ y ∈ P.C j, flatWeight κ y = flatWeight κ (P.x j)) ∧
      (∀ t j, ∀ y ∈ P.C j, ((R t).rows y-(R t).rows (P.x j)).variation univ ≤ η) ∧
      (∀ t j, ∀ y ∈ P.C j, ((S t).rows y-(S t).rows (P.x j)).variation univ ≤ η) ∧
      (∀ j, ∀ y ∈ P.C j, |rowScore r δ l y-rowScore r δ l (P.x j)| < 0.01) ∧
      (∀ j, ∀ y ∈ P.C j, √(ProbabilityPosition.squaredDistance (rowPosition r δ l ρ y)
        (rowPosition r δ l ρ (P.x j))) < s/4))
    (hDiscardR : TerminalDiscardBound α (R ⟨1, by norm_num⟩) (rowScore r δ l) (rowPosition r δ l ρ) s ρD)
    (hDiscardS : TerminalDiscardBound α (S ⟨1, by norm_num⟩) (rowScore r δ l) (rowPosition r δ l ρ) s ρD) :
    KernelData (X := X) (RowIndex o) p M ε ρD s m where
  R := R
  S := S
  E := retainedRows o N
  measurableSet_E := measurableSet_retainedRows o N
  par := rowParity
  gradedR := hGradedR
  gradedS := hGradedS
  comm := hcomm
  sq := hsq
  tailR := hTailR
  tailS := hTailS
  contR := hContR
  contS := hContS
  w := flatWeight κ
  measurable_w := flatWeight_measurable κ
  w_nonneg y := (flatWeight_bounds hκ y).1
  w_le_one y := (flatWeight_bounds hκ y).2
  w_par y hy := by
    unfold flatWeight at hy
    split_ifs at hy with h
    · simp [rowParity,h]
    · exact (hy rfl).elim
  o := initialRow o
  o_mem := by
    constructor
    · change 0 ≤ N^2
      omega
    · rw [initialRow_variation]
      positivity
  w_o := flatWeight_initial (o := o) κ
  startR := hStartR
  startS := hStartS
  image := hImage
  integral := hIntegral
  q := rowScore r δ l
  π := rowPosition r δ l ρ
  q_inv := rowScore_smul r δ l
  π_equiv := rowPosition_smul r δ l ρ
  support := hSupport
  cells := hCells
  discardR := hDiscardR
  discardS := hDiscardS

private def assembleKernelData (p : D) (hp : p*p = p) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ x, σ x • o = x)
    {r : ℝ} (hr : 1 ≤ r) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j) {l : ℕ} (hl : (1/64:ℝ) ≤ δ l)
    {ρ : ℝ} (hρ : 0 < ρ) (hρsmall : (64*Cmu 1)*ρ ≤ 0.01) (hδl : ρ+∑ j ∈ Finset.range (l+1), δ j < 1/8)
    (C : Conn G) (n ζ κ : ℝ) (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N)
    {M ε : ℝ≥0} {ρD s : ℝ} (hs0 : 0 < s)
    (AR : ∀ τ : I, Admissible o (baseLayer α o p b hb) (rowCoefficient σ (C.scale τ.val) .even n ζ κ b) M)
    (AS : ∀ τ : I, Admissible o (baseLayer α o p b hb) (rowCoefficient σ (C.scale τ.val) .odd n ζ κ b) M)
    (hC : ∀ τ : I, (C.scale τ.val).RespectsCosetLabels o)
    (K Dm : ℕ → ℝ) (hK0 : ∀ m, 0 ≤ K m) (hD0 : ∀ m, 0 ≤ Dm m)
    (hK : ∀ (τ : I) kind m J (y : RowIndex o) z, |rowCoefficient σ (C.scale τ.val) kind n ζ κ b m J (y,z)| ≤ K m)
    (hc : ∀ m, ENNReal.ofReal (K m)*(baseLayer α o p b hb m).variation univ ≤ ENNReal.ofReal (Dm m))
    (hs : Summable fun m => (2:ℝ)^m*Dm m)
    (hcomm : ∀ t y, (((AR t).rows).comp ((AS t).rows)).rows y = (((AS t).rows).comp ((AR t).rows)).rows y)
    (hsq : ∀ t y, (((AS t).rows).comp ((AS t).rows)).rows y =
      (((AR t).rows).comp ((AR t).rows)).rows y - (((((AR t).rows).comp ((AR t).rows)).comp ((AR t).rows))).rows y)
    (hTailR : ∀ t y, ((AR t).rows.rows y).variation (retainedRows o N)ᶜ ≤ ε)
    (hTailS : ∀ t y, ((AS t).rows.rows y).variation (retainedRows o N)ᶜ ≤ ε)
    (hDiscardR : TerminalDiscardBound α (AR ⟨1,by norm_num⟩).rows (rowScore r δ l) (rowPosition r δ l ρ) s ρD)
    (hDiscardS : TerminalDiscardBound α (AS ⟨1,by norm_num⟩).rows (rowScore r δ l) (rowPosition r δ l ρ) s ρD) :
    KernelData (X := X) (RowIndex o) p M ε ρD s ⌊Real.exp (|C₀| * (4*r))⌋₊ := by
  have hEndpoint := flatKernelEndpoint (o := o) α p hp hb0 hb σ (C := C.scale 0)
    (hC ⟨0,by norm_num⟩) (Conn.scale_flat C) n ζ κ hκ (AR ⟨0,by norm_num⟩) K (hK ⟨0,by norm_num⟩ .even)
  refine kernelData_from_rows (o := o) α p (r := r) (ρ := ρ) (N := N) δ l hκ
    (fun t => (AR t).rows) (fun t => (AS t).rows) ?_ ?_ hcomm hsq hTailR hTailS ?_ ?_ ?_ ?_
    hEndpoint.1 hEndpoint.2 (rowPosition_support hX σ hσ hr δ hδ hl hρ hρsmall) ?_ hDiscardR hDiscardS
  · intro t y E _ hE
    exact rowCoefficient_even_rows _ σ _ n ζ κ b (AR t) y E hE
  · intro t y E _ hE
    exact rowCoefficient_odd_rows _ σ _ n ζ κ b (AS t) y E hE
  · intro y
    exact continuous_residualRows_scale (baseLayer α o p b hb) σ C .even n ζ κ b Subtype.val
      continuous_subtype_val AR K hK0 (fun t => hK t .even) y Dm hD0 hc hs
  · intro y
    exact continuous_residualRows_scale (baseLayer α o p b hb) σ C .odd n ζ κ b Subtype.val
      continuous_subtype_val AS K hK0 (fun t => hK t .odd) y Dm hD0 hc hs
  · exact even_rows_flat_factor (baseLayer α o p b hb) σ (Conn.scale_flat C) (AR ⟨0,by norm_num⟩)
  · exact odd_rows_flat (baseLayer α o p b hb) σ (Conn.scale_flat C) (AS ⟨0,by norm_num⟩)
  · intro η hη
    exact globalCells hX σ hσ hr δ hδ hl hρ hρsmall hδl (baseLayer α o p b hb) C n ζ κ b hN AR AS
      hC K Dm hK0 hD0 hK hc hs hη hs0

omit [MeasurableSingletonClass X] [IsIsometricSMul G X] in
private theorem residualRows_cast (p : D) {b : ℝ}
    (hb : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    (σ : X → G) {C C' : Conn G} (h : C = C') (kind : ResidualKind)
    (n ζ κ : ℝ) {M : ℝ≥0}
    (AR : Admissible o (baseLayer α o p b hb) (rowCoefficient σ C kind n ζ κ b) M) :
    (show Admissible o (baseLayer α o p b hb) (rowCoefficient σ C' kind n ζ κ b) M from h ▸ AR).rows = AR.rows := by
  subst C'
  rfl

private theorem assemble_at_scale [MulAction.IsPretransitive G X] {C₀ : ℝ}
    (hX : GrowthBound X C₀) (o : X) (σ : X → G) (hσ : ∀ x, σ x • o = x) (p : D) (hp : p*p=p)
    {L ρ a γ ζ c εstar : ℝ} (hL : 1 ≤ L) (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01) (ha : 0 < a)
    (hεstar : 0 < εstar) (hE : εstar ≤ 1/1000)
    {N l : ℕ} (hn1 : 1 ≤ N) (hn : 0 < (N:ℝ)) (hζn : 1 ≤ (64*ζ)*(N:ℝ))
    (hl₁ : (1/64:ℝ) ≤ dyadicTimeScale L N l) (hl₂ : dyadicTimeScale L N l ≤ 1/32)
    (hb : Integrable (fun g => Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖) μ)
    (K Dm : ℕ → ℝ) (hK0 : ∀ m, 0 ≤ K m) (hD0 : ∀ m, 0 ≤ Dm m)
    (hmass : ∀ m, ENNReal.ofReal (K m)*(baseLayer α o p (a/2) hb m).variation univ ≤ ENNReal.ofReal (Dm m))
    (hs : Summable (fun m => (2:ℝ)^m*Dm m)) :
    let Ct (t : I) := transportForm (G := G) hX o hL hn l hl₂ hρ hρ' hεstar t.val (1/8)
    let Q : ℝ≥0 := ⟨Real.exp (γ*N), (Real.exp_pos _).le⟩
    let ε : ℝ≥0 := ⟨Real.exp (-c*(N:ℝ)^2), (Real.exp_pos _).le⟩
    let δ := dyadicTimeScale L N
    let s := (N:ℝ)^(-(1/32):ℝ)
    let ρD := Real.exp (-(ρ/5-γ)*N)
    ∀ (A0 : ∀ (t : I) (kind : ResidualKind),
        Admissible o (baseLayer α o p (a/2) hb) (rowCoefficient σ (Ct t) kind N (64*ζ) (a/4) (a/2)) Q),
      (∀ (t : I) kind m J (y : RowIndex o) z,
        |rowCoefficient σ (Ct t) kind N (64*ζ) (a/4) (a/2) m J (y,z)| ≤ K m) →
      (∀ t kind y, ((A0 t kind).rows.rows y).variation (retainedRows o N)ᶜ ≤ ε) →
      (∀ kind, TerminalDiscardBound α (A0 ⟨1, by norm_num⟩ kind).rows
        (rowScore (L^2) δ l) (rowPosition (L^2) δ l ρ) s ρD) →
      Nonempty (KernelData (X := X) (RowIndex o) p Q ε ρD s ⌊Real.exp (|C₀| * (4*(L^2)))⌋₊) := by
  intro Ct Q ε δ s ρD A0 hbound hTail hDiscard
  let C := transportForm (G := G) hX o hL hn l hl₂ hρ hρ' hεstar 1 (1/8)
  have hCt (t : I) : Ct t = C.scale t.val :=
    transportForm_scale (G := G) hX o hL hn l hl₂ hρ hρ' hεstar t.val (1/8)
  have hC (t : I) : (Ct t).RespectsCosetLabels o :=
    respectsCosetLabels_transportForm (G := G) hX o hL hn l hl₂ hρ hρ' hεstar t.val (1/8)
  let A (t : I) (kind : ResidualKind) :
      Admissible o (baseLayer α o p (a/2) hb) (rowCoefficient σ (C.scale t.val) kind N (64*ζ) (a/4) (a/2)) Q :=
    hCt t ▸ A0 t kind
  have hrows (t : I) (kind : ResidualKind) : (A t kind).rows = (A0 t kind).rows := by
    exact residualRows_cast α p hb σ (hCt t) kind N (64*ζ) (a/4) (A0 t kind)
  have hsmall : (64*Cmu 1)*ρ ≤ 0.01 := by
    have h := Cmu_nonneg 1
    nlinarith
  have hC' (t : I) : (C.scale t.val).RespectsCosetLabels o := hCt t ▸ hC t
  have hK' (t : I) kind m J (y : RowIndex o) z :
      |rowCoefficient σ (C.scale t.val) kind N (64*ζ) (a/4) (a/2) m J (y,z)| ≤ K m :=
    hCt t ▸ hbound t kind m J y z
  have hident' (t : I) :
      (∀ y, ((A t .even).rows.comp (A t .odd).rows).rows y =
        ((A t .odd).rows.comp (A t .even).rows).rows y) ∧
      (∀ y, ((A t .odd).rows.comp (A t .odd).rows).rows y =
        ((A t .even).rows.comp (A t .even).rows).rows y -
          (((A t .even).rows.comp (A t .even).rows).comp (A t .even).rows).rows y) := by
    rw [hrows t .even, hrows t .odd]
    exact Bost.Paper.measure_rowWeight (o := o) α hX p hp σ hσ hL hn l hl₂ hρ hρ' hεstar hE t.val (1/8)
      (b := a/2) (by positivity) hb (ζ := 64*ζ) (κ := a/4) hζn (by positivity)
      (N := Q) (A0 t .even) (A0 t .odd)
  have hTail' (t : I) (kind : ResidualKind) (y : RowIndex o) :
      ((A t kind).rows.rows y).variation (retainedRows o N)ᶜ ≤ ε := by
    rw [hrows]
    exact hTail t kind y
  have hDiscard' (kind : ResidualKind) : TerminalDiscardBound α (A ⟨1,by norm_num⟩ kind).rows
      (rowScore (L^2) δ l) (rowPosition (L^2) δ l ρ) s ρD := by
    rw [hrows]
    exact hDiscard kind
  exact ⟨assembleKernelData (o := o) α p hp (b := a/2) (by positivity : 0 ≤ a/2) hb hX σ hσ
    (r := L^2) (by nlinarith : 1 ≤ L^2) δ (dyadicTimeScale_pos (by linarith) hn) (l := l) hl₁ hρ hsmall
    (dyadicTimeScale_total (by linarith) hn l hl₂ hρ') C N (64*ζ) (a/4) (by positivity) hn1
    (M := Q) (ε := ε) (ρD := ρD) (s := s) (by positivity)
    (fun t => A t .even) (fun t => A t .odd) hC' K Dm hK0 hD0 hK' hmass hs
    (fun t => (hident' t).1) (fun t => (hident' t).2)
    (fun t => hTail' t .even) (fun t => hTail' t .odd) (hDiscard' .even) (hDiscard' .odd)⟩

private theorem kernelData_at_scale [MulAction.IsPretransitive G X] {C₀ : ℝ}
    (hX : GrowthBound X C₀) (o : X) (σ : X → G) (hσ : ∀ x, σ x • o = x) (p : D) (hp : p*p=p)
    {L ρ a γ ζ c εstar : ℝ} (hL : 1 ≤ L) (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01) (ha : 0 < a)
    (hεstar : 0 < εstar) (hE : εstar ≤ 1/1000)
    {N l : ℕ} (hn1 : 1 ≤ N) (hn : 0 < (N:ℝ)) (hζn : 1 ≤ (64*ζ)*(N:ℝ))
    (hl₁ : (1/64:ℝ) ≤ dyadicTimeScale L N l) (hl₂ : dyadicTimeScale L N l ≤ 1/32)
    (hRows : ResidualRowsAtScale α o σ p
      (fun τ => transportForm (G := G) hX o hL hn l hl₂ hρ hρ' hεstar τ (1/8))
      (dyadicTimeScale L N) l N L ρ a γ ζ c) :
    Nonempty (KernelData (X := X) (RowIndex o) p ⟨Real.exp (γ*N), (Real.exp_pos _).le⟩
      ⟨Real.exp (-c*(N:ℝ)^2), (Real.exp_pos _).le⟩
      (Real.exp (-(ρ/5-γ)*N)) ((N:ℝ)^(-(1/32):ℝ)) ⌊Real.exp (|C₀| * (4*(L^2)))⌋₊) := by
  unfold ResidualRowsAtScale at hRows
  obtain ⟨hdata,hmajor⟩ := hRows
  obtain ⟨hb,K,Dm,hK0,hD0,hmass,hs,hbound⟩ := hmajor
  let Ct (t : I) := transportForm (G := G) hX o hL hn l hl₂ hρ hρ' hεstar t.val (1/8)
  have hC (t : I) : (Ct t).RespectsCosetLabels o :=
    respectsCosetLabels_transportForm (G := G) hX o hL hn l hl₂ hρ hρ' hεstar t.val (1/8)
  let Q : ℝ≥0 := ⟨Real.exp (γ*N), (Real.exp_pos _).le⟩
  let ε : ℝ≥0 := ⟨Real.exp (-c*(N:ℝ)^2), (Real.exp_pos _).le⟩
  let δ := dyadicTimeScale L N
  let s := (N:ℝ)^(-(1/32):ℝ)
  let ρD := Real.exp (-(ρ/5-γ)*N)
  have hdata' (t : I) (kind : ResidualKind) := hdata t.val t.property kind
  let A0 (t : I) (kind : ResidualKind) :
      Admissible o (baseLayer α o p (a/2) hb) (rowCoefficient σ (Ct t) kind N (64*ζ) (a/4) (a/2)) Q :=
    Classical.choose (Classical.choose_spec (hdata' t kind))
  have hA0 (t : I) (kind : ResidualKind) := Classical.choose_spec (Classical.choose_spec (hdata' t kind))
  have hTail (t : I) (kind : ResidualKind) (y : RowIndex o) :
      ((A0 t kind).rows.rows y).variation (retainedRows o N)ᶜ ≤ ε := by
    obtain ⟨P,Q',hPQ,hQ,hT⟩ := ((hA0 t kind).2 y).1
    have he := rows_eq_marked α p hb σ (Ct t) (hC t) kind N (64*ζ) (a/4) (A0 t kind) y K
      (fun m J z => hbound t.val t.property kind m J y z) Q' P hPQ hQ
    rw [ENNReal.coe_nnreal_eq]
    exact retainedRows_tail_of_marked α (A0 t kind).rows y Q' he hT
  have hDiscard (kind : ResidualKind) : TerminalDiscardBound α (A0 ⟨1,by norm_num⟩ kind).rows
      (rowScore (L^2) δ l) (rowPosition (L^2) δ l ρ) s ρD := by
    intro y k E F hF hE hd hdis
    let t : I := ⟨1,by norm_num⟩
    change (∑ j, ‖(A0 t kind).rows.rows y (E j)-blockCut (hF j)
      ((A0 t kind).rows.rows y (E j))‖) ≤ ρD
    obtain ⟨P,Q',hPQ,hQ,hT⟩ := ((hA0 t kind).2 y).2 rfl E F hE hF hdis
    exact maskedRows_discard_bound α hb σ (Ct t) (hC t) kind N (64*ζ) (a/4)
      (A0 t kind) K (fun m J y z => hbound t.val t.property kind m J y z) E F hE hF hd y
      (Real.exp_pos _).le P Q' hPQ hQ hT
  exact assemble_at_scale α hX o σ hσ p hp (γ := γ) (ζ := ζ) (c := c)
    hL hρ hρ' hρsmall ha hεstar hE (N := N) (l := l) hn1 hn hζn hl₁ hl₂ hb K Dm hK0 hD0 hmass hs
    A0 (fun t => hbound t.val t.property) hTail hDiscard

theorem eventually_kernelData [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀)
    (o : X) (σ : X → G) (hσ : ∀ x, σ x • o = x) (p : D) (hp : p*p=p)
    {ρ a M γ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hρsmall : (64*Cmu 1)*(2*ρ) ≤ 0.01) (ha : 0 < a) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hMomentInt : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ)
    (hMoment : ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M) :
    ∃ L c : ℝ, 1 ≤ L ∧ 0 < c ∧
      ∀ᶠ N : ℕ in atTop, Nonempty
        (KernelData (X := X) (RowIndex o) p ⟨Real.exp (γ*N), (Real.exp_pos _).le⟩
          ⟨Real.exp (-c*(N:ℝ)^2), (Real.exp_pos _).le⟩
          (Real.exp (-(ρ/5-γ)*N)) ((N:ℝ)^(-(1/32):ℝ)) ⌊Real.exp (|C₀| * (4*(L^2)))⌋₊) := by
  obtain ⟨L,εstar,ζ,c,hL,hεstar,hE,hζ,hc,hev⟩ :=
    eventually_residualRows α hX o σ hσ p hρ hρ' hρsmall ha hM hγ hMomentInt hMoment
  refine ⟨L,c,hL,hc,?_⟩
  filter_upwards [hev,eventually_ge_atTop 1,eventually_ge_atTop ⌈(64*ζ)⁻¹⌉₊] with N hN hn1 hnζ
  have hζn : 1 ≤ (64*ζ)*(N:ℝ) := by
    have hcast : (⌈(64*ζ)⁻¹⌉₊ : ℝ) ≤ (N:ℝ) := by exact_mod_cast hnζ
    have h : (64*ζ)⁻¹ ≤ (N:ℝ) := (Nat.le_ceil ((64*ζ)⁻¹)).trans hcast
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 64*ζ)).mp (by simpa [one_div] using h)
  obtain ⟨hn,l,hl₁,hl₂,hRows⟩ := hN
  exact kernelData_at_scale α hX o σ hσ p hp (γ := γ) (ζ := ζ) (c := c)
    hL hρ hρ' hρsmall ha hεstar hE (N := N) (l := l) hn1 hn hζn hl₁ hl₂ hRows

theorem kernelData_family [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀)
    (o : X) (σ : X → G) (hσ : ∀ x, σ x • o = x) (p : D) (hp : p*p=p)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hMomentInt : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ)
    (hMoment : ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M) :
    ∃ (m : ℕ) (M ε : ℕ → ℝ≥0) (ρ r : ℕ → ℝ)
      (γ c : ℝ), 1 ≤ m ∧ 0 < γ ∧ 0 < c ∧
      (∀ n, Nonempty (KernelData (X := X) (RowIndex o) p (M n) (ε n) (ρ n) (r n) m)) ∧
      (∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (γ*n)) ∧
      (∀ᶠ n : ℕ in atTop, (ε n : ℝ) ≤ Real.exp (-c*(n:ℝ)^2)) ∧
      (∀ n, 0 ≤ ρ n) ∧ (∀ᶠ n : ℕ in atTop, ρ n ≤ Real.exp (-(9*γ)*n)) ∧
      (∀ n, 0 < r n) ∧ ∀ᶠ n : ℕ in atTop, r n = (n:ℝ)^(-(1/32):ℝ) := by
  classical
  let C := 64*Cmu 1
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Cmu_nonneg 1)
  let ρ := min (1/64:ℝ) (0.01/(2*(C+1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ' : ρ < 1/32 := (min_le_left _ _).trans_lt (by norm_num)
  have hρsmall : C*(2*ρ) ≤ 0.01 := by
    have he := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp (min_le_right (1/64:ℝ) (0.01/(2*(C+1))))
    change ρ*(2*(C+1)) ≤ 0.01 at he
    nlinarith
  let γ := ρ/50
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨L,c,hL,hc,hdata⟩ := eventually_kernelData α hX o σ hσ p hp hρ hρ' hρsmall ha hM hγ hMomentInt hMoment
  let m := ⌊Real.exp (|C₀| * (4*(L^2)))⌋₊
  have hm : 1 ≤ m := by
    apply Nat.le_floor
    have he := Real.one_le_exp (show 0 ≤ |C₀| * (4*(L^2)) by positivity)
    simpa using he
  let M (n : ℕ) : ℝ≥0 := ⟨Real.exp (γ*n),(Real.exp_pos _).le⟩
  let ε (n : ℕ) : ℝ≥0 := ⟨Real.exp (-c*(n:ℝ)^2),(Real.exp_pos _).le⟩
  let disc (n : ℕ) := Real.exp (-(ρ/5-γ)*n)
  let s (n : ℕ) := (n:ℝ)^(-(1/32):ℝ)
  let P (n : ℕ) : Prop := 1 ≤ n ∧ Nonempty (KernelData (X := X) (RowIndex o) p (M n) (ε n) (disc n) (s n) m)
  have hP : ∀ᶠ n : ℕ in atTop, P n := by
    filter_upwards [eventually_ge_atTop 1,hdata] with n h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨n₀,hn₀⟩ := hP.exists
  let k (n : ℕ) := if P n then n else n₀
  have hk (n : ℕ) : P (k n) := by dsimp [k]; split_ifs with h; exact h; exact hn₀
  have he : ∀ᶠ n : ℕ in atTop, k n = n := by
    filter_upwards [hP] with n hn
    simp [k,hn]
  refine ⟨m,M ∘ k,ε ∘ k,disc ∘ k,s ∘ k,γ,c,hm,hγ,hc,fun n => (hk n).2,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [he] with n hn
    change Real.exp (γ*k n) ≤ Real.exp (γ*n)
    rw [hn]
  · filter_upwards [he] with n hn
    change Real.exp (-c*(k n:ℝ)^2) ≤ Real.exp (-c*(n:ℝ)^2)
    rw [hn]
  · intro n
    exact (Real.exp_pos _).le
  · filter_upwards [he] with n hn
    change Real.exp (-(ρ/5-γ)*k n) ≤ Real.exp (-(9*γ)*n)
    rw [hn, Real.exp_le_exp]
    have h : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hm := mul_nonneg hρ.le h
    dsimp [γ]
    nlinarith
  · intro n
    have h : 0 < ((k n : ℕ):ℝ) := by exact_mod_cast (show 0 < k n from (hk n).1)
    change 0 < ((k n:ℕ):ℝ)^(-(1/32):ℝ)
    positivity
  · filter_upwards [he] with n hn
    simp [s,hn]

end Bost.Index
