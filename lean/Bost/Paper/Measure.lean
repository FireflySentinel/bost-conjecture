module

public import Bost.Index.ResidualRowsAlgebra
public import Bost.Index.TransportPatterns
public import Bost.Index.JointJetBounds
public import Bost.Bounds.Rows

@[expose] public noncomputable section

open Set Filter Function MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped Topology ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Paper

open Bost.Index Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

section Weight

variable {Y D : Type*} [MeasurableSpace Y] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

private theorem integral_density_weight (μ : VectorMeasure Y D)
    {u : Y → ℝ} (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x) (hi : μ.Integrable u)
    {f : Y → D} (hf : StronglyMeasurable f) (huf : μ.Integrable (fun x => u x • f x)) :
    (∫ᵛ x, f x ∂[rowMul; μ.withDensity u (lsmul ℝ ℝ)]) = ∫ᵛ x, u x • f x ∂[rowMul; μ] := by
  let ν := μ.withDensity u (lsmul ℝ ℝ)
  have hfi : ν.Integrable f := by
    change Integrable f ν.variation
    rw [show ν.variation = μ.variation.withDensity (fun x => ‖u x‖ₑ) from by
      change (μ.withDensity u (lsmul ℝ ℝ)).variation = _
      rw [variation_withDensity hi (fun r a => nnnorm_smul r a), variation_transpose_lsmul]]
    apply (integrable_withDensity_iff_integrable_smul' hu.enorm (ae_of_all _ fun _ => enorm_lt_top)).mpr
    convert huf using 1
    funext x
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg (hu₀ x)]
  let E (n : ℕ) := {x | ‖f x‖ ≤ n}
  let F (n : ℕ) := (E n).indicator f
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le hf.norm.measurable measurable_const
  have hFm (n : ℕ) : StronglyMeasurable (F n) := hf.indicator (hE n)
  have hF (n : ℕ) (x : Y) : ‖F n x‖ ≤ ‖f x‖ := by
    by_cases hx : x ∈ E n <;> simp [F,hx]
  have hFn (n : ℕ) (x : Y) : ‖F n x‖ ≤ n := by
    by_cases hx : x ∈ E n
    · change ‖(E n).indicator f x‖ ≤ (n:ℝ)
      rw [indicator_of_mem hx]
      exact hx
    · simp [F,hx]
  have hlim (x : Y) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖f x‖⌉₊] with n hn
    have hx : x ∈ E n := by
      change ‖f x‖ ≤ (n:ℝ)
      exact (Nat.le_ceil ‖f x‖).trans (by exact_mod_cast hn)
    exact (indicator_of_mem hx _).symm
  have hl := VectorMeasure.tendsto_integral_of_dominated_convergence (B:=rowMul) (μ:=ν) (fun x => ‖f x‖)
    (fun n => (hFm n).aestronglyMeasurable) hfi.norm
    (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)
  have hr := VectorMeasure.tendsto_integral_of_dominated_convergence (B:=rowMul) (μ:=μ)
    (fun x => ‖u x • f x‖) (fun n => (hu.stronglyMeasurable.smul (hFm n)).aestronglyMeasurable)
    huf.norm (fun n => ae_of_all _ fun x => by
      change ‖u x • F n x‖ ≤ ‖u x • f x‖
      rw [norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (hF n x) (norm_nonneg (u x)))
    (ae_of_all _ fun x => tendsto_const_nhds.smul (hlim x))
  have he (n : ℕ) : (∫ᵛ x, F n x ∂[rowMul; ν]) = ∫ᵛ x, u x • F n x ∂[rowMul; μ] :=
    integral_smul_density rowMul μ hu.stronglyMeasurable hi (hFm n) (Nat.cast_nonneg n) (hFn n)
  exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n => (he n).symm))

def unweightedRow {M : ℝ≥0} (Z : Y → ℝ) (R : BoundedRows Y D M) (y : Y) : VectorMeasure Y D :=
  Z y • (R.rows y).withDensity (fun z => (Z z)⁻¹) (lsmul ℝ ℝ)

private def weightedAction {M : ℝ≥0} (Z : Y → ℝ) (R : BoundedRows Y D M)
    (f : Y → D) (y : Y) : D := Z y • act R (fun z => (Z z)⁻¹ • f z) y

private theorem wact_integral_unweighted {M : ℝ≥0} (Z : Y → ℝ) (hZ : Measurable Z)
    {c : ℝ} (hc : 0 < c) (hcZ : ∀ x, c ≤ Z x) (R : BoundedRows Y D M)
    {f : Y → D} (hf : StronglyMeasurable f) (h : Bounded (fun z => (Z z)⁻¹ • f z)) (y : Y) :
    weightedAction Z R f y = ∫ᵛ x, f x ∂[rowMul; unweightedRow Z R y] := by
  have := BoundedRows.finiteRows R y
  have h0 (x : Y) : 0 ≤ (Z x)⁻¹ := inv_nonneg.mpr ((hc.trans_le (hcZ x)).le)
  have hU : (R.rows y).Integrable (fun z => (Z z)⁻¹) := by
    refine Integrable.of_bound hZ.inv.stronglyMeasurable.aestronglyMeasurable c⁻¹ (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    exact inv_anti₀ hc (hcZ x)
  rw [unweightedRow, integral_smul_vectorMeasure]
  have he := integral_density_weight (R.rows y) (u := fun z => (Z z)⁻¹) hZ.inv h0 hU hf (h.integrable _)
  rw [he]
  rfl

omit [CompleteSpace D] in
private theorem bounded_unscale {Z : Y → ℝ} (hZ : Measurable Z) {c : ℝ} (hc : 0 < c)
    (hcZ : ∀ x, c ≤ Z x) {f : Y → D} (hf : Bounded f) : Bounded (fun x => (Z x)⁻¹ • f x) := by
  obtain ⟨hfm,A,hA,hfA⟩ := hf
  refine ⟨hZ.inv.stronglyMeasurable.smul hfm,A/c,div_nonneg hA hc.le,fun x => ?_⟩
  have hx : 0 < Z x := hc.trans_le (hcZ x)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),div_eq_mul_inv,mul_comm A _]
  exact mul_le_mul (inv_anti₀ hc (hcZ x)) (hfA x) (norm_nonneg _) (inv_nonneg.mpr hc.le)

private theorem bounded_unscale_wact {Z : Y → ℝ} (hZ : ∀ x, Z x ≠ 0) {M : ℝ≥0}
    (K : BoundedRows Y D M) {f : Y → D} (hf : Bounded (fun x => (Z x)⁻¹ • f x)) :
    Bounded (fun x => (Z x)⁻¹ • weightedAction Z K f x) := by
  have h : (fun x => (Z x)⁻¹ • weightedAction Z K f x) = act K (fun x => (Z x)⁻¹ • f x) :=
    funext fun x => inv_smul_smul₀ (hZ x) _
  rw [h]
  exact Bost.Index.BoundedRows.bounded_act K hf

private def weightedWord {M : ℝ≥0} (Z : Y → ℝ) (K : Bool → BoundedRows Y D M) (f : Y → D) :
    List Bool → Y → D
  | [] => f
  | b :: bs => weightedAction Z (K b) (weightedWord Z K f bs)

private theorem bounded_unscale_word {Z : Y → ℝ} (hZ : ∀ x, Z x ≠ 0) {M : ℝ≥0}
    (K : Bool → BoundedRows Y D M) {f : Y → D} (hf : Bounded (fun x => (Z x)⁻¹ • f x))
    (bs : List Bool) : Bounded (fun x => (Z x)⁻¹ • weightedWord Z K f bs x) := by
  induction bs with
  | nil => exact hf
  | cons b bs ih => exact bounded_unscale_wact hZ (K b) ih

private theorem weightedWord_change {W Z : Y → ℝ} (hW : Measurable W) (hZ : Measurable Z)
    {cW cZ : ℝ} (hcW : 0 < cW) (hcZ : 0 < cZ) (hWc : ∀ x, cW ≤ W x) (hZc : ∀ x, cZ ≤ Z x)
    {M N : ℝ≥0} (K : Bool → BoundedRows Y D M) (L : Bool → BoundedRows Y D N)
    (hK : ∀ b y, unweightedRow W (K b) y = unweightedRow Z (L b) y)
    {f : Y → D} (hf : Bounded f) (bs : List Bool) : weightedWord W K f bs = weightedWord Z L f bs := by
  have hW0 (x : Y) : W x ≠ 0 := (hcW.trans_le (hWc x)).ne'
  have hZ0 (x : Y) : Z x ≠ 0 := (hcZ.trans_le (hZc x)).ne'
  have hfw := bounded_unscale hW hcW hWc hf
  have hfz := bounded_unscale hZ hcZ hZc hf
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hw := bounded_unscale_word hW0 K hfw bs
    have hz := bounded_unscale_word hZ0 L hfz bs
    let g := weightedWord W K f bs
    have hg : StronglyMeasurable g := by
      have h := hW.stronglyMeasurable.smul hw.1
      convert h using 1
      exact funext fun y => (smul_inv_smul₀ (hW0 y) (g y)).symm
    funext y
    change weightedAction W (K b) g y = weightedAction Z (L b) (weightedWord Z L f bs) y
    rw [← ih]
    have hz' : Bounded (fun x => (Z x)⁻¹ • g x) := by simpa only [g,ih] using hz
    rw [wact_integral_unweighted W hW hcW hWc (K b) hg hw,
      wact_integral_unweighted Z hZ hcZ hZc (L b) hg hz', hK]

end Weight

section Rows

variable {X D : Type*} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Countable X] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

private theorem weighted_measure {o : X} {W Z : RowIndex o → ℝ} (hW : Measurable W) (hZ : Measurable Z)
    {cW cZ : ℝ} (hcW : 0 < cW) (hcZ : 0 < cZ) (hWc : ∀ x, cW ≤ W x) (hZc : ∀ x, cZ ≤ Z x)
    {M N : ℝ≥0} (R S : BoundedRows (RowIndex o) D M) (RZ SZ : BoundedRows (RowIndex o) D N)
    (hR : ∀ y, unweightedRow W R y = unweightedRow Z RZ y)
    (hS : ∀ y, unweightedRow W S y = unweightedRow Z SZ y)
    (hcomm : ∀ f ∈ tests o D, wact W R (wact W S f) = wact W S (wact W R f))
    (hsq : ∀ f ∈ tests o D,
      wact W S (wact W S f) + wact W R (wact W R (wact W R f)) = wact W R (wact W R f))
    (y : RowIndex o) :
    (RZ.comp SZ).rows y = (SZ.comp RZ).rows y ∧
      (SZ.comp SZ).rows y = (RZ.comp RZ).rows y - ((RZ.comp RZ).comp RZ).rows y := by
  let K (b : Bool) := if b then S else R
  let L (b : Bool) := if b then SZ else RZ
  have hK (b : Bool) (y : RowIndex o) : unweightedRow W (K b) y = unweightedRow Z (L b) y := by
    cases b
    · exact hR y
    · exact hS y
  have hT : ∀ f ∈ tests o D, Bounded f := by
    intro f hf
    let O : RowIndex o → ℝ := fun _ => 1
    have hs := separating (D:=D) (Z:=O) measurable_const zero_lt_one (fun _ => le_rfl)
    simpa [O] using hs.bounded _ ⟨f,hf,rfl⟩
  refine Bost.Index.measure hZ hcZ hZc RZ SZ ?_ ?_ y
  · intro f hf
    change weightedWord Z L f [false,true] = weightedWord Z L f [true,false]
    rw [← weightedWord_change hW hZ hcW hcZ hWc hZc K L hK (hT f hf) [false,true],
      ← weightedWord_change hW hZ hcW hcZ hWc hZc K L hK (hT f hf) [true,false]]
    exact hcomm f hf
  · intro f hf
    change weightedWord Z L f [true,true] + weightedWord Z L f [false,false,false] = weightedWord Z L f [false,false]
    rw [← weightedWord_change hW hZ hcW hcZ hWc hZc K L hK (hT f hf) [true,true],
      ← weightedWord_change hW hZ hcW hcZ hWc hZc K L hK (hT f hf) [false,false,false],
      ← weightedWord_change hW hZ hcW hcZ hWc hZc K L hK (hT f hf) [false,false]]
    exact hsq f hf

end Rows

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact.HaarWords
  Bost.Index.Concat Bost.Bounds Bost.Analytic

universe u𝕜 uG uA uK uX

variable {𝕜 : Type u𝕜} {G : Type uG} {A : Type uA} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  {K : Type uK} [Fintype K] [DecidableEq K]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "M" => Matrix K K B
local instance measureRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

variable {X : Type uX} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]
  [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X]
  {o : X}

omit [IsIsometricSMul G X] in
private theorem measure_of_connection (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x) (C : Conn G)
    (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (hjoint : ∀ q, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀)
    {b : ℝ} (hb : 0 ≤ b) (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {n ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0}
    (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
    (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N)
    {Z : RowIndex o → ℝ} (hZ : Measurable Z) {c : ℝ} (hc : 0 < c) (hcZ : ∀ y, c ≤ Z y)
    {Q : ℝ≥0} (RZ SZ : BoundedRows (RowIndex o) M Q)
    (hR : ∀ y, unweightedRow (rowWeight n ζ κ) AR.rows y = unweightedRow Z RZ y)
    (hS : ∀ y, unweightedRow (rowWeight n ζ κ) AS.rows y = unweightedRow Z SZ y) :
    (∀ y, (RZ.comp SZ).rows y = (SZ.comp RZ).rows y) ∧
    (∀ y, (SZ.comp SZ).rows y = (RZ.comp RZ).rows y - ((RZ.comp RZ).comp RZ).rows y) := by
  let T := haarSetting α p hp σ hσ C
  obtain ⟨A₀,hA,hj⟩ := hjoint 2
  have hT := haarSetting_good α p hp σ hσ C hC hj
  obtain ⟨L,hL,hP⟩ := Haar.pathMeasure_exponential_mass α p
  have hP' : ∀ m : ℕ, (T.W.P (m+1)).variation.real univ ≤ L^(m+1) := fun m => hP (m+1)
  obtain ⟨hcomm,hsq⟩ := residual_rows_algebra α p hp σ hσ C hC hT hfinite hjoint hL hP' hb hm hζ hκ AR AS
  have H (y : RowIndex o) := weighted_measure (rowWeight_measurable (o:=o) n ζ κ) hZ (by norm_num : (0:ℝ) < 1)
    hc (rowWeight_one_le hζ hκ) hcZ AR.rows AS.rows RZ SZ hR hS hcomm hsq y
  exact ⟨fun y => (H y).1,fun y => (H y).2⟩

theorem measure [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀)
    (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x)
    {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n) (l : ℕ)
    (hl : dyadicTimeScale L n l ≤ 1/32) (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000) (τ ν : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0} :
    let C := transportForm (G := G) hX o hL hn l hl hρ hρ' hεstar τ ν
    ∀ (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
      (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N)
      {Z : RowIndex o → ℝ}, Measurable Z → ∀ {c : ℝ}, 0 < c → (∀ y, c ≤ Z y) →
      ∀ {Q : ℝ≥0} (RZ SZ : BoundedRows (RowIndex o) M Q),
      (∀ y, unweightedRow (rowWeight n ζ κ) AR.rows y = unweightedRow Z RZ y) →
      (∀ y, unweightedRow (rowWeight n ζ κ) AS.rows y = unweightedRow Z SZ y) →
      (∀ y, (RZ.comp SZ).rows y = (SZ.comp RZ).rows y) ∧
      (∀ y, (SZ.comp SZ).rows y = (RZ.comp RZ).rows y - ((RZ.comp RZ).comp RZ).rows y) := by
  intro C AR AS Z hZ c hc hcZ Q RZ SZ hR hS
  have hC : C.RespectsCosetLabels o :=
    respectsCosetLabels_transportForm hX o hL hn l hl hρ hρ' hεstar τ ν
  have hfinite : C.FinitePatterns :=
    transportForm_finitePatterns (G := G) o hX hL hn l hl hρ hρ' hεstar τ ν
  have hjoint (q : ℕ) : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ConnJointBound C q A₀ :=
    transportForm_jointBound (G := G) hX o hL hn l hl hρ hρ' hεstar hεstar' τ ν q
  exact measure_of_connection α p hp σ hσ C hC hfinite hjoint hb hm hζ hκ AR AS hZ hc hcZ RZ SZ hR hS

theorem measure_rowWeight [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀)
    (p : M) (hp : p*p=p) (σ : X → G) (hσ : ∀ x, σ x • o=x)
    {L n ρ εstar : ℝ} (hL : 1 ≤ L) (hn : 0 < n) (l : ℕ)
    (hl : dyadicTimeScale L n l ≤ 1/32) (hρ : 0 < ρ) (hρ' : ρ < 1/32)
    (hεstar : 0 < εstar) (hεstar' : εstar ≤ 1/1000) (τ ν : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hm : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix.{u𝕜,uA,uG,uK} α p g‖) μ)
    {ζ κ : ℝ} (hζ : 1 ≤ ζ*n) (hκ : 0 ≤ κ) {N : ℝ≥0} :
    let C := transportForm (G := G) hX o hL hn l hl hρ hρ' hεstar τ ν
    ∀ (AR : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .even n ζ κ b) N)
      (AS : Admissible o (baseLayer.{u𝕜,uA,uG,uK,uX} α o p b hm) (rowCoefficient σ C .odd n ζ κ b) N),
      (∀ y, (AR.rows.comp AS.rows).rows y = (AS.rows.comp AR.rows).rows y) ∧
      (∀ y, (AS.rows.comp AS.rows).rows y = (AR.rows.comp AR.rows).rows y - ((AR.rows.comp AR.rows).comp AR.rows).rows y) := by
  intro C AR AS
  let Z := rowWeight (o := o) n ζ κ
  have hZ : Measurable Z := rowWeight_measurable n ζ κ
  have hcZ (y : RowIndex o) : 1 ≤ Z y := rowWeight_one_le hζ hκ y
  exact measure α hX p hp σ hσ hL hn l hl hρ hρ' hεstar hεstar' τ ν hb hm hζ hκ
    AR AS (Z := Z) hZ zero_lt_one hcZ AR.rows AS.rows (fun _ => rfl) (fun _ => rfl)

end Bost.Paper
