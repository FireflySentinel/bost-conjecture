module

public import Bost.Index.Rows
public import Bost.Index.RowLayer
public import Bost.Bounds.Rows
public import Bost.Bounds.Locality

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.HaarWords Bost.Bounds Bost.Analytic Timeline

section Variation

variable {X : Type*} [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSingletonClass X] [Countable X] [DecidableEq X] {o : X}

omit [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] in
theorem variationBetween_ofFn (o : X) : ∀ (n : ℕ) (f : Fin (n+1) → X),
    variationBetween (f 0) o (List.ofFn fun i : Fin n => f i.succ) =
      (∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) o
  | 0, f => by simp [variationBetween]
  | n + 1, f => by
    rw [List.ofFn_succ, variationBetween, variationBetween_ofFn o n (fun i => f i.succ), Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero]
    rw [← add_assoc]
    rfl

omit [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
    [Countable X] [DecidableEq X] in
theorem coordinateVariation_row_eq (y : RowIndex o) :
    Timeline.coordinateVariation o y.val.1.val =
      (∑ i : Fin (rowLength y), dist (rowInitial y i.castSucc) (rowInitial y i.succ)) +
        dist (rowInitial y (Fin.last (rowLength y))) o := by
  exact variationBetween_ofFn o (rowLength y) (rowInitial y)

variable {G : Type*} [Group G] [MulAction G X] (σ : X → G) (hσ : ∀ x, σ x • o = x)

omit [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]
    [Countable X] [DecidableEq X] in
include hσ in
theorem historyVariation_row_eq (y : RowIndex o) :
    historyVariation o (rowHistory σ y) = Timeline.coordinateVariation o y.val.1.val := by
  classical
  rw [coordinateVariation_row_eq, historyVariation]
  have hsum : (∑ i ∈ (rowHistory σ y).tame.toFinset.filter (· < 0),
      dist ((rowHistory σ y).b i • o) ((rowHistory σ y).b (i+1) • o)) =
      ∑ i ∈ (rowHistory σ y).tame.toFinset.filter (· < 0), dist (rowLabel y i) (rowLabel y (i+1)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [rowHistory_label σ hσ, rowHistory_label σ hσ]
  rw [hsum, rowHistory_label σ hσ]
  let T := Finset.Ico (-(rowLength y:ℤ)) 0
  have hsubset : ((rowHistory σ y).tame.toFinset.filter (· < 0)) ⊆ T := by
    intro i hi
    obtain ⟨hj, hi0⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_Ico.mpr ⟨?_, hi0⟩
    by_contra! hlow
    have h₁ : ((rowLength y:ℤ) + i).toNat = 0 := by omega
    have h₂ : ((rowLength y:ℤ) + (i+1)).toNat = 0 := by omega
    have he : rowLabel y i = rowLabel y (i+1) := by simp only [rowLabel, h₁, h₂]
    exact ((rowHistory σ y).tame.mem_toFinset.mp hj) (congrArg σ he)
  rw [Finset.sum_subset hsubset (fun i hi hn => ?_)]
  · have hemb : Finset.map
        (⟨fun i : Fin (rowLength y) => (i.val : ℤ)-rowLength y, by
          intro i j h
          change (i.val:ℤ)-rowLength y = (j.val:ℤ)-rowLength y at h
          apply Fin.ext
          omega⟩ : Fin (rowLength y) ↪ ℤ) Finset.univ = T := by
      ext i
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨j, rfl⟩
        change -(rowLength y:ℤ) ≤ (j.val:ℤ)-rowLength y ∧ (j.val:ℤ)-rowLength y < 0
        have := j.isLt
        omega
      · intro hi
        let j : Fin (rowLength y) := ⟨(i+rowLength y).toNat, by omega⟩
        refine ⟨j, ?_⟩
        change (j.val:ℤ)-rowLength y = i
        dsimp only [j]
        omega
    rw [← hemb, Finset.sum_map]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      change dist (rowLabel y ((i.val:ℤ)-rowLength y))
          (rowLabel y ((i.val:ℤ)-rowLength y+1)) = dist (rowInitial y i.castSucc) (rowInitial y i.succ)
      rw [show ((i.val:ℤ)-rowLength y+1) = ((i.succ.val:ℕ):ℤ)-rowLength y by simp; ring]
      rw [show ((i.val:ℤ)-rowLength y) = ((i.castSucc.val:ℕ):ℤ)-rowLength y by rfl]
      rw [rowLabel_initial, rowLabel_initial]
    · congr 1
      unfold rowLabel
      congr 1
      apply Fin.ext
      simp [Fin.last]
  · have hi0 := (Finset.mem_Ico.mp hi).2
    have hnot : i ∉ (rowHistory σ y).tame.toFinset := fun h => hn (Finset.mem_filter.mpr ⟨h, hi0⟩)
    have hEq : (rowHistory σ y).b i = (rowHistory σ y).b (i+1) := by
      exact not_not.mp (fun h => hnot ((rowHistory σ y).tame.mem_toFinset.mpr h))
    rw [← rowHistory_label σ hσ, ← rowHistory_label σ hσ, hEq, dist_self]

end Variation

section Assembly

variable {G X : Type*} {A : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ]
  [IsMulLeftInvariant μ] {d : ℕ}

local notation "B" => BanachUnitization ℂ (HaarCrossedProduct α μ)
local notation "D" => Matrix (Fin d) (Fin d) B
local instance kernelFactoryRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ _

omit [T2Space G] [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem readRow_eq_marked (o : X) (m : ℕ) (J : WordMark m) (y : RowIndex o)
    (z : WordLayerDomain G m) (h : z ∈ LongSet m) :
    ((readRow o m J.val z).val.1.val, (readRow o m J.val z).val.2) =
      markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2 := by
  have hJ : ∀ i ∈ J.val, 0 < i := fun i hi =>
    (Finset.mem_Ioo.mp (Finset.mem_powerset.mp J.property hi)).1
  rw [readRow_val, readWindow, ite_eq_left ⟨h, hJ⟩]
  exact (markedNormalizedWindow_eq_of_long o (rowInitial y) (fun _ : Fin 1 => o)
    (rowOld y) (fun _ : Fin 0 => 0) (rowTimes y) 0 J.val hJ z.1 z.2
    (rowOld_nonpos y) (fun i => Fin.elim0 i) h.1).symm

def markedRead {o : X} (y : RowIndex o) {m : ℕ} (J : WordMark m) (z : WordLayerDomain G m) : MarkedWindow X :=
  markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2

def markedCoefficient {o : X} (σ : X → G) (C : Conn G) (kind : ResidualKind) (n ζ κ : ℝ)
    (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m) : ℝ :=
  let w := markedRead y J z
  (if w.2.card = J.val.card then (ζ*n)^J.val.card/(ζ*n)^(rowMarks y).card *
      Real.exp (κ*(coordinateVariation o w.1-coordinateVariation o y.val.1.val)) else 0) *
    residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2

omit [T2Space G] [MeasurableSingletonClass X] [IsIsometricSMul G X] in
theorem rowCoefficient_bound_of_marked (o : X) (σ : X → G) (C : Conn G) (kind : ResidualKind)
    {n ζ κ b K : ℝ} (hK : 0 ≤ K) (m : ℕ) (J : WordMark m) (y : RowIndex o)
    (z : WordLayerDomain G m)
    (hBound : let col := markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2
      let w := if col.2.card = J.val.card then (ζ*n)^J.val.card/(ζ*n)^(rowMarks y).card *
        Real.exp (κ*(Timeline.coordinateVariation o col.1 - Timeline.coordinateVariation o y.val.1.val)) else 0
      |w*residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2| ≤
        K*Real.exp (b*totalLength (displacement o) (m+1) z.1)) :
    |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ K := by
  classical
  by_cases h : z ∈ LongSet m
  · have he := readRow_eq_marked o m J y z h
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only at h₁ h₂
    unfold rowCoefficient
    dsimp only
    rw [h₁, h₂]
    dsimp only at hBound
    by_cases hc : (markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2).2.card = J.val.card
    · rw [ite_eq_left ⟨h, hc⟩]
      rw [ite_eq_left hc] at hBound
      rw [Real.exp_sub]
      let e := Real.exp (b*totalLength (displacement o) (m+1) z.1)
      have he' : 0 < e := Real.exp_pos _
      let q := (ζ*n)^J.val.card/(ζ*n)^(rowMarks y).card
      let V := Real.exp (κ*(Timeline.coordinateVariation o
        (markedNormalizedWindow o (rowInitial y) (rowOld y) (rowTimes y) J.val z.1 z.2).1 -
        Timeline.coordinateVariation o y.val.1.val))
      let r := residualWordCoefficient kind C (rowHistory σ y)
        (rowTimes y) (rowMarks y) J.val z.1 z.2
      change |q * (V / e) * r| ≤ K
      rw [← mul_div_assoc q V e, div_mul_eq_mul_div₀ (q * V) r e, abs_div, abs_of_pos he', div_le_iff₀ he']
      exact hBound
    · rw [ite_eq_right (fun h' => hc h'.2), abs_zero]
      exact hK
  · unfold rowCoefficient
    rw [ite_eq_right (fun h' => h h'.1), abs_zero]
    exact hK


omit [IsIsometricSMul G X] in
theorem residual_admissible (o : X) (p : D) (σ : X → G) (C : Conn G) (hC : C.RespectsCosetLabels o)
    (kind : ResidualKind) {b : ℝ}
    (hp : Integrable (fun g => Real.exp (b*displacement o g)*‖densityMatrix α p g‖) μ)
    {M n c U ζ κ : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hMoment : ‖scalarMatrix α p‖+(∫ g, Real.exp (b*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M)
    (hRate : 2*(2*(Real.exp 1*(c*9*M))) ≤ 1/2) {Q : ℝ≥0}
    (hQ : ((d:ℝ)*U)*M*(Real.exp (2*(2*(Real.exp 1*(c*9*M)))*n)+2) ≤ Q)
    (hCoeff : ∀ (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m),
      |rowCoefficient σ C kind n ζ κ b m J (y,z)| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m) :
    Admissible o (baseLayer α o p b hp) (rowCoefficient σ C kind n ζ κ b) Q := by
  let r := Real.exp 1*(c*9*M)
  let a : ℕ → ℝ := fun m => ((d:ℝ)*U)*M*rowRate r n m
  have ha (m : ℕ) : 0 ≤ a m := by dsimp [a,r,rowRate]; positivity
  have hb (m : ℕ) (J : WordMark m) (y : RowIndex o) :
      ∫⁻ z, ‖rowCoefficient σ C kind n ζ κ b m J (y,z)‖ₑ ∂(baseLayer α o p b hp m).variation ≤
        ENNReal.ofReal (a m) := by
    let V := U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m
    calc _ ≤ ∫⁻ _ : WordLayerDomain G m, ENNReal.ofReal V ∂(baseLayer α o p b hp m).variation := by
          refine lintegral_mono fun z => ?_
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hCoeff m J y z)
      _ = ENNReal.ofReal V*(baseLayer α o p b hp m).variation univ := lintegral_const _
      _ ≤ ENNReal.ofReal (a m) := by
        simpa only [Fintype.card_fin, a, r] using baseLayer_scaled_mass_le α o p b hp hM hn hc hU hMoment m
  have hr : 0 ≤ 2*r := by dsimp [r]; positivity
  obtain ⟨hs, hmass⟩ := rowRate_sum hr hRate hn
  have he (m : ℕ) : (2:ℝ)^m*a m = (((d:ℝ)*U)*M)*rowRate (2*r) n m := by
    simp only [a, rowRate]
    rw [show 2*r*(n/m)*(1+(m:ℝ)/n)^(1/4:ℝ) =
      2*(r*(n/m)*(1+(m:ℝ)/n)^(1/4:ℝ)) by simp only [mul_assoc], mul_pow (2:ℝ) _ m]
    exact mul_left_comm _ _ _
  have hs' : Summable (fun m => (2:ℝ)^m*a m) := hs.mul_left _ |>.congr (fun m => (he m).symm)
  refine admissible_of_uniform_layer_bound a (isFiniteMeasure_baseLayer α o p b hp)
    (fun m J => measurable_rowCoefficient σ C hC kind n ζ κ b J) ha hb hs' ?_
  simp only [he, tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans hQ

omit [T2Space G] [IsIsometricSMul G X] [IsScalarTower ℝ ℂ A] in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] in
theorem halfMoment (o : X) (p : D) {a : ℝ} (ha : 0 < a)
    (hp : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ) :
    Integrable (fun g => Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖) μ ∧
      (∫ g, Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤
        ∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ := by
  have hle : ∀ g : G, Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖ ≤
      Real.exp (a*displacement o g)*‖densityMatrix α p g‖ := fun g =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))
      (norm_nonneg _)
  have he : Measurable fun g : G => Real.exp ((a/2)*displacement o g) :=
    Real.measurable_exp.comp ((measurable_displacement o).const_mul _)
  have hden : StronglyMeasurable (densityMatrix α p) :=
    stronglyMeasurable_matrix fun i j => Lp.stronglyMeasurable (ofLp (p i j)).snd
  have hmeas := (he.stronglyMeasurable.mul hden.norm).aestronglyMeasurable (μ := μ)
  have hp' := hp.mono' hmeas (ae_of_all _ fun g => by
    change ‖Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖‖ ≤
      Real.exp (a*displacement o g)*‖densityMatrix α p g‖
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    exact hle g)
  exact ⟨hp', integral_mono hp' hp hle⟩

section Discard

open Bost.Finite Bost.An.Cn

variable {o : X} {ι : Type*} [Fintype ι]

def discardedDomain (m : ℕ) (J : WordMark m) (C : ι → Set (RowIndex o)) (F : ι → Set G) :
    Set (WordLayerDomain G m) := LongSet m ∩ ⋃ j,
      (readRow o m J.val) ⁻¹' (C j) ∩ (fun z => groupEndpoint (m+1) z.1) ⁻¹' (F j)ᶜ

omit [MeasurableSingletonClass X] in
omit [T2Space G] [IsIsometricSMul G X] in
theorem measurableSet_discardedDomain (m : ℕ) (J : WordMark m) (C : ι → Set (RowIndex o)) (F : ι → Set G)
    (hC : ∀ j, MeasurableSet (C j)) (hF : ∀ j, MeasurableSet (F j)) :
    MeasurableSet (discardedDomain m J C F) :=
  (measurableSet_longSet m).inter (MeasurableSet.iUnion fun j =>
    ((measurable_readRow o m J.val) (hC j)).inter
      (((continuous_groupEndpoint (G := G) (m+1)).measurable.comp measurable_fst) (hF j).compl))

omit [T2Space G] [MeasurableSingletonClass X] in
omit [Fintype ι] in
theorem discardedDomain_geometry {C₀ : ℝ} (hX : GrowthBound X C₀) (σ : X → G) (hσ : ∀ z, σ z • o = z)
    {L n ρ ε : ℝ} (hL : 1 ≤ L) (hn : 0 < n) {l : ℕ}
    (hl : (1/64:ℝ) ≤ dyadicTimeScale L n l) (hl' : dyadicTimeScale L n l ≤ 1/32)
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hsmall : (64*Cmu 1)*ρ ≤ 0.01) (hε : 0 ≤ ε)
    (y : RowIndex o) (C : ι → Set (RowIndex o)) (F : ι → Set G)
    (hdis : ∀ j, ∀ y' ∈ C j, ∀ g ∉ F j,
      Discard (rowScore (L^2) (dyadicTimeScale L n) l) (rowPosition (L^2) (dyadicTimeScale L n) l ρ) ε y (g • y'))
    (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m) (hz : z ∈ discardedDomain m J C F)
    (hT : 2 ≤ ∑ j, (z.2 j:ℝ)) (hT' : ∑ j, (z.2 j:ℝ) ≤ 9) :
    min (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes (rowTimes y) z.2)
        (kernelLabels (rowHistory σ y) z.1) (-1/2)).mapDomain (· • o)))
      (cosetScoreMaximum (L^2) ((avg (cdf (dyadicTimeScale L n) l) (kernelTimes (rowTimes y) z.2)
        (kernelLabels (rowHistory σ y) z.1) ((∑ j, (z.2 j:ℝ))-1/2)).mapDomain (· • o))) ≤ 0.72 ∨
    (1/2*ε)^2 < ∑ᶠ x, (cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ (kernelTimes (rowTimes y) z.2)
        (kernelLabels (rowHistory σ y) z.1) (∑ j, (z.2 j:ℝ)) x -
      cosetTerminalVector o (L^2) (dyadicTimeScale L n) l ρ (kernelTimes (rowTimes y) z.2)
        (kernelLabels (rowHistory σ y) z.1) 0 x)^2 := by
  obtain ⟨hLong, hz⟩ := hz
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
  have hcol := congrArg Prod.fst (readRow_eq_marked o m J y z hLong)
  exact discard_rowBound hX σ hσ (by nlinarith) _ (dyadicTimeScale_pos (by linarith) hn)
    hl hρ hsmall (dyadicTimeScale_total (by linarith) hn l hl' hρ') hε y (readRow o m J.val z)
    J.val z.1 z.2 hT hT' hcol (hdis j _ hj.1 _ hj.2)

end Discard

def ResidualRowsAtScale (o : X) (σ : X → G) (p : D) (Ct : ℝ → Conn G)
    (δ : ℕ → ℝ) (l n : ℕ) (L ρ a γ ζ c : ℝ) : Prop :=
  (∀ τ : ℝ, τ ∈ Icc (0:ℝ) 1 →
  let C := Ct τ
  ∀ (kind : ResidualKind), ∃ hp' : Integrable (fun g => Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖) μ,
    ∃ _ : Admissible o (baseLayer α o p (a/2) hp')
      (rowCoefficient σ C kind n (64*ζ) (a/4) (a/2)) ⟨Real.exp (γ*n), (Real.exp_pos _).le⟩,
      (∃ K : ℕ → ℝ, ∀ (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m),
        |rowCoefficient σ C kind n (64*ζ) (a/4) (a/2) m J (y,z)| ≤ K m) ∧
      ∀ y : RowIndex o, (∃ (P : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X) D)
        (Q : RowMeasure (MarkedWindow X) D),
        (∀ m J, RepresentsMatrixLayer α p m 9 (markedCoefficient σ C kind n (64*ζ) (a/4) m J y)
          (markedRead y J) (P m J)) ∧ (∀ E, Q E = ∑' m, (∑ J, P m J) E) ∧
        Q.variation {x : MarkedWindow X | n^2 < x.1.2.1 ∨ (n:ℝ)^2 < coordinateVariation o x.1} ≤
          ENNReal.ofReal (Real.exp (-c*(n:ℝ)^2))) ∧
      (τ = 1 → ∀ {k : ℕ} (E : Fin k → Set (RowIndex o)) (F : Fin k → Set G),
        (∀ j, MeasurableSet (E j)) → (∀ j, MeasurableSet (F j)) →
        (∀ j, ∀ y' ∈ E j, ∀ g ∉ F j,
          Bost.Finite.Discard (rowScore (L^2) δ l)
            (rowPosition (L^2) δ l ρ) ((n:ℝ)^(-(1/32):ℝ)) y (g • y')) →
        ∃ (P : (m : ℕ) → WordMark m → RowMeasure (MarkedWindow X) D)
          (Q : RowMeasure (MarkedWindow X) D),
          (∀ m J, RepresentsMatrixLayer α p m 9
            ((discardedDomain m J E F).indicator (markedCoefficient σ C kind n (64*ζ) (a/4) m J y))
            (markedRead y J) (P m J)) ∧ (∀ E, Q E = ∑' m, (∑ J, P m J) E) ∧
            Q.variation univ ≤ ENNReal.ofReal (Real.exp (-(ρ/5-γ)*n)))) ∧
  (∃ hp' : Integrable (fun g => Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖) μ,
    ∃ K Dm : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ (∀ m, 0 ≤ Dm m) ∧
      (∀ m, ENNReal.ofReal (K m)*(baseLayer α o p (a/2) hp' m).variation univ ≤ ENNReal.ofReal (Dm m)) ∧
      Summable (fun m => (2:ℝ)^m*Dm m) ∧
      (∀ τ : ℝ, τ ∈ Icc (0:ℝ) 1 → ∀ kind m J (y : RowIndex o) z,
        |rowCoefficient σ (Ct τ) kind
          n (64*ζ) (a/4) (a/2) m J (y,z)| ≤ K m))

theorem eventually_residualRows [MulAction.IsPretransitive G X] {C₀ : ℝ} (hX : GrowthBound X C₀)
    (o : X) (σ : X → G) (hσ : ∀ x, σ x • o = x) (p : D) {ρ a M γ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1/32) (hρsmall : (64*Bost.An.Cn.Cmu 1)*(2*ρ) ≤ 0.01)
    (ha : 0 < a) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hp : Integrable (fun g => Real.exp (a*displacement o g)*‖densityMatrix α p g‖) μ)
    (hMoment : ‖scalarMatrix α p‖+(∫ g, Real.exp (a*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M) :
    ∃ (L εstar ζ c : ℝ) (hL : 1 ≤ L) (hεstar : 0 < εstar), εstar ≤ 1/1000 ∧ 0 < ζ ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ (hn : 0 < (n:ℝ)) (l : ℕ),
        (1/64:ℝ) ≤ dyadicTimeScale L n l ∧ ∃ hl : dyadicTimeScale L n l ≤ 1/32,
          ResidualRowsAtScale α o σ p
            (fun τ => transportForm (G := G) hX o hL hn l hl hρ hρ' hεstar τ (1/8))
            (dyadicTimeScale L n) l n L ρ a γ ζ c := by
  obtain ⟨hp', hhalf⟩ := halfMoment α o p ha hp
  have hmoment' : ‖scalarMatrix α p‖+(∫ g, Real.exp ((a/2)*displacement o g)*‖densityMatrix α p g‖ ∂μ) ≤ M :=
    (add_le_add_right hhalf _).trans hMoment
  obtain ⟨εstar, hεstar, hE, ζ, c, c₀, U, hζ, hc, hc₀, hU, hRate, hbound⟩ :=
    row_bound (ι := Fin d) (α := α) (μ := μ) hX o hρ hρ' hρsmall ha hM hγ
  obtain ⟨L, hL, hboundL⟩ := ((eventually_ge_atTop (1:ℝ)).and hbound).exists
  refine ⟨L, εstar, ζ, c, hL, hεstar, hE, hζ, hc, ?_⟩
  filter_upwards [hboundL, eventually_ge_atTop ⌈32*L⌉₊, eventually_ge_atTop 1] with n hn hnL hn1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlarge : 32*L ≤ (n:ℝ) := (Nat.le_ceil (32*L)).trans (by exact_mod_cast hnL)
  have hLn : L/(n:ℝ) ≤ 1/32 := (div_le_iff₀ hn0).mpr (by linarith)
  obtain ⟨l, hl₁, hl₂, _⟩ := exists_dyadicTerminalScale (zero_lt_one.trans_le hL) hn0 hLn
  refine ⟨hn0, l, hl₁.le, hl₂, ?_⟩
  unfold ResidualRowsAtScale
  constructor
  · refine fun τ hτ kind => ⟨hp', ?_⟩
    let C := transportForm (G := G) hX o hL hn0 l hl₂ hρ hρ' hεstar τ (1/8)
    have hC := respectsCosetLabels_transportForm (G := G) hX o hL hn0 l hl₂ hρ hρ' hεstar τ (1/8)
    have hdata (y : RowIndex o) := hn.2 hL hn0 l hl₁.le hl₂ τ hτ p hp hMoment kind (rowHistory σ y) (rowTimes y)
      (rowTimes_monotone y) (rowInitial y) (rowOld y) (rowOld_nonpos y) (rowMarks y) (rowMarks_neg y)
      (Timeline.coordinateVariation o y.val.1.val) (historyVariation_row_eq σ hσ y).le
    let K : ℕ → ℝ := fun m => U n*(c₀*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m
    have hCoeff (m : ℕ) (J : WordMark m) (y : RowIndex o) (z : WordLayerDomain G m) :
        |rowCoefficient σ C kind n (64*ζ) (a/4) (a/2) m J (y,z)| ≤ K m := by
      have hUn := hU n
      exact rowCoefficient_bound_of_marked o σ C kind (K := K m) (by dsimp [K]; positivity) m J y z
        ((hdata y).1 m J z)
    have hA := residual_admissible α o p σ C hC kind hp' hM hn0 hc₀ (hU n) hmoment' hRate
      (Q := ⟨Real.exp (γ*n), (Real.exp_pos _).le⟩) (by
        change ((d:ℝ)*U n)*M*(Real.exp (2*(2*(Real.exp 1*(c₀*9*M)))*n)+2) ≤ Real.exp (γ*n)
        simpa only [Fintype.card_fin, mul_assoc] using hn.1) hCoeff
    refine ⟨hA, ⟨K, hCoeff⟩, fun y => ?_⟩
    constructor
    · obtain ⟨P,Q,hP,hQ,_,hT⟩ := (hdata y).2.1
      exact ⟨P,Q,hP,hQ,hT⟩
    · intro hτ1 k E F hE hF hdis
      have hs : (64*Bost.An.Cn.Cmu 1)*ρ ≤ 0.01 := by
        have h0 : 0 ≤ Bost.An.Cn.Cmu 1 := Bost.An.Cn.Cmu_nonneg _
        nlinarith
      obtain ⟨P,Q,hP,hQ,hD⟩ := (hdata y).2.2 hτ1 (fun m J => discardedDomain m J E F)
        (fun m J => measurableSet_discardedDomain m J E F hE hF)
        (discardedDomain_geometry hX σ hσ hL hn0 hl₁.le hl₂ hρ hρ' hs (by positivity) y E F hdis)
      refine ⟨P,Q,fun m J => ?_,hQ,hD⟩
      have he : (fun z => (discardedDomain m J E F).indicator (markedCoefficient σ C kind n (64*ζ) (a/4) m J y) z) =
        (fun z => (discardedDomain m J E F).indicator (fun z =>
          if (markedRead y J z).2.card = J.val.card then ((64*ζ)*n)^J.val.card/((64*ζ)*n)^(rowMarks y).card *
            Real.exp ((a/4)*(coordinateVariation o (markedRead y J z).1-coordinateVariation o y.val.1.val)) else 0) z *
          residualWordCoefficient kind C (rowHistory σ y) (rowTimes y) (rowMarks y) J.val z.1 z.2) := by
        funext z
        unfold markedCoefficient
        exact Set.indicator_mul_left _ _ _
      change RepresentsMatrixLayer α p m 9
        (fun z => (discardedDomain m J E F).indicator (markedCoefficient σ C kind n (64*ζ) (a/4) m J y) z)
        (markedRead y J) (P m J)
      rw [he]
      exact hP m J
  · let K : ℕ → ℝ := fun m => U n*(c₀*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m
    let r := Real.exp 1*(c₀*9*M)
    let Dm : ℕ → ℝ := fun m => ((d:ℝ)*U n)*M*rowRate r n m
    have hK0 (m : ℕ) : 0 ≤ K m := by dsimp [K]; have := hU n; positivity
    have hD0 (m : ℕ) : 0 ≤ Dm m := by dsimp [Dm,r,rowRate]; have := hU n; positivity
    refine ⟨hp',K,Dm,hK0,hD0,?_,?_,?_⟩
    · intro m
      simpa only [Fintype.card_fin, K, Dm, r] using baseLayer_scaled_mass_le α o p (a/2) hp'
        hM hn0 hc₀ (hU n) hmoment' m
    · have hr : 0 ≤ 2*r := by dsimp [r]; positivity
      obtain ⟨hs,_⟩ := rowRate_sum hr hRate hn0
      refine (hs.mul_left (((d:ℝ)*U n)*M)).congr fun m => ?_
      simp only [Dm,rowRate]
      rw [show 2*r*(n/m)*(1+(m:ℝ)/n)^(1/4:ℝ) =
        2*(r*(n/m)*(1+(m:ℝ)/n)^(1/4:ℝ)) by simp only [mul_assoc], mul_pow (2:ℝ) _ m]
      exact (mul_left_comm _ _ _).symm
    · intro τ hτ kind m J y z
      let C := transportForm (G := G) hX o hL hn0 l hl₂ hρ hρ' hεstar τ (1/8)
      have hdata := hn.2 hL hn0 l hl₁.le hl₂ τ hτ p hp hMoment kind (rowHistory σ y) (rowTimes y)
        (rowTimes_monotone y) (rowInitial y) (rowOld y) (rowOld_nonpos y) (rowMarks y) (rowMarks_neg y)
        (Timeline.coordinateVariation o y.val.1.val) (historyVariation_row_eq σ hσ y).le
      exact rowCoefficient_bound_of_marked o σ C kind (K := K m) (hK0 m) m J y z (hdata.1 m J z)

end Assembly

end Bost.Index
