module

public import Bost.LocallyCompact.HaarMarkedRowSeries
public import Bost.LocallyCompact.HaarWindowVariation

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal NNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel

variable {𝕜 A Y : Type*} {G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [MeasurableSpace Y]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

omit [T2Space G] in
theorem RepresentsWordLayer.restrict_eq {p : B} {m : ℕ} {T : ℝ}
    {f k : WordLayerDomain G m → ℝ} {read : WordLayerDomain G m → Y} (hread : Measurable read)
    {P Q : VectorMeasure Y B} (hP : RepresentsWordLayer α p m T f read P)
    (hQ : RepresentsWordLayer α p m T k read Q) {E : Set Y} (hE : MeasurableSet E)
    (h : ∀ z, read z ∈ E → f z = k z) : P.restrict E = Q.restrict E := by
  ext C hC
  rw [VectorMeasure.restrict_apply _ hE hC,VectorMeasure.restrict_apply _ hE hC]
  apply unitizedHaar_ext_of_setIntegral α μ
  · rw [(hP _ (hC.inter hE)).1,(hQ _ (hC.inter hE)).1]
    refine setIntegral_congr_fun (hread.comp (measurable_const.prodMk measurable_id) (hC.inter hE)) fun t ht => ?_
    rw [h _ ht.2]
  · intro D hD
    let V := HaarLabel.ofGroup '' D
    have hv : MeasurableSet V := HaarLabel.measurableEmbedding_ofGroup.measurableSet_image.mpr hD
    have he : HaarLabel.ofGroup ⁻¹' V = D := preimage_image_eq D Sum.inr_injective
    rw [← he,(hP _ (hC.inter hE)).2 V hv,(hQ _ (hC.inter hE)).2 V hv]
    refine setIntegral_congr_fun ((hread (hC.inter hE)).inter ?_) fun z hz => ?_
    · exact (measurable_taggedEndpoint _).comp measurable_fst hv
    · rw [h z hz.1.2]

theorem variation_markedRow_discard_le {V : Type*} [NormedRing V] [CompleteSpace V]
    (K L : ℕ → VectorMeasure Y V) (Q QN : VectorMeasure Y V)
    {C D : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m) (hD : ∀ m, 0 ≤ D m) (hs : Summable C)
    (hK : ∀ m, (K m).variation univ ≤ ENNReal.ofReal (C m))
    (hL : ∀ m, (L m).variation univ ≤ ENNReal.ofReal (D m))
    {E : Set Y} (hE : MeasurableSet E) (N : ℕ)
    (hshort : ∀ m < N, (K m).restrict E = (L m).restrict E)
    (hQ : ∀ U, Q U = ∑' m, K m U) (hQN : ∀ U, QN U = ∑' m, K (N+m) U) :
    Q.variation E ≤ QN.variation E+ENNReal.ofReal (∑ m ∈ Finset.range N, D m) := by
  have he : Q.restrict E = QN.restrict E+∑ m ∈ Finset.range N, (L m).restrict E := by
    ext U hU
    let eval : VectorMeasure Y V →+ V :=
      { toFun := fun Q => Q U
        map_zero' := _root_.zero_apply U
        map_add' := fun P Q => _root_.add_apply P Q U }
    have hsum : (∑ m ∈ Finset.range N, (L m).restrict E) U =
        ∑ m ∈ Finset.range N, (L m).restrict E U := map_sum eval _ _
    rw [_root_.add_apply,VectorMeasure.restrict_apply _ hE hU,
      VectorMeasure.restrict_apply _ hE hU,hQ,hQN,hsum]
    have hu : Summable (fun m => K m (U ∩ E)) :=
      hs.of_norm_bounded fun m => by
        have hM := (measure_mono (subset_univ (U ∩ E))).trans (hK m)
        refine (norm_measure_le_variation (μ := K m) (E := U ∩ E) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM)).trans ?_
        simpa only [Measure.real,ENNReal.toReal_ofReal (hC m)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    have hh (m : ℕ) (hm : m ∈ Finset.range N) :
        K m (U ∩ E) = (L m).restrict E U := by
      rw [← VectorMeasure.restrict_apply _ hE hU,hshort m (Finset.mem_range.mp hm)]
    rw [← Finset.sum_congr rfl hh,← add_comm]
    simpa only [Nat.add_comm N] using (hu.sum_add_tsum_nat_add N).symm
  rw [← Measure.restrict_apply_univ,← variation_restrict hE,he]
  refine (variation_add_le univ).trans ?_
  rw [Measure.add_apply,variation_restrict hE,Measure.restrict_apply_univ]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ m ∈ Finset.range N, ((L m).restrict E).variation univ := by
      simpa only [Measure.finsetSum_apply,MeasurableSet.univ] using
        (variation_finsetSum_le (Finset.range N) fun m => (L m).restrict E) univ
    _ ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal (D m) := Finset.sum_le_sum fun m _ => by
      rw [variation_restrict hE,Measure.restrict_apply_univ]
      exact (measure_mono (subset_univ E)).trans (hL m)
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun m _ => hD m)).symm

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [DiscreteTopology X]
  [Countable X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

theorem exists_markedResidualRow_retained {l : ℕ} (p : B) (k : ResidualKind) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (hOld : ∀ i, old i ≤ 0) (I : Finset ℤ) {a b M n c U : ℝ} (hab : b ≤ a)
    (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hp : Integrable (fun g => Real.exp (a*displacement o g)*‖(ofLp p).snd g‖) μ)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*displacement o g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (hrate : 2*(2*(Real.exp 1*(c*9*M))) ≤ 1/2)
    (w : (m : ℕ) → WordMark m → WordLayerDomain G m → ℝ)
    (hw : ∀ m J, Measurable (w m J))
    (hbound : ∀ m (J : WordMark m),
      ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
        |w m J z*residualWordCoefficient k C x v I J.val z.1 z.2| ≤
          U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength (displacement o) (m+1) z.1))
    (N : ℕ) (hN : n ≤ N) (R : ℝ) :
    let d := 2*(Real.exp 1*(c*9*M))
    let discarded := {y : MarkedWindow X | N < y.1.2.1 ∨ R < Timeline.coordinateVariation o y.1}
    ∃ (K : (m : ℕ) → WordMark m → VectorMeasure (MarkedWindow X) B) (Q : VectorMeasure (MarkedWindow X) B),
      (∀ m J, RepresentsWordLayer α p m 9
        (fun z => w m J z*residualWordCoefficient k C x v I J.val z.1 z.2)
        (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) (K m J)) ∧
      (∀ E, Q E = ∑' m, (∑ J, K m J) E) ∧
      Q.variation univ ≤ ENNReal.ofReal ((U*M)*(Real.exp (2*d*n)+2)) ∧
      Q.variation discarded ≤ ENNReal.ofReal ((U*M)*(2*(1/2:ℝ)^N))+
        ENNReal.ofReal ((Real.exp ((b-a)*R)*(U*M))*(Real.exp (2*d*n)+2)) := by
  dsimp only
  let d := 2*(Real.exp 1*(c*9*M))
  let E := {y : MarkedWindow X | N < y.1.2.1 ∨ R < Timeline.coordinateVariation o y.1}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst.snd.fst).union
    (measurableSet_lt measurable_const ((Timeline.measurable_coordinateVariation o).comp measurable_fst))
  have hell : Measurable (displacement (G := G) o) :=
    (continuous_const.dist (continuous_id.smul (continuous_const (y := o)))).measurable
  have hzero (m : ℕ) (J : WordMark m) (z : WordLayerDomain G m)
      (hT : ¬2 ≤ ∑ i, (z.2 i:ℝ)) :
      residualWordCoefficient k C x v I J.val z.1 z.2 = 0 := by
    have he := residualWordForm_zero_of_length k C x v z.1 z.2 (Or.inl (lt_of_not_ge hT))
    simp [residualWordCoefficient,he,entry]
  obtain ⟨K,KL,Q,QN,QL,hK,hKL,hK',hKL',hQ,hQN,_,hseries⟩ :=
    exists_markedResidualRow α p k hC x v initial old I hell (by simp [displacement])
      (fun _ => dist_nonneg) hab hM hn hc hU hp hM' hrate w hw hbound N hN R
  have he (m : ℕ) (hm : m < N) (J : WordMark m) : (K m J).restrict E = (KL m J).restrict E := by
    apply RepresentsWordLayer.restrict_eq α (measurable_markedNormalizedWindow o initial old v J.val) (hK m J)
      (hKL m J) hE
    intro z hz
    let A := {z : WordLayerDomain G m | R ≤ totalLength (displacement o) (m+1) z.1}
    let f := fun z : WordLayerDomain G m => w m J z*residualWordCoefficient k C x v I J.val z.1 z.2
    change f z = A.indicator f z
    by_cases hl : z ∈ A
    · exact (indicator_of_mem hl _).symm
    by_cases hT : 2 ≤ ∑ i, (z.2 i:ℝ)
    · have hL : totalLength (displacement o) (m+1) z.1 ≤ R :=
        (lt_of_not_ge (show ¬ R ≤ totalLength (displacement o) (m+1) z.1 from hl)).le
      have ht := markedNormalizedWindow_retained o initial old v J.val z.1 z.2 hOld
        ((by norm_num : (1:ℝ) ≤ 2).trans hT) hm.le hL
      exact (hz.elim (not_lt_of_ge ht.1) (not_lt_of_ge ht.2)).elim
    · rw [indicator_of_notMem hl]
      exact mul_eq_zero.mpr (Or.inr (hzero m J z hT))
  have he' (m : ℕ) (hm : m < N) :
      (∑ J, K m J).restrict E = (∑ J, KL m J).restrict E := by
    change VectorMeasure.restrictGm E (∑ J, K m J) = VectorMeasure.restrictGm E (∑ J, KL m J)
    rw [_root_.map_sum,_root_.map_sum]
    exact Finset.sum_congr rfl fun J _ => he m hm J
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hs := rowRate_sum hd hrate hn
  have hD (m : ℕ) : 0 ≤ (Real.exp ((b-a)*R)*(U*M))*rowRate d n m := by unfold rowRate; positivity
  have hmass := variation_markedRow_discard_le (fun m => ∑ J, K m J) (fun m => ∑ J, KL m J) Q QN
    (fun m => by unfold rowRate; positivity) hD (hs.1.mul_left (U*M)) hK' hKL' hE N he'
    (fun V => (hseries V).1) (fun V => (hseries V).2.1)
  have htot : (∑ m ∈ Finset.range N, (Real.exp ((b-a)*R)*(U*M))*rowRate d n m) ≤
      (Real.exp ((b-a)*R)*(U*M))*(Real.exp (2*d*n)+2) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (hs.1.sum_le_tsum _ (fun m _ => by unfold rowRate; positivity)).trans hs.2
  exact ⟨K,Q,hK,(fun V => (hseries V).1),hQ,hmass.trans
    (add_le_add (hQN E) (ENNReal.ofReal_le_ofReal htot))⟩

end Bost.LocallyCompact.HaarWords
