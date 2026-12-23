module

public import Bost.LocallyCompact.HaarMarkedColumns
public import Bost.LocallyCompact.HaarWordRowSeries
public import Bost.LocallyCompact.HaarResidualRows

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MeasureTheory.VectorMeasure WithLp Bost.Analytic
open scoped ENNReal NNReal

namespace Bost.LocallyCompact.VectorKernelSampling

variable {Y D : Type*} [MeasurableSpace Y] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem variation_sum_markedRows_le {ι : Type*} {m : ℕ} (s : Finset ι) (K : ι → VectorMeasure Y D)
    (d n A b : ℝ) (hd : 0 ≤ d) (hn : 0 < n) (hA : 0 ≤ A) (_ : 0 ≤ b)
    (hcard : (s.card:ℝ) ≤ b^m)
    (hK : ∀ i ∈ s, (K i).variation univ ≤ ENNReal.ofReal (A*rowRate d n m)) :
    (∑ i ∈ s, K i).variation univ ≤ ENNReal.ofReal (A*rowRate (b*d) n m) := by
  have hrate : 0 ≤ rowRate d n m := by unfold rowRate; positivity
  have h₀ : 0 ≤ A*rowRate d n m := mul_nonneg hA hrate
  calc
    _ ≤ ∑ i ∈ s, (K i).variation univ := by
      simpa only [Measure.finsetSum_apply,MeasurableSet.univ] using (variation_finsetSum_le s K) univ
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (A*rowRate d n m) := Finset.sum_le_sum hK
    _ = ENNReal.ofReal ((s.card:ℝ)*(A*rowRate d n m)) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (b^m*(A*rowRate d n m)) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard h₀)
    _ = _ := by
      congr 1
      simp only [rowRate,mul_assoc]
      ring

end Bost.LocallyCompact.VectorKernelSampling

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel

variable {𝕜 A : Type*} {G X : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace X] [DiscreteTopology X]
  [MeasurableSpace X] [BorelSpace X] [Countable X] [DecidableEq X]
  [MulAction G X] [ContinuousSMul G X]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local instance : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

def wordMarks (m : ℕ) : Finset (Finset ℤ) := (Finset.Ioo (0:ℤ) m).powerset

abbrev WordMark (m : ℕ) := ↥(wordMarks m)

theorem card_wordMarks_le (m : ℕ) : ((wordMarks m).card:ℝ) ≤ 2^m := by
  rw [wordMarks,Finset.card_powerset]
  have h : (Finset.Ioo (0:ℤ) (m:ℤ)).card ≤ m := by rw [Int.card_Ioo]; omega
  exact_mod_cast pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) h

theorem exists_markedDensityRow {l : ℕ} (p : B) (o : X)
    (initial : Fin (l+1) → X) (old : Fin l → ℝ) (v : ℤ → ℝ)
    {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0)
    {a M n c U : ℝ} (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (F : (m : ℕ) → WordMark m → WordLayerDomain G m → ℝ)
    (hF : ∀ m J, AEStronglyMeasurable (F m J)
      ((wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9)))
    (hbound : ∀ m J, ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
      |F m J z| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) z.1)) :
    let d := 2*(Real.exp 1*(c*9*M))
    ∃ (K : (m : ℕ) → WordMark m → VectorMeasure (MarkedWindow X) B) (Q : VectorMeasure (MarkedWindow X) B),
      (∀ m J, RepresentsWordLayer α p m 9 (F m J)
        (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2) (K m J)) ∧
      (∀ m, (∑ J, K m J).variation univ ≤ ENNReal.ofReal ((U*M)*rowRate d n m)) ∧
      (∀ E, Q E = ∑' m, (∑ J, K m J) E) ∧
      Q.variation univ ≤ ENNReal.ofReal (∑' m, (U*M)*rowRate d n m) := by
  dsimp only
  let d := Real.exp 1*(c*9*M)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have h₀ (m : ℕ) (J : WordMark m) := exists_taggedDegreeRow α p hell hell₀ a hp hM hn hc hU
    (by norm_num : (0:ℝ) ≤ 9) hM' m (F m J) (hF m J) (hbound m J)
    (fun z => markedNormalizedWindow o initial old v J.val z.1 z.2)
    (measurable_markedNormalizedWindow o initial old v J.val)
  choose K hK hK' using h₀
  have hcount (m : ℕ) : ((Finset.univ : Finset (WordMark m)).card:ℝ) ≤ 2^m := by
    simpa only [Finset.card_univ,WordMark,Fintype.card_coe] using card_wordMarks_le m
  have hdeg (m : ℕ) : (∑ J, K m J).variation univ ≤ ENNReal.ofReal ((U*M)*rowRate (2*d) n m) :=
    VectorKernelSampling.variation_sum_markedRows_le Finset.univ (K m) d n _ 2 hd hn (mul_nonneg hU hM)
      (by norm_num) (hcount m) (fun J _ => hK m J)
  let C := fun m => (U*M)*rowRate (2*d) n m
  have hC (m : ℕ) : 0 ≤ C m := by dsimp only [C,rowRate]; positivity
  have hs := (summable_rowRate (show 0 ≤ 2*d by positivity) hn).mul_left (U*M)
  let Q := VectorKernelSampling.rowSeries (fun m => ∑ J, K m J) C hC hdeg hs
  exact ⟨K,Q,hK',hdeg,fun _ => rfl,VectorKernelSampling.variation_rowSeries_le _ C hC hdeg hs⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [Countable X] [ContinuousSMul G X] in
theorem abs_markedResidualWordCoefficient_le {l m : ℕ} (k : ResidualKind) (C : Conn G) (o : X)
    (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (I : Finset ℤ) (J : WordMark m) (hi : ∀ i ∈ I, i < 0)
    (z : WordLayerDomain G m) (variation : MarkedWindow X → ℝ)
    {n ζ κ V L gain U₀ D a : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ U₀) (hD : 0 ≤ D)
    (hκa : 2*κ ≤ a) (hL : 0 ≤ L) (d : ℤ → ℝ) (hd : ∀ i, i ∈ I ∪ future m → 0 ≤ d i)
    (hpath : ∑ i ∈ I ∪ future m, d i ≤ V+L)
    (hfinal : 2 ≤ (∑ i, (z.2 i:ℝ)) → variation (markedNormalizedWindow o initial old v J.val z.1 z.2) ≤ L)
    (hq : C.logZ (kernelLabels x z.1) 0 m (kernelTimes v z.2) ≤ (κ/2)*(V+L)+gain)
    (hcoef : ∀ H, H ⊆ I ∪ future m → |residualWordForm k C x v z.1 z.2 H| ≤
      (U₀*D^(m+1))*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) :
    let E := 1+2/κ
    let U := U₀*D*8*E^3*Real.exp gain
    let c := 16*E*ζ*D
    |markedTerminalWeight o initial old v I J.val n ζ κ V variation z.1 z.2 *
      residualWordCoefficient k C x v I J.val z.1 z.2| ≤
        U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L) := by
  dsimp only
  let E := 1+2/κ
  let U := U₀*D*8*E^3*Real.exp gain
  let c := 16*E*ζ*D
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hr : 0 ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L) := by
    dsimp only [U,c,E]; positivity
  by_cases hT : 2 ≤ (∑ i, (z.2 i:ℝ))
  · have hm : 0 < m := by
      by_contra! hs
      have he : m = 0 := by omega
      subst m
      norm_num at hT
    have hj : J.val ⊆ Finset.Ioo (0:ℤ) (m:ℤ) := Finset.mem_powerset.mp J.property
    have hw := abs_weightedResidualWordCoefficient_le k C x v z.1 z.2 I J.val hm hi hj hn hζ hκ
      (mul_nonneg hB (pow_nonneg hD _)) hκa hL d hd hpath (hfinal hT) hq hcoef
    unfold markedTerminalWeight
    dsimp only
    split_ifs
    · have he : (U₀*D^(m+1)*8*E^3*Real.exp gain)*((16*E*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L) =
          U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L) := by
        simp only [U,c,pow_succ D,mul_pow]
        ring
      simpa only [mul_assoc,mul_left_comm,mul_comm,U,c,E] using hw.trans_eq he
    · simpa only [zero_mul,abs_zero] using hr
  · have hz := residualWordForm_zero_of_length k C x v z.1 z.2 (Or.inl (lt_of_not_ge hT))
    have hzero : residualWordCoefficient k C x v I J.val z.1 z.2 = 0 := by
      simp [residualWordCoefficient,hz,entry]
    simpa only [hzero,mul_zero,abs_zero] using hr

theorem exists_markedWordLayer {l : ℕ} (p : B) (k : ResidualKind) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (I : Finset ℤ) (m : ℕ) (J : WordMark m)
    {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0) (hell' : ∀ g, 0 ≤ ell g)
    {a b M n c U : ℝ} (hab : b ≤ a) (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (w : WordLayerDomain G m → ℝ) (hw : Measurable w)
    (hbound : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
      |w z*residualWordCoefficient k C x v I J.val z.1 z.2| ≤
        U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength ell (m+1) z.1)) (R : ℝ) :
    let F := fun z : WordLayerDomain G m => w z*residualWordCoefficient k C x v I J.val z.1 z.2
    let read := fun z : WordLayerDomain G m => markedNormalizedWindow o initial old v J.val z.1 z.2
    let high := {z : WordLayerDomain G m | R ≤ totalLength ell (m+1) z.1}
    let d := Real.exp 1*(c*9*M)
    ∃ K KL : VectorMeasure (MarkedWindow X) B,
      K.variation univ ≤ ENNReal.ofReal ((U*M)*rowRate d n m) ∧
      KL.variation univ ≤ ENNReal.ofReal ((Real.exp ((b-a)*R)*(U*M))*rowRate d n m) ∧
      RepresentsWordLayer α p m 9 F read K ∧ RepresentsWordLayer α p m 9 (high.indicator F) read KL := by
  dsimp only
  let F := fun z : WordLayerDomain G m => w z*residualWordCoefficient k C x v I J.val z.1 z.2
  let read := fun z : WordLayerDomain G m => markedNormalizedWindow o initial old v J.val z.1 z.2
  have hF : Measurable F := hw.mul (continuous_residualWordCoefficient k hC x v I J.val).measurable
  have hread : Measurable read := measurable_markedNormalizedWindow o initial old v J.val
  have hbound' : ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
      |F z| ≤ U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*totalLength ell (m+1) z.1) := by
    filter_upwards [hbound] with z hz
    have hl : 0 ≤ totalLength ell (m+1) z.1 := Finset.sum_nonneg fun _ _ => hell' _
    exact hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hl)) (by positivity))
  obtain ⟨K,hK,hK'⟩ := exists_taggedDegreeRow α p hell hell₀ a hp hM hn hc hU (by norm_num : (0:ℝ) ≤ 9)
    hM' m F hF.aestronglyMeasurable hbound' read hread
  obtain ⟨KL,hKL,hKL'⟩ := exists_taggedDegreeLengthTail α p (R := R) hell hell₀ hab hp hM hn hc hU
    (by norm_num : (0:ℝ) ≤ 9) hM' m F hF hbound read hread
  exact ⟨K,KL,hK,hKL,hK',hKL'⟩

theorem exists_markedResidualRow {l : ℕ} (p : B) (k : ResidualKind) {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (x : History G) (v : ℤ → ℝ) (initial : Fin (l+1) → X) (old : Fin l → ℝ)
    (I : Finset ℤ) {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0) (hell' : ∀ g, 0 ≤ ell g)
    {a b M n c U : ℝ} (hab : b ≤ a) (hM : 0 ≤ M) (hn : 0 < n) (hc : 0 ≤ c) (hU : 0 ≤ U)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ)
    (hM' : ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) ≤ M)
    (hrate : 2*(2*(Real.exp 1*(c*9*M))) ≤ 1/2)
    (w : (m : ℕ) → WordMark m → WordLayerDomain G m → ℝ)
    (hw : ∀ m J, Measurable (w m J))
    (hbound : ∀ m (J : WordMark m),
      ∀ᵐ z ∂(wordMeasure (HaarLabel.measure μ) (m+1)).prod (durationMeasure m 9),
        |w m J z*residualWordCoefficient k C x v I J.val z.1 z.2| ≤
          U*(c*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (b*totalLength ell (m+1) z.1))
    (N : ℕ) (hN : n ≤ N) (R : ℝ) :
    let F := fun m (J : WordMark m) (z : WordLayerDomain G m) =>
      w m J z*residualWordCoefficient k C x v I J.val z.1 z.2
    let read := fun m (J : WordMark m) (z : WordLayerDomain G m) =>
      markedNormalizedWindow o initial old v J.val z.1 z.2
    let high := fun m => {z : WordLayerDomain G m | R ≤ totalLength ell (m+1) z.1}
    let d := 2*(Real.exp 1*(c*9*M))
    ∃ (K KL : (m : ℕ) → WordMark m → VectorMeasure (MarkedWindow X) B)
      (Q QN QL : VectorMeasure (MarkedWindow X) B),
      (∀ m J, RepresentsWordLayer α p m 9 (F m J) (read m J) (K m J)) ∧
      (∀ m J, RepresentsWordLayer α p m 9 ((high m).indicator (F m J)) (read m J) (KL m J)) ∧
      (∀ m, (∑ J, K m J).variation univ ≤ ENNReal.ofReal ((U*M)*rowRate d n m)) ∧
      (∀ m, (∑ J, KL m J).variation univ ≤ ENNReal.ofReal
        ((Real.exp ((b-a)*R)*(U*M))*rowRate d n m)) ∧
      Q.variation univ ≤ ENNReal.ofReal ((U*M)*(Real.exp (2*d*n)+2)) ∧
      (∀ E, QN.variation E ≤ ENNReal.ofReal ((U*M)*(2*(1/2:ℝ)^N))) ∧
      QL.variation univ ≤ ENNReal.ofReal ((Real.exp ((b-a)*R)*(U*M))*(Real.exp (2*d*n)+2)) ∧
      ∀ E, Q E = ∑' m, (∑ J, K m J) E ∧ QN E = ∑' m, (∑ J, K (N+m) J) E ∧
        QL E = ∑' m, (∑ J, KL m J) E := by
  dsimp only
  let d := Real.exp 1*(c*9*M)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hU₀ := mul_nonneg hU hM
  have h₀ (m : ℕ) (J : WordMark m) :=
    exists_markedWordLayer α p k hC x v initial old I m J hell hell₀ hell' hab hM hn hc hU hp hM'
      (w m J) (hw m J) (hbound m J) R
  choose K KL hK hKL hK' hKL' using h₀
  have hcount (m : ℕ) : ((Finset.univ : Finset (WordMark m)).card:ℝ) ≤ 2^m := by
    simpa only [Finset.card_univ,WordMark,Fintype.card_coe] using card_wordMarks_le m
  have hdeg (m : ℕ) : (∑ J, K m J).variation univ ≤ ENNReal.ofReal ((U*M)*rowRate (2*d) n m) :=
    VectorKernelSampling.variation_sum_markedRows_le Finset.univ (K m) d n _ 2 hd hn hU₀
      (by norm_num) (hcount m) (fun J _ => hK m J)
  have hLdeg (m : ℕ) : (∑ J, KL m J).variation univ ≤
      ENNReal.ofReal ((Real.exp ((b-a)*R)*(U*M))*rowRate (2*d) n m) :=
    VectorKernelSampling.variation_sum_markedRows_le Finset.univ (KL m) d n _ 2 hd hn
      (by positivity) (by norm_num) (hcount m) (fun J _ => hKL m J)
  have hd₂ : 0 ≤ 2*d := by positivity
  obtain ⟨Q,hQ,eQ⟩ := VectorKernelSampling.exists_degreeControlledRow (fun m => ∑ J, K m J) hd₂ hrate hn hU₀ hdeg
  obtain ⟨QN,hQN,eQN⟩ := VectorKernelSampling.exists_degreeControlledTail (fun m => ∑ J, K m J)
    hd₂ hrate hn hU₀ hdeg N hN
  obtain ⟨QL,hQL,eQL⟩ := VectorKernelSampling.exists_degreeControlledRow (fun m => ∑ J, KL m J)
    hd₂ hrate hn (by positivity) hLdeg
  exact ⟨K,KL,Q,QN,QL,hK',hKL',hdeg,hLdeg,hQ,hQN,hQL,fun E => ⟨eQ E,eQN E,eQL E⟩⟩

end Bost.LocallyCompact.HaarWords
