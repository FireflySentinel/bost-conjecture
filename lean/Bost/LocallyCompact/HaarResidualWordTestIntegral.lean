module

public import Bost.LocallyCompact.HaarProjectedWordDensity
public import Bost.LocallyCompact.HaarTerminalFubini
public import Bost.LocallyCompact.HaarRemainderIntegral
public import Bost.LocallyCompact.HaarResidualCovariantReadout

@[expose] public section

noncomputable section
open MeasureTheory PowerSeries Filter Bost.Analytic Bost.An Bost.An.Ops Bost.An.Kernel
open scoped NNReal Topology

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 A V : Type*} {G X : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  [TopologicalSpace X] [DiscreteTopology X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "D" => TrivSqZeroExt ℝ V
local notation "ν" => HaarLabel.measure μ
local notation "H" p => haarPathSpace.nodeTree ν nextFrame (HaarFamilyWeight.act (frameStateFamilyWeight α P p))

def markedResidualTest {C : Conn G} {o : X} {m l : ℕ}
    (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (x : Node G)
    (I : Finset ℤ) (kind : ResidualKind) (g : MarkedWindow X → ℝ) (e : V) (J : Column)
    (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) : V :=
  let K := J.move m
  let w := markedNormalizedWindow o oldLabels old x.v K z.1 z.2
  let r := residualWordCoefficient kind C x.chart x.v I K z.1 z.2
  (if w.2.card = K.card then r * g w else 0) • e

def markedResidualProbe {o : X} {m l : ℕ}
    (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (x : Node G)
    (g : MarkedWindow X → ℝ) (e : V) (J : Column)
    (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) : V :=
  let K := J.move m
  let w := markedNormalizedWindow o oldLabels old x.v K z.1 z.2
  (if w.2.card = K.card then g w else 0) • e

theorem stronglyMeasurable_markedResidualProbe [MeasurableSpace X] [BorelSpace X] [Countable X]
    {o : X} {m l : ℕ} (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (x : Node G)
    {g : MarkedWindow X → ℝ} (hg : Measurable g) (e : V) (J : Column) :
    StronglyMeasurable (markedResidualProbe (o := o) (m := m) oldLabels old x g e J) := by
  let K := J.move m
  let w := fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
    markedNormalizedWindow o oldLabels old x.v K z.1 z.2
  have hw : Measurable w := measurable_markedNormalizedWindow o oldLabels old x.v K
  have hc : Measurable fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => (w z).2.card :=
    (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp hw.snd
  exact ((Measurable.ite (measurableSet_eq_fun hc measurable_const) (hg.comp hw) measurable_const).stronglyMeasurable).smul_const e

theorem markedResidualTest_eq_smul_probe_of_clock [MeasurableSpace X] [BorelSpace X] [Countable X]
    {C : Conn G} {o : X} {m l : ℕ}
    (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (hOld : ∀ j, old j ≤ 0)
    (x : Node G) (w : ℤ → ℝ) (hw : OpenCuts w) (I : Finset ℤ)
    (kind : ResidualKind) (g : MarkedWindow X → ℝ) (e : V) (J : Column) (hJ : J ∈ Column.window m)
    (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) :
    markedResidualTest (C := C) (o := o) oldLabels old (x.adapt w hw) I kind g e J z =
      residualWordCoefficient kind C x.chart w I (J.move m) z.1 z.2 •
        markedResidualProbe (o := o) oldLabels old x g e J z := by
  have hJ' (i : ℤ) (hi : i ∈ J.move m) : 0 < i :=
    (Finset.mem_Ioo.mp ((Column.mem_window m J).mp hJ hi)).1
  by_cases hT : 1 ≤ ∑ j, (z.2 j:ℝ)
  · have he := markedNormalizedWindow_eq_of_long o oldLabels oldLabels old old w x.v
      (J.move m) hJ' z.1 z.2 hOld hOld hT
    unfold markedResidualTest markedResidualProbe
    dsimp only [Node.adapt]
    rw [he]
    split_ifs <;> simp only [smul_smul,smul_zero,zero_smul]
  · have ht : (∑ j, (z.2 j:ℝ)) < 2 := (lt_of_not_ge hT).trans (by norm_num)
    have hzero := residualWordForm_zero_of_length kind C x.chart w z.1 z.2 (Or.inl ht)
    simp [markedResidualTest,Node.adapt,residualWordCoefficient,hzero,entry]

theorem stronglyMeasurable_markedResidualTest [MeasurableSpace X] [BorelSpace X] [Countable X]
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) {m l : ℕ}
    (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (x : Node G)
    (I : Finset ℤ) (kind : ResidualKind) {g : MarkedWindow X → ℝ} (hg : Measurable g) (e : V) (J : Column) :
    StronglyMeasurable (markedResidualTest (C := C) (o := o) (m := m) oldLabels old x I kind g e J) := by
  let K := J.move m
  let w := fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) =>
    markedNormalizedWindow o oldLabels old x.v K z.1 z.2
  have hw : Measurable w := measurable_markedNormalizedWindow o oldLabels old x.v K
  have hc : Measurable fun z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) => (w z).2.card :=
    (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp hw.snd
  have hr := (continuous_residualWordCoefficient (m := m) kind hC x.chart x.v I K).measurable
  exact ((Measurable.ite (measurableSet_eq_fun hc measurable_const) (hr.mul (hg.comp hw)) measurable_const).stronglyMeasurable).smul_const e

theorem norm_markedResidualTest_le_of_weightedBound {C : Conn G} {o : X} {m l : ℕ}
    (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (x : Node G) (I : Finset ℤ)
    (kind : ResidualKind) (g : MarkedWindow X → ℝ) (e : V) (J : Column)
    (n ζ κ V₀ : ℝ) (variation : MarkedWindow X → ℝ) (hscale : 1 ≤ ζ*n) (hκ : 0 ≤ κ)
    (hvariation : ∀ w, 0 ≤ variation w) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ w, |g w| ≤ M)
    (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hbound : |markedTerminalWeight o oldLabels old x.v I (J.move m) n ζ κ V₀ variation z.1 z.2 *
      residualWordCoefficient kind C x.chart x.v I (J.move m) z.1 z.2| ≤ B₀) :
    ‖markedResidualTest (C := C) (o := o) oldLabels old x I kind g e J z‖ ≤
      (((ζ*n)^I.card*Real.exp (κ*V₀))*M*‖e‖)*B₀ := by
  let K := J.move m
  let w := markedNormalizedWindow o oldLabels old x.v K z.1 z.2
  let r := residualWordCoefficient kind C x.chart x.v I K z.1 z.2
  let R := (ζ*n)^I.card*Real.exp (κ*V₀)
  let S := markedColumnWeight n ζ κ variation w
  have hζ : 0 < ζ*n := zero_lt_one.trans_le hscale
  have hR : 0 < R := mul_pos (pow_pos hζ _) (Real.exp_pos _)
  have hS : 1 ≤ S := one_le_markedColumnWeight hscale hκ hvariation w
  change ‖(if w.2.card = K.card then r*g w else 0) • e‖ ≤ R*M*‖e‖*B₀
  split_ifs with h
  · have hW := markedTerminalWeight_eq_div_of_card o oldLabels old x.v I K n ζ κ V₀ variation z.1 z.2 hζ h
    change |markedTerminalWeight o oldLabels old x.v I K n ζ κ V₀ variation z.1 z.2*r| ≤ B₀ at hbound
    rw [hW] at hbound
    change |(S/R)*r| ≤ B₀ at hbound
    rw [abs_mul,abs_div,abs_of_nonneg (zero_le_one.trans hS),abs_of_nonneg hR.le] at hbound
    have he : |r| ≤ R*B₀ := by
      calc
        |r| = 1*|r| := (one_mul _).symm
        _ ≤ S*|r| := mul_le_mul_of_nonneg_right hS (abs_nonneg _)
        _ = R*(S/R*|r|) := by field_simp [hR.ne'] <;> ring
        _ ≤ R*B₀ := mul_le_mul_of_nonneg_left hbound hR.le
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    calc
      (|r|*|g w|)*‖e‖ ≤ (R*B₀*M)*‖e‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul he (hg w) (abs_nonneg _) (mul_nonneg hR.le hB₀)) (norm_nonneg _)
      _ = _ := by ring
  · rw [zero_smul,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hR.le hM) (norm_nonneg _)) hB₀

def residualTerminalState {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (p : B) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (e : V)
    (m : ℕ) (I : Finset ℤ) (kind : ResidualKind) (y : Node G) : D :=
  let U := projectedScalarInput α P hC hfinite p hp F hF e
  let a := match kind with
    | .even => R C y.b y.v m 0
    | .odd => S C y.b y.v m 0
  C.z y.b 0 m y.v • ((-1:ℝ)^(m*I.card) •
    ((Gr.mapHom (algebraMap ℝ D) a * haarPathSpace.nodeCenter y U) (I ∪ future m)))

theorem integral_residualTerminalState {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    (hfinite : C.FinitePatterns) (hP : P.representation (1 : BanachUnitization 𝕜 A) = 1)
    (p : B) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (hRecent : RecentScalarTest F) (e : V)
    (g : MarkedWindow X → ℝ)
    (hRead : ∀ z : TerminalWindowChart (G := G) o,
      F z.history z.frame z.clock z.marks = if z.column.2.card = z.marks.card then g z.column else 0)
    {m l : ℕ} (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (ho : StrictMono old) (ho₀ : ∀ i, old i < 0)
    (x : Node G) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0) (T : ℝ)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0) (kind : ResidualKind)
    (hm : ∀ J ∈ Column.window m, StronglyMeasurable (markedResidualTest (C := C) (o := o) oldLabels old x I kind g e J))
    {ell : G → ℝ} (hell : Measurable ell) {b : ℝ}
    (hmoment : Integrable (fun a => Real.exp (b*ell (HaarLabel.groupValue a))*‖taggedCoefficient α p a‖) ν)
    (hb : ∀ J ∈ Column.window m, ∃ M : ℝ,
      ∀ z, ‖markedResidualTest (C := C) (o := o) oldLabels old x I kind g e J z‖ ≤
        M * Real.exp (b*totalLength ell (m+1) z.1)) :
    let ξ := (wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m T))
    let Q := residualTerminalState α P hC hfinite p hp F hF e m I kind
    Integrable (fun z => ((H p).wordDensity m x Q z).snd) ξ ∧
    (∫ z, ((H p).wordDensity m x Q z).snd ∂ξ) =
      ∑ J ∈ Column.window m, ∫ z, wordOperator α P p (m+1) z.1
        (markedResidualTest (C := C) (o := o) oldLabels old x I kind g e J z)
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m T) := by
  intro ξ Q
  let f := markedResidualTest (C := C) (o := o) oldLabels old x I kind g e
  let M (z : (Fin m → HaarLabel G) × (Fin m → ℝ)) := wordOperator α P p m z.1
    (∑ J ∈ Column.window m, ∫ a, P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a)
      (f J (Fin.snoc z.1 a,durationMap z.2)) ∂ν)
  obtain ⟨hInt,hEq⟩ := integral_wordOperator_terminal_sum α P p (Column.window m) m T f hm hell hmoment hb
  suffices h : ∀ᵐ z ∂ξ, ((H p).wordDensity m x Q z).snd = M z by
    exact ⟨hInt.congr h.symm,(integral_congr_ae h).trans hEq⟩
  have hstrict : ∀ᵐ z ∂ξ, StrictMono z.2 ∧ ∀ i, 0 < z.2 i :=
    Measure.quasiMeasurePreserving_snd.ae (ae_orderedTime_strict m T)
  have hordered : ∀ᵐ z ∂ξ, z.2 ∈ orderedTimeSimplex m T := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (isCompact_orderedTimeSimplex m T).measurableSet)
  filter_upwards [hstrict,hordered] with z hst hz
  rw [wordDensity_frame α P hP p Q x z.1 z.2 hst.1 hst.2]
  simp only [hx,hv,add_zero]
  apply congrArg (fun v => wordOperator α P p m z.1 v)
  let y := nodeWord m x z.1 z.2
  change (Q y).snd = ∑ J ∈ Column.window m, ∫ a,
    P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a)
      (f J (Fin.snoc z.1 a,durationMap z.2)) ∂ν
  obtain ⟨hy,hy₀,hyT⟩ := nodeWord_terminalTimes x hx hc hv (Fin.snoc z.1 HaarLabel.star) z.2 T hst.1 hst.2 hz
  simp only [Fin.init_snoc] at hy hy₀ hyT
  by_cases htime : 1 ≤ ∑ j, (durationMap z.2 j:ℝ)
  · have hlong : y.v 0+1 ≤ y.v y.l := by rwa [hy,hy₀,zero_add,hyT]
    simp only [Q,residualTerminalState]
    rw [residualNode_markedEntry α P hC hfinite p hp F hF hRecent e g hRead oldLabels old ho ho₀ x hx hc hv
      z.1 z.2 T hst.1 hst.2 hz I hI kind hlong htime]
    refine Finset.sum_congr rfl fun J _ => integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [f,markedResidualTest,ContinuousLinearMap.map_smul_of_tower]
  · have hshort : (∑ j, (durationMap z.2 j:ℝ)) < 2 := (lt_of_not_ge htime).trans (by norm_num)
    have hlen : len y.v 0 m < 2 := by rwa [len,zero_add,hy₀,sub_zero,hyT]
    have hzero : (Q y).snd = 0 := by
      cases kind with
      | even => simp [Q,residualTerminalState,y,R_off C _ (fun _ _ _ h => (nodeWord m x z.1 z.2).cuts.strict.monotone h) (Or.inl hlen)]
      | odd => simp [Q,residualTerminalState,y,S_off C _ (nodeWord m x z.1 z.2).cuts.strict.monotone (Or.inl hlen)]
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro J _
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun a => ?_
    have he := residualWordForm_zero_of_length kind C x.chart x.v (Fin.snoc z.1 a) (durationMap z.2) (Or.inl hshort)
    simp [f,markedResidualTest,residualWordCoefficient,he,entry]

theorem evenResidual_markedIntegral {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)
    (hfinite : C.FinitePatterns) (hP : P.representation (1 : BanachUnitization 𝕜 A) = 1)
    (p : B) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (hRecent : RecentScalarTest F) (e : V)
    (g : MarkedWindow X → ℝ)
    (hRead : ∀ z : TerminalWindowChart (G := G) o,
      F z.history z.frame z.clock z.marks = if z.column.2.card = z.marks.card then g z.column else 0)
    {m l : ℕ} (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (ho : StrictMono old) (ho₀ : ∀ i, old i < 0)
    (x : Node G) (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    (hm : ∀ J ∈ Column.window m, StronglyMeasurable
      (markedResidualTest (C := C) (o := o) oldLabels old x I .even g e J))
    {ell : G → ℝ} (hell : Measurable ell) {b : ℝ}
    (hmoment : Integrable (fun a => Real.exp (b*ell (HaarLabel.groupValue a))*‖taggedCoefficient α p a‖) ν)
    (hb : ∀ J ∈ Column.window m, ∃ M : ℝ,
      ∀ z, ‖markedResidualTest (C := C) (o := o) oldLabels old x I .even g e J z‖ ≤
        M * Real.exp (b*totalLength ell (m+1) z.1)) :
    let U := projectedScalarInput α P hC hfinite p hp F hF e
    let K := haarPathSpace.ops C ν nextFrame (frameStateFamilyWeight α P p).act
    (haarPathSpace.nodeCenter x (K.r m U) I).snd =
      ∑ J ∈ Column.window m, ∫ z, wordOperator α P p (m+1) z.1
        (markedResidualTest (C := C) (o := o) oldLabels old x I .even g e J z)
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m 10) := by
  intro U K
  let ξ := (wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10))
  let Q := residualTerminalState α P hC hfinite p hp F hF e m I .even
  let E := tailTerminalValue .r m I U
  let snd : D →L[ℝ] V := (TrivSqZeroExt.sndHom (R := ℝ) (M := V)).mkContinuous 1
    (fun d => by rw [one_mul,TrivSqZeroExt.norm_def]; exact le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨hInt,hEq⟩ := integral_residualTerminalState α P hC hfinite hP p hp F hF hRecent e g hRead oldLabels old ho ho₀
    x hx hc hv 10 I hI .even hm hell hmoment hb
  have hae : ∀ᵐ z ∂ξ, snd ((H p).wordDensity m x E z) = ((H p).wordDensity m x Q z).snd := by
    have hstrict : ∀ᵐ z ∂ξ, StrictMono z.2 ∧ ∀ i, 0 < z.2 i :=
      Measure.quasiMeasurePreserving_snd.ae (ae_orderedTime_strict m 10)
    have hordered : ∀ᵐ z ∂ξ, z.2 ∈ orderedTimeSimplex m 10 := Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (isCompact_orderedTimeSimplex m 10).measurableSet)
    filter_upwards [hstrict,hordered] with z hst hz
    change ((H p).wordDensity m x E z).snd = ((H p).wordDensity m x Q z).snd
    rw [wordDensity_frame α P hP p E x z.1 z.2 hst.1 hst.2,
      wordDensity_frame α P hP p Q x z.1 z.2 hst.1 hst.2]
    simp only [hx,hv,add_zero]
    let y := nodeWord m x z.1 z.2
    obtain ⟨hy,hy₀,_⟩ := nodeWord_terminalTimes x hx hc hv (Fin.snoc z.1 HaarLabel.star) z.2 10 hst.1 hst.2 hz
    simp only [Fin.init_snoc] at hy hy₀
    suffices hEQ : E y = Q y by rw [hEQ]
    simp only [E,Q,tailTerminalValue,longTerminalValue,hy,hy₀,and_self,ite_true,residualTerminalState,TailTerm.form,
      haarPathSpace.nodeIntegrand,zero_add,Gr.smul_apply]
    rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_comm]
  have hInt' : Integrable (fun z => snd ((H p).wordDensity m x E z)) ξ := hInt.congr hae.symm
  have he := tailOperator_jointIntegral_comp .r m I U x hTail hx hv (fun i hi => (hI i hi).le) snd hInt'
  change snd (haarPathSpace.nodeCenter x (K.r m U) I) = _
  rw [show snd (haarPathSpace.nodeCenter x (K.r m U) I) = ∫ z, snd ((H p).wordDensity m x E z) ∂ξ from
    by simpa only [haarPathSpace.tailSeries,Calculus.rs,coeff_mk,K,E,ξ] using he]
  exact (integral_congr_ae hae).trans hEq

theorem evenResidual_D_markedIntegral [MeasurableSpace X] [BorelSpace X] [Countable X]
    {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (hP : P.representation (1 : BanachUnitization 𝕜 A) = 1)
    (p : B) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (hRecent : RecentScalarTest F) (e : V)
    (g : MarkedWindow X → ℝ) (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hMg : ∀ w, |g w| ≤ M)
    (hRead : ∀ z : TerminalWindowChart (G := G) o,
      F z.history z.frame z.clock z.marks = if z.column.2.card = z.marks.card then g z.column else 0)
    {m l : ℕ} (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (ho : StrictMono old) (ho₀ : ∀ i, old i < 0)
    (x : Node G) (hTail : x.Tail) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0)
    {ell : G → ℝ} (hell : Measurable ell) {b : ℝ}
    (hmoment : Integrable (fun a => Real.exp (b*ell (HaarLabel.groupValue a))*‖taggedCoefficient α p a‖) ν)
    (hb : ∀ i ∈ I, ∀ᶠ s in 𝓝 (x.v i), ∀ (hs : OpenCuts (Function.update x.v i s)) J, J ∈ Column.window m →
      ∃ N : ℝ, ∀ z, ‖markedResidualTest (C := C) (o := o) oldLabels old (x.adapt _ hs) (I.erase i) .even g e J z‖ ≤
        N * Real.exp (b*totalLength ell (m+1) z.1)) :
    let U := projectedScalarInput α P hC hfinite p hp F hF e
    let K := haarPathSpace.ops C ν nextFrame (frameStateFamilyWeight α P p).act
    (haarPathSpace.nodeCenter x (K.D (K.r m U)) I).snd =
      ∑ J ∈ Column.window m, ∫ z, residualDRWordCoefficient C x.chart x.v I (J.move m) z.1 z.2 •
        wordOperator α P p (m+1) z.1 (markedResidualProbe (o := o) oldLabels old x g e J z)
        ∂(wordMeasure ν (m+1)).prod (durationMeasure m 10) := by
  intro U K
  let f (J : Column) (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) :=
    wordOperator α P p (m+1) z.1 (markedResidualProbe (o := o) oldLabels old x g e J z)
  let snd : D →L[ℝ] V := (TrivSqZeroExt.sndHom (R := ℝ) (M := V)).mkContinuous 1
    (fun d => by rw [one_mul,TrivSqZeroExt.norm_def]; exact le_add_of_nonneg_left (norm_nonneg _))
  have hf (J : Column) (_ : J ∈ Column.window m) :
      Integrable (f J) ((wordMeasure ν (m+1)).prod (durationMeasure m 10)) := by
    refine integrable_wordOperator_apply α P p (durationMeasure m 10) (m+1) _
      (stronglyMeasurable_markedResidualProbe oldLabels old x hg e J) (M := M*‖e‖) ?_
    intro z
    unfold markedResidualProbe
    dsimp only
    split_ifs with h
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hMg _) (norm_nonneg _)
    · rw [zero_smul,norm_zero]
      exact mul_nonneg hM (norm_nonneg _)
  have hclock (i : ℤ) (hi : i ∈ I) {s : ℝ} (hs : OpenCuts (Function.update x.v i s)) :
      (x.adapt _ hs).v 0 = 0 := by
    change Function.update x.v i s 0 = 0
    rw [Function.update_of_ne (hI i hi).ne',hv]
  have he (i : ℤ) {s : ℝ} (hs : OpenCuts (Function.update x.v i s)) (J : Column) (hJ : J ∈ Column.window m)
      (z : (Fin (m+1) → HaarLabel G) × (Fin m → NNReal)) :
      residualWordCoefficient .even C x.chart (Function.update x.v i s) (I.erase i) (J.move m) z.1 z.2 • f J z =
        wordOperator α P p (m+1) z.1
          (markedResidualTest (C := C) (o := o) oldLabels old (x.adapt _ hs) (I.erase i) .even g e J z) := by
    rw [markedResidualTest_eq_smul_probe_of_clock oldLabels old (fun j => (ho₀ j).le) x _ hs (I.erase i)
      .even g e J hJ z,ContinuousLinearMap.map_smul_of_tower]
  have hu (i : ℤ) (hi : i ∈ I) (J : Column) (hJ : J ∈ Column.window m) : Integrable
      (fun z => residualWordCoefficient .even C x.chart x.v (I.erase i) (J.move m) z.1 z.2 • f J z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m 10)) := by
    have hs : OpenCuts (Function.update x.v i (x.v i)) := by simpa only [Function.update_eq_self] using x.cuts
    obtain ⟨N,hN⟩ := (hb i hi).self_of_nhds hs J hJ
    have hint := integrable_wordOperator_apply_of_exponentialGrowth α P p (durationMeasure m 10) (m+1) _
      (stronglyMeasurable_markedResidualTest hC oldLabels old (x.adapt _ hs) (I.erase i) .even hg e J) hell hmoment hN
    refine hint.congr (ae_of_all _ fun z => ?_)
    simpa only [Function.update_eq_self] using (he i hs J hJ z).symm
  change snd (haarPathSpace.nodeCenter x (K.D (K.r m U)) I) = _
  symmetry
  apply integral_residualDR_node hC hfinite x hTail hx hc hv 10 (by norm_num) I hI
    (Column.window m) (fun J => J.move m) f snd (K.r m U) hf (fun J hJ i hi => hu i hi J hJ)
  intro i hi
  filter_upwards [x.cuts.perturb i,hb i hi] with s hs hN
  let y := x.adapt _ hs
  have hy : y.l = 0 := hx
  have hyc : y.c = 1 := hc
  have hyTail : y.Tail := hTail
  have hzero := hclock i hi hs
  have hI' (j : ℤ) (hj : j ∈ I.erase i) : j < 0 := hI j (Finset.mem_erase.mp hj).2
  rw [← haarPathSpace.nodeCenter_adapt_old x (K.r m U) (I.erase i) (show x.v x.l = 0 by rwa [hx])
    (fun j hj => hx.symm ▸ (hI' j hj).le) (show i ≠ x.l by rw [hx]; exact (hI i hi).ne) hs]
  rw [show snd (haarPathSpace.nodeCenter y (K.r m U) (I.erase i)) = _ from
    evenResidual_markedIntegral α P hC hfinite hP p hp F hF hRecent e g hRead oldLabels old ho ho₀ y hyTail hy hyc hzero
      (I.erase i) hI' (fun J _ => stronglyMeasurable_markedResidualTest hC oldLabels old y (I.erase i) .even hg e J)
      hell hmoment (hN hs)]
  exact Finset.sum_congr rfl (fun J hJ => integral_congr_ae (ae_of_all _ (he i hs J hJ)))

theorem nodeWord_wrScalarAgreement {C : Conn G} {m : ℕ}
    (x : Node G) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (T : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T) (I J : Finset ℤ) :
    let y := nodeWord m x (Fin.init u) t
    C.z y.b 0 m y.v * entry (wr C y.b y.v m 0) m I J =
      residualWRWordCoefficient C x.chart x.v I J u (durationMap t) := by
  intro y
  have h := nodeWord_sameCuts C x hx hc hv u t T ht h₀ hT
  have hC := nodeWord_residualAgreement C x hx hc hv u t T ht h₀ hT
  rw [residualWRWordCoefficient,← hC.1,h.toAgreementD.wr_eq y.tame (tame_kernelLabels x.chart u)]

theorem integral_oddResidual_split {C : Conn G} {m : ℕ} (x : Node G) (I : Finset ℤ) (T : ℝ)
    (F : Column → (Fin (m+1) → HaarLabel G) × (Fin m → NNReal) → V)
    (hD : ∀ J ∈ Column.window m, Integrable
      (fun z => residualDRWordCoefficient C x.chart x.v I (J.move m) z.1 z.2 • F J z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m T)))
    (hW : ∀ J ∈ Column.window m, Integrable
      (fun z => residualWRWordCoefficient C x.chart x.v I (J.move m) z.1 z.2 • F J z)
      ((wordMeasure ν (m+1)).prod (durationMeasure m T))) :
    let ξ := (wordMeasure ν (m+1)).prod (durationMeasure m T)
    (∑ J ∈ Column.window m, ∫ z, residualWordCoefficient .odd C x.chart x.v I (J.move m) z.1 z.2 • F J z ∂ξ) =
      (∑ J ∈ Column.window m, ∫ z, residualDRWordCoefficient C x.chart x.v I (J.move m) z.1 z.2 • F J z ∂ξ) +
      (∑ J ∈ Column.window m, ∫ z, residualWRWordCoefficient C x.chart x.v I (J.move m) z.1 z.2 • F J z ∂ξ) := by
  intro ξ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  simp_rw [residualOdd_decomposition,add_smul]
  exact integral_add (hD J hJ) (hW J hJ)

end Bost.LocallyCompact.HaarWords
