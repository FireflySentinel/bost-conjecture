module

public import Bost.LocallyCompact.HaarProjectedTerminal
public import Bost.LocallyCompact.HaarNodeTimeline
public import Bost.LocallyCompact.HaarIterationIntegral
public import Bost.LocallyCompact.HaarWordComposition
public import Bost.LocallyCompact.HaarResidualLocality
public import Bost.LocallyCompact.HaarTerminalWindowReadout

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic Bost.An Bost.An.Ops Bost.An.Kernel
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 A V : Type*} {G : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "D" => TrivSqZeroExt ℝ V
local notation "T" p => haarPathSpace.nodeTree (HaarLabel.measure μ) nextFrame (HaarFamilyWeight.act (frameStateFamilyWeight α P p))

theorem wordDensity_frame (hP : P.representation (1 : BanachUnitization 𝕜 A) = 1)
    (p : B) (F : Node G → D) {m : ℕ} (x : Node G)
    (u : Fin m → HaarLabel G) (t : Fin m → ℝ) (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) :
    ((T p).wordDensity m x F (u,t)).snd =
      wordOperator α P p m u (F (nodeWord m x u (fun i => t i+x.v x.l))).snd := by
  induction m generalizing x with
  | zero =>
    change (F x).snd = _
    simp [wordOperator,groupEndpoint,wordCoeff,coefficient,endpoint,CovariantRepresentation.homogeneous,hP]
  | succ m ih =>
    let y := x.advance (nextFrame x.c (u 0)) (t 0+x.v x.l)
    let w : Fin m → ℝ := fun i => t i.succ-t 0
    have h : x.v x.l < t 0+x.v x.l := by linarith [h₀ 0]
    have hy : y.v y.l = t 0+x.v x.l := by
      change (x.advance (nextFrame x.c (u 0)) (t 0+x.v x.l)).v
        (x.advance (nextFrame x.c (u 0)) (t 0+x.v x.l)).l = _
      rw [Node.advance,dite_eq_left h]
      change x.times (t 0+x.v x.l) (x.l+1) = _
      rw [Node.times,ite_eq_right (by omega : ¬ x.l+1 ≤ x.l),
        show x.l+1-x.l-1 = (0:ℤ) by omega,Int.cast_zero,add_zero]
    have hmono : StrictMono w := fun i j hij =>
      sub_lt_sub_right (ht (show i.succ < j.succ from hij)) _
    have hw (i : Fin m) : 0 < w i := sub_pos.mpr (ht (Fin.succ_pos i))
    have ht' : (fun i => w i+y.v y.l) = Fin.tail (fun j => t j+x.v x.l) := by
      funext i
      simp only [hy,w,Fin.tail]
      ring
    change ((frameStateFamilyWeight α P p).act x.c (u 0)
      ((T p).wordDensity m y F (Fin.tail u,w))).snd = _
    rw [frameStateFamilyWeight_snd,ih y (Fin.tail u) w hmono hw,ht']
    conv_rhs => rw [← Fin.cons_self_tail u,wordOperator_cons_apply]
    rfl

theorem integrable_wordDensity_frame (hP : P.representation (1 : BanachUnitization 𝕜 A) = 1)
    (p : B) (F : Node G → D) (m : ℕ) (x : Node G) (L : ℝ)
    (hMeas : StronglyMeasurable (fun z : (Fin m → HaarLabel G) × (Fin m → ℝ) =>
      (F (nodeWord m x z.1 (fun i => z.2 i+x.v x.l))).snd))
    {M : ℝ} (hNorm : ∀ z : (Fin m → HaarLabel G) × (Fin m → ℝ),
      ‖(F (nodeWord m x z.1 (fun i => z.2 i+x.v x.l))).snd‖ ≤ M) :
    Integrable ((T p).wordDensity m x F)
      ((wordMeasure (HaarLabel.measure μ) m).prod (volume.restrict (orderedTimeSimplex m L))) := by
  let σ := (volume : Measure (Fin m → ℝ)).restrict (orderedTimeSimplex m L)
  let τ := (wordMeasure (HaarLabel.measure μ) m).prod σ
  letI : IsFiniteMeasure σ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_orderedTimeSimplex m L).measure_lt_top⟩
  cases m with
  | zero =>
    haveI : IsFiniteMeasure (wordMeasure (HaarLabel.measure μ) 0) := ⟨by simp [wordMeasure,Measure.pi_univ]⟩
    exact integrable_const (F x)
  | succ m =>
    let f := fun z : (Fin (m+1) → HaarLabel G) × (Fin (m+1) → ℝ) =>
      wordOperator α P p (m+1) z.1 (F (nodeWord (m+1) x z.1 (fun i => z.2 i+x.v x.l))).snd
    have hf : Integrable f τ := integrable_wordOperator_apply α P p σ (m+1) _ hMeas hNorm
    refine (frameInr.integrable_comp hf).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_orderedTime_strict (m+1) L)] with z hz
    apply TrivSqZeroExt.ext
    · change (0:ℝ) = ((T p).wordDensity (m+1) x F z).fst
      rw [HaarTransition.wordDensity,frameStateFamilyWeight_fst]
    · exact (wordDensity_frame α P hP p F x z.1 z.2 hz.1 hz.2).symm

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]

theorem residualNode_entry {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (p : B) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (hRecent : RecentScalarTest F) (e : V)
    (x : Node G) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    {m : ℕ} (u : Fin m → HaarLabel G) (t : Fin m → ℝ) (L : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m L)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0) (kind : ResidualKind)
    (hLong : let y := nodeWord m x u t; y.v 0+1 ≤ y.v y.l) :
    let y := nodeWord m x u t
    let a := match kind with
      | .even => R C y.b y.v m 0
      | .odd => S C y.b y.v m 0
    let U := projectedScalarInput α P hC hfinite p hp F hF e
    (C.z y.b 0 m y.v • ((-1:ℝ)^(m*I.card) •
      ((Gr.mapHom (algebraMap ℝ D) a * haarPathSpace.nodeCenter y U) (I ∪ future m)))).snd =
      ∑ J ∈ Column.window m, ∫ a,
        residualWordCoefficient kind C x.chart x.v I (J.move m) (Fin.snoc u a) (durationMap t) •
          (let j := space.colRow y.b y.tame y.v y.l (y.cuts.before y.hl) y.c J
           P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a)
             (F j.x (nextFrame j.c a) j.v j.I • e)) ∂HaarLabel.measure μ := by
  dsimp only
  let y := nodeWord m x u t
  let a := match kind with
    | .even => R C y.b y.v m 0
    | .odd => S C y.b y.v m 0
  let U := projectedScalarInput α P hC hfinite p hp F hF e
  change (C.z y.b 0 m y.v • ((-1:ℝ)^(m*I.card) •
    ((Gr.mapHom (algebraMap ℝ D) a * haarPathSpace.nodeCenter y U) (I ∪ future m)))).snd = _
  have hy : y.l = m := by
    rw [show y.l = x.l+m from (nodeWord_geometry x u t ht (by simpa only [hx,hv] using h₀)).2.1,hx,zero_add]
  rw [TrivSqZeroExt.snd_smul,
    projectedScalarInput_entry α P hC hfinite p hp F hF e hRecent y hy hLong I hI a,Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← integral_smul,← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have hu : Fin.init (Fin.snoc u g) = u := Fin.init_snoc _ _
  have hChart := nodeWord_residualAgreement C x hx hc hv (Fin.snoc u g) t L ht h₀ hT
  simp only [hu] at hChart
  have hscalar : C.z y.b 0 m y.v * entry a m I (J.move m) =
      residualWordCoefficient kind C x.chart x.v I (J.move m) (Fin.snoc u g) (durationMap t) := by
    change C.z y.b 0 m y.v * entry a m I (J.move m) =
      C.z (kernelLabels x.chart (Fin.snoc u g)) 0 m (kernelTimes x.v (durationMap t)) *
        entry (residualWordForm kind C x.chart x.v (Fin.snoc u g) (durationMap t)) m I (J.move m)
    rw [← hChart.1]
    cases kind
    · rw [← hChart.2.1]
    · rw [← hChart.2.2]
  rw [smul_smul,hscalar]

theorem residualNode_markedEntry [DecidableEq X] {C : Conn G} {o : X}
    (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
    (p : B) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (hRecent : RecentScalarTest F) (e : V)
    (g : MarkedWindow X → ℝ)
    (hRead : ∀ z : TerminalWindowChart (G := G) o,
      F z.history z.frame z.clock z.marks = if z.column.2.card = z.marks.card then g z.column else 0)
    {m l : ℕ} (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ) (ho : StrictMono old) (ho₀ : ∀ i, old i < 0)
    (x : Node G) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (u : Fin m → HaarLabel G) (t : Fin m → ℝ) (L : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m L)
    (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0) (kind : ResidualKind)
    (hLong : let y := nodeWord m x u t; y.v 0+1 ≤ y.v y.l)
    (hTime : 1 ≤ ∑ j, (durationMap t j:ℝ)) :
    let y := nodeWord m x u t
    let a := match kind with
      | .even => R C y.b y.v m 0
      | .odd => S C y.b y.v m 0
    let U := projectedScalarInput α P hC hfinite p hp F hF e
    (C.z y.b 0 m y.v • ((-1:ℝ)^(m*I.card) •
      ((Gr.mapHom (algebraMap ℝ D) a * haarPathSpace.nodeCenter y U) (I ∪ future m)))).snd =
      ∑ J ∈ Column.window m, ∫ a,
        let u' := Fin.snoc u a
        let K := J.move m
        let w := markedNormalizedWindow o oldLabels old x.v K u' (durationMap t)
        let b := residualWordCoefficient kind C x.chart x.v I K u' (durationMap t)
        (if w.2.card = K.card then b * g w else 0) •
          P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a) e ∂HaarLabel.measure μ := by
  rw [residualNode_entry α P hC hfinite p hp F hF hRecent e x hx hc hv u t L ht h₀ hT I hI kind hLong]
  refine Finset.sum_congr rfl fun J hJ => integral_congr_ae (ae_of_all _ fun a => ?_)
  have he := nodeWord_windowRead o oldLabels old ho ho₀ x hx hc hv (Fin.snoc u a) t L ht h₀ hT hTime J hJ F g hRead
  simp only [Fin.init_snoc,Fin.snoc_last] at he
  dsimp only at he ⊢
  rw [he,ContinuousLinearMap.map_smul_of_tower]
  split_ifs <;> simp only [smul_smul,zero_smul,smul_zero]

end Bost.LocallyCompact.HaarWords
