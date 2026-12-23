module

public import Bost.LocallyCompact.HaarRemainderWords
public import Bost.LocallyCompact.HaarIterationIntegral
public import Bost.LocallyCompact.HaarNodeTimeline
public import Bost.LocallyCompact.HaarTailWeighted

@[expose] public section

noncomputable section
open MeasureTheory PowerSeries Bost.An Bost.An.Ops Bost.An.Kernel
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {G A : Type} [Group G] [MeasurableSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {ν : Measure (HaarLabel G)} [SigmaFinite ν]
  {W : G → HaarLabel G → A →L[ℝ] A} {C : Conn G}

open haarPathSpace

local notation "T" => nodeTree ν nextFrame W
local notation "V" => relative C ν nextFrame W

def longTerminalValue (form : (ℤ → G) → (ℤ → ℝ) → Bost.An.Gr ℝ)
    (m : ℕ) (I : Finset ℤ) (u : V) (y : Node G) : A :=
  if y.l = m ∧ y.v 0 = 0 then
    (-1:ℤ)^(m*I.card) • (nodeIntegrand C 0 m u (form y.b y.v) y) (I ∪ future m)
  else 0

def tailTerminalValue (P : TailTerm) (m : ℕ) (I : Finset ℤ) (u : V) (y : Node G) : A :=
  longTerminalValue (fun b v => P.form C b v m 0) m I u y

private theorem tailTerminalValue_late (P : TailTerm) (m : ℕ) (I : Finset ℤ) (u : V) (y : Node G)
    (hy : (10:ℝ) ≤ y.v y.l) : tailTerminalValue P m I u y = 0 := by
  unfold tailTerminalValue longTerminalValue
  split_ifs with h <;> try rfl
  obtain ⟨hl,h₀⟩ := h
  have ht : 9 < len y.v 0 m := by
    rw [len,zero_add,h₀,sub_zero,← hl]
    linarith
  rw [P.off C y.b y.cuts.strict.monotone (Or.inr ht)]
  simp [nodeIntegrand]

theorem tailOperator_jointIntegral (P : TailTerm) (m : ℕ) (I : Finset ℤ) (u : V) (x : Node G)
    (hx : x.Tail) (hl : x.l = 0) (hv : x.v 0 = 0) (hI : ∀ i ∈ I, i ≤ 0)
    (hInt : ∀ k y, y.v y.l < 10 →
      Integrable (T.wordDensity k y (tailTerminalValue P m I u)) (T.wordTimeMeasure k y 10)) :
    nodeCenter x (coeff m (tailSeries (C := C) (μ := ν) (g := nextFrame) (W := W) P) u) I =
      ∫ z, T.wordDensity m x (tailTerminalValue P m I u) z
        ∂(wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)) := by
  have hI' : ∀ i ∈ I, i ≤ x.l := fun i hi => hl.symm ▸ hI i hi
  have he := (relativeHaarWord_iff.mp (relativeTail (C := C) (μ := ν) (g := nextFrame) (W := W) P m)) x hx u I hI'
  change T.Iter m x _ _ at he
  have he' := he.congr (G := tailTerminalValue P m I u) (fun y hy => by
    obtain ⟨hp,hl'⟩ := nodeReach hy
    have hly : y.l = m := by rw [hl',hl,zero_add]
    have hvy : y.v 0 = 0 := (hp.cuts 0 hl.ge).trans hv
    simp only [tailTerminalValue,longTerminalValue,hly,hvy,and_self,ite_true,hl,extra,future,zero_add])
  have hcut : ∀ y a t, T.time y < t → T.time (T.next y a t) = t :=
    fun y a t h => advance_lastTime y (nextFrame y.c a) h
  have hx' : T.time x < 10 := by change x.v x.l < 10; rw [hl,hv]; norm_num
  have h := HaarTransition.Iter.integral_ordered T hcut (tailTerminalValue_late P m I u) hInt hx' he'
  simpa only [HaarTransition.wordTimeMeasure,nodeTree,hl,hv,sub_zero] using h

theorem relativeWord_jointIntegral_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {m : ℕ} {Q : AddMonoid.End V} (form : (ℤ → G) → (ℤ → ℝ) → ℤ → Bost.An.Gr ℝ)
    (hQ : RelativeHaarWord m Q (fun l y => form y.b y.v l)) (I : Finset ℤ) (u : V) (x : Node G)
    (hx : x.Tail) (hl : x.l = 0) (hv : x.v 0 = 0) (hI : ∀ i ∈ I, i ≤ 0) (L : A →L[ℝ] U)
    (hoff : ∀ b v, Monotone v → 9 < len v 0 m → form b v 0 = 0)
    (hInt : Integrable (fun z => L (T.wordDensity m x (longTerminalValue (fun b v => form b v 0) m I u) z))
      ((wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)))) :
    L (nodeCenter x (Q u) I) =
      ∫ z, L (T.wordDensity m x (longTerminalValue (fun b v => form b v 0) m I u) z)
        ∂(wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)) := by
  have hI' : ∀ i ∈ I, i ≤ x.l := fun i hi => hl.symm ▸ hI i hi
  let F := longTerminalValue (fun b v => form b v 0) m I u
  have he := (relativeHaarWord_iff.mp hQ) x hx u I hI'
  change T.Iter m x _ _ at he
  have he' := he.congr (G := F) (fun y hy => by
    obtain ⟨hp,hl'⟩ := nodeReach hy
    have hly : y.l = m := by rw [hl',hl,zero_add]
    have hvy : y.v 0 = 0 := (hp.cuts 0 hl.ge).trans hv
    simp only [F,longTerminalValue,hly,hvy,and_self,ite_true,hl,extra,future,zero_add])
  have hlate (y : Node G) (hy : 10 ≤ T.time y) : F y = 0 := by
    change 10 ≤ y.v y.l at hy
    unfold F longTerminalValue
    split_ifs with h <;> try rfl
    have hT : 9 < len y.v 0 m := by rw [len,zero_add,h.2,sub_zero,← h.1]; linarith
    rw [hoff y.b y.v y.cuts.strict.monotone hT]
    simp [nodeIntegrand]
  have hcut : ∀ y a t, T.time y < t → T.time (T.next y a t) = t :=
    fun y a t h => advance_lastTime y (nextFrame y.c a) h
  have hx' : T.time x < 10 := by change x.v x.l < 10; rw [hl,hv]; norm_num
  have hξ : T.wordTimeMeasure m x 10 = (wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)) := by
    simp only [HaarTransition.wordTimeMeasure,nodeTree,hl,hv,sub_zero]
  have h := HaarTransition.Iter.integral_ordered_comp T hcut hlate L (hξ.symm ▸ hInt) hx' he'
  simpa only [hξ] using h

theorem tailOperator_jointIntegral_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (P : TailTerm) (m : ℕ) (I : Finset ℤ) (u : V) (x : Node G)
    (hx : x.Tail) (hl : x.l = 0) (hv : x.v 0 = 0) (hI : ∀ i ∈ I, i ≤ 0) (L : A →L[ℝ] U)
    (hInt : Integrable (fun z => L (T.wordDensity m x (tailTerminalValue P m I u) z))
      ((wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)))) :
    L (nodeCenter x (coeff m (tailSeries (C := C) (μ := ν) (g := nextFrame) (W := W) P) u) I) =
      ∫ z, L (T.wordDensity m x (tailTerminalValue P m I u) z)
        ∂(wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)) :=
  relativeWord_jointIntegral_comp (fun b v l => P.form C b v m l) (relativeTail P m) I u x hx hl hv hI L
    (fun b v hv hT => P.off C b hv (Or.inr hT)) hInt

theorem wrOperator_jointIntegral_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (m : ℕ) (I : Finset ℤ) (u : V) (x : Node G)
    (hx : x.Tail) (hl : x.l = 0) (hv : x.v 0 = 0) (hI : ∀ i ∈ I, i ≤ 0) (L : A →L[ℝ] U)
    (hInt : Integrable (fun z => L (T.wordDensity m x (longTerminalValue (fun b v => wr C b v m 0) m I u) z))
      ((wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)))) :
    let Q := ops C ν nextFrame W
    L (nodeCenter x ((∑ i ∈ Finset.range (m+1), Q.w i*Q.r (m-i)) u) I) =
      ∫ z, L (T.wordDensity m x (longTerminalValue (fun b v => wr C b v m 0) m I u) z)
        ∂(wordMeasure ν m).prod (volume.restrict (orderedTimeSimplex m 10)) := by
  intro Q
  exact relativeWord_jointIntegral_comp (fun b v l => wr C b v m l) (relativeWR m) I u x hx hl hv hI L
    (fun b v hv hT => wr_off C b hv (Or.inr hT)) hInt

theorem tailNode_scalarAgreement (P : TailTerm) (x : Node G) (hl : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (B : ℝ) (ht : StrictMono t) (ht₀ : ∀ i, 0 < t i)
    (hT : t ∈ orderedTimeSimplex m B) (I J : Finset ℤ) :
    let y := nodeWord m x (Fin.init u) t
    C.z y.b 0 m y.v * entry (P.form C y.b y.v m 0) m I J =
      tailWordCoefficient P C x.chart x.v I J u (durationMap t) := by
  let y := nodeWord m x (Fin.init u) t
  have he := nodeWord_sameCuts C x hl hc hv u t B ht ht₀ hT
  have hz := congrArg Real.exp (he.toAgreementD.toAgreement.logZ 0 m le_rfl (by positivity) le_rfl)
  exact congrArg₂ (· * ·) hz
    (congrArg (fun V => entry V m I J) (P.same C he y.tame (tame_kernelLabels x.chart u)))

end Bost.LocallyCompact.HaarWords
