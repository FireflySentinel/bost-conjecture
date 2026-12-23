module

public import Bost.LocallyCompact.HaarWindowCutGeometry
public import Bost.LocallyCompact.HaarWindowProbe
public import Bost.LocallyCompact.HaarNodeTimeline
public import Bost.An.Ops.Window

@[expose] public section

noncomputable section
open Set MeasureTheory Bost.An Bost.An.Ops

namespace Bost.LocallyCompact.HaarWords

open Timeline

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [DecidableEq X] [MulAction G X]

theorem nodeWord_terminalFrame {m : ℕ} (x : Node G) (hx : x.l = 0) (hc : x.c = 1)
    (hv : x.v 0 = 0) (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) :
    nextFrame (nodeWord m x (Fin.init u) t).c (u (Fin.last m)) = groupEndpoint (m+1) u := by
  have h := (nodeWord_geometry x (Fin.init u) t ht (by simpa only [hx,hv] using h₀)).2.2.2.2
  rw [nextFrame,h,hc,one_mul,groupEndpoint,groupValue_endpoint_prod,listGroups_init,List.prod_append]
  simp only [List.prod_cons,List.prod_nil,mul_one]

theorem nodeWord_terminalWindow {m l : ℕ} (o a : X) (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ)
    (x : Node G) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (T : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T)
    (hlong : 1 ≤ ∑ j, (durationMap t j:ℝ)) (J : Column) (hJ : J ∈ Column.window m) :
    let y := nodeWord m x (Fin.init u) t
    let r := space.colRow y.b y.tame y.v y.l (y.cuts.before y.hl) y.c J
    let c := nextFrame r.c (u (Fin.last m))
    let p := normalizedWindow (labelKey o oldLabels u) old (durationMap t)
    (∀ᵐ s ∂volume, s ∈ Ioo (-1:ℝ) 0 →
      Bost.An.Cn.ev (cosetIndicator o a c) (Bost.An.Cn.stepP r.v r.x.b (r.v 0) s) = labelTest a (p.sample s)) ∧
    (∀ i ∈ J.val, (r.v i-r.v 0,c⁻¹ • (r.x.b i • o),c⁻¹ • (r.x.b (i+1) • o)) ∈
      cutLabels p.initial p.cuts) ∧
    (windowCoordinates o (reduceWindow (-1) 0 p),
      windowMarks J.val (fun i => r.v i-r.v 0) (windowCoordinates o (reduceWindow (-1) 0 p))) =
      markedNormalizedWindow o oldLabels old x.v (J.move m) u (durationMap t) := by
  intro y r c p
  obtain ⟨hl,_,hvlast⟩ := nodeWord_terminalTimes x hx hc hv u t T ht h₀ hT
  have hcoord := nodeWord_kernelCoordinates x hx hc hv u t T ht h₀ hT
  have hclock (i : ℤ) : r.v i = y.v (i+m)-y.v m := by
    change y.v (i+y.l)-y.v (0+y.l) = _
    rw [hl,zero_add]
  have hhist (i : ℤ) (hi : i ≤ 0) : r.x.b i = y.b (i+m) := by
    change y.b (min i 0+y.l) = _
    rw [hl,min_eq_left hi]
  have hv₀ : r.v 0 = 0 := by rw [hclock,zero_add,sub_self]
  have hc' : c = groupEndpoint (m+1) u := nodeWord_terminalFrame x hx hc hv u t ht h₀
  have hJmove := (Column.mem_window m J).mp hJ
  have hcoordJ (i : ℤ) (hi : i ∈ J.val) :
      r.v i-r.v 0 = kernelTimes x.v (durationMap t) (i+m)-(∑ j, (durationMap t j:ℝ)) := by
    rw [hv₀,sub_zero,hclock,hvlast,(hcoord _ (by have := J.property i hi; omega)).2]
  refine ⟨?_,?_,?_⟩
  · rw [hc']
    refine normalizedHaarWindow_profile o a oldLabels old x.v r.v u (durationMap t) r.x
      (fun i j hij => by rw [hclock,hclock]; exact sub_le_sub_right (y.cuts.strict.monotone (by omega)) _)
      hv₀ hlong ?_ ?_
    · intro i
      rw [hclock,sub_add_cancel,hvlast,(hcoord _ (by exact_mod_cast i.isLt.le)).2]
    · intro i
      rw [hhist _ (by have := i.isLt; omega),show ((i.val:ℤ)-m+1)+m = (i.val:ℤ)+1 by omega,
        (hcoord _ (by have := i.isLt; omega)).1,kernelLabels_eq_added]
  · intro i hi
    have hmem := Finset.mem_Ioo.mp (hJmove (Finset.mem_image_of_mem (· + (m:ℤ)) hi))
    have hi' := J.property i hi
    rw [hcoordJ i hi,hc',hhist i hi'.le,hhist (i+1) (by omega),
      show i+1+(m:ℤ) = i+m+1 by omega,(hcoord _ (by omega)).1,(hcoord _ (by omega)).1]
    exact normalizedHaarWindow_cutLabels o oldLabels old x.chart x.v u (durationMap t) (i+m) hmem.1 hmem.2
  · let w := windowCoordinates o (reduceWindow (-1) 0 p)
    apply Prod.ext rfl
    change windowMarks J.val (fun i => r.v i-r.v 0) w =
      windowMarks (J.move m) (fun i => kernelTimes x.v (durationMap t) i-∑ j, (durationMap t j:ℝ)) w
    ext j
    simp only [mem_windowMarks,Column.move,Finset.mem_image]
    constructor
    · rintro ⟨hj,i,hi,he⟩
      exact ⟨hj,i+m,⟨i,hi,rfl⟩,(hcoordJ i hi).symm.trans he⟩
    · rintro ⟨hj,i,⟨k,hk,rfl⟩,he⟩
      exact ⟨hj,k,hk,(hcoordJ k hk).trans he⟩

variable [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

theorem nodeWord_windowRead {m l : ℕ} (o : X) (oldLabels : Fin (l+1) → X) (old : Fin l → ℝ)
    (ho : StrictMono old) (ho₀ : ∀ i, old i < 0)
    (x : Node G) (hx : x.l = 0) (hc : x.c = 1) (hv : x.v 0 = 0)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → ℝ) (T : ℝ)
    (ht : StrictMono t) (h₀ : ∀ i, 0 < t i) (hT : t ∈ orderedTimeSimplex m T)
    (hlong : 1 ≤ ∑ j, (durationMap t j:ℝ)) (J : Column) (hJ : J ∈ Column.window m)
    (F : State G ℝ) (g : MarkedWindow X → ℝ)
    (hF : ∀ z : TerminalWindowChart (G := G) o,
      F z.history z.frame z.clock z.marks = if z.column.2.card = z.marks.card then g z.column else 0) :
    let y := nodeWord m x (Fin.init u) t
    let r := space.colRow y.b y.tame y.v y.l (y.cuts.before y.hl) y.c J
    let w := markedNormalizedWindow o oldLabels old x.v (J.move m) u (durationMap t)
    F r.x (nextFrame r.c (u (Fin.last m))) r.v J.val = if w.2.card = (J.move m).card then g w else 0 := by
  intro y r w
  let p := normalizedWindow (labelKey o oldLabels u) old (durationMap t)
  let c := nextFrame r.c (u (Fin.last m))
  have hpos (i : Fin m) : (0:ℝ) < durationMap t i := by
    rw [durationMap,NNReal.coe_pos,Real.toNNReal_pos]
    by_cases h : i.val = 0
    · simpa only [previousTime,h,ite_true,sub_zero] using h₀ i
    · simpa only [previousTime,h,ite_false] using
        sub_pos.mpr (ht (show (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m) < i from by
          change i.val-1 < i.val
          omega))
  let z : TerminalWindowChart (G := G) o :=
    { history := r.x
      frame := c
      clock := r.v
      marks := J.val
      timeline := p
      ordered := normalizedWindow_pairwise _ old _ ho ho₀ hpos
      profile := fun a => (nodeWord_terminalWindow o a oldLabels old x hx hc hv u t T ht h₀ hT hlong J hJ).1
      negative := fun i hi => (J.property i hi).ne
      orderedMarks := fun i _ j _ hij => by
        change (y.v (i+y.l)-y.v (0+y.l))-(y.v (0+y.l)-y.v (0+y.l)) <
          (y.v (j+y.l)-y.v (0+y.l))-(y.v (0+y.l)-y.v (0+y.l))
        exact sub_lt_sub_right (sub_lt_sub_right (y.cuts.strict (by omega)) _) _
      cut := (nodeWord_terminalWindow o o oldLabels old x hx hc hv u t T ht h₀ hT hlong J hJ).2.1 }
  have hz : z.column = w := (nodeWord_terminalWindow o o oldLabels old x hx hc hv u t T ht h₀ hT hlong J hJ).2.2
  have hcard : (J.move m).card = J.val.card := by
    rw [Column.move,Finset.card_image_of_injective]
    exact add_left_injective _
  rw [show F r.x c r.v J.val = _ from hF z,hz,hcard]

end Bost.LocallyCompact.HaarWords
