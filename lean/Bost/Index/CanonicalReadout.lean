module

public import Bost.Index.WindowCanonical

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Classical NNReal ENNReal Matrix.Norms.Operator

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Timeline
  Bost.LocallyCompact.HaarWords

section Rows

variable {X : Type*} [DecidableEq X] [MetricSpace X] [DiscreteTopology X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] {o : X}

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowLength_of_window (y : RowIndex o) (p : Timeline X)
    (h : y.val.1.val = windowCoordinates o p) : rowLength y = p.cuts.length := congrArg (fun x : WindowCoordinates X => x.2.1) h

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem chartLabel_eq_rowLabel (y : RowIndex o) (p : Timeline X)
    (h : y.val.1.val = windowCoordinates o p) : chartLabel p = rowLabel y := by
  have hn := rowLength_of_window y p h
  have hInit (j : Fin (rowLength y+1)) : rowInitial y j =
      if j.val = 0 then p.initial else (p.cuts[j.val-1]?.getD (0,p.initial)).2 := by
    refine Fin.cases ?_ (fun r => ?_) j
    · simp only [rowInitial,Fin.cons_zero,Fin.val_zero,ite_true,h,windowCoordinates]
    · have hr : r.val < p.cuts.length := by have := r.isLt; omega
      simp only [rowInitial,Fin.cons_succ,Fin.val_succ,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,h,windowCoordinates,
        List.getElem?_eq_getElem hr,Option.getD_some]
  funext i
  rw [rowLabel,hInit]
  simp only [chartLabel,hn]
  by_cases hN : p.cuts.length = 0
  · have hNil : p.cuts = [] := List.length_eq_zero_iff.mp hN
    simp [hNil]
  by_cases hi : 0 < (p.cuts.length:ℤ)+i
  · have hmin : min p.cuts.length ((p.cuts.length:ℤ)+i).toNat ≠ 0 := by omega
    simp only [ite_eq_left hi,ite_eq_right hmin]
  · rw [ite_eq_right hi,show ((p.cuts.length:ℤ)+i).toNat = 0 by omega]
    simp

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem chartClock_eq_rowEvalClock (y : RowIndex o) (p : Timeline X)
    (h : y.val.1.val = windowCoordinates o p) : chartClock p = rowEvalClock y := by
  have hn := rowLength_of_window y p h
  have hp (c : ℝ × X) (hc : c ∈ p.cuts) : -1 < c.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have hh := y.val.1.property.1 i (by change i < rowLength y; rw [hn]; exact hi)
    rw [h] at hh
    simpa only [windowCoordinates,List.getElem?_eq_getElem hi,Option.getD_some] using hh.1
  funext i
  by_cases hi : 0 ≤ i
  · rcases eq_or_lt_of_le hi with rfl|hi
    · rw [chartClock_zero,rowEvalClock_zero]
    · rw [chartClock_nonnegative p hi.le,ite_eq_right hi.ne',rowEvalClock,ite_eq_right hi.not_ge]
  · by_cases hj : -(p.cuts.length:ℤ) ≤ i
    · let r := (i+p.cuts.length).toNat
      have hr : r < p.cuts.length := by dsimp [r]; omega
      have he : i = (r:ℤ)-p.cuts.length := by dsimp [r]; omega
      rw [he,chartClock_at_cut p r hr,rowEvalClock,ite_eq_left (by omega),rowTimes,ite_eq_right (by omega),hn,ite_eq_left (by omega),h]
      simp only [windowCoordinates,sub_add_cancel,Int.toNat_natCast,List.getElem?_eq_getElem hr,Option.getD_some]
    · rw [chartClock_tail p (by omega) hp,rowEvalClock,ite_eq_left (by omega),rowTimes,ite_eq_right hi,hn,ite_eq_right hj]

omit [DecidableEq X] [MetricSpace X] [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem chartMarks_eq_rowMarks (y : RowIndex o) (p : Timeline X)
    (h : y.val.1.val = windowCoordinates o p) :
    chartMarks p y.val.2 = rowMarks y := by
  rw [chartMarks,rowMarks,rowLength_of_window y p h]

end Rows

open Bost.LocallyCompact.HaarWords
  Bost.LocallyCompact.VectorKernelSampling Bost.Bounds Bost.Analytic

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  {K : Type*} [Fintype K] [DecidableEq K]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "M" => Matrix K K B
local instance canonicalReadoutRealAlgebra : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ 𝕜 _

variable {X : Type*} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]
  [DiscreteTopology X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X] [MeasurableSingletonClass X] [Countable X]

omit [MeasurableSingletonClass X] in
omit [IsIsometricSMul G X] in
theorem terminalReadout_of_canonical (p : M) (hp : p*p = p) {o : X} (σ : X → G) (hσ : ∀ x, σ x • o = x) (C : Conn G)
    {f : Setting.Form X M} {g : RowIndex o → M}
    (hf : Setting.WindowLocal f) (hRecent : Setting.RecentOnOpenCuts f)
    (hErase : Setting.ErasesWindowClock f) (hTrans : Setting.TranslatedOnOpenCuts f)
    (hRow : ∀ y, f (rowLabel y) (rowEvalClock y) (rowMarks y) = g y) :
    TerminalReadout α p hp σ hσ C f g := by
  intro y m u t hpos hT hLong J hJ
  let S := haarSetting α p hp σ hσ C
  let w := kernelTimes (rowTimes y) t
  let T := ∑ j, (t j:ℝ)
  let v : ℤ → ℝ := fun i => w (i+m)-T
  let pth := normalizedWindow (labelKey o (fun _ : Fin 1 => o) u) (fun _ : Fin 0 => (0:ℝ)) t
  have hLen : pth.cuts.length = m := by simp [pth,normalizedWindow,length_starts]
  have hm : 0 < m := by
    by_contra! h
    let : IsEmpty (Fin m) := ⟨fun i => by have := i.isLt; omega⟩
    have he : (∑ j, (t j:ℝ)) = 0 := Finset.sum_eq_zero fun i _ => isEmptyElim i
    linarith
  have hw₀ : w 0 = 0 := by simp [w,kernelTimes,Bost.An.Rows.extendT]
  have hw_m : w m = T := by
    have e := kernelTimes_length (rowTimes y) t
    simpa only [Kernel.len,zero_add,show kernelTimes (rowTimes y) t 0 = 0 from hw₀,sub_zero] using e
  have hw : OpenCuts w := by
    have hEq : kernelTimes (rowEvalClock y) t = w := by
      funext i
      by_cases hi : i ≤ 0
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_true,rowEvalClock,rowTimes,le_refl]
      · simp only [w,kernelTimes,Bost.An.Rows.extendT,hi,ite_false]
    rw [← hEq]
    exact openCuts_kernelTimes _ (rowEvalClock_openCuts y) t hpos hT
  have hv₀ : v 0 = 0 := by simp [v,hw_m]
  have hv : OpenCuts v := by
    rw [show v = translate (w ∘ Reidx.shift (m:ℤ)) (-T) from by funext i; change w (i+m)-T = w (i+m)+(-T); ring]
    exact Setting.openCuts_translate (Setting.openCuts_shift hw m (by omega)) _
  have hS : pth.cuts.Pairwise (fun c d => c.1 < d.1) :=
    normalizedWindow_pairwise _ _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hpos
  have hGet (i : Fin m) : pth.cuts[i.val]'(by rw [hLen]; exact i.isLt) =
      (w i.val-T,(groupEndpoint (m+1) u)⁻¹ • addedLabels o u i) := by
    have h := normalizedHaarWindow_getElem o (fun _ : Fin 1 => o) (fun _ : Fin 0 => (0:ℝ)) (rowTimes y) u t i
    simpa only [Nat.zero_add] using h
  have hNeg (c : ℝ × X) (hc : c ∈ pth.cuts) : c.1 < 0 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    let j : Fin m := ⟨i,by rw [hLen] at hi; exact hi⟩
    have he := hGet j
    rw [show pth.cuts[i] = (w i-T,(groupEndpoint (m+1) u)⁻¹ • addedLabels o u j) from he]
    linarith [hw.strict (show (i:ℤ) < m by rw [hLen] at hi; omega)]
  have hc := chartClock_openCuts pth hS hNeg
  let j₀ : ℤ := -(m:ℤ)
  have hEarly : v j₀ ≤ v 0-1 := by
    change w (-(m:ℤ)+m)-T ≤ v 0-1
    rw [neg_add_cancel,hw₀,hv₀]
    linarith
  have hEarly' : chartClock pth j₀ ≤ chartClock pth 0-1 := by
    rw [chartClock_zero,show j₀ = ((0:ℕ):ℤ)-pth.cuts.length by simp [j₀,hLen],
      chartClock_at_cut pth 0 (by rw [hLen]; exact hm)]
    have h := hGet ⟨0,hm⟩
    rw [h]
    change w 0-T ≤ 0-1
    rw [hw₀]
    linarith
  have hClock (i : ℤ) (hi : j₀ < i) (hi₀ : i ≤ 0) : v i = chartClock pth i := by
    by_cases h0 : i = 0
    · simp [h0,hv₀,chartClock_zero]
    · let r : Fin m := ⟨(i+m).toNat,by dsimp [j₀] at hi; omega⟩
      have hr : (r.val:ℤ) = i+m := by dsimp [r,j₀] at *; omega
      have he : i = (r.val:ℤ)-pth.cuts.length := by rw [hr,hLen]; ring
      rw [he,chartClock_at_cut pth r.val (by rw [hLen]; exact r.isLt),hGet r]
      change w ((r.val:ℤ)-pth.cuts.length+m)-T = w r.val-T
      rw [hLen,sub_add_cancel]
  have htot : S.W.total u = groupEndpoint (m+1) u := by
    change ((List.ofFn fun j => HaarLabel.groupValue (u j)).take (m+1)).prod = _
    rw [List.take_of_length_le (by rw [List.length_ofFn]),groupEndpoint,groupValue_endpoint_prod,List.map_ofFn]
    rfl
  have hLab (i : ℤ) (hi : j₀ < i) (hi₀ : i ≤ 0) : S.col (rowLabel y) u i = chartLabel pth i := by
    let r : Fin m := ⟨(i+m-1).toNat,by dsimp [j₀] at hi; omega⟩
    have hr : (r.val:ℤ) = i+m-1 := by dsimp [r,j₀] at *; omega
    have he : i = (r.val:ℤ)-pth.cuts.length+1 := by rw [hr,hLen]; ring
    rw [he,chartLabel_after_cut pth r.val (by rw [hLen]; exact r.isLt),hGet r]
    rw [← he,Concat.col_apply,htot]
    have hh := ext_haar_coset α p hp σ hσ C y u (i+m) (by omega)
    change σ (S.ext (rowLabel y) u (i+m)) • o = _ at hh
    rw [hσ,show i+(m:ℤ) = (r.val:ℤ)+1 by omega,kernelLabels_eq_added o (rowHistory σ y) u r] at hh
    rw [show i+(m:ℤ) = (r.val:ℤ)+1 by omega,hh]
  let I := J.image (·-(m:ℤ))
  have hI (i : ℤ) (hi : i ∈ I) : j₀ < i ∧ i < 0 := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have h := Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hk)
    dsimp [j₀]; omega
  have hL := Concat.jumps_col S (finiteJumps_rowLabel y) u
  have hTrans' := hTrans (S.col (rowLabel y) u) (w ∘ Reidx.shift m) hL (Setting.openCuts_shift hw m (by omega)) (-T)
  have hvEq : translate (w ∘ Reidx.shift (m:ℤ)) (-T) = v := by funext i; change w (i+m)+(-T) = w (i+m)-T; ring
  rw [hvEq] at hTrans'
  have hEq := hf (S.col (rowLabel y) u) (chartLabel pth) v (chartClock pth) j₀ hL (chartLabel_finiteJumps pth)
    hv hc (by dsimp [j₀]; omega) hEarly hEarly' hLab hClock
  have hcan := Setting.read_canonical_window hf hRecent hErase pth hS hNeg I (fun i hi => (hI i hi).2)
  change f (S.col (rowLabel y) u) (w ∘ Reidx.shift m) I = _
  rw [← hTrans',hEq,hcan]
  let q := reduceWindow (-1) 0 pth
  let z := readRow o m J (u,t)
  have hread : rowEmbed z = (windowCoordinates o q,windowMarks J (fun i => kernelTimes 0 t i-T) (windowCoordinates o q)) := by
    change readWindow o m J (u,t) = _
    unfold readWindow
    rw [ite_eq_left ⟨⟨hLong,hpos⟩,fun i hi => (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hi)).1⟩]
    rfl
  have hCoord : z.val.1.val = windowCoordinates o q := congrArg Prod.fst hread
  have hMark : z.val.2 = windowMarks I (chartClock pth) (windowCoordinates q.initial q) := by
    rw [show z.val.2 = _ from congrArg (fun a : MarkedWindow X => a.2) hread]
    ext r
    simp only [mem_windowMarks,windowCoordinates]
    constructor
    · rintro ⟨hr,i,hi,he⟩
      have hi' : i-m ∈ I := Finset.mem_image_of_mem (·-(m:ℤ)) hi
      have hh := hI _ hi'
      have ht' := hClock (i-m) hh.1 hh.2.le
      change w (i-m+m)-T = chartClock pth (i-m) at ht'
      rw [sub_add_cancel] at ht'
      have hktime : kernelTimes 0 t i = w i := by
        have hi₀ := (Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hi)).1
        simp [w,kernelTimes,Bost.An.Rows.extendT,ite_eq_right hi₀.not_ge]
      refine ⟨hr,i-m,hi',?_⟩
      rw [← ht',← hktime,he,List.getElem?_eq_getElem hr,Option.getD_some]
      rfl
    · rintro ⟨hr,i,hi,he⟩
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      have hh := Finset.mem_Ioo.mp (Finset.mem_powerset.mp hJ hk)
      have ht' := hClock (k-m) (by dsimp [j₀]; omega) (by omega)
      change w (k-m+m)-T = chartClock pth (k-m) at ht'
      rw [sub_add_cancel] at ht'
      have hktime : kernelTimes 0 t k = w k := by simp [w,kernelTimes,Bost.An.Rows.extendT,ite_eq_right hh.1.not_ge]
      refine ⟨hr,k,hk,?_⟩
      rw [hktime,ht',he,List.getElem?_eq_getElem hr,Option.getD_some]
      rfl
  change (if (windowMarks I (chartClock pth) (windowCoordinates q.initial q)).card = I.card then
      f (chartLabel q) (chartClock q) (chartMarks q (windowMarks I (chartClock pth) (windowCoordinates q.initial q))) else 0) =
    if z.val.2.card = J.card then g z else 0
  rw [← hMark,show I.card = J.card from Finset.card_image_of_injective _ (fun _ _ h => by omega),
    chartLabel_eq_rowLabel z q hCoord,chartClock_eq_rowEvalClock z q hCoord,chartMarks_eq_rowMarks z q hCoord,hRow]

end Bost.Index
