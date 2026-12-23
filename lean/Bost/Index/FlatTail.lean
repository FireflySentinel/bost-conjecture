module

public import Bost.Index.FlatRows

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Bost.Index

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact Bost.LocallyCompact.HaarWords Timeline

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X]
  [DecidableEq X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem groupEndpoint_cons (a : HaarLabel G) {m : ℕ} (u : Fin m → HaarLabel G) :
    groupEndpoint (m+1) (Fin.cons a u) = HaarLabel.groupValue a * groupEndpoint m u := by
  simp only [groupEndpoint,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,endpoint,HaarLabel.groupValue_mul]

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X] [Countable X] [DecidableEq X] [DiscreteTopology X] [ContinuousSMul G X] [IsIsometricSMul G X] in
theorem addedLabels_cons (o : X) (a : HaarLabel G) {m : ℕ} (u : Fin m → HaarLabel G) (i : Fin m) :
    addedLabels o (Fin.cons a u) i = HaarLabel.groupValue a • (wordPrefix u ⟨i.val,by omega⟩ • o) := by
  unfold addedLabels wordPrefix
  have he : (fun j : Fin (i.val+1) => (Fin.cons (α := fun _ : Fin (m+1) => HaarLabel G) a u) (⟨j.val,by omega⟩ : Fin (m+1))) =
      Fin.cons a (fun j : Fin i.val => u ⟨j.val,by omega⟩) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · let j' : Fin m := ⟨j.val,by omega⟩
      change (Fin.cons (α := fun _ : Fin (m+1) => HaarLabel G) a u) j'.succ = u j'
      rw [Fin.cons_succ]
  rw [he,groupEndpoint_cons,mul_smul]

omit [IsIsometricSMul G X] in
omit [T2Space G] in
omit [MeasurableSingletonClass X] in
theorem markedNormalizedWindow_cons (o : X) {m : ℕ} (a b : HaarLabel G) (u : Fin m → HaarLabel G)
    (J : Finset ℤ) (t : Fin m → NNReal) (hJ : ∀ i ∈ J, 0 < i) (hT : 1 ≤ ∑ j, (t j:ℝ)) :
    markedNormalizedWindow o (fun _ : Fin 1 => o) (fun _ : Fin 0 => 0) 0 J (Fin.cons a u) t =
      markedNormalizedWindow o (fun _ : Fin 1 => o) (fun _ : Fin 0 => 0) 0 J (Fin.cons b u) t := by
  let a₀ := HaarLabel.groupValue a
  let b₀ := HaarLabel.groupValue b
  let x := fun _ : Fin 1 => a₀ • o
  let y := fun _ : Fin 1 => b₀ • o
  rw [markedNormalizedWindow_eq_of_long o (fun _ : Fin 1 => o) x (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0) 0 0 J hJ _ t (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hT,
      markedNormalizedWindow_eq_of_long o (fun _ : Fin 1 => o) y (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0) 0 0 J hJ _ t (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hT]
  have hkey : (labelKey o x (Fin.cons a u)).2 = (labelKey o y (Fin.cons b u)).2 := by
    apply Prod.ext
    · funext i
      simp only [labelKey,x,y,groupEndpoint_cons,mul_inv_rev,mul_smul,a₀,b₀,inv_smul_smul]
    · funext i
      simp only [labelKey,groupEndpoint_cons,mul_inv_rev,mul_smul,addedLabels_cons,inv_smul_smul]
  have hlen (v : Fin m → X) : Segments.length (List.ofFn fun j => (t j,v j)) = ∑ j, (t j:ℝ) := by
    simp [Segments.length,List.map_ofFn,List.sum_ofFn]
  have hwin : normalizedWindow (labelKey o x (Fin.cons a u)) (fun _ : Fin 0 => 0) t =
      normalizedWindow (labelKey o y (Fin.cons b u)) (fun _ : Fin 0 => 0) t := by
    simp only [normalizedWindow,hlen,hkey,List.ofFn_zero,List.nil_append]
  simp only [markedNormalizedWindow,hwin]

omit [IsIsometricSMul G X] in
omit [T2Space G] in
omit [MeasurableSingletonClass X] in
theorem readRow_cons (o : X) {m : ℕ} (a b : HaarLabel G) (u : Fin m → HaarLabel G)
    (J : WordMark m) (t : Fin m → NNReal) :
    readRow o m J.val (Fin.cons a u,t) = readRow o m J.val (Fin.cons b u,t) := by
  have hJ : ∀ i ∈ J.val, 0 < i := fun i hi => (Finset.mem_Ioo.mp (Finset.mem_powerset.mp J.property hi)).1
  have he : readWindow o m J.val (Fin.cons a u,t) = readWindow o m J.val (Fin.cons b u,t) := by
    by_cases h : (Fin.cons a u,t) ∈ LongSet m
    · have h' : (Fin.cons b u,t) ∈ LongSet m := h
      unfold readWindow
      rw [ite_eq_left ⟨h,hJ⟩,ite_eq_left ⟨h',hJ⟩]
      exact markedNormalizedWindow_cons o a b u J.val t hJ h.1
    · have h' : (Fin.cons b u,t) ∉ LongSet m := h
      simp [readWindow,h,h']
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst he
  · change (readWindow o m J.val (Fin.cons a u,t)).2 = (readWindow o m J.val (Fin.cons b u,t)).2
    exact congrArg Prod.snd he

omit [IsIsometricSMul G X] in
omit [T2Space G] in
omit [MeasurableSingletonClass X] in
theorem markedCoefficient_flat_initial_cons (o : X) (σ : X → G) {C : Conn G} (hC : Flat C)
    (n ζ κ b : ℝ) (m : ℕ) (J : WordMark m) (a a' : HaarLabel G) (u : Fin m → HaarLabel G) (t : Fin m → NNReal) :
    rowCoefficient σ C .even n ζ κ b m J (initialRow o,(Fin.cons a u,t))*Real.exp (b*totalLength (displacement o) (m+1) (Fin.cons a u)) =
      rowCoefficient σ C .even n ζ κ b m J (initialRow o,(Fin.cons a' u,t))*Real.exp (b*totalLength (displacement o) (m+1) (Fin.cons a' u)) := by
  have hread := readRow_cons o a a' u J t
  have hco : residualWordCoefficient .even C (rowHistory σ (initialRow o)) (rowTimes (initialRow o))
      (rowMarks (initialRow o)) J.val (Fin.cons a u) t = residualWordCoefficient .even C (rowHistory σ (initialRow o))
      (rowTimes (initialRow o)) (rowMarks (initialRow o)) J.val (Fin.cons a' u) t := by
    have hZ (x : ℤ → G) (v : ℤ → ℝ) : C.logZ x 0 m v = 0 := by simp [Conn.logZ,Conn.theta,hC _]
    simp only [residualWordCoefficient,residualWordForm,hZ,Real.exp_zero,one_mul]
    rw [hC.R_const _ _ _ _ _ 0 (fun i hi => rfl)]
  by_cases h : (Fin.cons a u,t) ∈ LongSet m ∧ (readRow o m J.val (Fin.cons a u,t)).val.2.card = J.val.card
  · have h' : (Fin.cons a' u,t) ∈ LongSet m ∧ (readRow o m J.val (Fin.cons a' u,t)).val.2.card = J.val.card := by
      exact ⟨h.1,by rw [← hread]; exact h.2⟩
    unfold rowCoefficient
    dsimp only
    rw [ite_eq_left h,ite_eq_left h',hread,hco,Real.exp_sub,Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  · have h' : ¬ ((Fin.cons a' u,t) ∈ LongSet m ∧ (readRow o m J.val (Fin.cons a' u,t)).val.2.card = J.val.card) := by
      intro hz
      exact h ⟨hz.1,by rw [hread]; exact hz.2⟩
    unfold rowCoefficient
    dsimp only
    rw [ite_eq_right h,ite_eq_right h',zero_mul,zero_mul]

end Bost.Index
