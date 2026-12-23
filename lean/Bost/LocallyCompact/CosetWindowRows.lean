module

public import Bost.LocallyCompact.CosetReducedCutLabels
public import Bost.LocallyCompact.CosetCylinderCoordinates
public import Bost.An.Ops.State
public import Bost.An.Conn.Path

@[expose] public section

noncomputable section
open Set Bost.An.Ops Bost.An.Cn

namespace Bost.LocallyCompact.Timeline

variable {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]

def windowSlot (w : WindowCoordinates X) (i : ℤ) : ℕ :=
  min w.2.1 (i+(w.2.1:ℤ)).toNat

def windowHistory (w : WindowCoordinates X) (lift : X → G) : History G where
  b i := lift (beforeWindowCut w (windowSlot w i))
  tame := (Set.finite_Ico (-(w.2.1:ℤ)) 0).subset fun i hi => by
    by_contra h
    have he : windowSlot w i = windowSlot w (i+1) := by
      simp only [Set.mem_Ico,not_and_or,not_le,not_lt] at h
      rcases h with h|h
      · simp only [windowSlot,show (i+(w.2.1:ℤ)).toNat = 0 by omega,
          show (i+1+(w.2.1:ℤ)).toNat = 0 by omega]
      · exact (min_eq_left (by omega)).trans (min_eq_left (by omega)).symm
    exact hi (congrArg (fun n => lift (beforeWindowCut w n)) he)
  tail i hi := by
    unfold windowSlot
    rw [min_eq_left (by omega),min_eq_left (by omega)]

def windowClock (w : WindowCoordinates X) (i : ℤ) : ℝ :=
  if 0 ≤ i then 0 else if i+(w.2.1:ℤ) < 0 then (i:ℝ)-1 else (w.2.2 ((i+(w.2.1:ℤ)).toNat)).1

omit [DecidableEq X] in
theorem windowClock_ordered (o : X) (w : ReducedWindow o) : Ordered (windowClock w.val) := by
  let n := w.val.2.1
  constructor
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · have h0 : windowClock w.val 0 = 0 := by simp [windowClock]
      rw [h0]
      change windowClock w.val (-1) < 0
      simp only [windowClock,show ¬ 0 ≤ (-1:ℤ) by omega,ite_false]
      split_ifs with h
      · norm_num
      · exact (w.property.1 _ (show ((0-1 : ℤ)+(n:ℤ)).toNat < n by omega)).2
    · rw [windowClock,windowClock,ite_eq_right (by omega : ¬ 0 ≤ i-1),ite_eq_right hi.not_ge]
      by_cases h : i+(n:ℤ) < 0
      · rw [ite_eq_left (by omega : i-1+(n:ℤ) < 0),ite_eq_left h]
        push_cast
        linarith
      · rw [ite_eq_right h]
        by_cases h' : i-1+(n:ℤ) < 0
        · rw [ite_eq_left h']
          have hcut := (w.property.1 ((i+(n:ℤ)).toNat) (by omega)).1
          have hi' : (i:ℝ) < 0 := by exact_mod_cast hi
          push_cast
          linarith
        · rw [ite_eq_right h']
          exact w.property.2.1 _ _ (by omega) (by omega)
  · refine ⟨-(n:ℤ)-1,by omega,?_⟩
    rw [windowClock,windowClock,ite_eq_right (by omega : ¬ 0 ≤ -(n:ℤ)-1),
      ite_eq_left (by omega : -(n:ℤ)-1+(n:ℤ) < 0),ite_eq_left le_rfl]
    push_cast
    have hn : 0 ≤ (n:ℝ) := by positivity
    linarith

def windowRow (o : X) (w : ReducedWindow o) (J : Finset ℕ) (hJ : J ⊆ Finset.range w.val.2.1)
    (lift : X → G) : Row G where
  x := windowHistory w.val lift
  c := 1
  v := windowClock w.val
  hv := windowClock_ordered o w
  I := J.image (fun j : ℕ => (j:ℤ)-(w.val.2.1:ℤ))
  old i hi := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have h := Finset.mem_range.mp (hJ hj)
    omega

omit [DecidableEq X] in
omit [MulAction G X] in
@[simp] theorem windowRow_zero (o : X) (w : ReducedWindow o) (J : Finset ℕ)
    (hJ : J ⊆ Finset.range w.val.2.1) (lift : X → G) : (windowRow o w J hJ lift).v 0 = 0 := by
  simp [windowRow,windowClock]

omit [DecidableEq X] in
omit [MulAction G X] in
theorem windowRow_initial (o : X) (w : ReducedWindow o) (J : Finset ℕ)
    (hJ : J ⊆ Finset.range w.val.2.1) (lift : X → G) :
    bL (windowRow o w J hJ lift).x.b = lift w.val.1 := by
  apply bL_eq (windowRow o w J hJ lift).x.tame (i0 := -(w.val.2.1:ℤ))
  intro i hi
  change lift (beforeWindowCut w.val (windowSlot w.val i)) = lift w.val.1
  simp only [windowSlot,show (i+(w.val.2.1:ℤ)).toNat = 0 by omega,Nat.min_zero,beforeWindowCut,ite_true]

omit [DecidableEq X] in
theorem cutLabels_decodeWindow (o : X) (w : ReducedWindow o) :
    let p := decodeWindow w.val
    cutLabels p.initial p.cuts = List.ofFn fun j : Fin w.val.2.1 =>
      ((w.val.2.2 j.val).1,beforeWindowCut w.val j,afterWindowCut w.val j) := by
  intro p
  apply List.ext_getElem
  · simp only [length_cutLabels,p,decodeWindow,List.length_ofFn]
  · intro i hi hj
    have hi' : i < p.cuts.length := by simpa only [length_cutLabels] using hi
    simpa only [List.getElem_ofFn,windowCoordinates_decodeWindow o w.property,p] using
      cutLabels_getElem o p.initial p.cuts i hi'

omit [DecidableEq X] in
theorem windowRow_cut (o : X) (w : ReducedWindow o) (J : Finset ℕ)
    (hJ : J ⊆ Finset.range w.val.2.1) (lift : X → G) (hLift : ∀ x, lift x • o = x)
    (j : ℕ) (hj : j < w.val.2.1) :
    let r := windowRow o w J hJ lift
    let i := (j:ℤ)-(w.val.2.1:ℤ)
    r.v i = (w.val.2.2 j).1 ∧
      r.x.b i • o = beforeWindowCut w.val j ∧ r.x.b (i+1) • o = afterWindowCut w.val j := by
  intro r i
  have hindex : (i+(w.val.2.1:ℤ)).toNat = j := by dsimp only [i]; omega
  have hindex' : (i+1+(w.val.2.1:ℤ)).toNat = j+1 := by dsimp only [i]; omega
  have h₀ : ¬ 0 ≤ i := by dsimp only [i]; omega
  have h₁ : ¬ i+(w.val.2.1:ℤ) < 0 := by dsimp only [i]; omega
  refine ⟨?_,?_,?_⟩
  · change windowClock w.val i = _
    rw [windowClock,ite_eq_right h₀,ite_eq_right h₁,hindex]
  · change lift (beforeWindowCut w.val (windowSlot w.val i)) • o = _
    rw [windowSlot,hindex,min_eq_right hj.le,hLift]
  · change lift (beforeWindowCut w.val (windowSlot w.val (i+1))) • o = _
    rw [windowSlot,hindex',min_eq_right hj,hLift]
    simp [beforeWindowCut,afterWindowCut]

omit [DecidableEq X] in
theorem windowRow_jump_iff (o : X) (w : ReducedWindow o) (J : Finset ℕ)
    (hJ : J ⊆ Finset.range w.val.2.1) (lift : X → G) (hLift : ∀ x, lift x • o = x) (i : ℤ) :
    let r := windowRow o w J hJ lift
    r.x.b i ≠ r.x.b (i+1) ↔ -(w.val.2.1:ℤ) ≤ i ∧ i < 0 := by
  intro r
  by_cases h : -(w.val.2.1:ℤ) ≤ i ∧ i < 0
  · refine ⟨fun _ => h,fun _ he => ?_⟩
    let j := (i+(w.val.2.1:ℤ)).toNat
    have hj : j < w.val.2.1 := by dsimp only [j]; omega
    obtain ⟨_,hbefore,hafter⟩ := windowRow_cut o w J hJ lift hLift j hj
    have hij : (j:ℤ)-(w.val.2.1:ℤ) = i := by dsimp only [j]; omega
    rw [hij] at hbefore hafter
    exact beforeWindowCut_ne_after o w.property j hj
      (hbefore.symm.trans ((congrArg (· • o) he).trans hafter))
  · have he : windowSlot w.val i = windowSlot w.val (i+1) := by
      rcases not_and_or.mp h with hleft|hright
      · simp only [windowSlot,show (i+(w.val.2.1:ℤ)).toNat = 0 by omega,
          show (i+1+(w.val.2.1:ℤ)).toNat = 0 by omega]
      · unfold windowSlot
        rw [min_eq_left (by omega),min_eq_left (by omega)]
    have hb : r.x.b i = r.x.b (i+1) := congrArg (fun n => lift (beforeWindowCut w.val n)) he
    simp only [hb,ne_self_iff_false,h]

end Bost.LocallyCompact.Timeline
