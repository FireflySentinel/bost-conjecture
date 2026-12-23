module

public import Bost.An.Rows.TerminalFace
public import Bost.An.Rows.Seam
public import Bost.An.Rows.Corner
public import Bost.An.Ops.Smooth

@[expose] public section

noncomputable section
open Function
namespace Bost.An.Ops
open Gr Kernel Rows
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {F : State H A} {p : H → A} {k : ℤ} {x : History H}

def centreTime (v : ℤ → ℝ) (i : ℤ) := v i - v 0

theorem Ordered.centreTime {v : ℤ → ℝ} (hv : Ordered v) : Ordered (Ops.centreTime v) := by
  refine ⟨fun i hi => sub_lt_sub_right (hv.inc i hi) _,?_⟩
  obtain ⟨i,hi,h⟩ := hv.past
  exact ⟨i,hi,by unfold Ops.centreTime; linarith⟩

def State.restart (F : State H A) : State H A :=
  fun x c v => ⟨fun I => cut (v 0) • pack x.cuts (F x c (centreTime v)).coeff I⟩

omit [Group H] [CompleteSpace A] in
theorem restart_top (F : State H A) : TopCut F.restart 3 := by
  intro x c v hv
  ext I
  simp [State.restart,cut_zero hv]

namespace Supported
variable (h : Supported F)
include h

omit [Group H] [CompleteSpace A] in
theorem restart_eq (c : H) (v : ℤ → ℝ) (I : Finset ℤ) {s : Finset ℤ} (hs : x.cuts ⊆ s) :
    F.restart x c v I = cut (v 0) • pack s (F x c (centreTime v)).coeff I := by
  simp only [State.restart,mk_apply,pack]
  congr 1
  refine Finset.sum_subset (Finset.powerset_mono.mpr (Finset.erase_subset_erase _ hs)) ?_
  intro J hj hn
  rw [Finset.mem_powerset,Finset.subset_iff] at hn
  push Not at hn
  obtain ⟨i,hi,hn⟩ := hn
  have he := (Finset.mem_erase.mp (Finset.mem_powerset.mp hj hi)).1
  rw [(h x c).zero _ _ _ hi (fun hh => hn (Finset.mem_erase.mpr ⟨he,hh⟩)),smul_zero]

omit [CompleteSpace A] [Group H] in
theorem restart : Supported F.restart := by
  intro x c
  constructor
  · intro v w e
    have he := e 0 (by simp)
    have hf := (h x c).eq (centreTime v) (centreTime w) fun i hi => by
      simp [centreTime,he,e i hi]
    simp [State.restart,hf,he]
  intro v I i hi hn
  simp only [State.restart,mk_apply,pack]
  rw [Finset.sum_eq_zero,smul_zero]
  intro J hj
  have hs := Finset.mem_powerset.mp hj
  have h0 : 0 ∉ J := fun e => Finset.notMem_erase _ _ (hs e)
  have ht : terminal 0 J I = 0 := by
    by_contra e
    rcases Finset.mem_insert.mp ((terminal_minor 0 h0 e).1 hi) with rfl|h'
    · simp at hn
    exact hn (Finset.mem_of_mem_erase (hs h'))
  rw [ht,zero_smul]

omit [CompleteSpace A] [Group H] in
theorem reset : Reset F.read F.restart.read := by
  intro j
  let S := (j.x.cuts.erase 0).powerset
  let r : S → Column := fun J => ⟨J.val,fun i hi =>
    let h' := Finset.mem_erase.mp (Finset.mem_powerset.mp J.property hi)
    (j.x.old h'.2).lt_of_ne h'.1⟩
  have hr : Injective r := fun _ _ e => Subtype.ext (congrArg (fun a : Column => a.val) e)
  refine (hr.hasSum_iff ?_).mp ?_
  · intro J hn
    have he : ¬J.val ⊆ j.x.cuts := by
      intro he
      have hJ : J.val ∈ S := Finset.mem_powerset.mpr fun i hi =>
        Finset.mem_erase.mpr ⟨(J.property _ hi).ne,he hi⟩
      exact hn ⟨⟨J.val,hJ⟩,rfl⟩
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp he
    simp only [State.read,Row.atZero,(h j.x j.c).zero _ J.val i hi hn,smul_zero]
  convert hasSum_fintype _ using 1
  symm
  simp only [comp_apply,State.read,State.restart,Row.atZero,mk_apply,pack,mul_smul,
    Finset.smul_sum]
  exact Finset.sum_attach S (fun J => cut (j.v 0) • terminal 0 J j.I •
    F j.x j.c (centreTime j.v) J)

end Supported

omit [Group H] [CompleteSpace A] in
theorem SmoothState.restart (h : SmoothState F) (hs : Supported F) : SmoothState F.restart := by
  constructor
  intro ι x c s hx I
  have he (a : ι) : (x a).cuts ⊆ insert 0 s := by
    intro i hi
    exact Finset.mem_insert.mpr ((History.mem_cuts.mp hi).imp_right (hx a i))
  simp_rw [hs.restart_eq _ _ _ (he _),pack]
  refine SmoothFamily.smul ?_ fun v hv => cut_smooth.comp (hv 0)
  refine SmoothFamily.sum (F:=fun J a v => terminal 0 J I • F (x a) (c a) (centreTime v) J)
    _ fun J _ => ?_
  exact ((h.family x c s hx J).comp centreTime (fun _ hv i => (hv i).sub (hv 0))).smul
    (fun _ _ => contDiff_const)

omit [CompleteSpace A] in
theorem Corner.restart (h : Corner p F) : Corner p F.restart := by
  intro x c v I
  simp only [State.restart,mk_apply,pack,Finset.smul_sum,Finset.mul_sum]
  refine hasSum_sum fun J _ => ?_
  refine (((h x c (centreTime v) J).const_smul _).const_smul _).congr_fun fun g => ?_
  rw [mul_smul_comm,mul_smul_comm]

end Bost.An.Ops
