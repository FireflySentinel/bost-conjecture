import Bost.An.Rows.Based

/-! # Finite support of a state and its translates -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {C : Conn H} {x : History H} {F : State H A} {v w : ℤ → ℝ}

def History.cuts (x : History H) : Finset ℤ := insert 0 x.tame.toFinset

omit [Group H] in
@[simp] theorem History.mem_cuts {i : ℤ} :
    i ∈ x.cuts ↔ i = 0 ∨ x.b i ≠ x.b (i+1) := by
  rw [History.cuts,Finset.mem_insert,x.tame.mem_toFinset]; rfl

omit [Group H] in
theorem History.old {i : ℤ} (hi : i ∈ x.cuts) : i ≤ 0 := by
  by_contra! h
  simp [x.tail i h.le,x.tail (i+1) (by omega),h.ne'] at hi

omit [Group H] in
theorem History.extend_mem (g : H) {i : ℤ} (h : x.extend g i ≠ x.extend g (i+1)) :
    i ∈ x.cuts := by
  by_cases e : i = 0
  · simp [e]
  by_cases hi : i < 0
  · exact mem_cuts.mpr (.inr (by simpa [History.extend,hi,hi.le] using h))
  simp [History.extend,show ¬i ≤ 0 by omega,hi] at h

omit [Group H] in
theorem History.next_mem (g : H) {i : ℤ} (h : i ∈ (x.next g).cuts) :
    i = 0 ∨ i+1 ∈ x.cuts :=
  (History.mem_cuts.mp h).imp_right fun hi => x.extend_mem g hi

def Supported (F : State H A) := ∀ x c, Based x.cuts (F x c)

namespace Supported
variable (h : Supported F)
include h

theorem diff (C : Conn H) : Supported (F.diff C) := fun x c =>
  (h x c).deriv.add ((Based.form C (b:=x.b) (s:=x.cuts)
    (fun i hi => History.mem_cuts.mpr (.inr hi)) (l:=0) (by simp)).map.mul (h x c))

omit [NormedAlgebra ℝ A] [Group H] in
theorem at_next (g : H) (he : ∀ i ∈ x.cuts, v i = w i) (t : ℝ) :
    F (x.next g) g (update v 1 t ∘ Reidx.shift 1) =
      F (x.next g) g (update w 1 t ∘ Reidx.shift 1) := by
  refine (h _ _).eq _ _ fun i hi => ?_
  rcases x.next_mem g hi with rfl|h'
  · simp
  have hn : i + 1 ≠ 1 := by have := x.old h'; omega
  simp [hn,he _ h']

theorem transport (C : Conn H) (g : H) (he : ∀ i ∈ x.cuts, v i = w i) (t : ℝ) :
    F.transport C x g (update v 1 t) = F.transport C x g (update w 1 t) := by
  have ha (u : ℝ) (i : ℤ) := C.irrel (update v 1 t) (update w 1 t) (x.extend g) u i
    (fun j hj => by
      have h' := x.extend_mem g hj
      have hn : j ≠ 1 := by have := x.old h'; omega
      simp [hn,he j h'])
  simp only [State.transport,Conn.along,State.front,pull,h.at_next g he t,Conn.z,
    Conn.logZ,Conn.theta,ha,update_self,update_of_ne (by decide : (0:ℤ) ≠ 1),he 0 (by simp)]

theorem advance (C : Conn H) (p : H → A) (B : ℝ) : Supported (F.advance C p B) := by
  intro x c
  constructor
  · intro v w he
    ext I
    simp only [State.advance,State.segment,segInt,fiber,mk_apply,he 0 (by simp),h.transport C _ he]
  intro v I i hi hn
  by_cases e : i = 1
  · subst i
    simp [State.advance,hi]
  simp only [State.advance,mk_apply]
  split
  · rfl
  refine (hasSum_zero.congr_fun ?_).tsum_eq
  intro g
  have hj : i-1 ∉ (x.next g).cuts := by
    intro hk
    rcases x.next_mem g hk with he|he
    · omega
    exact hn (by simpa using he)
  have hz (t : ℝ) := (h (x.next g) g).zero (update v 1 t ∘ Reidx.shift 1)
    ((insert 1 I).image (· - 1)) (i-1)
    (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi)) hj
  simp only [State.segment,segInt,fiber,mk_apply,State.transport,Conn.along,Gr.smul_apply,mul_zero,
    State.front,pull,push_shift_apply,hz,smul_zero,intervalIntegral.integral_zero]

end Supported
end Bost.An.Ops
