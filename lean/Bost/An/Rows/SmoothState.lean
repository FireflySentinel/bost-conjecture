module

public import Bost.An.Rows.UniformSum
public import Bost.An.Rows.Plots
public import Bost.An.Ops.Test

@[expose] public section

noncomputable section
open scoped ContDiff
open Function
namespace Bost.An.Ops
open Gr Rows
universe uState
variable {H : Type uState} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {F : State H A} {C : Conn H} {p : H → A} {ι : Type uState}
  {x : ι → History H} {s : Finset ℤ}

structure SmoothState (F : State H A) : Prop where
  family : ∀ {ι : Type uState} (x : ι → History H) (c : ι → H) (s : Finset ℤ),
    (∀ a i, (x a).b i ≠ (x a).b (i+1) → i ∈ s) →
    ∀ I, SmoothFamily fun a v => F (x a) (c a) v I

def State.diff (F : State H A) (C : Conn H) : State H A :=
  fun x c => cov (C.liftForm A x.b 0) (F x c)

def State.advance (F : State H A) (C : Conn H) (p : H → A) (L : ℝ) : State H A :=
  fun x c v => ⟨fun I => if 1 ∈ I then 0 else ∑' g, p (c⁻¹*g) * F.segment C L x g v I⟩

namespace SmoothState
variable (h : SmoothState F) (hC : C.FinitePatterns)
  (hx : ∀ a i, (x a).b i ≠ (x a).b (i+1) → i ∈ s)

include h in
omit [Group H] [CompleteSpace A] in
theorem fixed (x : History H) (I : Finset ℤ) : SmoothFamily fun c v => F x c v I :=
  h.family (fun _ => x) id x.tame.toFinset (fun _ _ hh => x.tame.mem_toFinset.mpr hh) I

include h in
omit [Group H] [CompleteSpace A] in
theorem gcd (x : History H) (c : H) : GCD ∞ (F x c) := fun I => (h.fixed x I).cd c

include h hC in
omit [CompleteSpace A] in
theorem diff : SmoothState (F.diff C) := by
  constructor
  intro ι x c s hx I
  have hf := h.family x c s hx
  have hd : SmoothFamily fun a v => d (F (x a) (c a)) v I := by
    simp only [d_apply]
    exact SmoothFamily.sum (F := fun i a v => (-1:ℤ)^(I.filter (· < i)).card •
      pd i (fun w => F (x a) (c a) w (I.erase i)) v) I
      (fun i _ => ((hf _).pd i).zsmul _)
  have hm : SmoothFamily fun a v => (C.liftForm A (x a).b 0 v * F (x a) (c a) v) I := by
    simp only [Gr.mul_apply]
    refine SmoothFamily.sum (F := fun J a v => (-1:ℤ)^Gr.inv J (I \ J) •
      (C.liftForm A (x a).b 0 v J * F (x a) (c a) v (I \ J))) I.powerset ?_
    intro J _
    exact ((SmoothFamily.of_pattern (hC.form (b:=fun a => (x a).b) hx 0 J)
      (fun a => C.plot_form (x a).tame 0 J)).mul (hf _)).zsmul _
  exact hd.add hm

include hx in
omit [Group H] in
theorem extend_jumps (g : ι → H) (a : ι) (i : ℤ)
    (h : (x a).extend (g a) i ≠ (x a).extend (g a) (i+1)) : i ∈ insert 0 s := by
  by_cases e : i = 0
  · simp [e]
  refine Finset.mem_insert_of_mem (hx a i ?_)
  by_cases hi : i < 0
  · simpa [History.extend,hi,hi.le] using h
  simp [History.extend,show ¬i ≤ 0 by omega,hi] at h

include h hC hx in
theorem segment (g : ι → H) (B : ℝ) (I : Finset ℤ) :
    SmoothFamily fun a v => F.segment C B (x a) (g a) v I := by
  let y := fun a => (x a).next (g a)
  have hy (a : ι) (i : ℤ) (hi : (y a).b i ≠ (y a).b (i+1)) :
      i ∈ (insert 0 s).image (· - 1) :=
    Finset.mem_image.mpr ⟨i+1,extend_jumps hx g a _ hi,by omega⟩
  let J := (insert (1:ℤ) I).image (· - 1)
  have hp := (h.family y g _ hy J).comp (fun v => v ∘ Reidx.shift 1)
    (fun _ hv i => hv _)
  have ht := hp.scale (hC.z (b:=fun a => (x a).extend (g a)) (extend_jumps hx g) 0 1)
    fun a => C.plot_z ((x a).tame_extend (g a)) 0 1
  simp only [State.segment,segInt,fiber,Gr.mk_apply,State.transport,Conn.along,
    Gr.smul_apply,State.front,pull,push_shift_apply]
  exact (ht.integrate 1 B).zsmul _

end SmoothState
end Bost.An.Ops
