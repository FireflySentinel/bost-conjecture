import Bost.An.Ops.Past

/-! # Independence of the unused coordinates beyond the next cut -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {p : H → A} {v w : ℤ → ℝ}

def Until (v w : ℤ → ℝ) := ∀ i ≤ 1, v i = w i

namespace Until
variable (h : Until v w) (C : Conn H) (x : History H) (g : H)
include h

theorem coeff (s : ℝ) (i : ℤ) :
    C.a v (x.extend g) s i = C.a w (x.extend g) s i := by
  apply C.irrel
  intro j hj
  by_cases hi : j ≤ 1
  · exact h j hi
  simp only [History.extend,ite_eq_right (by omega : ¬j ≤ 0),
    ite_eq_right (by omega : ¬j+1 ≤ 0),ne_eq,not_true_eq_false] at hj

theorem logZ : C.logZ (x.extend g) 0 1 v = C.logZ (x.extend g) 0 1 w := by
  rw [Conn.logZ,Conn.logZ,h 0 (by decide),h 1 le_rfl]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Conn.theta,h.coeff C x g s]

theorem form {l : ℤ} (hl : l ≤ 1) :
    C.form (x.extend g) l v = C.form (x.extend g) l w := by
  unfold Conn.form
  congr 1
  funext i
  simp only [Conn.endpoint,h l hl,h.coeff C x g,Conn.theta]

theorem update (i : ℤ) (s : ℝ) :
    Until (Function.update v i s) (Function.update w i s) := by
  intro j hj
  by_cases he : j = i
  · simp [he]
  rw [update_of_ne he,update_of_ne he,h j hj]

theorem y (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ 1) :
    C.y (x.extend g) 0 1 v I = C.y (x.extend g) 0 1 w I := by
  rw [C.y_eq (x.tame_extend g),C.y_eq (x.tame_extend g),
    h.form C x g (by decide : (0 : ℤ) ≤ 1),h.form C x g le_rfl]
  simp only [Gr.sub_apply,d_apply]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [pd,h i (hI _ hi),fun s => (h.update i s).logZ C x g]

theorem front (u : space C p) (hv : Ordered (v ∘ Reidx.shift 1))
    (hw : Ordered (w ∘ Reidx.shift 1)) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ 1) :
    (space.rep u).front x g v I = (space.rep u).front x g w I := by
  have hs : ∀ i ∈ I.image (· - 1), i ≤ 0 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact sub_nonpos.mpr (hI _ hj)
  let j : Row H := ⟨x.next g,g,_,hv,_,hs⟩
  let k : Row H := ⟨x.next g,g,_,hw,_,hs⟩
  rw [State.front,pull,pull,push_shift_apply,push_shift_apply]
  change (space.rep u).read j = (space.rep u).read k
  rw [(space.test u).read,(space.test u).read]
  obtain ⟨l,hl,hv'⟩ := hv.past
  have he (i : ℤ) (hi : i ≤ 0) : j.v i = k.v i := h (i+1) (by omega)
  refine (space.test u).locality _ _ l ⟨rfl,hl,hv'.le,?_,fun i _ hi => he _ hi,fun _ _ _ => rfl⟩
  rw [← he l hl,← he 0 le_rfl]
  exact hv'.le

theorem transport (u : space C p) (hv : Ordered (v ∘ Reidx.shift 1))
    (hw : Ordered (w ∘ Reidx.shift 1)) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ 1) :
    (space.rep u).transport C x g v I = (space.rep u).transport C x g w I := by
  simp only [State.transport,Conn.along,Conn.z,Gr.smul_apply,h.logZ C x g,
    h.front C x g u hv hw I hI]

theorem bend (u : space C p) (hv : Ordered (v ∘ Reidx.shift 1))
    (hw : Ordered (w ∘ Reidx.shift 1)) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ 1) :
    C.bend (x.extend g) ((space.rep u).front x g) v I =
      C.bend (x.extend g) ((space.rep u).front x g) w I := by
  apply Gr.mul_congr
  · intro J hJ
    rw [mapHom_apply,mapHom_apply,h.y C x g J (fun i hi => hI i (hJ hi))]
  exact fun J hJ => h.transport C x g u hv hw J (fun i hi => hI i (hJ hi))

end Until
end Bost.An.Ops
