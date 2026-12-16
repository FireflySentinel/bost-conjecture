import Bost.An.Ops.Locality

/-! # Local factors as forms on a single simplex -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {b : ℤ → H} {v : ℤ → ℝ}

def past (b : ℤ → H) (l : ℤ) (i : ℤ) := b (min i l)

omit [Group H] in
theorem tame_past (hb : Tame b) (l : ℤ) : Tame (past b l) := by
  apply hb.subset
  intro i hi
  change b (min i l) ≠ b (min (i+1) l) at hi
  by_cases h : i < l
  · simpa only [Set.mem_ofPred_eq,min_eq_left h.le,min_eq_left (by omega : i+1 ≤ l)] using hi
  rw [min_eq_right (by omega : l ≤ i),min_eq_right (by omega : l ≤ i+1)] at hi
  exact (hi rfl).elim

theorem start_shift (C : Conn H) (hb : Tame b) (l : ℤ) :
    C.Compatible (past b l) (History.atCut b hb l).b (Reidx.shift l) := by
  have he : (History.atCut b hb l).b = (fun i => (1:H) * past b l (i+l)) := by
    funext i
    rw [one_mul]
    change b (min i 0 + l) = b (min (i+l) l)
    congr 1; omega
  rw [he]
  exact C.shift_compatible (tame_past hb l) l 1

theorem end_shift (C : Conn H) (hb : Tame b) (l : ℤ) :
    C.Compatible (past b (l+1)) ((History.atCut b hb l).extend (b (l+1))) (Reidx.shift l) := by
  have he : (History.atCut b hb l).extend (b (l+1)) =
      (fun i => (1:H) * past b (l+1) (i+l)) := by
    funext i
    rw [one_mul]
    change (if i ≤ 0 then b (min i 0 + l) else b (l+1)) = b (min (i+l) (l+1))
    split <;> congr 1 <;> omega
  rw [he]
  exact C.shift_compatible (tame_past hb (l+1)) l 1

namespace OpenCuts
variable (hv : OpenCuts v) (C : Conn H) (hb : Tame b) {l : ℤ} (hl : 0 ≤ l)
include hv hb hl

theorem start_omega :
    pull (Reidx.shift l) (C.omega (History.atCut b hb l).b 0) v = C.omega b l v := by
  rw [(start_shift C hb l).omega,Reidx.shift_apply,zero_add]
  exact hv.omega C (tame_past hb l) hb (fun i hi => congrArg b (min_eq_left hi)) hl le_rfl

theorem step_y :
    pull (Reidx.shift l) (C.y ((History.atCut b hb l).extend (b (l+1))) 0 1) v =
      C.y b l (l+1) v := by
  rw [(end_shift C hb l).y,Reidx.shift_apply,Reidx.shift_apply,zero_add,add_comm 1 l]
  exact hv.y C (tame_past hb (l+1)) hb (fun i hi => congrArg b (min_eq_left hi)) hl (by omega) le_rfl

theorem step_z :
    C.z ((History.atCut b hb l).extend (b (l+1))) 0 1 (v ∘ Reidx.shift l) =
      C.z b l (l+1) v := by
  rw [(end_shift C hb l).z,Reidx.shift_apply,Reidx.shift_apply,zero_add,add_comm 1 l,
    Conn.z,Conn.z]
  exact congrArg Real.exp (hv.logZ C (tame_past hb (l+1)) hb
    (fun i hi => congrArg b (min_eq_left hi)) hl (by omega) le_rfl)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem transport (f : State H A) :
    push (Reidx.shift l)
      (f.transport C (History.atCut b hb l) (b (l+1)) (v ∘ Reidx.shift l)) =
    C.z b l (l+1) v • f.atCut b hb (l+1) (b (l+1)) v := by
  rw [State.transport,Conn.along,push_smul,hv.step_z C hb hl,State.front_atCut]

theorem bend (f : State H A) :
    push (Reidx.shift l)
      (C.bend ((History.atCut b hb l).extend (b (l+1)))
        (f.front (History.atCut b hb l) (b (l+1))) (v ∘ Reidx.shift l)) =
    mapHom (algebraMap ℝ A) (C.y b l (l+1) v) *
      (C.z b l (l+1) v • f.atCut b hb (l+1) (b (l+1)) v) := by
  rw [Conn.bend,map_mul,push_mapHom,← hv.transport C hb hl,← hv.step_y C hb hl]
  rfl

variable [CompleteSpace A] {p : H → A}

theorem curvature (u : space C p) (c : H) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ l) :
    (space.rep ((space.ops C p).h u)).atCut b hb l c v I =
    (mapHom (algebraMap ℝ A) (C.omega b l v - 1) * (space.rep u).atCut b hb l c v) I := by
  rw [State.atCut_apply _ _ _ _ _ (hv.before hl) _ _ hI,(space.test _).read,space.H_apply,
    ← hv.start_omega C hb hl,pull,State.atCut,pull,← map_one (push (Reidx.shift l)),
    ← map_sub,← push_mapHom,← map_mul,push_shift_apply,map_one]
  rfl

end OpenCuts
end Bost.An.Ops
