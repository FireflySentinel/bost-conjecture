module

public import Bost.An.Rows.LocalDiff

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {x y : History H} {c d : H} {l : ℤ} {v w : ℤ → ℝ} {F : State H A}
  {L : ℝ} {t : ℝ}

omit [Group H] in
theorem Ordered.extend_visit (hv : Ordered v) (ht : v 0 < t) (x : History H) (g : H) :
    Visit (x.extend g) (update v 1 t) 1 := by
  refine ⟨x.tame_extend g,?_,?_⟩
  · intro i hi
    simp [History.extend,show ¬i ≤ 0 by omega,show ¬i+1 ≤ 0 by omega]
  intro i j he
  have ha := (hv.advance ht).mono (sub_le_sub_right he 1)
  have hm (k : ℤ) : min (k-1) 0 + 1 = min k 1 := by omega
  simpa only [comp_apply,Reidx.shift_apply,hm] using ha

theorem Near.extend (h : Near x y c d v w l) (ht : v 0 < t) (r : H) :
    Compare (x.extend (c*r)) (y.extend (d*r)) c d (update v 1 t) (update w 1 t) l 1 := by
  have hn := h.neg
  refine ⟨h.left.extend_visit ht _ _,h.right.extend_visit (h.now ▸ ht) _ _,hn,by decide,
    ?_,?_,?_,?_⟩
  · simpa [Early,show l ≠ 1 by omega] using h.past
  · simpa [Early,show l ≠ 1 by omega] using h.past'
  · intro i hi ho
    by_cases e : i = 1
    · simp [e]
    simp [e,h.times i hi (by omega)]
  intro i hi ho
  by_cases e : i = 1
  · simp [e,History.extend]
  simp [History.extend,show i ≤ 0 by omega,h.letters i hi (by omega)]

namespace LocalState
variable (h : LocalState F) (hl : TopCut F L)
include h hl

omit [CompleteSpace A] in
theorem segment_eq (C : Conn H) (hn : Near x y c d v w l) (r : H) (I : Finset ℤ) :
    F.segment C L x (c*r) v I = F.segment C L y (d*r) w I := by
  by_cases hv : L ≤ v 0
  · rw [hl.segment_zero C _ _ _ hv,hl.segment_zero C _ _ _ (hn.now ▸ hv)]
  simp only [State.segment,segInt,fiber,mk_apply,← hn.now]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (not_le.mp hv).le
  intro t ht
  have he := (hn.extend ht.1 r).logZ C (i:=0) (j:=1) le_rfl (by decide) le_rfl
  simp only [State.transport,Conn.along,Conn.z,he,State.front,pull,h.equal (hn.next r ht.1)]

omit [CompleteSpace A] in
theorem advance (C : Conn H) (p : H → A) : LocalState (F.advance C p L) := by
  constructor
  · intro x y c d v w l he
    ext I
    simp only [State.advance,mk_apply]
    split
    · rfl
    rw [← (Equiv.mulLeft c).tsum_eq,← (Equiv.mulLeft d).tsum_eq
      (fun g => p (d⁻¹*g) * F.segment C L y g w I)]
    exact tsum_congr fun g => by simp [h.segment_eq hl C he g I]
  intro x c v hv I i hi ho he
  by_cases hL : L ≤ v 0
  · rw [hl.advance C p x c v hL,Gr.zero_apply]
  simp only [State.advance,mk_apply]
  split
  · rfl
  refine (hasSum_zero.congr_fun ?_).tsum_eq
  intro g
  have hz : F.segment C L x g v I = 0 := by
    simp only [State.segment,segInt,fiber,mk_apply]
    have hz : ∫ t in v 0..L, F.transport C x g (update v 1 t) (insert 1 I) = 0 := by
      rw [intervalIntegral.integral_of_le (not_le.mp hL).le]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have he' : Early (update v 1 t ∘ Reidx.shift 1) (i-1) := by
        simp only [Early,comp_apply,Reidx.shift_apply,sub_add_cancel,zero_add,
          update_of_ne (show i ≠ 1 by omega),update_self]
        unfold Early at he
        linarith [ht.1]
      have hh := h.early (x.next g) g _ (hv.advance ht.1) ((insert 1 I).image (· - 1)) (i-1)
        (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi)) (by omega) he'
      simp only [State.transport,Conn.along,State.front,pull,push_shift_apply,Gr.smul_apply,
        hh,smul_zero]
    rw [hz,smul_zero]
  simp [hz]

end LocalState
end Bost.An.Ops
