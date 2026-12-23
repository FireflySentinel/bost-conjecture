module

public import Bost.An.Rows.Cutoff
public import Bost.An.Rows.FaceDiff

@[expose] public section

noncomputable section
open Function MeasureTheory
namespace Bost.An.Ops
open Gr
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {F : State H A} {k : ℤ} {x y : History H} {C : Conn H}
  {p : H → A} {v : ℤ → ℝ} {I : Finset ℤ} {L : ℝ}

theorem collapse_update (hk : k ≤ 0) (v : ℤ → ℝ) (t : ℝ) :
    update (v ∘ collapse k) 1 t = update v 1 t ∘ collapse k := by
  funext i
  by_cases e : i = 1
  · subst i; simp [collapse_of_ge (by omega : k ≤ 1)]
  have he : collapse k i ≠ 1 := by rw [collapse_apply]; split <;> omega
  simp [he,e]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem collapse_shift (k : ℤ) (f : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) :
    pull (collapse k) (pull (Reidx.shift 1) f) v =
    pull (Reidx.shift 1) (pull (collapse (k-1)) f) v := by
  have he : ∀ i, (collapse k).comp (Reidx.shift 1) i =
      (Reidx.shift 1).comp (collapse (k-1)) i := by
    intro i
    simp only [Reidx.comp_apply,Reidx.shift_apply,collapse_apply]
    split_ifs <;> omega
  have h : (v ∘ collapse k) ∘ Reidx.shift 1 = (v ∘ Reidx.shift 1) ∘ collapse (k-1) :=
    funext fun i => congrArg v (he i)
  simp only [pull,h,← push_comp]
  exact push_ext he _

namespace Faces
variable (h : Faces F) (hx : Inserted x y k) (hv : Ordered v) (hi : ∀ i ∈ I, i ≤ 0)
include h hx hv hi

omit [CompleteSpace A] in
theorem transport (C : Conn H) (g : H) {t : ℝ} (ht : v 0 < t) :
    (∑ J ∈ (collapse k).lifts I,
      F.transport C y g (update (v ∘ collapse k) 1 t) (insert 1 J)) =
    F.transport C x g (update v 1 t) (insert 1 I) := by
  have hk := hx.old
  rw [← push_new _ hk hi,collapse_update hk,State.transport,State.transport,Conn.along,
    Conn.along,push_smul,(hx.compatible C g).z,collapse_of_ge hk,
    collapse_of_ge (by omega : k ≤ 1),Gr.smul_apply,Gr.smul_apply]
  congr 1
  change pull (collapse k) (pull (Reidx.shift 1) (F (y.next g) g)) (update v 1 t) _ = _
  rw [collapse_shift,pull,push_shift_apply,State.front,pull,pull,push_shift_apply]
  apply h (hx.next g) _ _ (hv.advance ht)
  intro i h'
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h'
  rcases Finset.mem_insert.mp hj with rfl|hj
  · omega
  have := hi _ hj
  omega

omit [CompleteSpace A] in
theorem segment (hs : SmoothState F) (hl : TopCut F L) (C : Conn H) (g : H) :
    (∑ J ∈ (collapse k).lifts I, F.segment C L y g (v ∘ collapse k) J) =
      F.segment C L x g v I := by
  have he : (v ∘ collapse k) 0 = v 0 := by simp [hx.old]
  by_cases hL : L ≤ v 0
  · rw [hl.segment_zero C x g v hL]
    exact Finset.sum_eq_zero fun J _ => hl.segment_zero C y g _ (by rw [he]; exact hL) J
  have hc (J : Finset ℤ) (hJ : J ∈ (collapse k).lifts I) :
      F.segment C L y g (v ∘ collapse k) J =
      (-1:ℤ)^I.card • ∫ t in v 0..L,
        F.transport C y g (update (v ∘ collapse k) 1 t) (insert 1 J) := by
    simp only [State.segment,segInt,fiber,mk_apply,he,(Reidx.mem_lifts.mp hJ).1]
  rw [Finset.sum_congr rfl hc,← Finset.smul_sum,
    ← intervalIntegral.integral_finsetSum (fun J _ => hs.integrable C y g _ (insert 1 J) _ _)]
  simp only [State.segment,segInt,fiber,mk_apply]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (not_le.mp hL).le
  intro t ht
  exact h.transport hx hv hi C g ht.1

omit hx hv hi in
theorem advance (hs : SmoothState F) (hl : TopCut F L) (hc : C.FinitePatterns)
    (hp : Projector p) : Faces (F.advance C p L) := by
  intro x y k hx c v hv I hi
  let T := (collapse k).lifts I
  have hn : 1 ∉ I := fun e => (by decide : ¬(1:ℤ) ≤ 0) (hi _ e)
  have he (g : H) := h.segment hx hv hi hs hl C g
  have hj (J : Finset ℤ) (hJ : J ∈ T) :
      HasSum (fun g => p (c⁻¹*g) * F.segment C L y g (v ∘ collapse k) J)
        (F.advance C p L y c (v ∘ collapse k) J) := by
    have hz : 1 ∉ J := fun e => (by decide : ¬(1:ℤ) ≤ 0) (collapse_old hx.old hi hJ _ e)
    simp only [State.advance,mk_apply,ite_eq_right hz]
    obtain ⟨D,hD⟩ := (hs.fixed_segment hc y L J).bound (v ∘ collapse k)
    exact (hp.bounded hD c).hasSum
  rw [pull,push_apply]
  change (∑ J ∈ T, F.advance C p L y c (v ∘ collapse k) J) = _
  rw [← (hasSum_sum hj).tsum_eq]
  simp only [State.advance,mk_apply,ite_eq_right hn,← Finset.mul_sum,T,he]

end Faces
end Bost.An.Ops
