module

public import Bost.An.Rows.Compare

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {x y : History H} {c d : H} {l : ℤ} {v w : ℤ → ℝ} {F : State H A}

theorem Early.neg {i : ℤ} (he : Early v i) (hi : i ≤ 0) : i < 0 :=
  hi.lt_of_ne fun e => by subst i; unfold Early at he; linarith

theorem Early.of_le {i j : ℤ} (he : Early v j) (hv : Ordered v)
    (hj : j ≤ 0) (hi : i ≤ j) : Early v i :=
  lt_of_le_of_lt (by simpa only [min_eq_left hj,min_eq_left (hi.trans hj)] using hv.mono hi)
    he

namespace LocalState
variable (h : LocalState F)
include h

theorem pd_zero (x : History H) (c : H) (hv : Ordered v) {i : ℤ} (hi : i ≤ 0)
    (he : Early v i) (J : Finset ℤ) : pd i (fun z => F x c z J) v = 0 := by
  have hz : (fun t => F x c (update v i t) J) =ᶠ[𝓝 (v i)] fun _ => F x c v J := by
    filter_upwards [hv.perturb i hi,he.perturb i] with t ht he'
    have ha : Near x x c c (update v i t) v i :=
      ⟨ht,hv,he.neg hi,he',he,fun j hj _ => update_of_ne hj.ne' _ _,fun _ _ _ => rfl⟩
    rw [h.equal ha]
  rw [pd,hz.deriv_eq,deriv_const]

theorem pd_eq (hn : Near x y c d v w l) {i : ℤ} (hi : i ≤ 0) (J : Finset ℤ) :
    pd i (fun z => F x c z J) v = pd i (fun z => F y d z J) w := by
  rcases le_or_gt i l with he|he
  · rw [h.pd_zero x c hn.left hi (hn.past.of_le hn.left hn.neg.le he),
      h.pd_zero y d hn.right hi (hn.past'.of_le hn.right hn.neg.le he)]
  rw [pd,pd,← hn.times i he hi]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hn.perturb he hi] with t ht
  rw [h.equal ht]

theorem diff (hs : Supported F) (C : Conn H) : LocalState (F.diff C) := by
  constructor
  · intro x y c d v w l he
    ext I
    by_cases hi : ∀ i ∈ I, i ≤ 0
    · simp only [State.diff,cov,Gr.add_apply,d_apply,Conn.liftForm,
        he.compare.form C le_rfl le_rfl,h.equal he]
      congr 1
      exact Finset.sum_congr rfl fun i e => congrArg (_ • ·) (h.pd_eq he (hi i e) _)
    push Not at hi
    obtain ⟨i,hi,ho⟩ := hi
    rw [(hs.diff C x c).zero _ _ _ hi (fun ht => ho.not_ge (x.old ht)),
      (hs.diff C y d).zero _ _ _ hi (fun ht => ho.not_ge (y.old ht))]
  intro x c v hv I i hi ho he
  simp only [State.diff,cov,Gr.add_apply,d_apply,Gr.mul_apply,Conn.liftForm,mapHom_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:A))
  · refine Finset.sum_eq_zero fun j hj => ?_
    by_cases hj' : j ≤ 0
    · by_cases e : i = j
      · subst j; rw [h.pd_zero x c hv ho he,smul_zero]
      have hz : (fun t => F x c (update v j t) (I.erase j)) =ᶠ[𝓝 (v j)] fun _ => (0:A) := by
        filter_upwards [hv.perturb j hj',he.perturb j] with t ht ha
        exact h.early _ _ _ ht _ i (Finset.mem_erase.mpr ⟨e,hi⟩) ho ha
      rw [pd,hz.deriv_eq,deriv_const,smul_zero]
    have hz (t : ℝ) : F x c (update v j t) = F x c v :=
      (hs x c).eq _ _ fun k hk => update_of_ne (fun e : k = j => hj' (e ▸ x.old hk)) _ _
    simp [pd,hz]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases hJ : i ∈ J
  · have hz : C.form x.b 0 v J = 0 := by
      rw [Conn.form,oneForm_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      split
      · rename_i e
        have hi' : i = j := Finset.mem_singleton.mp (e ▸ hJ)
        subst j
        simp [Conn.endpoint,(he.neg ho).ne',(hv.visit x).zero C ho (s:=v 0)
          (fun e => he.not_ge e.1.le)]
      · rfl
    simp [hz]
  simp [h.early x c v hv _ i (Finset.mem_sdiff.mpr ⟨hi,hJ⟩) ho he]

end LocalState
end Bost.An.Ops
