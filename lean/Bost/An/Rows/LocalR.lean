module

public import Bost.An.Rows.SeriesR

@[expose] public section

noncomputable section
open MeasureTheory
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  (d : Scale L a M N ε) (τ : unitInterval) (p : H → A) (F : Sections H A)
  (m : ℕ)

omit [CompleteSpace A] in
theorem stateR_support : Supported (d.stateR τ p F m) := by
  intro x c
  constructor
  · intro v w he
    ext I
    simp only [stateR,Gr.mk_apply]
    split
    swap; · rfl
    refine tsum_congr fun k => congrArg (p (c⁻¹*k) * ·) ?_
    refine Finset.sum_congr rfl fun J _ => tsum_congr fun q => ?_
    apply integral_congr_ae
    filter_upwards with u
    unfold atomR
    congr 1
    apply pureR_eq (extendB_tame _ _ _) (fun _ h => extendB_jump h)
      (fun i hi hr => Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi,hr⟩))
    intro i hi
    by_cases h : i ≤ 0
    · have hc : i ∈ x.cuts := by
        rcases Finset.mem_union.mp hi with ht|ht
        · exact ht
        have hi' := (Finset.mem_Icc.mp ht).1
        rw [le_antisymm h hi']
        exact Finset.mem_insert_self _ _
      simp [extendT,h,he _ hc,he 0 (Finset.mem_insert_self _ _)]
    simp [extendT,h]
  intro v I i hi hn
  simp only [stateR,Gr.mk_apply]
  split
  swap; · rfl
  rename_i ho
  have hl : i < 0 := lt_of_le_of_ne (ho i hi) fun e => hn (e ▸ Finset.mem_insert_self _ _)
  have he : x.b i = x.b (i+1) := Classical.byContradiction fun h =>
    hn (Finset.mem_insert_of_mem (x.tame.mem_toFinset.mpr h))
  have hz {κ : Type} {f : κ → A} (h : ∀ j, f j = 0) : ∑' j, f j = 0 := by simp [h]
  refine hz fun k => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun J _ => hz fun q => ?_
  have hb : extendB x k q i = extendB x k q (i+1) := by
    simp [extendB,hl.le,show i+1 ≤ 0 by omega,he]
  simp [integralR,atomR,pureR_zero _ (extendB_tame _ _ _) J.property i hi hl hb]

omit [CompleteSpace A] in
theorem stateR_near {x y : History H} {c c' : H} {v w : ℤ → ℝ} {l : ℤ}
    (h : Ops.Near x y c c' v w l) : d.stateR τ p F m x c v = d.stateR τ p F m y c' w := by
  ext I
  simp only [stateR,Gr.mk_apply]
  split
  swap; · rfl
  rw [← (Equiv.mulLeft c).tsum_eq,← (Equiv.mulLeft c').tsum_eq
    (fun k => p (c'⁻¹*k) * d.blockR τ p F m y k w I)]
  refine tsum_congr fun r => ?_
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left]
  refine congrArg (p r * ·) (Finset.sum_congr rfl fun J _ => tsum_congr fun q => ?_)
  apply integral_congr_ae
  filter_upwards [ae_interior m] with u hu
  exact congrArg (· • d.tailValue p F J q u)
    (Compare.pure (extendT_open h.left hu) (extendT_open h.right hu) (d.conn τ)
      (extend_compare h hu r q) I J.val)

omit [CompleteSpace A] in
theorem stateR_local : LocalState (d.stateR τ p F m) := by
  refine ⟨fun h => d.stateR_near τ p F m h,?_⟩
  intro x c v hv I i hi ho ht
  have hn : i < 0 := lt_of_le_of_ne ho (fun e => by subst i; unfold Early at ht; linarith)
  let y : History H := {
    b := fun j => x.b (max j (i+1))
    tame := x.tame.subset (by
      intro j hj
      change x.b (max j (i+1)) ≠ x.b (max (j+1) (i+1)) at hj
      by_cases h : i+1 ≤ j
      · change x.b j ≠ x.b (j+1); simpa only [max_eq_left h,max_eq_left (by omega : i+1 ≤ j+1)] using hj
      simp [max_eq_right (by omega : j ≤ i+1),max_eq_right (by omega : j+1 ≤ i+1)] at hj)
    tail := by
      intro j hj
      rw [max_eq_left (by omega : i+1 ≤ j),max_eq_left (by omega : i+1 ≤ 0),x.tail j hj] }
  have he : Ops.Near x y c c v v i := by
    refine ⟨hv,hv,hn,ht,ht,fun _ _ _ => rfl,?_⟩
    intro j hj _
    simp [y,max_eq_left (by omega : i+1 ≤ j)]
  rw [d.stateR_near τ p F m he]
  refine (d.stateR_support τ p F m y c).zero v I i hi ?_
  intro hh
  have hj := y.tame.mem_toFinset.mp ((Finset.mem_insert.mp hh).resolve_left hn.ne)
  apply hj
  simp [y]

end Bost.An.Rows.Scale
