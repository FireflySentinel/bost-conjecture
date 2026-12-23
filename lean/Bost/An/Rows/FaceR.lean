module

public import Bost.An.Rows.ItineraryR

@[expose] public section

noncomputable section
open Function
namespace Bost.An.Rows
open Gr Ops Kernel
variable {H : Type} [Group H] {m : ℕ} {x y : History H} {v : ℤ → ℝ}
  {k : H} {q : Fin m → H} {u : Fin m → ℝ} {l : ℤ} {I J U : Finset ℤ}

theorem push_union (hl : l ≤ 0) (hi : ∀ i ∈ I, i ≤ 0) (hu : ∀ i ∈ U, 0 < i) (f : Gr ℝ) :
    push (collapse l) f (I ∪ U) = ∑ K ∈ (collapse l).lifts I, f (K ∪ U) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [push_apply]
  | @insert i U h ih =>
    have hp := hu i (Finset.mem_insert_self _ _)
    have he (j : ℤ) : collapse l j = i ↔ j = i := by
      rw [collapse_apply]; split <;> omega
    have hn : i ∉ I ∪ U := fun hi' =>
      (Finset.mem_union.mp hi').elim (fun ha => hp.not_ge (hi _ ha)) h
    have hz (L : Finset ℤ) (hL : L ∈ (collapse l).lifts (I ∪ U)) : i ∉ L := by
      intro ha
      apply hn
      rw [← (Reidx.mem_lifts.mp hL).2,← (he i).mpr rfl]
      exact Finset.mem_image_of_mem _ ha
    simp only [Finset.union_insert]
    rw [push_apply,lifts_insert he hn,Finset.sum_image]
    · exact ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) ⟨fun K => f (insert i K)⟩
    intro J hj K hK eq
    simpa only [Finset.erase_insert (hz J hj),Finset.erase_insert (hz K hK)] using
      congrArg (fun M : Finset ℤ => M.erase i) eq

theorem extend_compatible (C : Conn H) (hx : Inserted x y l) (k : H) (q : Fin m → H) :
    C.Compatible (extendB x k q) (extendB y k q) (collapse l) := by
  have hl := hx.old
  have he : extendB y k q = insB l (y.b l) (fun j => extendB x k q (j+1)) := by
    funext i
    rcases lt_trichotomy i l with hi|rfl|hi
    · simp [insB,hi,extendB,show i ≤ 0 by omega,show i+1 ≤ 0 by omega,hx.before i hi]
    · simp [insB,extendB,hl]
    simp only [insB,ite_eq_right hi.not_gt,ite_eq_right hi.ne',sub_add_cancel,extendB]
    split
    · exact hx.after i hi (by assumption)
    · rfl
  have h₁ := C.shift_compatible (extendB_tame x k q) 1 1
  simp only [one_mul] at h₁
  have h₂ := C.face_compatible h₁.tame' l (y.b l)
  rw [← he] at h₂
  refine ⟨h₁.tame,h₂.tame',?_⟩
  intro v t j
  change (∑ i ∈ ((Reidx.shift 1).fib j).biUnion (Reidx.degen l).fib,
    C.a ((v ∘ Reidx.shift 1) ∘ Reidx.degen l) (extendB y k q) t i) = _
  rw [Finset.sum_biUnion]
  · simp_rw [h₂.coeff,h₁.coeff]
  intro i _ j _ hn
  exact Finset.disjoint_left.mpr fun r hr hr' => hn
    ((((Reidx.degen l).mem_fib _ _).mp hr).symm.trans (((Reidx.degen l).mem_fib _ _).mp hr'))

def atomR (C : Conn H) (x : History H) (k : H) (q : Fin m → H)
    (I J : Finset ℤ) (v : ℤ → ℝ) (u : Fin m → ℝ) :=
  pureR C m I J (extendB x k q) (extendT v u)

theorem atomR_face (C : Conn H) (hx : Inserted x y l) (hi : ∀ i ∈ I, i ≤ 0)
    (hj : J ∈ choices m) :
    (∑ K ∈ (collapse l).lifts I, atomR C y k q K J (v ∘ collapse l) u) =
      atomR C x k q I J v u := by
  have hl := hx.old
  have hc := extend_compatible C hx k q
  have he : extendT (v ∘ collapse l) u = extendT v u ∘ collapse l := by
    funext i
    by_cases e : i ≤ 0
    · simp [extendT,e,collapse_of_ge hl,(collapse_pre hl).mpr e]
    simp [extendT,e,collapse_of_ge (by omega : l ≤ i)]
  let t := extendT v u
  have hm : MapR C (push (collapse l)) (extendB y k q) (extendB x k q)
      (t ∘ collapse l) t m := by
    refine ⟨push_smul _,fun i h _ => by simp [collapse_of_ge (hl.trans h)],
      fun i h _ => by simp [collapse_of_ge (hl.trans h)],?_,?_⟩
    · intro i h _
      simpa only [pull,collapse_of_ge (hl.trans h)] using congrFun (hc.omega i) t
    intro i h _
    simpa only [pull,collapse_of_ge (hl.trans h),collapse_of_ge (show l ≤ i+1 by omega)] using
      congrFun (hc.y i (i+1)) t
  have ht := hm.term (J:=J) (fun i hi => by
    obtain ⟨ha,hb⟩ := Finset.mem_Ioo.mp (mem_choices.mp hj hi)
    exact ⟨ha.le,hb.le⟩) (by omega)
  have hr := hm.r m (l:=0) le_rfl (by omega)
  have hz := hc.z t 0 m
  rw [collapse_of_ge hl,collapse_of_ge (by omega : l ≤ (m:ℤ))] at hz
  change (∑ K ∈ (collapse l).lifts I,
    pureR C m K J (extendB y k q) (extendT (v ∘ collapse l) u)) =
      pureR C m I J (extendB x k q) t
  simp only [pureR,entry,he,show extendT v u = t from rfl,hz]
  conv_rhs => rw [← hr,← ht,← map_mul,push_union (U:=future m) hl hi (fun _ h => (Finset.mem_Ioc.mp h).1),
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hk => ?_
  rw [(Reidx.mem_lifts.mp hk).1]

end Bost.An.Rows
