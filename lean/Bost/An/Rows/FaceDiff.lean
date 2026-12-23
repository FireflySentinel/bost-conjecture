module

public import Bost.An.Rows.Insertion

@[expose] public section

noncomputable section
open Function Filter
namespace Bost.An.Ops
open Gr
variable {H : Type*} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {F : State H A} {k : ℤ}

theorem Faces.diff [CompleteSpace A] (h : Faces F) (hs : SmoothState F) (C : Conn H) : Faces (F.diff C) := by
  intro x y k hx c v hv I hI
  have he := hx.form C hv
  unfold pull at he
  simp only [State.diff,pull,cov,map_add,map_mul,Conn.liftForm,push_mapHom,he,Gr.add_apply]
  congr 1
  · rw [← show d (pull (collapse k) (F y c)) v =
        push (collapse k) (d (F y c) (v ∘ collapse k)) from
        d_pull ((hs.gcd _ _).of_le (by simp)) _ _,d_apply,d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hv.perturb i (hI _ hi)] with t ht
    exact h hx c _ ht _ fun j hj => hI _ (Finset.mem_of_mem_erase hj)
  exact Gr.mul_congr (fun _ _ => rfl) fun J hj =>
    h hx c v hv J fun i hi => hI _ (hj hi)

theorem lifts_insert {π : Reidx} {i : ℤ} (he : ∀ j, π j = i ↔ j = i)
    {I : Finset ℤ} (hi : i ∉ I) :
    π.lifts (insert i I) = (π.lifts I).image (insert i) := by
  ext J
  constructor
  · intro hJ
    obtain ⟨hc,hm⟩ := Reidx.mem_lifts.mp hJ
    have hj : i ∈ J := by
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp (hm.symm ▸ Finset.mem_insert_self i I :
        i ∈ J.image π)
      exact (he j).mp e ▸ hj
    refine Finset.mem_image.mpr ⟨J.erase i,Reidx.mem_lifts.mpr ⟨?_,?_⟩,Finset.insert_erase hj⟩
    · rw [Finset.card_erase_of_mem hj,hc,Finset.card_insert_of_notMem hi,Nat.add_sub_cancel]
    ext j
    by_cases e : j = i
    · subst j
      simp [he,hi]
    constructor
    · intro h
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_insert.mp (hm ▸ Finset.mem_image_of_mem π
        (Finset.mem_of_mem_erase hl) : π l ∈ insert i I)).resolve_left e
    intro h
    have hj' : j ∈ J.image π := by rw [hm]; exact Finset.mem_insert_of_mem h
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj'
    exact Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨mt (he l).mpr e,hl⟩,rfl⟩
  intro h
  obtain ⟨K,hk,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hc,hm⟩ := Reidx.mem_lifts.mp hk
  have e := (he i).mpr rfl
  have hn : i ∉ K := by
    intro h
    apply hi
    rw [← hm,← e]
    exact Finset.mem_image_of_mem _ h
  rw [Reidx.mem_lifts,Finset.card_insert_of_notMem hn,Finset.card_insert_of_notMem hi,
    hc,Finset.image_insert,hm,e]
  exact ⟨rfl,rfl⟩

omit [NormedAlgebra ℝ A] in
theorem push_new (f : Gr A) (hk : k ≤ 0) {I : Finset ℤ} (hi : ∀ i ∈ I, i ≤ 0) :
    push (collapse k) f (insert 1 I) =
      ∑ J ∈ (collapse k).lifts I, f (insert 1 J) := by
  have he (j : ℤ) : collapse k j = 1 ↔ j = 1 := by
    rw [collapse_apply]; split <;> omega
  rw [push_apply,lifts_insert he (fun h => (by decide : ¬(1:ℤ) ≤ 0) (hi _ h)),
    Finset.sum_image]
  intro J hj K hK eq
  have hz (L : Finset ℤ) (hL : L ∈ (collapse k).lifts I) : 1 ∉ L :=
    fun e => (by decide : ¬(1:ℤ) ≤ 0) (collapse_old hk hi hL _ e)
  simpa only [Finset.erase_insert (hz J hj),Finset.erase_insert (hz K hK)] using
    congrArg (fun M : Finset ℤ => M.erase 1) eq

end Bost.An.Ops
