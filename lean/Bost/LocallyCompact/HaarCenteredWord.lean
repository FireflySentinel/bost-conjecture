module

public import Bost.LocallyCompact.HaarWordOperators
public import Bost.An.Ops.RelativeWord
public import Bost.An.Ops.Window

@[expose] public section

noncomputable section
open Function Filter MeasureTheory

namespace Bost.LocallyCompact.haarPathSpace

open Bost.An Bost.An.Ops Gr Kernel Node

variable {H M : Type} {A : Type*} [Group H] [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Conn H} {μ : Measure M} {g : H → M → H} {W : H → M → A →L[ℝ] A}

local notation "U" => haarPathSpace C μ g W
local notation "V" => relative C μ g W

private theorem forgetReach {n : ℕ} {x y : Node H} (h : (nodeTree μ g W).Reach n x y) :
    (Node.tree (fun _ : H => (0:A))).Reach n x y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨j,t,ht,hr⟩ := h
    exact ⟨g x.c j,t,ht,ih hr⟩

theorem nodeTail_reach {n : ℕ} {x y : Node H} (h : x.Tail) (hr : (nodeTree μ g W).Reach n x y) : y.Tail :=
  tail_reach h (forgetReach hr)

theorem nodeCovers_jumps {n : ℕ} {x y : Node H} {S : Finset ℤ} (h : x.Covers S) (hS : x.tame.toFinset ⊆ S)
    (hr : (nodeTree μ g W).Reach n x y) : y.tame.toFinset ⊆ S ∪ extra x.l n :=
  h.jumps hS (forgetReach hr)

theorem move_iter {n : ℕ} {x : Node H} {F : Node H → A} {a : A} (t : ℝ)
    (h : (nodeTree μ g W).Iter n (x.move t) F a) :
    (nodeTree μ g W).Iter n x (fun y => F (y.move t)) a := by
  induction n generalizing x a with
  | zero => exact h
  | succ n ih =>
    obtain ⟨f,⟨hf,hI,hs⟩,he⟩ := h
    have hp := (measurePreserving_add_right volume t).restrict_preimage (measurableSet_Ioi (a := x.v x.l+t))
    rw [show (fun r => r+t) ⁻¹' Set.Ioi (x.v x.l+t) = Set.Ioi (x.v x.l) by ext; simp] at hp
    let f' := fun j r => f j (r+t)
    have hd (j : M) : (nodeTree μ g W).density x f' j = (nodeTree μ g W).density (x.move t) f j := by
      change W x.c j (∫ r in Set.Ioi (x.v x.l), f j (r+t)) =
        W x.c j (∫ r in Set.Ioi (x.v x.l+t), f j r)
      rw [hp.integral_comp (MeasurableEquiv.addRight t).measurableEmbedding]
      rfl
    refine ⟨f',⟨fun j => (hp.integrable_comp (g := f j) (hf j).aestronglyMeasurable).mpr (hf j),?_,?_⟩,?_⟩
    · simp_rw [hd]
      exact hI
    · simp_rw [hd]
      exact hs
    · intro j r hr
      apply ih
      rw [show (nodeTree μ g W).next x j r = x.advance (g x.c j) r from rfl,← move_next x t _ hr]
      exact he j (r+t) (add_lt_add_left hr _)

theorem ext_apply (u : V) : Reset u.val.val u.val.val := by
  have h : P u.val = u.val := congrArg Subtype.val (retract C μ g W u)
  have he := reset_eq u.val
  rwa [h] at he

def nodeCenter (x : Node H) (u : V) : Gr A := nodeRead (x.move (-x.v x.l)) u.val

def nodeColumn (x : Node H) (u : V) (J : Column) : A :=
  u.val.val (space.colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J)

theorem nodeColumns (x : Node H) (u : V) (I : Finset ℤ) (hI : ∀ i ∈ I, i ≤ x.l) :
    HasSum (fun J : Column => terminal x.l (J.move x.l) I • (cut (x.v x.l) • nodeColumn x u J))
      (nodeRead x u.val I) := by
  rw [nodeRead_eq _ _ hI]
  refine (ext_apply u (x.row I hI)).congr_fun fun J => ?_
  rw [terminal_shift,push_shift_apply,← mul_smul,mul_comm]
  simp only [nodeColumn,space.colRow,Node.row,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,zero_add]

theorem nodeCenter_sum (x : Node H) (u : V) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    HasSum (fun J : Column => terminal x.l (J.move x.l) I • nodeColumn x u J) (nodeCenter x u I) := by
  let y := x.move (-x.v x.l)
  have hs := nodeColumns y u I hi
  refine hs.congr_fun fun J => ?_
  have he : y.v y.l = 0 := by simp [y,move,Gr.translate]
  rw [he,cut_one (by norm_num : (0:ℝ) ≤ 2),one_smul]
  unfold nodeColumn
  congr 2
  simp only [y,move,space.colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,
    Gr.translate,zero_add,add_neg_cancel,neg_zero,add_zero,sub_eq_add_neg]

theorem nodeEntry_sum (x : Node H) (u : V) {m : ℕ} (hl : x.l = m) (I : Finset ℤ)
    (hI : ∀ i ∈ I, i < 0) (a : Gr ℝ) :
    HasSum (fun J : Column => entry a m I (J.move m) • nodeColumn x u J)
      ((-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) a * nodeCenter x u) (I ∪ future m))) := by
  simp only [entry,mul_smul]
  apply HasSum.const_smul
  apply terminal_mul
  intro K hK
  have hOld (i : ℤ) (hi : i ∈ K) : i ≤ x.l := by
    rcases Finset.mem_union.mp (hK hi) with hi|hi
    · exact (hI i hi).le.trans x.hl
    · exact (Finset.mem_Ioc.mp hi).2.trans_eq hl.symm
  simpa only [hl] using nodeCenter_sum x u K hOld

theorem nodeEntry_window (x : Node H) (u : V) {m : ℕ} (hl : x.l = m)
    (hm : x.v 0+1 ≤ x.v x.l) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0) (a : Gr ℝ)
    (hRecent : ∀ (J : Column) i, i ∈ J.val → x.v (i+x.l) ≤ x.v x.l-1 → nodeColumn x u J = 0) :
    (∑ J ∈ Column.window m, entry a m I (J.move m) • nodeColumn x u J) =
      (-1 : ℝ)^(m*I.card) • ((mapHom (algebraMap ℝ A) a * nodeCenter x u) (I ∪ future m)) := by
  rw [← (nodeEntry_sum x u hl I hI a).tsum_eq]
  symm
  apply tsum_eq_sum
  intro J hJ
  rw [Column.mem_window] at hJ
  obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp hJ
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have hlt := J.property _ hj
  rw [Finset.mem_Ioo] at ho
  have hv := x.cuts.strict.monotone (show j+x.l ≤ 0 by omega)
  rw [hRecent J j hj (by linarith),smul_zero]

theorem nodeRead_move (x : Node H) (u : V) (t : ℝ) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    nodeRead (x.move t) u.val I = cut (x.v x.l+t) • nodeCenter x u I := by
  let y := x.move t
  have hs := nodeColumns y u I hi
  refine hs.unique (((nodeCenter_sum x u I hi).const_smul (cut (x.v x.l+t))).congr_fun fun J => ?_)
  rw [smul_comm (cut (x.v x.l+t))]
  unfold nodeColumn
  have hv : (fun i => y.v (i+y.l)-y.v y.l) = (fun i => x.v (i+x.l)-x.v x.l) := by
    funext i
    simp [y,move,Gr.translate]
  simp only [space.colRow,Row.atZero,Row.atCut,Function.comp_apply,Reidx.shift_apply,zero_add,hv]
  rfl

theorem nodeRead_center (x : Node H) (u : V) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    nodeRead x u.val I = cut (x.v x.l) • nodeCenter x u I := by
  have he : x.move 0 = x := by
    cases x; unfold move; congr 1; funext i; simp [Gr.translate]
  simpa only [he,add_zero] using nodeRead_move x u 0 I hi

private theorem nodeColumn_jumps (x : Node H) (u : V) (J : Column) (h : nodeColumn x u J ≠ 0) :
    J.move x.l ⊆ x.tame.toFinset := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  let row := space.colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J
  have hneg := J.property j hj
  apply x.tame.mem_toFinset.mpr
  intro he
  have hzero : j ∉ row.x.cuts := by
    rw [History.mem_cuts]
    push Not
    refine ⟨hneg.ne,?_⟩
    change x.b (min j 0+x.l) = x.b (min (j+1) 0+x.l)
    rw [min_eq_left hneg.le,min_eq_left (show j+1 ≤ 0 by omega),show j+1+x.l = j+x.l+1 by omega]
    exact he
  apply h
  change u.val.val row = 0
  rw [← (test u.val).read row]
  exact ((test u.val).supported row.x row.c).zero row.v row.I j hj hzero

theorem nodeCenter_horizontal {x : Node H} (u : V) {S : Finset ℤ} (hs : x.Covers S)
    (hS : x.tame.toFinset ⊆ S) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    interior S (nodeCenter x u) I = 0 := by
  have hh (i : ℤ) (h : i ∈ S) :
      HasSum (fun J : Column => ins i (terminal x.l (J.move x.l)) I • nodeColumn x u J)
        (ins i (nodeCenter x u) I) := by
    simp only [ins_apply]
    by_cases he : i ∈ I
    · simp [he]
    simp only [he,ite_false]
    have hj : ∀ j ∈ insert i I, j ≤ x.l := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hs.old _ h
      exact hi _ hj
    refine ((nodeCenter_sum x u _ hj).const_smul _).congr_fun fun J => ?_
    rw [smul_assoc]
  rw [interior_apply,Gr.sum_apply]
  refine (hasSum_sum hh).unique ?_
  have he : (fun J : Column => ∑ i ∈ S, ins i (terminal x.l (J.move x.l)) I • nodeColumn x u J) =
      fun _ => (0:A) := by
    funext J
    rw [← Finset.sum_smul,← Gr.sum_apply,← interior_apply]
    by_cases h : nodeColumn x u J = 0
    · rw [h,smul_zero]
    rw [interior_terminal hs.here (fun j hj => hS (nodeColumn_jumps x u J h hj)),Gr.zero_apply,zero_smul]
  rw [he]
  exact hasSum_zero

def nodeIntegrand (C : Conn H) (l : ℤ) (n : ℕ) (u : V) (a : Gr ℝ) (y : Node H) :=
  C.z y.b l (l+n) y.v • (mapHom (algebraMap ℝ A) a * nodeCenter y u)

theorem nodeIntegrand_horizontal {x : Node H} {S : Finset ℤ} (u : V) (l : ℤ) (n : ℕ) (a : Gr ℝ)
    (hs : x.Covers S) (hS : x.tame.toFinset ⊆ S) (ha : interior S a = 0)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) : interior S (nodeIntegrand C l n u a x) I = 0 := by
  rw [nodeIntegrand,Node.interior_smul,interior_mul,Node.interior_map,ha,map_zero,zero_mul,zero_add,
    Gr.smul_apply,Gr.mul_apply]
  suffices (∑ J ∈ I.powerset, (-1:ℤ)^Gr.inv J (I \ J) •
      (bar (mapHom (algebraMap ℝ A) a) J * interior S (nodeCenter x u) (I \ J))) = 0 by rw [this,smul_zero]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [nodeCenter_horizontal u hs hS _ (fun i h => hi _ (Finset.mem_sdiff.mp h).1),mul_zero,smul_zero]

def HaarIntegrates (n : ℕ) (x : Node H) (F : Node H → Gr A) (f : Gr A) :=
  ∀ (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) → (nodeTree μ g W).Iter n x
    (fun y => (-1:ℤ)^(n*I.card) • F y (I ∪ extra x.l n)) (f I)

theorem HaarIntegrates.horizontal {n : ℕ} {x : Node H} {f : Gr A} {F : Node H → Gr A} {S : Finset ℤ}
    (h : HaarIntegrates (μ := μ) (g := g) (W := W) n x F f) (hs : x.Covers S)
    (hf : ∀ y, (nodeTree μ g W).Reach n x y → ∀ I, (∀ i ∈ I, i ≤ y.l) →
      interior (S ∪ extra x.l n) (F y) I = 0)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) : interior S f I = 0 := by
  let r := (-1:ℤ)^(n*(I.card+1))
  have hh (i : ℤ) (hS : i ∈ S) :
      (nodeTree μ g W).Iter n x (fun y => r • ins i (F y) (I ∪ extra x.l n)) (ins i f I) := by
    by_cases he : i ∈ I
    · simp only [ins_apply,he,Finset.mem_union,true_or,ite_true,smul_zero]
      exact HaarTransition.Iter.zero _ _ _
    have hj : ∀ j ∈ insert i I, j ≤ x.l := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hs.old _ hS
      exact hi _ hj
    rw [ins_apply,ite_eq_right he]
    refine ((h _ hj).zsmul _).congr fun y _ => ?_
    rw [ins_extra _ (hs.old _ hS) _ _ he,Finset.card_insert_of_notMem he,smul_comm]
  rw [interior_apply,Gr.sum_apply]
  refine (HaarTransition.Iter.sum hh).unique ?_
  refine (HaarTransition.Iter.zero _ _ _).congr fun y hy => ?_
  rw [← Finset.smul_sum,← Gr.sum_apply,← interior_apply,← interior_extra,
    hf y hy _ (fun i h' => (extra_le hi n i h').trans (nodeReach hy).2.ge),smul_zero]

theorem nodeCenter_cut {T : AddMonoid.End U} (x : Node H) (u : V)
    (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (hl : x.l ∉ I) :
    nodeCenter x ((ops C μ g W).cut T u) I =
      nodeRead (x.move (-x.v x.l)) (T u.val) I := by
  rw [nodeCenter,nodeRead_eq _ _ hi,nodeRead_eq _ _ hi]
  apply ((reset_eq (T u.val)).restrict _ _ _).symm
  · simp [Node.row,Row.atCut,move,Gr.translate]
  simp [Node.row,Row.atCut,move,sub_eq_zero,hl]

def RelativeHaarWord (n : ℕ) (T : AddMonoid.End V) (F : Field H) : Prop :=
  ∀ (x : Node H), x.Tail → ∀ (u : V) (I : Finset ℤ), (∀ i ∈ I, i ≤ x.l) →
    ∀ a : Gr ℝ, Within x.l a →
    (nodeTree μ g W).Iter n x (fun y => (-1:ℤ)^(n*I.card) •
      nodeIntegrand C x.l n u (flip n a * F x.l y) y (I ∪ extra x.l n))
      ((mapHom (algebraMap ℝ A) a * nodeCenter x (T u)) I)

variable {n : ℕ} {T : AddMonoid.End (haarPathSpace C μ g W)} {F : Field H}

theorem HaarWord.shifted (h : HaarWord n T F) (hf : Invariant F)
    (x : Node H) (u : V) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) (a : Gr ℝ) (ha : Within x.l a) :
    (nodeTree μ g W).Iter n x (fun y => (-1:ℤ)^(n*I.card) •
      nodeIntegrand C x.l n u (flip n a * weight n F x.l y) y (I ∪ extra x.l n))
      ((mapHom (algebraMap ℝ A) a * nodeRead (x.move (-x.v x.l)) (T u.val)) I) := by
  let t := -x.v x.l
  refine (move_iter t (h (x.move t) u.val I hi a ha)).congr fun y hy => ?_
  obtain ⟨hp,hl⟩ := nodeReach hy
  have he : (mapHom (algebraMap ℝ A) (flip n a * F x.l y) * nodeRead (y.move t) u.val)
      (I ∪ extra x.l n) = (mapHom (algebraMap ℝ A) (flip n a * F x.l y) *
        (cut (len y.v x.l n) • nodeCenter y u)) (I ∪ extra x.l n) := by
    refine Gr.mul_congr (fun _ _ => rfl) fun J hj => ?_
    rw [nodeRead_move y u t J (fun i hm => (extra_le hi n i (hj hm)).trans hl.ge),
      Gr.smul_apply,len,hl,hp.cuts x.l le_rfl,sub_eq_add_neg]
  simp only [show (x.move t).l = x.l from rfl,hf x.l y t,
    show (y.move t).b = y.b from rfl,show (y.move t).v = Gr.translate y.v t from rfl,
    C.translate_z y.tame,he,nodeIntegrand,weight,mul_smul_comm,mapReal_smul,smul_mul_assoc,
    Gr.smul_apply]

theorem HaarWord.integrates (h : HaarWord n T F) (hf : Invariant F) (x : Node H) (u : V) :
    HaarIntegrates (μ := μ) (g := g) (W := W) n x (fun y => nodeIntegrand C x.l n u (weight n F x.l y) y)
      (nodeRead (x.move (-x.v x.l)) (T u.val)) := by
  intro I hi
  simpa only [flip_one,map_one,one_mul] using h.shifted hf x u I hi 1 (Within.one _)

theorem HaarWord.reset (h : HaarWord n T F) (hf : Invariant F) (hh : Horizontal n F)
    (x : Node H) (hx : x.Tail) (u : V) (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ x.l) :
    nodeCenter x ((ops C μ g W).cut T u) I = nodeRead (x.move (-x.v x.l)) (T u.val) I := by
  obtain ⟨S,hs,hj⟩ := cover hx
  refine hs.eq (nodeCenter_horizontal _ hs hj) ((h.integrates hf x u).horizontal hs ?_)
    (fun J hJ hl => nodeCenter_cut x u J hJ hl) I hi
  intro y hy J hJ
  obtain ⟨hp,hl⟩ := nodeReach hy
  apply nodeIntegrand_horizontal _ _ _ _ (hs.extend hp hl) (nodeCovers_jumps hs hj hy) _ _ hJ
  rw [weight,Node.interior_smul,hh x.l y _ (nodeCovers_jumps hs hj hy) (hs.range n),smul_zero]

theorem HaarWord.cut (h : HaarWord n T F) (hf : Invariant F) (hh : Horizontal n F) :
    RelativeHaarWord n ((ops C μ g W).cut T) (weight n F) := by
  intro x hx u I hi a ha
  rw [Gr.mul_congr (fun _ _ => rfl) (fun J hj => h.reset hf hh x hx u J (fun i h => hi i (hj h)))]
  exact h.shifted hf x u I hi a ha

end Bost.LocallyCompact.haarPathSpace
