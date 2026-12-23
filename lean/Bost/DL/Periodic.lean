module

public import Bost.DL.Cycles

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable [BottData 𝕜] [Charts G X]

abbrev Generator (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (j : ℤ) :=
  Σ a, Cycle 𝕜 G X (LV 𝕜 j a)

abbrev gen {j : ℤ} (a : ℕ) (c : Cycle 𝕜 G X (LV 𝕜 j a)) :
    FreeAbelianGroup (Generator 𝕜 G X j) := .of ⟨a,c⟩

def next {j : ℤ} (a : ℕ) (c : Cycle 𝕜 G X (LV 𝕜 j a)) :
    Cycle 𝕜 G X (LV 𝕜 j (a+1)) :=
  Cycle.pack (c.unpack.bott.comap (snocHomeo _ _ a) (snocHomeo _ _ a).isProperMap)

inductive Relation (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Charts G X] (j : ℤ) :
    FreeAbelianGroup (Generator 𝕜 G X j) → Prop
  | sum (a) (c d : Cycle 𝕜 G X (LV 𝕜 j a)) :
      Relation _ _ _ j (gen a (c.add d) - gen a c - gen a d)
  | iso (a) (c d : Cycle 𝕜 G X (LV 𝕜 j a)) (h : c.Iso d) :
      Relation _ _ _ j (gen a c - gen a d)
  | htpy (a) (H : Cycle 𝕜 G X (LV 𝕜 j a × I)) :
      Relation _ _ _ j (gen a (H.at' 0) - gen a (H.at' 1))
  | degen (a) (c : Cycle 𝕜 G X (LV 𝕜 j a)) (h : c.degen) :
      Relation _ _ _ j (gen a c)
  | bott (a) (c : Cycle 𝕜 G X (LV 𝕜 j a)) :
      Relation _ _ _ j (gen (a+1) (next a c) - gen a c)

def Periodic (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] [Charts G X] (j : ℤ) :=
  FreeAbelianGroup (Generator 𝕜 G X j) ⧸ AddSubgroup.closure {x | Relation 𝕜 G X j x}

variable {j : ℤ}
instance : AddCommGroup (Periodic 𝕜 G X j) := by unfold Periodic; infer_instance

def mk (a : ℕ) (c : Cycle 𝕜 G X (LV 𝕜 j a)) : Periodic 𝕜 G X j :=
  QuotientAddGroup.mk (gen a c)

theorem rel_zero {x : FreeAbelianGroup (Generator 𝕜 G X j)} (h : Relation 𝕜 G X j x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Generator 𝕜 G X j) ⧸
      AddSubgroup.closure {x | Relation 𝕜 G X j x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

def enter (a : ℕ) : KC 𝕜 G X (LV 𝕜 j a) →+ Periodic 𝕜 G X j :=
  KC.lift (fun c => mk a (Cycle.pack c)) (KC.lift_rel _ (by
    intro c d
    have h := rel_zero (Relation.sum a (Cycle.pack c) (Cycle.pack d))
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
    exact h) (by
    intro c d hc
    have h := rel_zero (Relation.iso a (Cycle.pack c) (Cycle.pack d) hc)
    rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
    exact h) (by
    intro H
    have h := rel_zero (Relation.htpy a (Cycle.pack H))
    rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
    exact h) (by
    intro c h
    exact rel_zero (Relation.degen a (Cycle.pack c) (congrFun h))))

@[simp] theorem enter_mk (a : ℕ) (c : Cyc 𝕜 G X (LV 𝕜 j a)) :
    enter a (KC.mk c) = mk a (Cycle.pack c) := KC.lift_mk _ _ _

abbrev base (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :=
  Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat → ℝ

theorem enter_step (a : ℕ) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    enter (a+1) (bottStep 𝕜 G X (base 𝕜 j) a x) = enter a x := by
  obtain ⟨c,rfl⟩ := KC.exists_cyc x
  have h := rel_zero (Relation.bott a (Cycle.pack c))
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  rw [bottStep, AddMonoidHom.comp_apply, KC.bott_mk, KC.comap_mk, enter_mk, enter_mk]
  exact h

theorem enter_trans (a b : ℕ) (hab : a ≤ b) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    enter b (bottTrans 𝕜 G X (base 𝕜 j) a b hab x) = enter a x := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [bottTrans_succ _ _ _ _ _ _ h, AddMonoidHom.comp_apply, enter_step, ih]

def fromGeom : KGeom 𝕜 G X j →+ Periodic 𝕜 G X j :=
  AddCommGroup.DirectLimit.lift _ _ _ enter enter_trans

end Bost.DL
