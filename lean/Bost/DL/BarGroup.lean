module

public import Bost.DL.BarBott

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace BarCycle
variable [BottData 𝕜] {j : ℤ}

abbrev Gen (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (j : ℤ) :=
  Σ a, BarCycle 𝕜 G X (LV 𝕜 j a)

abbrev gen (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    FreeAbelianGroup (Gen 𝕜 G X j) := .of ⟨a,c⟩

def step (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    BarCycle 𝕜 G X (LV 𝕜 j (a+1)) :=
  c.bott.comap (snocHomeo _ _ a) (snocHomeo _ _ a).isProperMap

inductive Rel (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (j : ℤ) :
    FreeAbelianGroup (Gen 𝕜 G X j) → Prop
  | sum (a) (c d : BarCycle 𝕜 G X (LV 𝕜 j a)) :
      Rel _ _ _ j (gen a (c.add d) - gen a c - gen a d)
  | iso (a) (c d : BarCycle 𝕜 G X (LV 𝕜 j a)) (h : c.proj.Iso d.proj) :
      Rel _ _ _ j (gen a c - gen a d)
  | htpy (a) (H : BarCycle 𝕜 G X (LV 𝕜 j a × I)) :
      Rel _ _ _ j (gen a (H.at' 0) - gen a (H.at' 1))
  | degen (a) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) (h : c.proj.p = c.proj.q) :
      Rel _ _ _ j (gen a c)
  | bott (a) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
      Rel _ _ _ j (gen (a+1) (step a c) - gen a c)

def GroupK (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (j : ℤ) :=
  FreeAbelianGroup (Gen 𝕜 G X j) ⧸ AddSubgroup.closure {x | Rel 𝕜 G X j x}

instance : AddCommGroup (GroupK 𝕜 G X j) := by unfold GroupK; infer_instance

def cls (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) : GroupK 𝕜 G X j :=
  QuotientAddGroup.mk (gen a c)

theorem rel_zero {x : FreeAbelianGroup (Gen 𝕜 G X j)} (h : Rel 𝕜 G X j x) :
    (QuotientAddGroup.mk x : FreeAbelianGroup (Gen 𝕜 G X j) ⧸
      AddSubgroup.closure {x | Rel 𝕜 G X j x}) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

theorem cls_add (a : ℕ) (c d : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    cls a (c.add d) = cls a c + cls a d := by
  have h := rel_zero (Rel.sum a c d)
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_sub,sub_sub,sub_eq_zero] at h
  exact h

theorem cls_iso (a : ℕ) (c d : BarCycle 𝕜 G X (LV 𝕜 j a)) (he : c.proj.Iso d.proj) :
    cls a c = cls a d := by
  have h := rel_zero (Rel.iso a c d he)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

theorem cls_htpy (a : ℕ) (H : BarCycle 𝕜 G X (LV 𝕜 j a × I)) :
    cls a (H.at' 0) = cls a (H.at' 1) := by
  have h := rel_zero (Rel.htpy a H)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

theorem cls_step (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    cls (a+1) (step a c) = cls a c := by
  have h := rel_zero (Rel.bott a c)
  rw [QuotientAddGroup.mk_sub,sub_eq_zero] at h
  exact h

def evalGen (x : Gen 𝕜 G X j) : KGeom 𝕜 G X j := incl x.1 (KC.mk x.2.proj)

theorem evalGen_rel (x : FreeAbelianGroup (Gen 𝕜 G X j)) (h : Rel 𝕜 G X j x) :
    FreeAbelianGroup.lift evalGen x = 0 := by
  cases h with
  | sum a c d =>
    simp only [gen,map_add,map_sub,FreeAbelianGroup.lift_apply_of,evalGen,sub_sub,sub_eq_zero]
    exact (congrArg (incl a) (KC.mk_add c.proj d.proj)).trans (map_add _ _ _)
  | iso a c d he =>
    simp [gen,evalGen,KC.mk_iso he]
  | htpy a c =>
    simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,evalGen,sub_eq_zero]
    exact congrArg (incl a) (KC.mk_htpy c.proj)
  | degen a c he =>
    simp [gen,evalGen,KC.mk_degen he]
  | bott a c =>
    simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,evalGen,sub_eq_zero]
    rw [← incl_step a (KC.mk c.proj),bottStep,AddMonoidHom.comp_apply,KC.bott_mk,KC.comap_mk]
    rfl

def toGeom : GroupK 𝕜 G X j →+ KGeom 𝕜 G X j :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift evalGen) (by
    rw [AddSubgroup.closure_le]; exact fun _ h => evalGen_rel _ h)

@[simp] theorem toGeom_cls (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    toGeom (cls a c) = incl a (KC.mk c.proj) :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of evalGen ⟨a,c⟩)

end BarCycle
end Bost.DL
