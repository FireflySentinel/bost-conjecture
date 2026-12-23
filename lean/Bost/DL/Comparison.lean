module

public import Bost.DL.Periodic

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

variable [BottData 𝕜] [Charts G X] {j : ℤ}

def incl (a : ℕ) : KC 𝕜 G X (LV 𝕜 j a) →+ KGeom 𝕜 G X j :=
  AddCommGroup.DirectLimit.of (fun a => KC 𝕜 G X (LV 𝕜 j a))
    (bottTrans 𝕜 G X (base 𝕜 j)) a

omit [Charts G X] in
theorem incl_step (a : ℕ) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    incl (a+1) (bottStep 𝕜 G X (base 𝕜 j) a x) = incl a x := by
  have he : bottTrans 𝕜 G X (base 𝕜 j) a (a+1) (Nat.le_succ a) =
      bottStep 𝕜 G X (base 𝕜 j) a := by
    rw [bottTrans_succ _ _ _ _ _ _ le_rfl,bottTrans_self,AddMonoidHom.comp_id]
  rw [← he]
  exact AddCommGroup.DirectLimit.of_f _ _

def classOf (x : Generator 𝕜 G X j) : KGeom 𝕜 G X j := incl x.1 (KC.mk x.2.unpack)

theorem classOf_rel (x : FreeAbelianGroup (Generator 𝕜 G X j)) (h : Relation 𝕜 G X j x) :
    FreeAbelianGroup.lift classOf x = 0 := by
  cases h with
  | sum a c d =>
    simp [gen,classOf,Cycle.add,KC.mk_add]
  | iso a c d he =>
    simp [gen,classOf,KC.mk_iso (show c.unpack.Iso d.unpack from he)]
  | htpy a c =>
    simp [gen,classOf,Cycle.at',KC.mk_htpy c.unpack]
  | degen a c he =>
    simp [gen,classOf,KC.mk_degen (c := c.unpack) (funext he)]
  | bott a c =>
    simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,classOf,sub_eq_zero]
    rw [← incl_step a (KC.mk c.unpack),bottStep,AddMonoidHom.comp_apply,KC.bott_mk,KC.comap_mk]
    rfl

def toGeom : Periodic 𝕜 G X j →+ KGeom 𝕜 G X j :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift classOf) (by
    rw [AddSubgroup.closure_le]; exact fun _ h => classOf_rel _ h)

@[simp] theorem toGeom_mk (a : ℕ) (c : Cycle 𝕜 G X (LV 𝕜 j a)) :
    toGeom (mk a c) = incl a (KC.mk c.unpack) :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of classOf ⟨a,c⟩)

@[simp] theorem fromGeom_incl (a : ℕ) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    fromGeom (incl a x) = enter a x := AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem hom_ext {A : Type*} [AddCommGroup A] {f g : Periodic 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) (c : Cycle 𝕜 G X (LV 𝕜 j a)), f (mk a c) = g (mk a c)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ (fun x => h x.1 x.2))

def comparison : Periodic 𝕜 G X j ≃+ KGeom 𝕜 G X j where
  toFun := toGeom
  invFun := fromGeom
  map_add' := map_add _
  left_inv := by
    have he : (fromGeom.comp toGeom : Periodic 𝕜 G X j →+ Periodic 𝕜 G X j) = AddMonoidHom.id _ := by
      apply hom_ext
      intro a c
      simp
    exact fun x => DFunLike.congr_fun he x
  right_inv := by
    intro x
    unfold KGeom at x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | _ a y =>
      change toGeom (fromGeom (incl (j := j) a y)) = incl (j := j) a y
      obtain ⟨c,rfl⟩ := KC.exists_cyc y
      simp

end Bost.DL
