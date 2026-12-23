module

public import Bost.DL.BarInverse

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace BarCycle
variable [BottData 𝕜] {j : ℤ} (r : Resolutions 𝕜 G X)

def enter (a : ℕ) : KC 𝕜 G X (LV 𝕜 j a) →+ GroupK 𝕜 G X j :=
  KC.lift (fun c => cls a (lift r c))
    (KC.lift_rel _ (lift_add r a) (fun _ _ => lift_iso r a _ _) (lift_htpy r a) (lift_degen r a))

@[simp] theorem enter_mk (a : ℕ) (c : Cyc 𝕜 G X (LV 𝕜 j a)) :
    enter r a (KC.mk c) = cls a (lift r c) := KC.lift_mk _ _ _

theorem enter_step (a : ℕ) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    enter r (a+1) (bottStep 𝕜 G X (base 𝕜 j) a x) = enter r a x := by
  obtain ⟨c,rfl⟩ := KC.exists_cyc x
  have he : KC.mk c = KC.mk (lift r c).proj := by
    simpa only [right_zero,right_one] using KC.mk_htpy (rightHtpy r c)
  rw [he,bottStep,AddMonoidHom.comp_apply,KC.bott_mk,KC.comap_mk,enter_mk,enter_mk,cls_lift_proj]
  exact (cls_lift_proj r (a+1) (step a (lift r c))).trans (cls_step a _)

theorem enter_trans (a b : ℕ) (hab : a ≤ b) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    enter r b (bottTrans 𝕜 G X (base 𝕜 j) a b hab x) = enter r a x := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [bottTrans_succ _ _ _ _ _ _ h, AddMonoidHom.comp_apply, enter_step, ih]

def fromGeom : KGeom 𝕜 G X j →+ GroupK 𝕜 G X j :=
  AddCommGroup.DirectLimit.lift _ _ _ (enter r) (enter_trans r)

@[simp] theorem fromGeom_incl (a : ℕ) (x : KC 𝕜 G X (LV 𝕜 j a)) :
    fromGeom r (incl a x) = enter r a x := AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem hom_ext {A : Type*} [AddCommGroup A] {f g : GroupK 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)), f (cls a c) = g (cls a c)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ (fun x => h x.1 x.2))

def comparison : GroupK 𝕜 G X j ≃+ KGeom 𝕜 G X j where
  toFun := toGeom
  invFun := fromGeom r
  map_add' := map_add _
  left_inv := by
    have he : ((fromGeom r).comp toGeom : GroupK 𝕜 G X j →+ GroupK 𝕜 G X j) = AddMonoidHom.id _ := by
      apply hom_ext
      intro a c
      simp
    exact fun x => DFunLike.congr_fun he x
  right_inv := by
    intro x
    unfold KGeom at x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | _ a y =>
      change toGeom (fromGeom r (incl (j := j) a y)) = incl (j := j) a y
      obtain ⟨c,rfl⟩ := KC.exists_cyc y
      rw [fromGeom_incl,enter_mk,toGeom_cls]
      exact congrArg (incl a) (by
        simpa only [right_zero,right_one] using (KC.mk_htpy (rightHtpy r c)).symm)

end BarCycle
end Bost.DL
