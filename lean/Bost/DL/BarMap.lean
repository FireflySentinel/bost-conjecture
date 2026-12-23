module

public import Bost.DL.BarComparison

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace BarCycle

variable {V : Type} [TopologicalSpace V]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  (f : X → Y) (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)

def push (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (c : BarCycle 𝕜 G X V) : BarCycle 𝕜 G Y V :=
  build (c.proj.map f hf he) c.wt c.cont (by
    intro z
    refine ⟨(c.valid z).1,(c.valid z).2.1,?_⟩
    rintro ⟨i,g,j⟩ h
    have h' : c.proj.lab i z = g • c.proj.lab j z := (c.valid z).2.2 (i,g,j) h
    exact (congrArg f h').trans (he _ _))

variable [BottData 𝕜] {j : ℤ}

def mapGen (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x)
    (x : Gen 𝕜 G X j) : GroupK 𝕜 G Y j :=
  cls x.1 (x.2.push f hf he)

theorem mapGen_rel (x : FreeAbelianGroup (Gen 𝕜 G X j)) (h : Rel 𝕜 G X j x) :
    FreeAbelianGroup.lift (mapGen f hf he) x = 0 := by
  cases h with
  | sum a c d =>
    simp only [gen,map_add,map_sub,FreeAbelianGroup.lift_apply_of,mapGen,sub_sub,sub_eq_zero]
    refine Eq.trans ?_ (cls_add a (c.push f hf he) (d.push f hf he))
    exact cls_iso a _ _ (Cyc.map_add f hf he c.proj d.proj)
  | iso a c d hi =>
    simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,mapGen,sub_eq_zero]
    exact cls_iso a _ _ (hi.map f hf he)
  | htpy a H =>
    simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,mapGen,sub_eq_zero]
    exact cls_htpy a (H.push f hf he)
  | degen a c hd =>
    simp only [gen,FreeAbelianGroup.lift_apply_of,mapGen]
    exact rel_zero (Rel.degen a (c.push f hf he) hd)
  | bott a c =>
    simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,mapGen,sub_eq_zero]
    exact cls_step a (c.push f hf he)

def map (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) (j : ℤ) :
    GroupK 𝕜 G X j →+ GroupK 𝕜 G Y j :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (mapGen f hf he)) (by
    rw [AddSubgroup.closure_le]; exact fun _ h => mapGen_rel _ _ _ _ h)

@[simp] theorem map_cls (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    map f hf he j (cls a c) = cls a (c.push f hf he) :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of (mapGen f hf he) ⟨a,c⟩)

theorem natural :
    toGeom.comp (map (𝕜 := 𝕜) f hf he j) = (KGeom.map 𝕜 G X f hf he j).comp toGeom := by
  apply hom_ext
  intro a c
  simp only [AddMonoidHom.comp_apply,map_cls,toGeom_cls]
  have h : KGeom.map 𝕜 G X f hf he j (incl a (KC.mk c.proj)) =
      incl a (KC.map f hf he (KC.mk c.proj)) :=
    AddCommGroup.DirectLimit.map_apply_of _ _ _
  rw [h,KC.map_mk]
  rfl

end BarCycle
end Bost.DL
