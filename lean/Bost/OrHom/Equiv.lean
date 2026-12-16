import Bost.OrHom.Compare

/-! # Identification with the single-orbit model -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.OrHom
open Spec Strict
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}

omit [Fintype N] in
theorem toPi_cls (p : OrbitLoop 𝕜 G (EFin G) ι N) : toPi (cls p) = cmark (markC p) := rfl
omit [Fintype N] in
theorem fromPi_mark (p : CLoop 𝕜 G ι N) : fromPi (cmark p) = cls (unmarkC p) := rfl

def toCone : Cone 𝕜 G (EFin G) j (GroupAt 𝕜 G j) where
  value := fun a {_} [_] [_] p => inC a (toPi p)
  mul := by
    intro a ι _ _ p q
    have e : toPi (p*q) = toPi p * toPi q := Coeff.onPi_mul _ _ _ _ _
    rw [e]
    exact (orbitCone 𝕜 G j).mul a _ _
  padR := by
    intro a ι κ _ _ _ _ p
    rw [toPi_cls,toPi_cls,mark_right]
    exact (orbitCone 𝕜 G j).right a _
  padL := by
    intro a ι κ _ _ _ _ p
    rw [toPi_cls,toPi_cls,mark_left]
    exact (orbitCone 𝕜 G j).left a _
  bott := by
    intro a ι _ _ p
    change inC (j:=j) (a+1) (cmark (markC (susp p))) = inC a (cmark (markC p))
    exact (congrArg (fun z => inC (j:=j) (a+1) (cmark z)) (mark_susp p)).trans
      (inC_susp a _)

def fromCone : OrbitCone 𝕜 G j (H 𝕜 G (EFin G) j) where
  value := fun a {_} [_] [_] p => level a (fromPi p)
  mul := by
    intro a ι _ _ p q
    have e : fromPi (p*q) = fromPi p * fromPi q := Coeff.onPi_mul _ _ _ _ _
    rw [e,level_mul]
  right := by
    intro a ι κ _ _ _ _ p
    rw [fromPi_mark,fromPi_mark,unmark_right,level_right]
  left := by
    intro a ι κ _ _ _ _ p
    rw [fromPi_mark,fromPi_mark,unmark_left,level_left]
  rename := by
    intro a ι κ _ _ _ _ r p
    rw [fromPi_mark,fromPi_mark,unmark_rename,level_rename]
  susp := by
    intro a ι _ _ p
    change level (j:=j) (a+1) (cls (unmarkC (suspC p))) = level a (cls (unmarkC p))
    exact (congrArg (fun z => level (j:=j) (a+1) (cls z)) (unmark_susp p)).trans
      (level_susp a _)

theorem to_level (a : ℕ) (p : OrbitPi 𝕜 G (EFin G) ι (axis 𝕜 j (a+1))) :
    toCone.lift (level a p) = inC a (toPi p) := toCone.lift_level a p

theorem from_level (a : ℕ) (p : CPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    fromCone.lift (inC a p) = level a (fromPi p) := fromCone.lift_inC a p

theorem from_comp_to :
    fromCone.lift.comp toCone.lift = AddMonoidHom.id (H 𝕜 G (EFin G) j) := by
  apply hom_ext
  intro a ι _ _ p
  rw [AddMonoidHom.comp_apply,to_level,from_level,from_to,AddMonoidHom.id_apply]

theorem to_comp_from :
    toCone.lift.comp fromCone.lift = AddMonoidHom.id (GroupAt 𝕜 G j) := by
  apply inC_ext
  intro a ι _ _ p
  rw [AddMonoidHom.comp_apply,from_level,to_level,to_from,AddMonoidHom.id_apply]

def normEquiv : H 𝕜 G (EFin G) j ≃+ GroupAt 𝕜 G j where
  toFun := toCone.lift
  invFun := fromCone.lift
  left_inv x := DFunLike.congr_fun from_comp_to x
  right_inv x := DFunLike.congr_fun to_comp_from x
  map_add' := _root_.map_add _

theorem normEquiv_level (a : ℕ) (p : OrbitLoop 𝕜 G (EFin G) ι (axis 𝕜 j (a+1))) :
    normEquiv (level a (cls p)) = inC a (cmark (markC p)) := to_level _ _

end Bost.OrHom
