import Bost.OrHom.Colimit

/-! # Functoriality in equivariant maps -/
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

namespace Arrow
variable (u : Arrow G X Y)

def pushCone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : Cone 𝕜 G X j (H 𝕜 G Y j) where
  value := fun a {_} [_] [_] p => level a (u.onGroup p)
  mul := by
    intro a ι _ _ p q
    rw [u.onGroup_mul,level_mul]
  padR := by
    intro a ι κ _ _ _ _ p
    rw [u.onGroup_cls,u.onGroup_cls,u.loop_right,level_right]
  padL := by
    intro a ι κ _ _ _ _ p
    rw [u.onGroup_cls,u.onGroup_cls,u.loop_left,level_left]
  bott := by
    intro a ι _ _ p
    change level (j:=j) (a+1) (cls (u.loop (susp p))) = level a (cls (u.loop p))
    exact (congrArg (fun z => level (j:=j) (a+1) (cls z)) (u.loop_susp p)).trans
      (level_susp a (u.loop p))

def map (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : H 𝕜 G X j →+ H 𝕜 G Y j :=
  (u.pushCone 𝕜 j).lift

theorem map_level (a : ℕ) (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) :
    u.map 𝕜 j (level a p) = level a (u.onGroup p) := (u.pushCone 𝕜 j).lift_level a p

theorem map_loop (a : ℕ) (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))) :
    u.map 𝕜 j (level a (cls p)) = level a (cls (u.loop p)) := u.map_level a _

def ident (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] :
    Arrow G X X := ⟨id,continuous_id,fun _ _ => rfl⟩

theorem map_id : (ident G X).map 𝕜 j = AddMonoidHom.id (H 𝕜 G X j) := by
  apply hom_ext_loop
  intro a ι _ _ p
  rw [map_loop,AddMonoidHom.id_apply]
  exact congrArg (fun z => level a (cls z)) (GenLoop.ext _ _ fun x => induce_id (p x))

variable {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [Nonempty Z]

def comp (v : Arrow G Y Z) (u : Arrow G X Y) : Arrow G X Z :=
  ⟨v.f ∘ u.f,v.cont.comp u.cont,fun g t => (congrArg v.f (u.eqv g t)).trans (v.eqv g _)⟩

theorem map_comp (v : Arrow G Y Z) (u : Arrow G X Y) :
    (v.comp u).map 𝕜 j = (v.map 𝕜 j).comp (u.map 𝕜 j) := by
  apply hom_ext_loop
  intro a ι _ _ p
  rw [AddMonoidHom.comp_apply,map_loop,map_loop,map_loop]
  exact congrArg (fun z => level a (cls z)) (GenLoop.ext _ _ fun x =>
    (induce_comp u.f u.eqv v.f v.eqv (p x)).symm)

end Arrow

end Bost.OrHom
