import Bost.Telescope.Comparison
import Bost.OrHom.Functor

/-! # Naturality of the comparison with the sequential direct limit -/
noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Topology ContinuousMap
namespace Bost.Telescope
open Spec Strict OrHom
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [Nonempty X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [Nonempty Y]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : Type} [Fintype N] {j : ℤ}
    {α τ ρ : Type} [Fintype α] [Fintype τ] [Fintype ρ]
    [DecidableEq α] [DecidableEq τ] [DecidableEq ρ]
open GenLoop
variable {A : Type*} [AddCommGroup A]
variable [NeZero (BottData.d 𝕜)]

section
variable (𝕜 j)

def mapAt (u : OrHom.Arrow G X Y) (a : ℕ) : GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G Y j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul (u.onGroup p.toMul))
    (fun p q => congrArg Additive.ofMul (u.onGroup_mul p.toMul q.toMul))

end

variable (u : OrHom.Arrow G X Y)

omit [NeZero (BottData.d 𝕜)] in
theorem mapAt_element (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    mapAt 𝕜 j u a (element a p) = element a (u.loop p) := rfl

omit [NeZero (BottData.d 𝕜)] in
theorem loop_advance (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    u.loop (advance p) = advance (u.loop p) :=
  (u.loop_right (κ:=Next 𝕜 (Width 𝕜 a)) (susp p)).trans
    (congrArg (right (Next 𝕜 (Width 𝕜 a))) (u.loop_susp p))

theorem mapAt_step (a : ℕ) (x : GroupAt 𝕜 G X j a) :
    mapAt 𝕜 j u (a+1) (step 𝕜 G X j a x) = step 𝕜 G Y j a (mapAt 𝕜 j u a x) := by
  obtain ⟨p,rfl⟩ := element_surj a x
  rw [mapAt_element,step_element,step_element,mapAt_element,loop_advance]

theorem mapAt_transition (a b : ℕ) (h : a ≤ b) (x : GroupAt 𝕜 G X j a) :
    mapAt 𝕜 j u b (transition 𝕜 G X j a b h x) =
      transition 𝕜 G Y j a b h (mapAt 𝕜 j u a x) := by
  induction b,h using Nat.le_induction with
  | base => rw [identity,identity]; rfl
  | succ b h ih =>
    rw [successor _ _ _ _ a b h,successor _ _ _ _ a b h,AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply,mapAt_step,ih]

variable (𝕜 j) in
/-- Map of direct limits induced by the maps of the individual homotopy groups. -/
def induced (v : OrHom.Arrow G X Y) : Limit 𝕜 G X j →+ Limit 𝕜 G Y j :=
  AddCommGroup.DirectLimit.map (mapAt 𝕜 j v)
    (fun a b h => AddMonoidHom.ext (mapAt_transition v a b h))

theorem induced_enter (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    induced 𝕜 j u (enter a p) = enter a (u.loop p) := by
  unfold induced enter includeAt
  rw [AddCommGroup.DirectLimit.map_apply_of,mapAt_element]

variable [NeZero (BottData.c 𝕜)]

theorem natural (x : Limit 𝕜 G X j) :
    comparison (induced 𝕜 j u x) = u.map 𝕜 j (comparison x) := by
  obtain ⟨a,p,rfl⟩ := represents x
  rw [induced_enter,comparison_enter,comparison_enter,OrHom.Arrow.map_loop]

end Bost.Telescope
