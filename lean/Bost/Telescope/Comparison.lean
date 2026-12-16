import Bost.Telescope.Limit
import Bost.Telescope.Universal

/-! # Identification of the coend group with the sequential direct limit -/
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

namespace SeqCone
variable (c : SeqCone 𝕜 G X j A)

def atStage (a : ℕ) : GroupAt 𝕜 G X j a →+ A :=
  liftAt a (c.value a) (c.hom a) (c.join a)

theorem atStage_element (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    c.atStage a (element a p) = c.value a p := rfl

theorem atStage_step (a : ℕ) (x : GroupAt 𝕜 G X j a) :
    c.atStage (a+1) (Telescope.step 𝕜 G X j a x) = c.atStage a x := by
  obtain ⟨p,rfl⟩ := element_surj a x
  exact c.step a p

theorem atStage_transition (a b : ℕ) (h : a ≤ b) (x : GroupAt 𝕜 G X j a) :
    c.atStage b (transition 𝕜 G X j a b h x) = c.atStage a x := by
  induction b,h using Nat.le_induction with
  | base => rw [identity]; rfl
  | succ b h ih => rw [successor _ _ _ _ a b h,AddMonoidHom.comp_apply,c.atStage_step,ih]

def descend : Limit 𝕜 G X j →+ A :=
  AddCommGroup.DirectLimit.lift _ _ _ c.atStage c.atStage_transition

theorem descend_enter (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    c.descend (enter a p) = c.value a p :=
  (AddCommGroup.DirectLimit.lift_of _ _ _ _ _).trans (c.atStage_element a p)

end SeqCone

def stableCone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) :
    SeqCone 𝕜 G X j (H 𝕜 G X j) where
  value a p := level a (cls p)
  hom a := fun h => congrArg (OrHom.level a) (Quotient.sound h)
  join a i p q := by
    rw [← show cls q * cls p = cls (transAt i p q) from HomotopyGroup.mul_spec (i:=i),level_mul]
    exact add_comm _ _
  step a p := (level_right (κ:=Next 𝕜 (Width 𝕜 a)) (j:=j) (a+1) (susp p)).trans (level_susp a p)

variable [NeZero (BottData.c 𝕜)]

def toStable : Limit 𝕜 G X j →+ H 𝕜 G X j := (stableCone 𝕜 G X j).descend

def fromStable : H 𝕜 G X j →+ Limit 𝕜 G X j := (canonical 𝕜 G X j).lift

omit [NeZero (BottData.c 𝕜)] in
theorem toStable_enter (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    toStable (enter a p) = level a (cls p) := (stableCone 𝕜 G X j).descend_enter a p

theorem fromStable_level (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    fromStable (level a (cls p)) = enter a p := (canonical 𝕜 G X j).lift_level a p

theorem to_from : toStable.comp fromStable = AddMonoidHom.id (H 𝕜 G X j) := by
  apply Telescope.ext
  intro a p
  rw [AddMonoidHom.comp_apply,fromStable_level,toStable_enter,AddMonoidHom.id_apply]

theorem from_to : fromStable.comp toStable = AddMonoidHom.id (Limit 𝕜 G X j) := by
  apply limit_ext
  intro a p
  rw [AddMonoidHom.comp_apply,toStable_enter,fromStable_level,AddMonoidHom.id_apply]

def comparison : Limit 𝕜 G X j ≃+ H 𝕜 G X j where
  toFun := toStable
  invFun := fromStable
  left_inv x := DFunLike.congr_fun from_to x
  right_inv x := DFunLike.congr_fun to_from x
  map_add' := _root_.map_add _

theorem comparison_enter (a : ℕ) (p : CubeAt 𝕜 G X j a) :
    comparison (enter a p) = level a (cls p) := toStable_enter a p

end Bost.Telescope
