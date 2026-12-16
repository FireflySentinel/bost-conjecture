import Bost.Telescope.Groups

/-! # The direct limit of the homotopy groups -/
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
variable (𝕜 G X j)

/-- The composite of the structure maps from level `a` to level `b`. -/
def transition (a : ℕ) : ∀ b, a ≤ b → (GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G X j b) :=
  fun _ h => Nat.leRec (motive:=fun b _ => GroupAt 𝕜 G X j a →+ GroupAt 𝕜 G X j b)
    (AddMonoidHom.id _) (fun b _ f => (step 𝕜 G X j b).comp f) h

theorem identity (a : ℕ) : transition 𝕜 G X j a a le_rfl = AddMonoidHom.id _ := by
  unfold transition
  rw [Nat.leRec_self]

theorem successor (a b : ℕ) (h : a ≤ b) :
    transition 𝕜 G X j a (b+1) (Nat.le.step h) =
      (step 𝕜 G X j b).comp (transition 𝕜 G X j a b h) := by
  unfold transition
  exact Nat.leRec_succ _ _ h

instance directed :
    DirectedSystem (GroupAt 𝕜 G X j) (fun a b h => transition 𝕜 G X j a b h) where
  map_self := by intro a x; rw [identity]; rfl
  map_map := by
    intro k b a hab hbk x
    induction k,hbk using Nat.le_induction with
    | base => rw [identity]; rfl
    | succ k h ih =>
      rw [successor _ _ _ _ b k h,successor _ _ _ _ a k (hab.trans h),
        AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ih]

/-- The equivariant homology group of `X` in degree `j` with coefficients in the topological K-theory
of the ℓ¹ transport groupoids of the orbits. It is the direct limit of the homotopy groups of the
balanced products along the structure maps. -/
abbrev Limit := AddCommGroup.DirectLimit (GroupAt 𝕜 G X j) (transition 𝕜 G X j)
end

def includeAt (a : ℕ) : GroupAt 𝕜 G X j a →+ Limit 𝕜 G X j :=
  AddCommGroup.DirectLimit.of _ _ a

theorem includeAt_step (a : ℕ) (x : GroupAt 𝕜 G X j a) :
    includeAt (a+1) (step 𝕜 G X j a x) = includeAt a x := by
  have e : transition 𝕜 G X j a (a+1) (Nat.le_succ a) = step 𝕜 G X j a := by
    rw [successor _ _ _ _ a a le_rfl,identity,AddMonoidHom.comp_id]
  rw [← e]
  exact AddCommGroup.DirectLimit.of_f _ _

def enter (a : ℕ) (p : CubeAt 𝕜 G X j a) : Limit 𝕜 G X j :=
  includeAt a (element a p)

def canonical (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X] (j : ℤ) :
    SeqCone 𝕜 G X j (Limit 𝕜 G X j) where
  value := enter
  hom a := fun h => congrArg (includeAt a) (element_hom a h)
  join a i p q := by unfold enter; rw [element_add,_root_.map_add]
  step a p := includeAt_step a (element a p)

theorem represents (x : Limit 𝕜 G X j) : ∃ a, ∃ p : CubeAt 𝕜 G X j a, x = enter a p := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih a y =>
    obtain ⟨p,rfl⟩ := element_surj a y
    exact ⟨a,p,rfl⟩

theorem limit_ext {f g : Limit 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) (p : CubeAt 𝕜 G X j a), f (enter a p) = g (enter a p)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,p,rfl⟩ := represents x
  exact h a p

theorem includeAt_eq_iff (a : ℕ) (x y : GroupAt 𝕜 G X j a) :
    includeAt a x = includeAt a y ↔
      ∃ b, ∃ h : a ≤ b, transition 𝕜 G X j a b h x = transition 𝕜 G X j a b h y := by
  constructor
  · intro h
    have he : includeAt a (x-y) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨b,hab,hb⟩ := AddCommGroup.DirectLimit.of.zero_exact a (x-y) he
    exact ⟨b,hab,sub_eq_zero.mp ((map_sub _ _ _).symm.trans hb)⟩
  · rintro ⟨b,h,he⟩
    have H := congrArg (includeAt b) he
    unfold includeAt at *
    rwa [AddCommGroup.DirectLimit.of_f,AddCommGroup.DirectLimit.of_f] at H

end Bost.Telescope
