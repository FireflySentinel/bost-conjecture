import Bost.OrHom.Group

/-! # The universal property of stable homotopy groups -/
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

structure Cone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Nonempty X]
    (j : ℤ) (A : Type*) [AddCommGroup A] where
  value : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1)) → A
  mul : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))),
    value a (p*q) = value a p + value a q
  padR : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))), value a (cls (right κ p)) = value a (cls p)
  padL : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))), value a (cls (left κ p)) = value a (cls p)
  bott : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))),
    value (a+1) (cls (susp p)) = value a (cls p)

variable {A : Type*} [AddCommGroup A]

def Cone.lift (c : Cone 𝕜 G X j A) : H 𝕜 G X j →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun v => c.value v.a v.value)) (by
    rw [AddSubgroup.closure_le]
    intro x h
    change FreeAbelianGroup.lift (fun v : Term 𝕜 G X j => c.value v.a v.value) x = 0
    cases h with
    | mul a p q =>
      simp only [symbol,map_sub,_root_.map_add,FreeAbelianGroup.lift_apply_of,sub_sub,sub_eq_zero]
      exact c.mul a p q
    | padR a p =>
      simp only [symbol,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero]
      exact c.padR a p
    | padL a p =>
      simp only [symbol,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero]
      exact c.padL a p
    | bott a p =>
      simp only [symbol,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero]
      exact c.bott a p)

theorem Cone.lift_level (c : Cone 𝕜 G X j A) (a : ℕ) (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))) :
    c.lift (level a p) = c.value a p :=
  (QuotientAddGroup.lift_mk _ _ _).trans
    (FreeAbelianGroup.lift_apply_of (fun v : Term 𝕜 G X j => c.value v.a v.value) ⟨a,ι,p⟩)

theorem hom_ext {f g : H 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))), f (level a p) = g (level a p)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ (fun v => h v.a v.value))

theorem hom_ext_loop {f g : H 𝕜 G X j →+ A}
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : OrbitLoop 𝕜 G X ι (axis 𝕜 j (a+1))), f (level a (cls p)) = g (level a (cls p))) :
    f = g := by
  apply hom_ext
  intro a ι _ _ p
  induction p using Quotient.inductionOn with
  | _ p => exact h a p

theorem isColimit (c : Cone 𝕜 G X j A) :
    ∃! f : H 𝕜 G X j →+ A, ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (p : OrbitPi 𝕜 G X ι (axis 𝕜 j (a+1))), f (level a p) = c.value a p :=
  ⟨c.lift,fun a _ _ _ p => c.lift_level a p,fun _ h =>
    hom_ext (fun a _ _ _ p => (h a p).trans (c.lift_level a p).symm)⟩

end Bost.OrHom
