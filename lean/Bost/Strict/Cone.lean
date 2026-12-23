module

public import Bost.Strict.Maps

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

open scoped Classical
structure OrbitCone (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (j : ℤ) (A : Type*) [AddCommGroup A] where
  value : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι], CPi 𝕜 G ι (axis 𝕜 j (a+1)) → A
  mul : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : CPi 𝕜 G ι (axis 𝕜 j (a+1))),
    value a (p*q) = value a p + value a q
  right : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))), value a (cmark (rightC κ p)) = value a (cmark p)
  left : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))), value a (cmark (leftC κ p)) = value a (cmark p)
  rename : ∀ (a : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (r : Rename 𝕜 G ι κ) (p : CLoop 𝕜 G κ (axis 𝕜 j (a+1))),
      value a (cmark (r.loop p)) = value a (cmark p)
  susp : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : CLoop 𝕜 G ι (axis 𝕜 j (a+1))),
    value (a+1) (cmark (suspC p)) = value a (cmark p)

variable {A : Type*} [AddCommGroup A]

omit [BottData 𝕜] [Fintype N] in
theorem pack_mark (p : SLoop 𝕜 G ι N) : packPi (smark p) = cmark (compress p) := rfl

def OrbitCone.lift (c : OrbitCone 𝕜 G j A) : GroupAt 𝕜 G j →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun v => c.value v.a v.value)) (by
    rw [AddSubgroup.closure_le]
    intro x h
    change FreeAbelianGroup.lift (fun v : Node 𝕜 G j => c.value v.a v.value) x = 0
    cases h with
    | mul a p q =>
      simp only [gen,map_sub,_root_.map_add,FreeAbelianGroup.lift_apply_of,sub_sub,sub_eq_zero,pack_mul]
      exact c.mul a (packPi p) (packPi q)
    | right a p q h =>
      simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero,pack_mark]
      rw [← right_compress]
      exact c.right a (compress p)
    | left a p q h =>
      simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero,pack_mark]
      rw [← left_compress]
      exact c.left a (compress p)
    | iso a p q h =>
      obtain ⟨r,e⟩ := rename_compress p q h
      simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero,pack_mark,e]
      exact c.rename a r (compress q)
    | susp a p =>
      simp only [gen,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero,pack_mark]
      exact (congrArg (fun x => c.value (a+1) (cmark x)) (suspC_compress p).symm).trans
        (c.susp a (compress p)))

theorem OrbitCone.lift_inC (c : OrbitCone 𝕜 G j A) (a : ℕ) (p : CPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    c.lift (inC a p) = c.value a p :=
  (QuotientAddGroup.lift_mk _ _ _).trans
    (FreeAbelianGroup.lift_apply_of (fun v : Node 𝕜 G j => c.value v.a v.value) ⟨a,ι,p⟩)

theorem inC_ext {f g : GroupAt 𝕜 G j →+ A}
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : CPi 𝕜 G ι (axis 𝕜 j (a+1))),
      f (inC a p) = g (inC a p)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ (fun v => h v.a v.value))
end Bost.Strict
