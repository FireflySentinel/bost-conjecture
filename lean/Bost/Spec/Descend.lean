module

public import Bost.Spec.Homology

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open scoped Classical
variable [BottData 𝕜] {j : ℤ} {A : Type*} [AddCommGroup A]
namespace Homology
def lift (c : BarCocone 𝕜 G j A) : Homology 𝕜 G j →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun v => c.value v.a v.value)) (by
    rw [AddSubgroup.closure_le]
    intro x h
    change FreeAbelianGroup.lift (fun v : Vertex 𝕜 G j => c.value v.a v.value) x = 0
    cases h with
    | mul a p q =>
      simp only [generator,map_sub,map_add,FreeAbelianGroup.lift_apply_of,sub_sub,sub_eq_zero]
      exact c.mul a p q
    | right a p =>
      simp only [generator,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero]
      exact c.right a p
    | left a p =>
      simp only [generator,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero]
      exact c.left a p
    | susp a p =>
      simp only [generator,map_sub,FreeAbelianGroup.lift_apply_of,sub_eq_zero]
      exact c.susp a p)

theorem lift_inj (c : BarCocone 𝕜 G j A) (a : ℕ) (p : BarPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    lift c (inj a p) = c.value a p :=
  (QuotientAddGroup.lift_mk _ _ _).trans
    (FreeAbelianGroup.lift_apply_of (fun v : Vertex 𝕜 G j => c.value v.a v.value) ⟨a,ι,p⟩)

theorem hom_ext {f g : Homology 𝕜 G j →+ A}
    (h : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : BarPi 𝕜 G ι (axis 𝕜 j (a+1))),
      f (inj a p) = g (inj a p)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ (fun v => h v.a v.value))

open BarCocone

def inverse : StablePi 𝕜 G (EFin G) j →+ Homology 𝕜 G j :=
  (standard_colimit cone).exists.choose

theorem inverse_apply (a : ℕ) (p : BarPi 𝕜 G ι (axis 𝕜 j (a+1))) :
    inverse ((standard j).value a p) = inj a p :=
  (standard_colimit (cone (𝕜 := 𝕜) (G := G) (j := j))).exists.choose_spec a p

def equivalence : Homology 𝕜 G j ≃+ StablePi 𝕜 G (EFin G) j where
  __ := lift (standard j)
  invFun := inverse
  left_inv := by
    have e : inverse.comp (lift (standard j)) = AddMonoidHom.id (Homology 𝕜 G j) := by
      apply hom_ext
      intro a ι _ _ p
      rw [AddMonoidHom.comp_apply,lift_inj,inverse_apply]
      rfl
    exact fun x => DFunLike.congr_fun e x
  right_inv := by
    have e : (lift (standard j)).comp inverse = AddMonoidHom.id (StablePi 𝕜 G (EFin G) j) := by
      apply (standard_colimit (standard j)).unique
      · intro a ι _ _ p
        rw [AddMonoidHom.comp_apply,inverse_apply,lift_inj]
      · intro a ι _ _ p
        rfl
    exact fun x => DFunLike.congr_fun e x

theorem equiv_loop (a : ℕ) (p : BarLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    equivalence (inj a (barMark p)) = incl (a+1) (Stage.ofLoop (readLoop p)).cls :=
  lift_inj (standard j) a (barMark p)

end Homology
end Bost.Spec
