module

public import Bost.Spec.Chart

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open Cyc
variable [Center X] [BottData 𝕜]

namespace Stage

omit [BottData 𝕜] [Fintype N] in
theorem hom_ext_loop {A : Type*} [AddCommGroup A] {f g : Stable 𝕜 G X N →+ A}
    (h : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Loops 𝕜 G X ι N),
      f (ofLoop p).cls = g (ofLoop p).cls) : f = g := by
  apply hom_ext
  intro a
  cases a
  rename_i ι fi de v
  induction v using Quotient.inductionOn with
  | _ p => exact h p

def shift : Stable 𝕜 G X N →+ Stable 𝕜 G X (N ⊕ B 𝕜) :=
  comparison.symm.toAddMonoidHom.comp ((KC.comap (split 𝕜 N) (split 𝕜 N).isProperMap).comp
    (KC.bott.comp comparison.toAddMonoidHom))

theorem shift_loop (p : Loops 𝕜 G X ι N) :
    shift (ofLoop p).cls = (ofLoop (suspend p)).cls := by
  apply comparison.injective
  simp only [shift,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,
    comparison_loop,suspend_cls]

end Stage

omit [Center X] [BottData 𝕜] in
theorem pull_comp {U : Type} [TopologicalSpace U] (f : U ≃ₜ V) (g : V ≃ₜ W)
    (x : KC 𝕜 G X W) : pullEquiv f (pullEquiv g x) = pullEquiv (f.trans g) x := by
  have e : (KC.comap f f.isProperMap).comp (KC.comap g g.isProperMap) =
      KC.comap (𝕜 := 𝕜) (G := G) (X := X) (f.trans g) (f.trans g).isProperMap := by
    apply KC.hom_ext
    intro c
    rw [AddMonoidHom.comp_apply,KC.comap_mk,KC.comap_mk,KC.comap_mk]
    rfl
  exact DFunLike.congr_fun e x

omit [Center X] in
theorem pull_bott (f : V ≃ₜ W) (x : KC 𝕜 G X W) :
    pullEquiv (f.prodCongr (Homeomorph.refl _)) (KC.bott x) = KC.bott (pullEquiv f x) := by
  let g := f.prodCongr (Homeomorph.refl (BR 𝕜))
  have e : (KC.comap g g.isProperMap).comp KC.bott =
      (KC.bott (𝕜 := 𝕜) (G := G) (X := X)).comp (KC.comap f f.isProperMap) := by
    apply KC.hom_ext
    intro c
    simp only [AddMonoidHom.comp_apply,KC.comap_mk,KC.bott_mk]
    rfl
  exact DFunLike.congr_fun e x

abbrev Level (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G]
    (X : Type*) [TopologicalSpace X] [MulAction G X] [Center X] (j : ℤ) (a : ℕ) :=
  Stage.Stable 𝕜 G X (axis 𝕜 j a)

def levelEquiv (j : ℤ) (a : ℕ) : Level 𝕜 G X j a ≃+ KC 𝕜 G X (LV 𝕜 j a) :=
  Stage.comparison.trans (pullEquiv (chart 𝕜 j a))

def step (j : ℤ) (a : ℕ) : Level 𝕜 G X j a →+ Level 𝕜 G X j (a+1) :=
  Stage.shift (N := axis 𝕜 j a)

theorem chart_succ (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (a : ℕ) :
    (chart 𝕜 j (a+1)).trans (split 𝕜 (axis 𝕜 j a)) =
      (snocHomeo _ (BR 𝕜) a).trans ((chart 𝕜 j a).prodCongr (Homeomorph.refl _)) := by
  rw [chart]
  ext x : 1
  exact (split 𝕜 _).apply_symm_apply _

theorem step_equiv (j : ℤ) (a : ℕ) (x : Level 𝕜 G X j a) :
    levelEquiv j (a+1) (step j a x) = bottStep 𝕜 G X _ a (levelEquiv j a x) := by
  change pullEquiv (chart 𝕜 j (a+1)) (Stage.comparison (N := axis 𝕜 j a ⊕ B 𝕜)
    (Stage.shift x)) = _
  simp only [Stage.shift,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
  change pullEquiv (chart 𝕜 j (a+1)) (pullEquiv (split 𝕜 (axis 𝕜 j a))
    (KC.bott (Stage.comparison x))) = _
  refine (pull_comp (chart 𝕜 j (a+1)) (split 𝕜 (axis 𝕜 j a))
    (KC.bott (Stage.comparison x))).trans ?_
  rw [chart_succ,← pull_comp,pull_bott]
  rfl

end Bost.Spec
