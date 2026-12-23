module

public import Bost.Spec.Lift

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

variable [Center X]
namespace Stage

def inverse : Std.K 𝕜 G X (Euclid N) →+ Stable 𝕜 G X N :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun c => c.stage.cls)) (by
    rw [AddSubgroup.closure_le]
    intro x hx
    change FreeAbelianGroup.lift (fun c : Std 𝕜 G X (Euclid N) => c.stage.cls) x = 0
    cases hx with
    | sum c d => simp [Std.gen,Std.stage_add]
    | iso c d h => simp [Std.gen,Std.stage_iso h]
    | htpy H => simp [Std.gen,Std.stage_htpy H]
    | degen c h => simp [Std.gen,Std.stage_degen h])

@[simp] theorem inverse_cls (c : Std 𝕜 G X (Euclid N)) : inverse c.cls = c.stage.cls :=
  (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

omit [Fintype N] in
theorem hom_ext {A : Type*} [AddCommGroup A] {f g : Stable 𝕜 G X N →+ A}
    (h : ∀ c : Stage 𝕜 G X N, f c.cls = g c.cls) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

variable [BottData 𝕜]

def equivStd : Stable 𝕜 G X N ≃+ Std.K 𝕜 G X (Euclid N) where
  __ := eval
  invFun := inverse
  left_inv := by
    have h : inverse.comp eval = AddMonoidHom.id (Stable 𝕜 G X N) := by
      apply hom_ext
      intro a
      cases a
      rename_i ι fi de v
      induction v using Quotient.inductionOn with
      | _ p =>
        change inverse (fromLoop p).cls = (ofLoop p).cls
        rw [inverse_cls,Std.stage,Std.pi_loop]
        rfl
    exact fun x => DFunLike.congr_fun h x
  right_inv := by
    have h : eval.comp inverse = AddMonoidHom.id (Std.K 𝕜 G X (Euclid N)) := by
      apply Std.hom_ext
      intro c
      rw [AddMonoidHom.comp_apply,inverse_cls,eval_cls]
      exact Std.eval_pi c
    exact fun x => DFunLike.congr_fun h x

def comparison : Stable 𝕜 G X N ≃+ KC 𝕜 G X (Euclid N) := equivStd.trans Std.comparison

theorem comparison_loop (p : Loops 𝕜 G X ι N) :
    comparison (ofLoop p).cls = (fromLoop p).f.cls := by
  change Std.eval (eval (ofLoop p).cls) = _
  rw [eval_cls]
  exact Std.eval_cls (fromLoop p)

end Stage
end Bost.Spec
