module

public import Bost.Loc.Finish
public import Bost.Loc.Control

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

theorem Stage.lift {r a b : ℕ} (h : Control 𝕜 m r C B δ e)
    (d : Stage 𝕜 G Pt (V × (Fin b → BR 𝕜)) ι m n B δ e) (hn : n + r = m+1)
    (y : KC 𝕜 G Pt (V × (Fin a → BR 𝕜))) (hab : a ≤ b)
    (hy : d.c.cls = bottTrans 𝕜 G Pt V a b hab y) :
    ∃ j haj x, forgetLab 𝕜 G _ x = bottTrans 𝕜 G Pt V a j haj y := by
  induction r generalizing b n ι B e with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst n
    have he := h.smallProp
    exact ⟨b, hab, _, (d.forget_finish h.large h.nonneg h.small' he).trans hy⟩
  | succ r ih =>
    let f := snocHomeo V (BR 𝕜) b
    let d' := d.step f h.uniform h.large h.bound h.nonneg h.one h.pos h.window
    refine ih h.step d' (by omega) (Nat.le_succ_of_le hab) ?_
    rw [bottTrans_succ _ _ _ _ _ _ hab, AddMonoidHom.comp_apply, ← hy]
    exact d.cls_step _ _ _ _ _ _ _ _

end Bost.Loc
