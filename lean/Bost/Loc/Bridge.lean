module

public import Bost.Loc.Blocks

@[expose] public section

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost.Loc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G] {ι κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    [Fintype ι] [DecidableEq ι] {m n : ℕ} {C B δ e : ℝ}
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

structure Bridge (f : ι ⊕ κ ≃ ρ)
    (a : Stage 𝕜 G (EFin G) V ι m n B δ e)
    (b : Stage 𝕜 G Pt V κ m n B δ e)
    (c d : Stage 𝕜 G Pt (V × I) ρ m n B δ e) : Prop where
  t₁ : ∀ z, c.t (z,0) = a.t z
  t₂ : ∀ z, c.t (z,0) = b.t z
  l₁ : ∀ z i, c.l (z,0) (f (.inl i)) = a.l z i
  l₂ : ∀ z i, c.l (z,0) (f (.inr i)) = b.l z i
  p₀ : ∀ z, Blocks f (a.p z) (b.p z) (c.p (z,0))
  q₀ : ∀ z, Blocks f (a.q z) (b.q z) (c.q (z,0))
  t : ∀ z, c.t (z,1) = d.t (z,0)
  l : ∀ z, c.l (z,1) = d.l (z,0)
  p : ∀ z, c.p (z,1) = d.p (z,0)
  q : ∀ z, c.q (z,1) = d.q (z,0)
  deg : ∀ z, b.p z = b.q z
  last : ∀ z, d.p (z,1) = d.q (z,1)

def cyl (g : W ≃ₜ V × BR 𝕜) : W × I ≃ₜ (V × I) × BR 𝕜 :=
  (g.prodCongr (Homeomorph.refl I)).trans (Cyc.swapHomeo V (BR 𝕜))

namespace Bridge

variable {f : ι ⊕ κ ≃ ρ}
    {a : Stage 𝕜 G (EFin G) V ι m n B δ e}
    {b : Stage 𝕜 G Pt V κ m n B δ e}
    {c d : Stage 𝕜 G Pt (V × I) ρ m n B δ e}
    {r : ℕ} (h : Bridge f a b c d)

include h in
theorem step (u : Control 𝕜 m (r+1) C B δ e) (g : W ≃ₜ V × BR 𝕜) :
    Bridge (plusIdx f (BI 𝕜))
      (a.step g u.uniform u.large u.bound u.nonneg u.one u.pos u.window)
      (b.step g u.uniform u.large u.bound u.nonneg u.one u.pos u.window)
      (c.step (cyl g) u.uniform u.large u.bound u.nonneg u.one u.pos u.window)
      (d.step (cyl g) u.uniform u.large u.bound u.nonneg u.one u.pos u.window) := by
  constructor
  · exact fun z => congrArg (fun t => extendTime n t (g z).2.2) (h.t₁ (g z).1)
  · exact fun z => congrArg (fun t => extendTime n t (g z).2.2) (h.t₂ (g z).1)
  · exact fun z i => h.l₁ (g z).1 i.1
  · exact fun z i => h.l₂ (g z).1 i.1
  · exact fun z => (h.p₀ (g z).1).approx _ _ _ _ _ _ _ (h.l₁ _) (h.l₂ _)
  · exact fun z => (h.q₀ (g z).1).approx _ _ _ _ _ _ _ (h.l₁ _) (h.l₂ _)
  · exact fun z => congrArg (fun t => extendTime n t (g z).2.2) (h.t (g z).1)
  · exact fun z => congrArg (fun l => fun i : ρ × BI 𝕜 => l i.1) (h.l (g z).1)
  · exact fun z => congrArg₂ (fun l p => approxStep m n (shift m) l p (g z).2)
      (h.l (g z).1) (h.p (g z).1)
  · exact fun z => congrArg₂ (fun l p => approxStep m n (shift m) l p (g z).2)
      (h.l (g z).1) (h.q (g z).1)
  · exact fun z => congrArg (fun p => approxStep m n (shift m) (b.l (g z).1) p (g z).2) (h.deg _)
  · exact fun z => congrArg (fun p => approxStep m n (shift m) (d.l ((g z).1,1)) p (g z).2) (h.last _)

theorem finish
    {a : Stage 𝕜 G (EFin G) V ι m (m+1) B δ e}
    {b : Stage 𝕜 G Pt V κ m (m+1) B δ e}
    {c d : Stage 𝕜 G Pt (V × I) ρ m (m+1) B δ e}
    (hh : Bridge f a b c d) (u : Control 𝕜 m 0 C B δ e) : a.c.cls = 0 := by
  let a' := a.finish u.large u.nonneg u.small' u.smallProp
  let b' := b.finish u.large u.nonneg u.small' u.smallProp
  let c' := c.finish u.large u.nonneg u.small' u.smallProp
  let d' := d.finish u.large u.nonneg u.small' u.smallProp
  have hs : (a'.add b').cls = (c'.at' 0).cls := by
    refine Fam.cls_congr f ?_ ?_ ?_
    · intro z i j
      have he := (hh.p₀ z).fix ((a.nearp z).defect u.large u.nonneg u.small')
        ((b.nearp z).defect u.large u.nonneg u.small')
        ((c.nearp (z,0)).defect u.large u.nonneg u.small')
      exact (congrFun (congrFun he i) j).symm
    · intro z i j
      have he := (hh.q₀ z).fix ((a.nearq z).defect u.large u.nonneg u.small')
        ((b.nearq z).defect u.large u.nonneg u.small')
        ((c.nearq (z,0)).defect u.large u.nonneg u.small')
      exact (congrFun (congrFun he i) j).symm
    · rintro z (i|i)
      · exact congrArg₂ (newLab m (shift m)) (hh.t₁ z).symm (hh.l₁ z i).symm
      · exact congrArg₂ (newLab m (shift m)) (hh.t₂ z).symm (hh.l₂ z i).symm
  have hm : c'.at' 1 = d'.at' 0 := by
    refine Fam.ext (funext fun z => congrArg idemFix (hh.p z))
      (funext fun z => congrArg idemFix (hh.q z)) ?_
    exact funext fun i => funext fun z => congrArg₂ (newLab m (shift m)) (hh.t z)
      (congrFun (hh.l z) i)
  have hb : b'.cls = 0 := Fam.cls_degen (funext fun z => congrArg idemFix (hh.deg z))
  have hd : (d'.at' 1).cls = 0 := Fam.cls_degen (funext fun z => congrArg idemFix (hh.last z))
  rw [Fam.cls_add, hb, add_zero, Fam.cls_htpy, hm, Fam.cls_htpy, hd] at hs
  exact (a.cls_finish u.large u.nonneg u.small' u.smallProp).symm.trans hs

theorem kill {i j : ℕ}
    {a : Stage 𝕜 G (EFin G) (V × (Fin j → BR 𝕜)) ι m n B δ e}
    {b : Stage 𝕜 G Pt (V × (Fin j → BR 𝕜)) κ m n B δ e}
    {c d : Stage 𝕜 G Pt ((V × (Fin j → BR 𝕜)) × I) ρ m n B δ e}
    (hh : Bridge f a b c d) (u : Control 𝕜 m r C B δ e) (hn : n + r = m+1)
    (x : KC 𝕜 G (EFin G) (V × (Fin i → BR 𝕜))) (hij : i ≤ j)
    (hx : a.c.cls = bottTrans 𝕜 G (EFin G) V i j hij x) :
    ∃ k hik, bottTrans 𝕜 G (EFin G) V i k hik x = 0 := by
  induction r generalizing j n ι κ ρ B e with
  | zero =>
    simp only [Nat.add_zero] at hn
    subst n
    exact ⟨j,hij,hx.symm.trans (hh.finish u)⟩
  | succ r ih =>
    let g := snocHomeo V (BR 𝕜) j
    refine ih (hh.step u g) u.step (by omega) (Nat.le_succ_of_le hij) ?_
    rw [bottTrans_succ _ _ _ _ _ _ hij, AddMonoidHom.comp_apply, ← hx]
    exact a.cls_step _ _ _ _ _ _ _ _

end Bridge
end Bost.Loc
