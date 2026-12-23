module

public import Bost.Strict.Level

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
namespace Cyl

def Agree (a : ℕ) (p : Cyl 𝕜 G ι (axis 𝕜 j (a+1))) :=
  ∀ h : p.Mono 0, ∀ k : p.Mono 1, level a (monoRow h) = level a (monoRow k)

theorem agree_of_mono (p : Cyl 𝕜 G ι (axis 𝕜 j (a+1))) (h : ∀ t, p.Mono t) : Agree a p := by
  intro h0 h1
  apply level_hom
  exact post_hom (fun z => ⟨p.val z,h z.1 z.2⟩) (p.val.continuous.subtype_mk _)
    (fun _ => rfl) (fun _ => rfl) (fun t x hx => Subtype.ext (p.bd t x hx))

def agreement (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) : Rule 𝕜 G j where
  claim := fun a => Agree a
  mono := fun a {_} [_] [_] p => agree_of_mono (a := a) p
  slide := by
    intro a ι _ _ p q h e h0 h1
    obtain ⟨k0,hk0⟩ := (h 0).2 h0 h0
    obtain ⟨k1,hk1⟩ := (h 1).2 h1 h1
    exact (level_hom hk0).trans ((e k0 k1).trans (level_hom hk1).symm)
  step := by
    intro a ι _ _ p q h e h0 h1
    obtain ⟨k0,hk0⟩ := (h 0).2 h0 h0.susp
    obtain ⟨k1,hk1⟩ := (h 1).2 h1 h1.susp
    rw [← level_susp a (monoRow h0),← level_susp a (monoRow h1)]
    exact (level_hom (a := a+1) (j := j) hk0).trans
      ((e k0 k1).trans (level_hom (a := a+1) (j := j) hk1).symm)

end Cyl

theorem reflect_hom {p q : SLoop 𝕜 G ι (axis 𝕜 j (a+1))}
    (h : mark (dropS p) = mark (dropS q)) : level a p = level a q := by
  obtain ⟨H⟩ : GenLoop.Homotopic (dropS p) (dropS q) := Quotient.exact h
  let r : Cyl 𝕜 G ι (axis 𝕜 j (a+1)) :=
    ⟨⟨H,H.continuous⟩,fun t x hx => (H.prop' t x hx).trans ((dropS p).property x hx)⟩
  have h0 : r.Mono 0 := fun x => (H.apply_zero x).symm ▸ (show Single (dropS p x) from (p x).property)
  have h1 : r.Mono 1 := fun x => (H.apply_one x).symm ▸ (show Single (dropS q x) from (q x).property)
  have e0 : Cyl.monoRow h0 = p := GenLoop.ext _ _ fun x => Subtype.ext (H.apply_zero x)
  have e1 : Cyl.monoRow h1 = q := GenLoop.ext _ _ fun x => Subtype.ext (H.apply_one x)
  rw [← e0,← e1]
  exact (Cyl.agreement 𝕜 G j).run (a := a) r h0 h1

end Bost.Strict
