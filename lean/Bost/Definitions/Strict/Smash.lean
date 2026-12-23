module

public import Definitions.Strict.Cylinder

@[expose] public section

open scoped unitInterval Topology

noncomputable section

namespace Bost.Strict

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]


open Spec Matrix

variable [BottData 𝕜]

open ContinuousMap

open scoped Topology.Homotopy

variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

section

variable {A D : Type*} [TopologicalSpace A] [TopologicalSpace D] {a₀ : A} {d₀ : D}
    (f : Euclid (B 𝕜) → A → D)
    (hc : Continuous fun z : Euclid (B 𝕜) × A => f z.1 z.2)
    (hu : ∀ v, f v a₀ = d₀) (ho : ∀ {v}, 1 ≤ ‖v‖ → ∀ x, f v x = d₀)

def smash (p : Ω^ N A a₀) : Ω^ (N ⊕ B 𝕜) D d₀ := by
  have hl : Continuous fun x : I^(N ⊕ B 𝕜) => (fun i : N => x (.inl i)) :=
    continuous_pi fun i => continuous_apply _
  have hr : Continuous fun x : I^(N ⊕ B 𝕜) => expand 1 (fun i : B 𝕜 => x (.inr i)) := by
    unfold expand
    fun_prop
  refine ⟨⟨fun x => f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i))),
    hc.comp (hr.prodMk (p.val.continuous.comp hl))⟩,?_⟩
  rintro x ⟨i,hi⟩
  change f (expand 1 (fun i => x (.inr i))) (p (fun i => x (.inl i))) = _
  cases i with
  | inl i => rw [show p (fun i => x (.inl i)) = a₀ from p.property _ ⟨i,hi⟩,hu]
  | inr i =>
    apply ho
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rcases hi with hi | hi
    · norm_num [expand, hi]
    · norm_num [expand, hi]

def smashHomotopy {p q : Ω^ N A a₀}
    (H : ContinuousMap.HomotopyRel p.val q.val (Cube.boundary N)) :
    ContinuousMap.HomotopyRel (smash f hc hu ho p).val (smash f hc hu ho q).val
      (Cube.boundary (N ⊕ B 𝕜)) := by
  let F (z : I × I^(N ⊕ B 𝕜)) := f (Cyl.right 𝕜 z) (H (Cyl.left 𝕜 z))
  have hl : Continuous (Cyl.left 𝕜 (N := N)) := by
    unfold Cyl.left
    fun_prop
  have hr : Continuous (Cyl.right 𝕜 (N := N)) := by
    unfold Cyl.right expand
    fun_prop
  have hF : Continuous F := hc.comp (hr.prodMk (H.continuous.comp hl))
  refine ⟨⟨⟨F, hF⟩, ?_, ?_⟩, ?_⟩
  · intro x
    exact congrArg (f (Cyl.right 𝕜 (0, x))) (H.apply_zero (fun i => x (.inl i)))
  · intro x
    exact congrArg (f (Cyl.right 𝕜 (1, x))) (H.apply_one (fun i => x (.inl i)))
  · intro t x hx
    refine Eq.trans ?_ ((smash f hc hu ho p).property x hx).symm
    obtain ⟨i, hi⟩ := hx
    change f (Cyl.right 𝕜 (t, x)) (H (Cyl.left 𝕜 (t, x))) = d₀
    cases i with
    | inl i =>
      have he : H (Cyl.left 𝕜 (t, x)) = a₀ :=
        (H.prop' t (fun k => x (.inl k)) ⟨i, hi⟩).trans (p.property _ ⟨i, hi⟩)
      rw [he, hu]
    | inr i =>
      apply ho
      unfold Cyl.right
      refine le_trans ?_ (norm_le_pi_norm _ i)
      rcases hi with hi | hi
      · norm_num [expand, hi]
      · norm_num [expand, hi]

def smashPiHom [DecidableEq N] [Nonempty N] [targetDecEq : DecidableEq (N ⊕ B 𝕜)] :
    HomotopyGroup N A a₀ →* HomotopyGroup (N ⊕ B 𝕜) D d₀ := by
  let m : HomotopyGroup N A a₀ → HomotopyGroup (N ⊕ B 𝕜) D d₀ :=
    Quotient.map (smash f hc hu ho) (by
      rintro p q ⟨H⟩
      exact ⟨smashHomotopy f hc hu ho H⟩)
  refine MonoidHom.mk' m ?_
  intro p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let i := Classical.arbitrary N
      let mkSource (x : Ω^ N A a₀) : HomotopyGroup N A a₀ := Quotient.mk _ x
      let mkTarget (x : Ω^ (N ⊕ B 𝕜) D d₀) : HomotopyGroup (N ⊕ B 𝕜) D d₀ := Quotient.mk _ x
      change m (mkSource p * mkSource q) =
        mkTarget (smash f hc hu ho p) * mkTarget (smash f hc hu ho q)
      have hSource : mkSource p * mkSource q = mkSource (GenLoop.transAt i q p) :=
        HomotopyGroup.mul_spec (i := i)
      have hTarget : mkTarget (smash f hc hu ho p) * mkTarget (smash f hc hu ho q) =
          mkTarget (GenLoop.transAt (.inl i) (smash f hc hu ho q) (smash f hc hu ho p)) :=
        HomotopyGroup.mul_spec (i := Sum.inl i)
      rw [hSource, hTarget]
      change mkTarget (smash f hc hu ho (GenLoop.transAt i q p)) = _
      apply congrArg mkTarget
      apply GenLoop.ext
      intro x
      let l := fun k : N => x (.inl k)
      let r := fun k : B 𝕜 => x (.inr k)
      have hl (s : I) : (fun k : N => Function.update x (.inl i) s (.inl k)) =
          Function.update l i s := by
        funext k
        by_cases he : k = i
        · subst k
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h => he (Sum.inl.inj h)), Function.update_of_ne he]
      have hr (s : I) : (fun k : B 𝕜 => Function.update x (.inl i) s (.inr k)) = r := by
        funext k
        rw [Function.update_of_ne (by simp)]
      change f (expand 1 r) (GenLoop.transAt i q p l) = _
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      change f (expand 1 r) (if (x (.inl i) : ℝ) ≤ 1 / 2 then _ else _) = _
      split
      · change _ = f (expand 1 (fun k => Function.update x (.inl i) _ (.inr k)))
          (q (fun k => Function.update x (.inl i) _ (.inl k)))
        rw [hl, hr]
      · change _ = f (expand 1 (fun k => Function.update x (.inl i) _ (.inr k)))
          (p (fun k => Function.update x (.inl i) _ (.inl k)))
        rw [hl, hr]

end

end Bost.Strict
