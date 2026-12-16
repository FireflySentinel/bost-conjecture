import Bost.Telescope.Natural

/-! # Homotopy of representatives at a common finite stage -/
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

variable {a b : ℕ}

def later (h : a ≤ b) (p : CubeAt 𝕜 G X j a) : CubeAt 𝕜 G X j b :=
  Nat.leRec (motive:=fun k _ => CubeAt 𝕜 G X j k) p (fun _ _ q => advance q) h

omit [NeZero (BottData.d 𝕜)] in
theorem later_self (p : CubeAt 𝕜 G X j a) : later le_rfl p = p := by
  unfold later
  rw [Nat.leRec_self]

omit [NeZero (BottData.d 𝕜)] in
theorem later_succ (h : a ≤ b) (p : CubeAt 𝕜 G X j a) :
    later (Nat.le.step h) p = advance (later h p) := by
  unfold later
  exact Nat.leRec_succ _ _ h

omit [NeZero (BottData.d 𝕜)] in
theorem loop_later (u : OrHom.Arrow G X Y) (h : a ≤ b) (p : CubeAt 𝕜 G X j a) :
    u.loop (later h p) = later h (u.loop p) := by
  induction b,h using Nat.le_induction with
  | base => rw [later_self,later_self]
  | succ b h ih => rw [later_succ h,later_succ h,loop_advance,ih]

omit [NeZero (BottData.d 𝕜)] in
theorem later_trans {c : ℕ} (h : a ≤ b) (k : b ≤ c) (p : CubeAt 𝕜 G X j a) :
    later k (later h p) = later (h.trans k) p := by
  induction c,k using Nat.le_induction with
  | base => exact later_self _
  | succ c k ih => rw [later_succ k,later_succ (h.trans k),ih]

theorem transition_element (h : a ≤ b) (p : CubeAt 𝕜 G X j a) :
    transition 𝕜 G X j a b h (element a p) = element b (later h p) := by
  induction b,h using Nat.le_induction with
  | base => rw [identity,later_self]; rfl
  | succ b h ih =>
    rw [successor _ _ _ _ a b h,AddMonoidHom.comp_apply,ih,step_element,later_succ h]

theorem enter_later (h : a ≤ b) (p : CubeAt 𝕜 G X j a) :
    enter b (later h p) = enter a p := by
  unfold enter
  rw [← transition_element]
  exact AddCommGroup.DirectLimit.of_f h _

omit [NeZero (BottData.d 𝕜)] in
theorem element_eq_iff (p q : CubeAt 𝕜 G X j a) :
    element a p = element a q ↔ GenLoop.Homotopic p q :=
  ⟨fun h => Quotient.exact (congrArg Additive.toMul h),element_hom a⟩

theorem enter_eq_iff (p q : CubeAt 𝕜 G X j a) :
    enter a p = enter a q ↔
    ∃ b, ∃ h : a ≤ b, GenLoop.Homotopic (later h p) (later h q) := by
  unfold enter
  rw [includeAt_eq_iff]
  simp only [transition_element,element_eq_iff]

/-- Equality of two classes means that the two prescribed representatives
are homotopic at a common finite stage, even when their initial sizes differ. -/
theorem common_stage {c : ℕ} (p : CubeAt 𝕜 G X j a) (q : CubeAt 𝕜 G X j c) :
    enter a p = enter c q ↔ ∃ b, ∃ h : a ≤ b, ∃ k : c ≤ b,
      GenLoop.Homotopic (later h p) (later k q) := by
  constructor
  · intro e
    have ha := le_max_left a c
    have hc := le_max_right a c
    rw [← enter_later ha p,← enter_later hc q,enter_eq_iff] at e
    obtain ⟨b,h,hpq⟩ := e
    refine ⟨b,ha.trans h,hc.trans h,?_⟩
    rwa [later_trans,later_trans] at hpq
  · rintro ⟨b,h,k,hpq⟩
    rw [← enter_later h p,← enter_later k q]
    exact congrArg (includeAt b) (element_hom b hpq)

end Bost.Telescope
