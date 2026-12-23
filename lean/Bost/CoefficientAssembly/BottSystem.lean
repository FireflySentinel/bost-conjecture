module

public import Bost.Telescope.Smash
public import Bost.TopK.Limit
public import Bost.Coeff.Sphere

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy
open Bost.Spec GenLoop

namespace Bost.CoefficientAssembly

universe u
variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
variable (D : Type*) [NormedRing D] [NormedAlgebra 𝕜 D]

structure BottSystem where
  Space : ℕ → Type u
  topology : ∀ a, TopologicalSpace (Space a)
  base : ∀ a, Space a
  bott : ∀ a, Euclid (B 𝕜) → Space a → Space (a+1)
  continuous_bott : ∀ a,
    letI := topology a
    letI := topology (a+1)
    Continuous fun w : Euclid (B 𝕜) × Space a => bott a w.1 w.2
  bott_base : ∀ a v, bott a v (base a) = base (a+1)
  bott_outer : ∀ a {v}, 1 ≤ ‖v‖ → ∀ p, bott a v p = base (a+1)
  forget : ∀ a, Space a → TopK.Proj D (Telescope.Width 𝕜 a)
  continuous_forget : ∀ a,
    letI := topology a
    Continuous (forget a)
  forget_base : ∀ a, forget a (base a) = TopK.reference _ _
  forget_bott : ∀ a v p, forget (a+1) (bott a v p) = TopK.structureMap v (forget a p)

attribute [instance] BottSystem.topology

namespace BottSystem
variable {𝕜 D} (S : BottSystem 𝕜 D)
variable {j : ℤ} {a : ℕ}

abbrev Family (j : ℤ) (a : ℕ) :=
  Ω^ (axis 𝕜 j (a+1)) (S.Space a) (S.base a)

abbrev Stage (j : ℤ) (a : ℕ) :=
  Additive (HomotopyGroup (axis 𝕜 j (a+1)) (S.Space a) (S.base a))

def advance (p : S.Family j a) : S.Family j (a+1) :=
  Strict.smash (𝕜 := 𝕜) (S.bott a) (S.continuous_bott a) (S.bott_base a) (S.bott_outer a) p

def element (p : S.Family j a) : S.Stage j a :=
  Additive.ofMul (Quotient.mk _ p)

theorem represents (z : S.Stage j a) : ∃ p, z = S.element p := by
  obtain ⟨p, h⟩ := Quotient.exists_rep z.toMul
  exact ⟨p, congrArg Additive.ofMul h.symm⟩

variable [NeZero (BottData.d 𝕜)]

theorem element_add (i : axis 𝕜 j (a+1)) (p q : S.Family j a) :
    S.element (transAt i p q) = S.element p + S.element q := by
  rw [add_comm (S.element p) (S.element q)]
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i := i)).symm

def step (j : ℤ) (a : ℕ) : S.Stage j a →+ S.Stage j (a+1) :=
  AddMonoidHom.mk'
    (fun y => Quotient.lift (fun p => S.element (S.advance p)) (fun _ _ h =>
      congrArg Additive.ofMul (Quotient.sound (Strict.smash_hom (𝕜 := 𝕜)
        (S.bott a) (S.continuous_bott a) (S.bott_base a) (S.bott_outer a) h))) y.toMul) (by
    intro y z
    obtain ⟨p, rfl⟩ := S.represents y
    obtain ⟨q, rfl⟩ := S.represents z
    let i := Classical.arbitrary (axis 𝕜 j (a+1))
    rw [← S.element_add i p q]
    change S.element (S.advance (transAt i p q)) = S.element (S.advance p) + S.element (S.advance q)
    refine (congrArg S.element ((Strict.smash_trans (𝕜 := 𝕜) (S.bott a) (S.continuous_bott a)
      (S.bott_base a) (S.bott_outer a) i p q).trans ?_)).trans
        (S.element_add (.inl i) (S.advance p) (S.advance q))
    exact congrArg (fun d : DecidableEq (axis 𝕜 j (a+1) ⊕ B 𝕜) =>
      @transAt _ _ _ _ d (Sum.inl i) (S.advance p) (S.advance q)) (Subsingleton.elim _ _))

def transition (j : ℤ) (a : ℕ) : ∀ b, a ≤ b → (S.Stage j a →+ S.Stage j b) :=
  fun _ h => Nat.leRec (motive := fun b _ => S.Stage j a →+ S.Stage j b)
    (AddMonoidHom.id _) (fun b _ f => (S.step j b).comp f) h

theorem transition_self (a : ℕ) :
    S.transition j a a le_rfl = AddMonoidHom.id _ := by
  unfold transition
  rw [Nat.leRec_self]

theorem transition_succ (a b : ℕ) (h : a ≤ b) :
    S.transition j a (b+1) (Nat.le.step h) = (S.step j b).comp (S.transition j a b h) := by
  unfold transition
  exact Nat.leRec_succ _ _ h

instance directed (j : ℤ) : DirectedSystem (S.Stage j) (fun a b h => S.transition j a b h) where
  map_self := by intro a z; rw [S.transition_self]; rfl
  map_map := by
    intro c b a hab hbc z
    induction c, hbc using Nat.le_induction with
    | base => rw [S.transition_self]; rfl
    | succ c h ih =>
      rw [S.transition_succ b c h, S.transition_succ a c (hab.trans h),
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ih]

abbrev Limit (j : ℤ) := AddCommGroup.DirectLimit (S.Stage j) (S.transition j)

def image (p : S.Family j a) : TopK.Family 𝕜 D j a :=
  Spec.post (S.forget a) (S.continuous_forget a) (S.forget_base a) p

def forgetAt (j : ℤ) (a : ℕ) : S.Stage j a →+ TopK.Stage 𝕜 D j a :=
  AddMonoidHom.mk' (fun p => Additive.ofMul
    (Spec.onPi _ (S.forget a) (S.continuous_forget a) (S.forget_base a) p.toMul))
    (fun p q => congrArg Additive.ofMul
      (Coeff.onPi_mul (S.forget a) (S.continuous_forget a) (S.forget_base a) p.toMul q.toMul))

omit [NeZero (BottData.d 𝕜)] in
theorem image_advance (p : S.Family j a) :
    S.image (S.advance p) = TopK.advance (S.image p) :=
  GenLoop.ext _ _ fun _ => S.forget_bott a _ _

theorem forgetAt_step (z : S.Stage j a) :
    S.forgetAt j (a+1) (S.step j a z) = TopK.step 𝕜 D j a (S.forgetAt j a z) := by
  obtain ⟨p, rfl⟩ := S.represents z
  change TopK.element (S.image (S.advance p)) = TopK.element (TopK.advance (S.image p))
  rw [S.image_advance]

theorem forgetAt_transition (a b : ℕ) (h : a ≤ b) (z : S.Stage j a) :
    S.forgetAt j b (S.transition j a b h z) =
      TopK.transition 𝕜 D j a b h (S.forgetAt j a z) := by
  induction b, h using Nat.le_induction with
  | base => rw [S.transition_self, TopK.identity]; rfl
  | succ b h ih =>
    rw [S.transition_succ a b h, TopK.successor 𝕜 D j a b h,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, S.forgetAt_step, ih]

def evaluate (j : ℤ) : S.Limit j →+ TopK.K 𝕜 D j :=
  AddCommGroup.DirectLimit.map (S.forgetAt j)
    (fun a b h => AddMonoidHom.ext (S.forgetAt_transition a b h))

def later {b : ℕ} (h : a ≤ b) (p : S.Family j a) : S.Family j b :=
  Nat.leRec (motive := fun b _ => S.Family j b) p (fun _ _ q => S.advance q) h

theorem transition_element {b : ℕ} (h : a ≤ b) (p : S.Family j a) :
    S.transition j a b h (S.element p) = S.element (S.later h p) := by
  induction b, h using Nat.le_induction with
  | base => rw [S.transition_self, later, Nat.leRec_self]; rfl
  | succ b h ih =>
    have hl : S.later (Nat.le.step h) p = S.advance (S.later h p) := by
      unfold later
      exact Nat.leRec_succ _ _ h
    rw [S.transition_succ a b h, AddMonoidHom.comp_apply, ih, hl]
    rfl

theorem injective_of_null (j : ℤ)
    (hnull : ∀ a (p : S.Family j a), GenLoop.Homotopic (S.image p) GenLoop.const →
      AddCommGroup.DirectLimit.of _ (S.transition j) a (S.element p) = 0) :
    Function.Injective (S.evaluate j) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  ext z
  change S.evaluate j z = 0 ↔ z = 0
  refine ⟨fun h => ?_, fun h => h ▸ map_zero _⟩
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih a z =>
    obtain ⟨p, rfl⟩ := S.represents z
    rw [evaluate, AddCommGroup.DirectLimit.map_apply_of] at h
    obtain ⟨b, hab, hb⟩ := AddCommGroup.DirectLimit.of.zero_exact a (S.forgetAt j a (S.element p)) h
    rw [← S.forgetAt_transition a b hab, S.transition_element hab p] at hb
    have hn : GenLoop.Homotopic (S.image (S.later hab p)) GenLoop.const :=
      (TopK.element_eq _ _).mp hb
    rw [← AddCommGroup.DirectLimit.of_f hab (S.element p), S.transition_element hab p]
    exact hnull b (S.later hab p) hn

end BottSystem
end Bost.CoefficientAssembly
