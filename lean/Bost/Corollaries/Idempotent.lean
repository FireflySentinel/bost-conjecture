module

public import Bost.Corollaries.Regular
public import Bost.Statement.Theorems

@[expose] public section

noncomputable section

namespace Bost.Corollaries

open Statement

universe u

theorem finiteOrderRing_eq_bot {G : Type u} [Group G] (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    finiteOrderRing G = ⊥ := by
  refine le_bot_iff.mp (Subring.closure_le.mpr ?_)
  rintro q ⟨H, hH, rfl⟩
  have h1 : ∀ x : H, x = 1 := fun x => Subtype.ext (htf _ (orderOf_pos_iff.mp (by
    rw [Subgroup.orderOf_coe]
    exact orderOf_pos_iff.mpr (isOfFinOrder_of_finite x))))
  have hc : Nat.card H = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (h1 a).trans (h1 b).symm⟩, ⟨1⟩⟩
  rw [hc, Nat.cast_one, inv_one]
  exact one_mem _

theorem idempotent_of_trace (hT : TraceTheorem.{u}) : IdempotentTheorem.{u} := by
  intro G _ htf
  have hint : ∀ (n : ℕ) (e : Matrix (Fin n) (Fin n) (Ell1 G ℂ)), e * e = e →
      ∃ k : ℤ, (k : ℂ) = ∑ i, e i i 1 := by
    intro n e he
    obtain ⟨q, hq, hqe⟩ := hT G n e he
    rw [finiteOrderRing_eq_bot htf] at hq
    obtain ⟨k, rfl⟩ := Subring.mem_bot.mp hq
    exact ⟨k, by rw [← hqe, Rat.cast_intCast]⟩
  refine ⟨hint, fun e he => ?_⟩
  obtain ⟨k, hk⟩ := hint 1 (Matrix.of fun _ _ => e) (by
    ext i j : 2
    simp [Matrix.mul_apply, he])
  have hee : ∀ g, ∑' h, e h * e (h⁻¹ * g) = e g := fun g => by
    rw [← Ell1.mul_apply, he]
  have h1 : e 1 = k := by
    rw [hk]
    simp
  classical
  rcases idempotent_eq_zero_or_delta (Ell1.summable_norm e) hee h1 with h | h
  · exact Or.inl (Ell1.ext fun g => congrFun h g)
  · refine Or.inr (Ell1.ext fun g => ?_)
    rw [congrFun h g, Ell1.one_apply]

end Bost.Corollaries
