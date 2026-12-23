module

public import Bost.Analytic.Approximation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped BigOperators

namespace Bost.Analytic.Approximation

universe u v u' v'


variable {C : Type u} [Category.{v} C] [Preadditive C]

variable {A B P : C} {X : ℕ → C}

variable (j : ∀ n, X n ⟶ B) (hB : IsColimit (Cofan.mk B j))
  (r : ∀ n, X n ⟶ X (n + 1)) (p : ∀ n, X n ⟶ A) (σ : ∀ n, A ⟶ X n)
  (N : ℕ) (hσ : ∀ n, N ≤ n → σ n ≫ p n = 𝟙 A) (hp : ∀ n, r n ≫ p (n+1) = p n)
  (hr : ∀ n, N ≤ n → r n = p n ≫ σ (n + 1))
  (d : B ⟶ B) (hd : ∀ n, j n ≫ d = j n - r n ≫ j (n + 1))

private def extendRows (t : ∀ n, X n ⟶ B) (n : ℕ) : X n ⟶ B :=
  if n < N then j n + r n ≫ extendRows t (n + 1) else t n
termination_by N - n
decreasing_by omega

include hB hσ hr hd hp in
theorem isIso_splitTelescope {v : B ⟶ P} (hz : d ≫ v = 0)
    (hv : Mono d → Epi v) (f : P ⟶ A)
    (hf : ∀ n, j n ≫ v ≫ f = p n) : IsIso f := by
  let js : ℕ → (A ⟶ B) := fun n => σ n ≫ j n
  let t : ∀ n, X n ⟶ B :=
    fun n => j n - p n ≫ ∑ k ∈ Finset.range (n + 1), js k
  let u := extendRows j r N t
  let b : B ⟶ B := hB.desc (Cofan.mk B u)
  have hb (n : ℕ) : j n ≫ b = u n := hB.fac (Cofan.mk B u) ⟨n⟩
  have hu (n : ℕ) (hn : N ≤ n) : u n = t n := by
    unfold u
    rw [extendRows,ite_eq_right (not_lt.mpr hn)]
  have hσt (n : ℕ) (hn : N ≤ n) : σ (n + 1) ≫ t (n + 1) = -(∑ k ∈ Finset.range (n + 1), js k) := by
    change σ (n + 1) ≫ (j (n + 1) - p (n + 1) ≫ ∑ k ∈ Finset.range (n + 1 + 1), js k) = _
    rw [comp_sub, ← Category.assoc, hσ _ (by omega), Category.id_comp, Finset.sum_range_succ, sub_add_eq_sub_sub]
    change js (n + 1) - (∑ k ∈ Finset.range (n + 1), js k) - js (n + 1) = _
    abel
  have hdb : d ≫ b = 𝟙 B := by
    apply hB.hom_ext
    intro n
    rcases n with ⟨n⟩
    change j n ≫ d ≫ b = j n ≫ 𝟙 B
    rw [← Category.assoc, hd, sub_comp, Category.assoc, hb, hb, Category.comp_id]
    by_cases hn : n < N
    · unfold u
      rw [extendRows,ite_eq_left hn,add_sub_cancel_right]
    rw [hu n (by omega), hu (n+1) (by omega), hr n (by omega), Category.assoc, hσt n (by omega),
      comp_neg, sub_neg_eq_add]
    exact sub_add_cancel _ _
  have : Mono d := ⟨fun g g' h => by
    simpa only [Category.assoc, hdb, Category.comp_id] using congrArg (fun k => k ≫ b) h⟩
  have : Epi v := hv inferInstance
  have hstep (n : ℕ) : j n ≫ v = r n ≫ j (n + 1) ≫ v := by
    have hh : (j n ≫ d) ≫ v = 0 := by rw [Category.assoc, hz, comp_zero]
    rw [hd, sub_comp, Category.assoc, sub_eq_zero] at hh
    exact hh
  have hjsStep (n : ℕ) (hn : N ≤ n) : js n ≫ v = js (n + 1) ≫ v := by
    change (σ n ≫ j n) ≫ v = (σ (n + 1) ≫ j (n + 1)) ≫ v
    rw [Category.assoc, hstep n, hr n hn, ← Category.assoc (σ n), ← Category.assoc (σ n), hσ n hn,
      Category.id_comp, Category.assoc]
  have hjs (n : ℕ) (hn : N ≤ n) : js n ≫ v = js N ≫ v := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hjsStep n hn).symm.trans ih
  let g : A ⟶ P := js N ≫ v
  have htail (n : ℕ) (hn : N ≤ n) : j n ≫ v = p n ≫ g := by
    change j n ≫ v = p n ≫ js N ≫ v
    rw [hstep n, hr n hn, ← hjs (n+1) (by omega)]
    simp only [js, Category.assoc]
  have hall (n : ℕ) : j n ≫ v = p n ≫ g := by
    rcases le_total N n with hn|hn
    · exact htail n hn
    exact Nat.decreasingInduction (motive := fun k _ => j k ≫ v = p k ≫ g)
      (fun k _ ih => by rw [hstep k,ih,← Category.assoc,hp]) (htail N le_rfl) hn
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (cancel_epi v).1
    apply hB.hom_ext
    rintro ⟨n⟩
    change j n ≫ v ≫ f ≫ g = j n ≫ v ≫ 𝟙 P
    rw [← Category.assoc v f g, ← Category.assoc, hf, Category.comp_id, hall]
  · change ((σ N ≫ j N) ≫ v) ≫ f = 𝟙 A
    simp only [Category.assoc, hf, hσ N le_rfl]

end Bost.Analytic.Approximation
