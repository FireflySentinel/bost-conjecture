module

public import Bost.KK.Orbit.Resolution
public import Bost.KK.Descent.Factorization.Product
public import Bost.KK.PullbackSuspension

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}


abbrev Steps (X : ℕ → Obj.{u} 𝕜 G) := ∀ n, X n ⟶ X (n+1)

def EventuallyZero {X : ℕ → Obj.{u} 𝕜 G} (r : Steps X) : Prop :=
  ∀ U : CompactOpenStage G, ∃ k, ∀ n ≥ k, (res (acting U)).map (r n) = 0

def Sequential (W : Obj.{u} 𝕜 G) : Prop :=
  ∀ {X : ℕ → Obj.{u} 𝕜 G} {r : Steps X}, EventuallyZero r →
    ∀ P : ∀ n, (W ⟶ X n) → Prop, (∀ n, P n 0) →
    (∀ n s, P (n+1) (s ≫ r n) → P n s) → ∀ n s, P n s

theorem Sequential.retract (h : Sequential A) (i : W ⟶ A) (p : A ⟶ W)
    (hi : i ≫ p = 𝟙 W) : Sequential W := by
  intro X r hr P h0 hs n s
  have hh := h hr (fun k a => P k (i ≫ a)) (by intro k; rw [comp_zero]; exact h0 k)
    (fun k a ha => hs k _ (by rw [Category.assoc]; exact ha)) n (p ≫ s)
  simpa only [← Category.assoc,hi,Category.id_comp] using hh

theorem Sequential.iso (h : Sequential A) (e : A ≅ W) : Sequential W :=
  h.retract e.inv e.hom e.inv_hom_id

open Factorization in
theorem Sequential.prod (hA : Sequential A) (hB : Sequential B) :
    Sequential (prodObj A B) := by
  intro X r hr P h0 hs n s
  let Q : ∀ k, (A ⟶ X k) → Prop := fun k a => ∀ b : B ⟶ X k,
    P k (ofHom (prodFst A B) ≫ a + ofHom (prodSnd A B) ≫ b)
  have hz (k : ℕ) : Q k 0 := by
    intro b
    rw [comp_zero, zero_add]
    exact hB hr (fun j t => P j (ofHom (prodSnd A B) ≫ t))
      (by intro j; rw [comp_zero]; exact h0 j)
      (fun j t ht => hs j _ (by rw [Category.assoc]; exact ht)) k b
  have hq (k : ℕ) (a : A ⟶ X k) (ha : Q (k+1) (a ≫ r k)) : Q k a := by
    intro b
    apply hs
    rw [Preadditive.add_comp,Category.assoc,Category.assoc]
    exact ha (b ≫ r k)
  have ht := hA hr Q hz hq n (ofHom (prodInl A B) ≫ s) (ofHom (prodInr A B) ≫ s)
  simpa only [← Category.assoc,← Preadditive.add_comp,prod_sum,Category.id_comp] using ht

end Bost.KK.Proper
