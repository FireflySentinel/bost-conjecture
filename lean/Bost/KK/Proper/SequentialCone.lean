module

public import Bost.KK.Proper.SequentialShift

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}


open KKCone

theorem Sequential.cone_factor (hA : Sequential A) (f : EquivHom A B)
    {X : ℕ → Obj.{u} 𝕜 G} {r : Steps X} (hr : EventuallyZero r)
    (P : ∀ n, (obj f ⟶ X n) → Prop) (h0 : ∀ n, P n 0)
    (hs : ∀ n s, P (n+1) (s ≫ r n) → P n s)
    (n : ℕ) (s : obj f ⟶ X n) (hz : ofHom (incl f) ≫ s = 0) : P n s := by
  have h : ofHom (proj (proj f)) ≫ s = 0 := by
    rw [← retract_proj,Category.assoc,hz,comp_zero]
  obtain ⟨b,hb⟩ := factor_incl (proj (proj f)) s h
  let D := obj (proj (proj f))
  have hD : Sequential D := Sequential.retract hA.susp
    (ofHom (KKCone.retract (proj f))) (ofHom (embed (proj f))) (retract_embed _)
  let a : (obj f).susp ⟶ D := ofHom (incl (proj (proj f)))
  let Q := fun k (t : D ⟶ (X k).susp) => ∀ y : obj f ⟶ X k,
    a ≫ t = suspension.map y → P k y
  have hq0 (k) : Q k 0 := by
    intro y hy
    rw [comp_zero] at hy
    rw [suspension.map_injective (hy.symm.trans (suspension.map_zero _ _).symm)]
    exact h0 k
  have hq (k) (t : D ⟶ (X k).susp) (ht : Q (k+1) (t ≫ suspension.map (r k))) :
      Q k t := by
    intro y hy
    apply hs
    apply ht
    erw [← Category.assoc,hy,Functor.map_comp]
    rfl
  exact hD hr.susp Q hq0 hq n b s hb

theorem Sequential.cone (hA : Sequential A) (hB : Sequential B) (f : EquivHom A B) :
    Sequential (obj f) := by
  intro X r hr P h0 hs n s
  let Q := fun k (t : B.susp ⟶ X k) => ∀ y : obj f ⟶ X k, ofHom (incl f) ≫ y = t → P k y
  have hq0 (k) : Q k 0 := fun y hy => hA.cone_factor f hr P h0 hs k y hy
  have hq (k) (t : B.susp ⟶ X k) (ht : Q (k+1) (t ≫ r k)) : Q k t := by
    intro y hy
    exact hs k y (ht _ (by rw [← Category.assoc,hy]))
  exact hB.susp hr Q hq0 hq n _ s rfl

end Bost.KK.Proper
