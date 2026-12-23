module

public import Bost.KK.Proper.SequentialRestriction

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}


variable {X : ℕ → Obj.{u} 𝕜 G} {r : Steps X}

theorem EventuallyZero.susp (h : EventuallyZero r) :
    EventuallyZero (X := fun n => (X n).susp) (fun n => suspension.map (r n)) := by
  intro U
  obtain ⟨k,hk⟩ := h U
  exact ⟨k,fun n hn => res_susp_zero (acting U) _ (hk n hn)⟩

theorem Sequential.of_susp
    (h : Sequential A.susp) : Sequential A := by
  intro Y t ht P h0 hs n s
  let Q := fun k (a : A.susp ⟶ (Y k).susp) => ∀ b : A ⟶ Y k,
    suspension.map b = a → P k b
  have hz (k) : Q k 0 := by
    intro b hb
    rw [suspension.map_injective (hb.trans (suspension.map_zero _ _).symm)]
    exact h0 k
  have hq (k) (a : A.susp ⟶ (Y k).susp) (ha : Q (k+1) (a ≫ suspension.map (t k))) :
      Q k a := by
    intro b hb
    exact hs k b (ha (b ≫ t k) (by erw [Functor.map_comp,hb]; rfl))
  exact h ht.susp Q hz hq n _ s rfl

theorem Sequential.susp (h : Sequential A) : Sequential A.susp := by
  intro Y t ht P h0 hs n s
  let M : ℕ → Obj.{u} 𝕜 G := fun k => suspension.objPreimage (Y k)
  let e : ∀ k, (M k).susp ≅ Y k := fun k => suspension.objObjPreimageIso _
  let b : Steps M := fun k => suspension.preimage ((e k).hom ≫ t k ≫ (e (k+1)).inv)
  have he (k) : suspension.map (b k) = (e k).hom ≫ t k ≫ (e (k+1)).inv :=
    suspension.map_preimage _
  have hb : EventuallyZero b := by
    intro U
    obtain ⟨m,hm⟩ := ht U
    refine ⟨m,?_⟩
    intro k hk
    apply res_of_susp_zero
    erw [he,Functor.map_comp,Functor.map_comp,hm k hk,zero_comp,comp_zero]
  let Q := fun k (a : A ⟶ M k) => P k (suspension.map a ≫ (e k).hom)
  have hz (k) : Q k 0 := by
    unfold Q
    erw [suspension.map_zero,zero_comp]
    exact h0 k
  have hq (k) (a : A ⟶ M k) (ha : Q (k+1) (a ≫ b k)) : Q k a := by
    unfold Q at ha ⊢
    apply hs
    erw [Functor.map_comp, he, Category.assoc,Category.assoc,Category.assoc,
      Iso.inv_hom_id,Category.comp_id] at ha
    erw [Category.assoc]
    exact ha
  let a : A ⟶ M n := suspension.preimage (s ≫ (e n).inv)
  have ha : suspension.map a = s ≫ (e n).inv := suspension.map_preimage _
  have hf := h hb Q hz hq n a
  unfold Q at hf
  erw [ha,Category.assoc,Iso.inv_hom_id,Category.comp_id] at hf
  exact hf

end Bost.KK.Proper
