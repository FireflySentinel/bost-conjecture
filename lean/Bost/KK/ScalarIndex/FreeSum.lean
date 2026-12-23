module

public import Bost.KK.ScalarIndex.FreeModule

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped Classical BigOperators

namespace Bost.KK.ScalarIndex

open Analytic Statement _root_.Bost.KK.Group

universe u

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (ι κ : Type) [Fintype ι] [Fintype κ]

local notation "E" => copies (𝕜 := 𝕜) B ι
local notation "F" => copies (𝕜 := 𝕜) B κ
local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "K" => freeModule (𝕜 := 𝕜) B κ
local notation "P" => copies (𝕜 := 𝕜) B (ι ⊕ κ)
local notation "L" => freeModule (𝕜 := 𝕜) B (ι ⊕ κ)
local notation "W" => sumModule (H) (K)

def freeSplitLeft : (L).V →L[𝕜] (H).V :=
  ∑ i : ι,(Coproduct.inj E i).comp (Coproduct.proj P (Sum.inl i))

def freeSplitRight : (L).V →L[𝕜] (K).V :=
  ∑ j : κ,(Coproduct.inj F j).comp (Coproduct.proj P (Sum.inr j))

def freeSplit : (L).V →L[𝕜] (W).V :=
  (prodToSum H K).comp ((freeSplitLeft (𝕜 := 𝕜) B ι κ).prod (freeSplitRight (𝕜 := 𝕜) B ι κ))

omit [Fintype κ] in
theorem freeSplitLeft_inl (i : ι) (x : B) :
    freeSplitLeft B ι κ (Coproduct.inj P (Sum.inl i) x) = Coproduct.inj E i x := by
  rw [freeSplitLeft,sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [comp_apply,Coproduct.proj_inj]
  · intro j _ hj
    rw [comp_apply,Coproduct.proj_inj_ne P (fun h => hj (Sum.inl.inj h)),map_zero]

omit [Fintype κ] in
theorem freeSplitLeft_inr (j : κ) (x : B) :
    freeSplitLeft B ι κ (Coproduct.inj P (Sum.inr j) x) = 0 := by
  rw [freeSplitLeft,sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [comp_apply,Coproduct.proj_inj_ne P Sum.inl_ne_inr,map_zero]

omit [Fintype ι] in
theorem freeSplitRight_inl (i : ι) (x : B) :
    freeSplitRight B ι κ (Coproduct.inj P (Sum.inl i) x) = 0 := by
  rw [freeSplitRight,sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [comp_apply,Coproduct.proj_inj_ne P Sum.inr_ne_inl,map_zero]

omit [Fintype ι] in
theorem freeSplitRight_inr (j : κ) (x : B) :
    freeSplitRight B ι κ (Coproduct.inj P (Sum.inr j) x) = Coproduct.inj F j x := by
  rw [freeSplitRight,sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [comp_apply,Coproduct.proj_inj]
  · intro i _ hi
    rw [comp_apply,Coproduct.proj_inj_ne P (fun h => hi (Sum.inr.inj h)),map_zero]

omit [Fintype κ] in
theorem freeSplitLeft_proj (i : ι) (x : (L).V) :
    Coproduct.proj E i (freeSplitLeft B ι κ x) = Coproduct.proj P (Sum.inl i) x := by
  have h : (Coproduct.proj E i).comp (freeSplitLeft B ι κ) = Coproduct.proj P (Sum.inl i) := by
    apply Coproduct.ext P
    rintro (j|j) z
    · rw [comp_apply,freeSplitLeft_inl]
      by_cases hij : i=j
      · subst j; rw [Coproduct.proj_inj,Coproduct.proj_inj]
      · rw [Coproduct.proj_inj_ne E hij,Coproduct.proj_inj_ne P (fun h => hij (Sum.inl.inj h))]
    · rw [comp_apply,freeSplitLeft_inr,map_zero,Coproduct.proj_inj_ne P Sum.inl_ne_inr]
  exact congrArg (fun f : (L).V →L[𝕜] B => f x) h

omit [Fintype ι] in
theorem freeSplitRight_proj (i : κ) (x : (L).V) :
    Coproduct.proj F i (freeSplitRight B ι κ x) = Coproduct.proj P (Sum.inr i) x := by
  have h : (Coproduct.proj F i).comp (freeSplitRight B ι κ) = Coproduct.proj P (Sum.inr i) := by
    apply Coproduct.ext P
    rintro (j|j) z
    · rw [comp_apply,freeSplitRight_inl,map_zero,Coproduct.proj_inj_ne P Sum.inr_ne_inl]
    · rw [comp_apply,freeSplitRight_inr]
      by_cases hij : i=j
      · subst j; rw [Coproduct.proj_inj,Coproduct.proj_inj]
      · rw [Coproduct.proj_inj_ne F hij,Coproduct.proj_inj_ne P (fun h => hij (Sum.inr.inj h))]
  exact congrArg (fun f : (L).V →L[𝕜] B => f x) h

theorem freeSplit_inner (x y : (L).V) :
    (W).inner (freeSplit B ι κ x) (freeSplit B ι κ y) = (L).inner x y := by
  change (H).inner (freeSplitLeft B ι κ x) (freeSplitLeft B ι κ y) +
    (K).inner (freeSplitRight B ι κ x) (freeSplitRight B ι κ y) = (L).inner x y
  rw [freeInner B ι,freeInner B κ,freeInner B (ι⊕κ),Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [freeSplitLeft_proj B ι κ i x,freeSplitLeft_proj B ι κ i y]
  · exact Finset.sum_congr rfl fun i _ => by rw [freeSplitRight_proj B ι κ i x,freeSplitRight_proj B ι κ i y]

theorem freeSplit_surjective : Function.Surjective (freeSplit (𝕜 := 𝕜) B ι κ) := by
  intro z
  let a : (H).V := z.1
  let b : (K).V := z.2
  let x : (L).V := (∑ i : ι,Coproduct.inj P (Sum.inl i) (Coproduct.proj E i a))+
    (∑ j : κ,Coproduct.inj P (Sum.inr j) (Coproduct.proj F j b))
  have hx₁ (i : ι) : Coproduct.proj P (Sum.inl i) x = Coproduct.proj E i a := by
    dsimp only [x]
    rw [map_add,map_sum,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Coproduct.proj_inj]
    · rw [Finset.sum_eq_zero,add_zero]
      intro j _
      rw [Coproduct.proj_inj_ne P Sum.inl_ne_inr]
    · intro j _ hj
      rw [Coproduct.proj_inj_ne P (fun h => hj.symm (Sum.inl.inj h))]
  have hx₂ (i : κ) : Coproduct.proj P (Sum.inr i) x = Coproduct.proj F i b := by
    dsimp only [x]
    rw [map_add,map_sum,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Coproduct.proj_inj]
    · rw [Finset.sum_eq_zero,zero_add]
      intro j _
      rw [Coproduct.proj_inj_ne P Sum.inr_ne_inl]
    · intro j _ hj
      rw [Coproduct.proj_inj_ne P (fun h => hj.symm (Sum.inr.inj h))]
  refine ⟨x,SumSpace.ext ?_ ?_⟩
  · change freeSplitLeft B ι κ x=a
    calc
      _ = ∑ i : ι,Coproduct.inj E i (Coproduct.proj E i (freeSplitLeft B ι κ x)) := (freeExpansion B ι _).symm
      _ = ∑ i : ι,Coproduct.inj E i (Coproduct.proj E i a) := Finset.sum_congr rfl fun i _ => by
        rw [freeSplitLeft_proj B ι κ i x,hx₁ i]
      _ = _ := freeExpansion B ι a
  · change freeSplitRight B ι κ x=b
    calc
      _ = ∑ i : κ,Coproduct.inj F i (Coproduct.proj F i (freeSplitRight B ι κ x)) := (freeExpansion B κ _).symm
      _ = ∑ i : κ,Coproduct.inj F i (Coproduct.proj F i b) := Finset.sum_congr rfl fun i _ => by
        rw [freeSplitRight_proj B ι κ i x,hx₂ i]
      _ = _ := freeExpansion B κ b

def freeSplitIso : (L).V ≃ₗᵢ[𝕜] (W).V :=
  LinearIsometryEquiv.ofSurjective
    { (freeSplit (𝕜 := 𝕜) B ι κ).toLinearMap with
      norm_map' := by
        intro x
        have h := congrArg norm (freeSplit_inner B ι κ x x)
        simp only [HilbertModule.inner_norm] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
    (freeSplit_surjective B ι κ)

end Bost.KK.ScalarIndex
