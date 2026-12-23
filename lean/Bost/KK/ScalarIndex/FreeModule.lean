module

public import Bost.KK.ScalarIndex.MatrixRepresentation
public import Bost.KK.Group.DirectSum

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

theorem freeIdentity : ∑ i : ι,(Coproduct.inj E i).comp (Coproduct.proj E i) = ContinuousLinearMap.id 𝕜 (H).V := by
  apply Coproduct.ext E
  intro i x
  rw [sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [comp_apply,Coproduct.proj_inj]; rfl
  · intro j _ hj
    rw [comp_apply,Coproduct.proj_inj_ne E hj,map_zero]

theorem freeExpansion (x : (H).V) : (∑ i : ι,Coproduct.inj E i (Coproduct.proj E i x)) = x := by
  have h := congrArg (fun f : (H).V →L[𝕜] (H).V => f x) (freeIdentity (𝕜 := 𝕜) B ι)
  rw [sum_apply] at h
  exact h

theorem freeInner (x y : (H).V) : (H).inner x y = ∑ i : ι,star (Coproduct.proj E i x) * Coproduct.proj E i y := by
  have h := congrArg (fun z => (H).inner z y) (freeExpansion B ι x)
  rw [← h]
  have hf : (H).inner (∑ i : ι,Coproduct.inj E i (Coproduct.proj E i x)) y =
      ∑ i : ι,(H).inner (Coproduct.inj E i (Coproduct.proj E i x)) y := by
    rw [← HilbertModule.inner_star]
    let f := (H).innerLinear y
    change star (f (∑ i : ι,Coproduct.inj E i (Coproduct.proj E i x))) = _
    rw [map_sum,star_sum]
    exact Finset.sum_congr rfl fun i _ => (H).inner_star y _
  rw [hf]
  exact Finset.sum_congr rfl fun i _ => Coproduct.inner_inj E i _ _

def freeReindexMap (e : ι ≃ κ) : (H).V →L[𝕜] (K).V :=
  ∑ i : ι,(Coproduct.inj F (e i)).comp (Coproduct.proj E i)

omit [Fintype κ] in
theorem freeReindex_inj (e : ι ≃ κ) (i : ι) (x : B) :
    freeReindexMap B ι κ e (Coproduct.inj E i x) = Coproduct.inj F (e i) x := by
  rw [freeReindexMap,sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [comp_apply,Coproduct.proj_inj]
  · intro j _ hj
    rw [comp_apply,Coproduct.proj_inj_ne E hj,map_zero]

theorem freeReindex_inverse (e : ι ≃ κ) :
    (freeReindexMap B κ ι e.symm).comp (freeReindexMap B ι κ e) = ContinuousLinearMap.id 𝕜 (H).V := by
  apply Coproduct.ext E
  intro i x
  rw [comp_apply,freeReindex_inj,freeReindex_inj,e.symm_apply_apply]
  rfl

omit [Fintype κ] in
theorem freeReindex_proj (e : ι ≃ κ) (j : κ) (x : (H).V) :
    Coproduct.proj F j (freeReindexMap B ι κ e x) = Coproduct.proj E (e.symm j) x := by
  have h : (Coproduct.proj F j).comp (freeReindexMap B ι κ e) = Coproduct.proj E (e.symm j) := by
    apply Coproduct.ext E
    intro i z
    rw [comp_apply,freeReindex_inj]
    by_cases hj : j=e i
    · subst j
      rw [e.symm_apply_apply,Coproduct.proj_inj,Coproduct.proj_inj]
    · rw [Coproduct.proj_inj_ne F hj,Coproduct.proj_inj_ne E (fun h => hj (by rw [← h,e.apply_symm_apply]))]
  exact congrArg (fun f : (H).V →L[𝕜] B => f x) h

theorem freeReindex_inner (e : ι ≃ κ) (x y : (H).V) :
    (K).inner (freeReindexMap B ι κ e x) (freeReindexMap B ι κ e y) = (H).inner x y := by
  rw [freeInner, freeInner]
  apply Fintype.sum_equiv e.symm
  intro j
  rw [freeReindex_proj B ι κ e j x,freeReindex_proj B ι κ e j y]

def freeReindex (e : ι ≃ κ) : (H).V ≃ₗᵢ[𝕜] (K).V where
  toFun := freeReindexMap B ι κ e
  invFun := freeReindexMap B κ ι e.symm
  left_inv x := congrArg (fun f : (H).V →L[𝕜] (H).V => f x) (freeReindex_inverse B ι κ e)
  right_inv x := congrArg (fun f : (K).V →L[𝕜] (K).V => f x) (freeReindex_inverse B κ ι e.symm)
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    have h := congrArg norm (freeReindex_inner B ι κ e x x)
    simp only [HilbertModule.inner_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Bost.KK.ScalarIndex
