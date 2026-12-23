module

public import Bost.KK.Descent.Amplify
public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Amplify

open Analytic KK.Uniqueness

variable {𝕜 : Type} {B C : Type*} [RCLike 𝕜]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {M : HilbertModule 𝕜 B} {N : HilbertModule 𝕜 C} {η : B →⋆ₙₐ[𝕜] C}
  (T : M.V →L[𝕜] (C →L[𝕜] N.V))


abbrev creationInput := Finsupp.linearCombination 𝕜 (fun p : M.V × C => T p.1 p.2)

def creationOutput (η : B →⋆ₙₐ[𝕜] C) (x : M.V) :=
  Finsupp.linearCombination 𝕜 (fun p : M.V × C => η (M.inner x p.1) * p.2)

variable {T}
  (hT : ∀ e e' c c', N.inner (T e c) (T e' c') = star c * (η (M.inner e e') * c'))
  (hd : Dense (Submodule.span 𝕜 (Set.range fun p : M.V × C => T p.1 p.2) : Set N.V))
  (hη : ∀ b, ‖η b‖ ≤ ‖b‖)

include hT in
omit [StarModule 𝕜 B] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [CompleteSpace C] in
theorem creation_inner_comb (x : M.V) (r : C) (a : M.V × C →₀ 𝕜) :
    N.inner (T x r) (creationInput T a) = star r * creationOutput η x a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [creationInput,creationOutput]
  | add a b ha hb =>
    rw [map_add,map_add,N.inner_add,ha,hb,mul_add]
  | single p s =>
    rw [creationInput,creationOutput,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      N.inner_smul,hT,mul_smul_comm]

omit [StarModule 𝕜 B] [StarModule 𝕜 C] in
include hT hη in
omit [IsScalarTower 𝕜 C C] [CompleteSpace C] in
theorem creation_output_bound (x : M.V) (a : M.V × C →₀ 𝕜) :
    ‖creationOutput η x a‖ ≤ ‖x‖ * ‖creationInput T a‖ := by
  let r := creationOutput η x a
  let z := creationInput T a
  have h : ‖r‖ * ‖r‖ ≤ ‖x‖ * ‖r‖ * ‖z‖ := by
    calc
      _ = ‖star r * r‖ := (CStarRing.norm_star_mul_self (x:=r)).symm
      _ = ‖N.inner (T x r) z‖ := congrArg norm (creation_inner_comb hT x r a).symm
      _ ≤ ‖T x r‖ * ‖z‖ := N.inner_bound _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (norm_T_le hT hη x r) (norm_nonneg _)
  by_cases hr : ‖r‖ = 0
  · change ‖r‖ ≤ ‖x‖ * ‖z‖
    rw [hr]
    positivity
  · have hp : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    change ‖r‖ ≤ ‖x‖ * ‖z‖
    apply le_of_mul_le_mul_right _ hp
    calc
      ‖r‖ * ‖r‖ ≤ ‖x‖ * ‖r‖ * ‖z‖ := h
      _ = (‖x‖ * ‖z‖) * ‖r‖ := by ring

def pushCreationAdjoint (x : M.V) : N.V →L[𝕜] C :=
  (creationOutput η x).extendOfNorm (creationInput T)

include hT hd hη in
omit [IsScalarTower 𝕜 C C] [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem pushCreationAdjoint_comb (x : M.V) (a : M.V × C →₀ 𝕜) :
    pushCreationAdjoint (η:=η) (T:=T) x (creationInput T a) = creationOutput η x a :=
  LinearMap.extendOfNorm_eq
    (denseRange_combination (𝕜:=𝕜) N (fun p : M.V × C => T p.1 p.2) hd)
    ⟨‖x‖, creation_output_bound hT hη x⟩ a

include hT hd hη in
omit [IsScalarTower 𝕜 C C] [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem pushCreationAdjoint_apply (x e : M.V) (b : C) :
    pushCreationAdjoint (η:=η) (T:=T) x (T e b) = η (M.inner x e) * b := by
  have h := pushCreationAdjoint_comb hT hd hη x (Finsupp.single (e,b) 1)
  simpa only [creationInput,creationOutput,Finsupp.linearCombination_single,one_smul] using h

include hT hd hη in
omit [IsScalarTower 𝕜 C C] [StarModule 𝕜 B] [StarModule 𝕜 C] in
theorem pushCreationAdjoint_inner (x : M.V) (b : C) (z : N.V) :
    N.inner (T x b) z = star b * pushCreationAdjoint (η:=η) (T:=T) x z := by
  have h₁ : Continuous (fun y : N.V => N.inner (T x b) y) := (N.innerCLM (T x b)).continuous
  have h₂ : Continuous (fun y : N.V => star b * pushCreationAdjoint (η:=η) (T:=T) x y) :=
    continuous_const.mul (pushCreationAdjoint (η:=η) (T:=T) x).continuous
  have hdense : DenseRange (creationInput T) := denseRange_combination (𝕜:=𝕜) N (fun p : M.V × C => T p.1 p.2) hd
  refine hdense.induction_on z (isClosed_eq h₁ h₂) ?_
  intro a
  change N.inner (T x b) (creationInput T a) = star b * pushCreationAdjoint (η:=η) (T:=T) x (creationInput T a)
  rw [pushCreationAdjoint_comb hT hd hη]
  exact creation_inner_comb hT x b a

end Bost.KK.Amplify
