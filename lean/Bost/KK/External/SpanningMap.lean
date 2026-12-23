module

public import Bost.Analytic.DenseHilbertModuleEquivalence
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section
open Bost.Analytic ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External

variable {B C P : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (M : HilbertModule ℂ B) (N : HilbertModule ℂ C) (q : B →⋆ₙₐ[ℂ] C)
    (u : P → M.V) (v : P → N.V)
    (hu : Dense (Submodule.span ℂ (Set.range u) : Set M.V))
    (h : ∀ i j, N.inner (v i) (v j) = q (M.inner (u i) (u j)))

local notation "U" => Finsupp.linearCombination ℂ u
local notation "V" => Finsupp.linearCombination ℂ v

include h in
theorem pair_linearCombination (a b : P →₀ ℂ) : N.inner (V a) (V b) = q (M.inner (U a) (U b)) := by
  have h₀ (i : P) : N.inner (v i) (V b) = q (M.inner (u i) (U b)) := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,N.inner_zero_right,M.inner_zero_right,map_zero]
    | add b d hb hd => rw [map_add,map_add,N.inner_add,M.inner_add,map_add,hb,hd]
    | single j r => rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,N.inner_smul,M.inner_smul,map_smul,h i j]
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,N.inner_zero_left,M.inner_zero_left,map_zero]
  | add a d ha hd => rw [map_add,map_add,N.inner_add_left,M.inner_add_left,map_add,ha,hd]
  | single i r => rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,N.inner_smul_left,M.inner_smul_left,map_smul,h₀]

include h in
theorem norm_linearCombination_le (a : P →₀ ℂ) : ‖V a‖ ≤ ‖U a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← N.inner_norm,← M.inner_norm,pair_linearCombination M N q u v h]
  exact NonUnitalStarAlgHom.norm_apply_le q _

def spanningMap : M.V →L[ℂ] N.V := LinearMap.extendOfNorm V U

include hu h in
theorem spanningMap_combination (a : P →₀ ℂ) : spanningMap M N u v (U a) = V a :=
  LinearMap.extendOfNorm_eq (M.denseRange_combinationLeft u hu) ⟨1,fun x => by rw [one_mul]; exact norm_linearCombination_le M N q u v h x⟩ a

include hu h in
@[simp] theorem spanningMap_apply (i : P) : spanningMap M N u v (u i) = v i := by
  simpa only [Finsupp.linearCombination_single,one_smul] using spanningMap_combination M N q u v hu h (Finsupp.single i 1)

include hu h in
theorem spanningMap_inner (x y : M.V) : N.inner (spanningMap M N u v x) (spanningMap M N u v y) = q (M.inner x y) := by
  refine (M.denseRange_combinationLeft u hu).induction_on₂
    (isClosed_eq (N.continuous_pairing.comp (((spanningMap M N u v).continuous.comp continuous_fst).prodMk
      ((spanningMap M N u v).continuous.comp continuous_snd)))
      ((OAI.WeakPureInfiniteness.nonUnitalStarHom_continuous q).comp M.continuous_pairing))
    (fun a b => ?_) x y
  rw [spanningMap_combination M N q u v hu h,spanningMap_combination M N q u v hu h,pair_linearCombination M N q u v h]

include hu h in
theorem denseRange_spanningMap (hv : Dense (Submodule.span ℂ (Set.range v) : Set N.V)) : DenseRange (spanningMap M N u v) := by
  have hd := N.denseRange_combinationLeft v hv
  apply hd.mono
  rintro _ ⟨a,rfl⟩
  exact ⟨U a,spanningMap_combination M N q u v hu h a⟩

section Extensionality

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem ext_denseSpan {J : Type*} (f : J → X) (hf : Dense (Submodule.span ℂ (Set.range f) : Set X))
    {F G : X →L[ℂ] Y} (h : ∀ j, F (f j) = G (f j)) : F = G := by
  let T := F-G
  have hs : Submodule.span ℂ (Set.range f) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact sub_eq_zero.mpr (h j)
  exact ContinuousLinearMap.ext fun x => sub_eq_zero.mp (closure_minimal hs T.isClosed_ker (hf x))

theorem ext_denseSpan₂ {J K : Type*} (f : J → X) (g : K → Y)
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set X)) (hg : Dense (Submodule.span ℂ (Set.range g) : Set Y))
    {F G : X →L[ℂ] Y →L[ℂ] Z} (h : ∀ j k, F (f j) (g k) = G (f j) (g k)) : F = G :=
  ext_denseSpan f hf fun j => ext_denseSpan g hg (h j)

end Extensionality

end Bost.KK.External
