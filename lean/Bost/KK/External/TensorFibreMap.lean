module

public import Bost.KK.External.TensorOperator
public import Bost.KK.External.SpanningMap
public import Bost.KK.External.TensorDense

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External.TensorModel

universe u

variable {B C N L L' : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra N]
    [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra L'] [SeparableSpace N]
    {M : HilbertModule.{0,u,u} ℂ B} {K : HilbertModule.{0,u,u} ℂ C}
    (e : ModuleEmbedding (N := N) (L₀ := L) M) (e' : ModuleEmbedding (N := N) (L₀ := L') K)
    (q : B →⋆ₙₐ[ℂ] C) (f : M.V →L[ℂ] K.V)
    (hi : ∀ x y, K.inner (f x) (f y) = q (M.inner x y))


local notation "WM" => hilb e
local notation "WK" => hilb e'
local notation "qN" => minimalMapBoth q (NonUnitalStarAlgHom.id ℂ N)

local notation "uM" => (fun p : M.V × N => tmul e (Prod.fst p) (Prod.snd p))
local notation "vK" => (fun p : M.V × N => tmul e' (f (Prod.fst p)) (Prod.snd p))

def exteriorEvaluation : (WM).V →L[ℂ] (WK).V := spanningMap (WM) (WK) (uM) (vK)

omit [SeparableSpace N] in
include hi in
theorem exteriorEvaluation_pair (i j : M.V × N) :
    (WK).inner (vK i) (vK j) = qN ((WM).inner (uM i) (uM j)) := by
  rw [inner_tmul,inner_tmul,hi,minimalMapBoth_elementary]; rfl

omit [SeparableSpace N] in
include hi in
@[simp] theorem exteriorEvaluation_tmul (x : M.V) (n : N) :
    exteriorEvaluation e e' f (tmul e x n) = tmul e' (f x) n :=
  spanningMap_apply WM WK qN uM vK (dense_tmul_span e) (exteriorEvaluation_pair e e' q f hi) (x,n)

omit [SeparableSpace N] in
include hi in
theorem exteriorEvaluation_inner (x y : (WM).V) :
    (WK).inner (exteriorEvaluation e e' f x) (exteriorEvaluation e e' f y) = qN ((WM).inner x y) :=
  spanningMap_inner WM WK qN uM vK (dense_tmul_span e) (exteriorEvaluation_pair e e' q f hi) x y

omit [SeparableSpace N] in
include hi in
theorem exteriorEvaluation_dense (hf : DenseRange f) : DenseRange (exteriorEvaluation e e' f) := by
  let S : Submodule ℂ (vectors e') := Submodule.span ℂ (Set.range (vK))
  have h₀ (x : K.V) (n : N) : tmul e' x n ∈ closure (S : Set (vectors e')) := by
    refine hf.induction_on x (isClosed_closure.preimage ((tmulCLM e').flip n).continuous) fun v => ?_
    have hv : tmul e' (f v) n ∈ S := Submodule.subset_span ⟨(v,n),rfl⟩
    exact subset_closure hv
  have hspan : (Submodule.span ℂ (Set.range fun p : K.V × N => tmul e' p.1 p.2) : Set (vectors e')) ⊆ closure (S : Set (vectors e')) := by
    change _ ⊆ (S.topologicalClosure : Set (vectors e'))
    exact Submodule.span_le.mpr (by rintro _ ⟨⟨v,n⟩,rfl⟩; exact h₀ v n)
  have hd : Dense (S : Set (vectors e')) := fun x => closure_minimal hspan isClosed_closure (dense_tmul_span e' x)
  exact denseRange_spanningMap WM WK qN uM vK (dense_tmul_span e) (exteriorEvaluation_pair e e' q f hi) hd

variable (o : OperatorEmbedding e) (o' : OperatorEmbedding e') in
include hi in
omit [SeparableSpace N] in
theorem exteriorEvaluation_amp (T : M.adjointable) (S : K.adjointable)
    (h : ∀ x, f (T.val x) = S.val (f x)) (y : (WM).V) :
    exteriorEvaluation e e' f ((amp o T).val y) = (amp o' S).val (exteriorEvaluation e e' f y) := by
  have he : (exteriorEvaluation e e' f).comp (amp o T).val =
      (amp o' S).val.comp (exteriorEvaluation e e' f) := by
    apply ext_tmul e
    intro x n
    change exteriorEvaluation e e' f (ampOp o T (tmul e x n)) = ampOp o' S (exteriorEvaluation e e' f (tmul e x n))
    rw [ampOp_tmul,exteriorEvaluation_tmul e e' q f hi,exteriorEvaluation_tmul e e' q f hi,ampOp_tmul,h]
  exact DFunLike.congr_fun he y

include hi in
omit [SeparableSpace N] in
theorem exteriorEvaluation_lmul (n : N) (y : (WM).V) :
    exteriorEvaluation e e' f ((lmul e n).val y) = (lmul e' n).val (exteriorEvaluation e e' f y) := by
  have he : (exteriorEvaluation e e' f).comp (lmul e n).val =
      (lmul e' n).val.comp (exteriorEvaluation e e' f) := by
    apply ext_tmul e
    intro x m
    change exteriorEvaluation e e' f (lmulOp e n (tmul e x m)) = lmulOp e' n (exteriorEvaluation e e' f (tmul e x m))
    rw [lmulOp_tmul,exteriorEvaluation_tmul e e' q f hi,exteriorEvaluation_tmul e e' q f hi,lmulOp_tmul]
  exact DFunLike.congr_fun he y

include hi in
omit [SeparableSpace N] in
theorem exteriorEvaluation_right (hr : ∀ x b, f (M.right b x) = K.right (q b) (f x)) (x : (WM).V) (b : MinimalTensor B N) :
    exteriorEvaluation e e' f ((WM).right b x) = (WK).right (qN b) (exteriorEvaluation e e' f x) := by
  have hb (c : B) (n : N) : ∀ x : (WM).V,
      exteriorEvaluation e e' f ((WM).right (minimalElementary c n) x) = (WK).right (qN (minimalElementary c n)) (exteriorEvaluation e e' f x) := by
    have hh : (exteriorEvaluation e e' f).comp ((WM).right (minimalElementary c n)) =
        ((WK).right (qN (minimalElementary c n))).comp (exteriorEvaluation e e' f) := by
      apply ext_tmul e
      intro v m
      change exteriorEvaluation e e' f (right e (minimalElementary c n) (tmul e v m)) =
        right e' (qN (minimalElementary c n)) (exteriorEvaluation e e' f (tmul e v m))
      have h₁ := right_tmul e v m n c
      have h₂ := right_tmul e' (f v) m n (q c)
      have h₃ := congrArg (fun z : (WM).V => exteriorEvaluation e e' f z) h₁
      have h₄ := exteriorEvaluation_tmul e e' q f hi (M.right c v) (m*n)
      have h₅ : tmul e' (f (M.right c v)) (m*n) =
          right e' (qN (minimalElementary c n)) (exteriorEvaluation e e' f (tmul e v m)) := by
        rw [hr,exteriorEvaluation_tmul e e' q f hi,minimalMapBoth_elementary]
        exact h₂.symm
      exact h₃.trans (h₄.trans h₅)
    exact DFunLike.congr_fun hh
  let Q : MinimalTensor B N →L[ℂ] MinimalTensor C N :=
    { toLinearMap := qN
      cont := nonUnitalStarHom_continuous qN }
  let F : MinimalTensor B N →L[ℂ] (WK).V := (exteriorEvaluation e e' f).comp ((WM).right.flip x) -
    (((WK).right.flip (exteriorEvaluation e e' f x)).comp Q)
  have hbot : IsClosed ((⊥ : Submodule ℂ (WK).V) : Set (WK).V) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set (WK).V))
  have he : ∀ c n, F (minimalElementary c n) ∈ (⊥ : Submodule ℂ (WK).V) := by
    intro c n
    change exteriorEvaluation e e' f ((WM).right (minimalElementary c n) x) - (WK).right (qN (minimalElementary c n)) (exteriorEvaluation e e' f x) = 0
    rw [hb,sub_self]
  exact sub_eq_zero.mp (ContinuousKasparovCycle.tensorLinear_mem_of_elementary F _ hbot he b)

end Bost.KK.External.TensorModel
