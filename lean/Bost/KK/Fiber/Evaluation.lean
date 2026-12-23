module

public import Bost.KK.Fiber.PreHilbert
public import Bost.KK.Uniqueness.Fiber
public import Bost.Analytic.KasparovHomotopy
public import Definitions.Analytic.KasparovCycle
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.UnitInterval

@[expose] public noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.KK.Fiber

open Analytic Statement RealCStar

universe w

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)]

def constLinear : B →ₗ[𝕜] C(I, B) where
  toFun := ContinuousMap.const I
  map_add' b c := by ext s; rfl
  map_smul' r b := by ext s; rfl

variable (M : HilbertModule.{_, _, w} 𝕜 C(I, B)) (t : I)

abbrev preHilbert : PreHilbert.{w} 𝕜 B where
  X := M.V
  group := inferInstance
  module := inferInstance
  pair x := (ContinuousMap.evalCLM 𝕜 t).toLinearMap.comp (M.innerLinear x)
  pair_star x y := congrArg (fun b : C(I, B) => b t) (M.inner_star x y)
  pair_nonneg x := by
    obtain ⟨b, hb⟩ := M.inner_positive x
    exact ⟨b t, congrArg (fun b : C(I, B) => b t) hb⟩
  right := (ContinuousLinearMap.coeLM 𝕜 : (M.V →L[𝕜] M.V) →ₗ[𝕜] M.V →ₗ[𝕜] M.V).comp
    (M.right.toLinearMap.comp constLinear)
  right_mul b d x := by
    change M.right (ContinuousMap.const I (b * d)) x =
      M.right (ContinuousMap.const I d) (M.right (ContinuousMap.const I b) x)
    rw [show ContinuousMap.const I (b * d) = ContinuousMap.const I b * ContinuousMap.const I d from by ext s; rfl]
    exact M.right_mul _ _ _
  pair_right x y b := congrArg (fun b : C(I, B) => b t) (M.inner_right x y (ContinuousMap.const I b))

abbrev fiberModule := (preHilbert M t).toModule

def evaluation : M.V →L[𝕜] (fiberModule M t).V :=
  (preHilbert M t).embed.mkContinuous 1 fun x => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [(preHilbert M t).norm_embed_sq, ← M.inner_norm]
    exact ContinuousMap.norm_coe_le_norm (M.inner x x) t

theorem evaluation_inner (x y : M.V) :
    (fiberModule M t).inner (evaluation M t x) (evaluation M t y) = M.inner x y t :=
  (preHilbert M t).inner_embed x y

theorem dense_evaluation : DenseRange (evaluation M t) := (preHilbert M t).denseRange_embed

theorem evaluation_right (x : M.V) (b : C(I, B)) :
    evaluation M t (M.right b x) = (fiberModule M t).right (b t) (evaluation M t x) := by
  have he : evaluation M t (M.right b x) = evaluation M t (M.right (ContinuousMap.const I (b t)) x) := by
    rw [← sub_eq_zero, ← map_sub]
    apply norm_eq_zero.mp
    have hz := (preHilbert M t).norm_embed_sq (M.right b x - M.right (ContinuousMap.const I (b t)) x)
    change ‖evaluation M t (M.right b x - M.right (ContinuousMap.const I (b t)) x)‖ ^ 2 =
      ‖M.inner (M.right b x - M.right (ContinuousMap.const I (b t)) x)
        (M.right b x - M.right (ContinuousMap.const I (b t)) x) t‖ at hz
    rw [M.inner_sub_right, M.inner_right, M.inner_right] at hz
    simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply, sub_self, norm_zero] at hz
    nlinarith
  exact he.trans ((preHilbert M t).right_embed (b t) x).symm

theorem norm_evaluation_le (x : M.V) : ‖evaluation M t x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (fiberModule M t).inner_norm, evaluation_inner, ← M.inner_norm]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem countablyGenerated_fiber (hM : M.CountablyGenerated) : (fiberModule M t).CountablyGenerated := by
  obtain ⟨u, hu⟩ := hM
  refine ⟨fun n => evaluation M t (u n), ?_⟩
  let S := Submodule.span 𝕜 {z : (fiberModule M t).V |
    ∃ n b, (fiberModule M t).right b (evaluation M t (u n)) = z}
  change Dense (S : Set (fiberModule M t).V)
  have hS : ∀ x ∈ Submodule.span 𝕜 {z : M.V | ∃ n b, M.right b (u n) = z}, evaluation M t x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,b,rfl⟩ := hx
      exact Submodule.subset_span ⟨n,b t,(evaluation_right M t _ _).symm⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y hx hy h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
    | smul a x hx h₁ => rw [map_smul]; exact S.smul_mem a h₁
  have hc : IsClosed ((evaluation M t) ⁻¹' closure (S : Set (fiberModule M t).V)) :=
    isClosed_closure.preimage (evaluation M t).continuous
  have he : ∀ x, evaluation M t x ∈ closure (S : Set (fiberModule M t).V) := by
    intro x
    have hsub : (Submodule.span 𝕜 {z : M.V | ∃ n b, M.right b (u n) = z} : Set M.V) ⊆
        (evaluation M t) ⁻¹' closure (S : Set (fiberModule M t).V) := by
      intro y hy
      exact subset_closure (hS y hy)
    exact closure_minimal hsub hc (hu x)
  exact fun y => (dense_evaluation M t).induction_on y isClosed_closure he

def fiberOperator (T : M.adjointable) : (fiberModule M t).adjointable :=
  ⟨Uniqueness.fiberOp (evaluation M t) T.val,
    Uniqueness.fiberOp (evaluation M t) (star T).val,
    Uniqueness.fiberOp_isAdjoint (fun b : C(I,B) => b t) (evaluation_inner M t)
      (fun b => ContinuousMap.norm_coe_le_norm b t) (dense_evaluation M t) (M.isAdjoint_star T)⟩

@[simp] theorem fiberOperator_apply (T : M.adjointable) (x : M.V) :
    (fiberOperator M t T).val (evaluation M t x) = evaluation M t (T.val x) :=
  Uniqueness.fiberOp_apply (fun b : C(I,B) => b t) (evaluation_inner M t)
    (fun b => ContinuousMap.norm_coe_le_norm b t) (dense_evaluation M t) (M.isAdjoint_star T) x

theorem fiberOperator_ext {S T : (fiberModule M t).V →L[𝕜] (fiberModule M t).V}
    (h : ∀ x, S (evaluation M t x) = T (evaluation M t x)) : S = T :=
  Uniqueness.eq_of_comp_ev (dense_evaluation M t) h

theorem norm_fiberOperator_le (T : M.adjointable) : ‖fiberOperator M t T‖ ≤ ‖T‖ :=
  Uniqueness.norm_fiberOp_le (fun b : C(I,B) => b t) (evaluation_inner M t)
    (fun b => ContinuousMap.norm_coe_le_norm b t) (dense_evaluation M t) T

def fiberOperatorHom : M.adjointable →⋆ₐ[𝕜] (fiberModule M t).adjointable where
  toFun := fiberOperator M t
  map_one' := Subtype.ext (fiberOperator_ext M t fun x => by rw [fiberOperator_apply]; rfl)
  map_mul' T S := Subtype.ext (fiberOperator_ext M t fun x => by
    change (fiberOperator M t (T * S)).val (evaluation M t x) =
      (fiberOperator M t T).val ((fiberOperator M t S).val (evaluation M t x))
    rw [fiberOperator_apply, fiberOperator_apply, fiberOperator_apply]
    rfl)
  map_zero' := Subtype.ext (fiberOperator_ext M t fun x => by
    rw [fiberOperator_apply]; simp)
  map_add' T S := Subtype.ext (fiberOperator_ext M t fun x => by
    change (fiberOperator M t (T + S)).val (evaluation M t x) =
      (fiberOperator M t T).val (evaluation M t x) + (fiberOperator M t S).val (evaluation M t x)
    rw [fiberOperator_apply, fiberOperator_apply, fiberOperator_apply]
    exact map_add _ _ _)
  commutes' r := Subtype.ext (fiberOperator_ext M t fun x => by
    rw [fiberOperator_apply]; simp [Algebra.algebraMap_eq_smul_one, map_smul])
  map_star' T := (Subtype.ext (((fiberModule M t).isAdjoint_star (fiberOperator M t T)).unique
    (show (fiberModule M t).IsAdjoint (fiberOperator M t T).val (fiberOperator M t (star T)).val from
      Uniqueness.fiberOp_isAdjoint (fun b : C(I,B) => b t) (evaluation_inner M t)
        (fun b => ContinuousMap.norm_coe_le_norm b t) (dense_evaluation M t) (M.isAdjoint_star T)))).symm

def fiberOperatorCLM : M.adjointable →L[𝕜] ((fiberModule M t).V →L[𝕜] (fiberModule M t).V) :=
  (((fiberModule M t).adjointable.toSubmodule.subtype).comp (fiberOperatorHom M t).toLinearMap).mkContinuous 1
    (fun T => by rw [one_mul]; exact norm_fiberOperator_le M t T)

theorem fiberOperator_compact {T : M.adjointable} (hT : T.val ∈ M.compactOperators) :
    (fiberOperator M t T).val ∈ (fiberModule M t).compactOperators := by
  apply M.mapsTo_compact_of_adjointable (fiberModule M t) (fiberOperatorCLM M t) _ hT
  intro x y
  have h : (fiberOperator M t (M.adjointableRankOne x y)).val =
      (fiberModule M t).rankOne (evaluation M t x) (evaluation M t y) := by
    apply fiberOperator_ext M t
    intro z
    rw [fiberOperator_apply]
    change evaluation M t (M.rankOne x y z) = _
    rw [M.rankOne_apply, evaluation_right, (fiberModule M t).rankOne_apply, evaluation_inner]
  change (fiberOperator M t (M.adjointableRankOne x y)).val ∈ _
  rw [h]
  exact (fiberModule M t).rankOne_mem_compact _ _

end Bost.KK.Fiber
