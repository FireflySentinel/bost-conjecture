module

public import Bost.KK.Fiber.Evaluation
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Analytic.GradedMultiplierCycle

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic KK.Fiber

variable {B : Type*} [NonUnitalCStarAlgebra B] [Fact (Statement.IsCStar ℂ B)]
  (M : HilbertModule ℂ C(I, B)) (E : HilbertModule ℂ B) (t : I)

structure IsFiberMap (f : M.V →L[ℂ] E.V) : Prop where
  dense : DenseRange f
  inner (x y : M.V) : E.inner (f x) (f y) = M.inner x y t

namespace IsFiberMap

variable {M E t} {f : M.V →L[ℂ] E.V} (h : IsFiberMap M E t f)

include h in
theorem norm_apply (x : M.V) : ‖f x‖ = ‖evaluation M t x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← E.inner_norm, ← (fiberModule M t).inner_norm, h.inner, evaluation_inner]

include h in
theorem exists_linearIsometryEquiv :
    ∃ U : (fiberModule M t).V ≃ₗᵢ[ℂ] E.V, ∀ x, U (evaluation M t x) = f x := by
  let V := LinearMap.extendOfNorm (E := M.V) (Eₗ := (fiberModule M t).V) (F := E.V)
    (σ₁₂ := RingHom.id ℂ) f.toLinearMap (evaluation M t).toLinearMap
  have hV (x : M.V) : V (evaluation M t x) = f x :=
    LinearMap.extendOfNorm_eq (dense_evaluation M t)
      ⟨1, fun x => (h.norm_apply x).le.trans_eq (one_mul _).symm⟩ x
  have hVn (z : (fiberModule M t).V) : ‖V z‖ = ‖z‖ := by
    refine (dense_evaluation M t).induction_on (p := fun z => ‖V z‖ = ‖z‖) z
      (isClosed_eq V.continuous.norm continuous_norm) fun x => ?_
    rw [hV, h.norm_apply]
  let W : (fiberModule M t).V →ₗᵢ[ℂ] E.V := ⟨V.toLinearMap, hVn⟩
  have hsurj : Function.Surjective W := by
    intro y
    have hc : IsClosed (range W) := W.isometry.isClosedEmbedding.isClosed_range
    have hd : Dense (range W) := h.dense.mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, hV x⟩)
    have hy : y ∈ closure (range W) := hd y
    rwa [hc.closure_eq] at hy
  exact ⟨LinearIsometryEquiv.ofSurjective W hsurj, hV⟩

def unitary : (fiberModule M t).V ≃ₗᵢ[ℂ] E.V := h.exists_linearIsometryEquiv.choose

theorem unitary_evaluation (x : M.V) : h.unitary (evaluation M t x) = f x :=
  h.exists_linearIsometryEquiv.choose_spec x

theorem inner_unitary (a b : (fiberModule M t).V) :
    E.inner (h.unitary a) (h.unitary b) = (fiberModule M t).inner a b := by
  have hc : Continuous fun z : (fiberModule M t).V × (fiberModule M t).V =>
      E.inner (h.unitary z.1) (h.unitary z.2) :=
    E.continuous_pairing.comp ((h.unitary.continuous.comp continuous_fst).prodMk
      (h.unitary.continuous.comp continuous_snd))
  refine (dense_evaluation M t).induction_on₂ (p := fun a b =>
    E.inner (h.unitary a) (h.unitary b) = (fiberModule M t).inner a b)
    (isClosed_eq hc (fiberModule M t).continuous_pairing) (fun x y => ?_) a b
  rw [h.unitary_evaluation, h.unitary_evaluation, h.inner, evaluation_inner]

def conjugate (T : (fiberModule M t).V →L[ℂ] (fiberModule M t).V) : E.V →L[ℂ] E.V :=
  (h.unitary.toContinuousLinearEquiv : (fiberModule M t).V →L[ℂ] E.V).comp
    (T.comp (h.unitary.symm.toContinuousLinearEquiv : E.V →L[ℂ] (fiberModule M t).V))

theorem conjugate_apply (T : (fiberModule M t).V →L[ℂ] (fiberModule M t).V) (x : E.V) :
    h.conjugate T x = h.unitary (T (h.unitary.symm x)) := rfl

theorem isAdjoint_conjugate (T : M.adjointable) :
    E.IsAdjoint (h.conjugate (fiberOperator M t T).val)
      (h.conjugate (fiberOperator M t (star T)).val) := by
  intro x y
  have ha := (fiberModule M t).isAdjoint_star (fiberOperator M t T)
  have hs : star (fiberOperator M t T) = fiberOperator M t (star T) :=
    (map_star (fiberOperatorHom M t) T).symm
  rw [hs] at ha
  have h1 := h.inner_unitary ((fiberOperator M t T).val (h.unitary.symm x)) (h.unitary.symm y)
  have h2 := h.inner_unitary (h.unitary.symm x)
    ((fiberOperator M t (star T)).val (h.unitary.symm y))
  rw [h.unitary.apply_symm_apply] at h1 h2
  rw [conjugate_apply, conjugate_apply, h1, h2]
  exact ha _ _

def operator (T : M.adjointable) : E.adjointable :=
  ⟨h.conjugate (fiberOperator M t T).val, _, h.isAdjoint_conjugate T⟩

theorem operator_apply (T : M.adjointable) (x : M.V) : (h.operator T).val (f x) = f (T.val x) := by
  change h.unitary ((fiberOperator M t T).val (h.unitary.symm (f x))) = _
  rw [← h.unitary_evaluation x, h.unitary.symm_apply_apply, fiberOperator_apply,
    h.unitary_evaluation]

omit [Fact (Statement.IsCStar ℂ B)] in
include h in
theorem operator_ext {S T : E.adjointable} (hST : ∀ x, S.val (f x) = T.val (f x)) : S = T := by
  refine Subtype.ext (ContinuousLinearMap.ext fun y => ?_)
  exact h.dense.induction_on (p := fun y => S.val y = T.val y) y
    (isClosed_eq S.val.continuous T.val.continuous) hST

def operatorHom : M.adjointable →⋆ₐ[ℂ] E.adjointable where
  toFun := h.operator
  map_one' := h.operator_ext fun x => by
    rw [h.operator_apply]
    rfl
  map_mul' T S := h.operator_ext fun x => by
    change _ = (h.operator T).val ((h.operator S).val (f x))
    rw [h.operator_apply, h.operator_apply, h.operator_apply]
    rfl
  map_zero' := h.operator_ext fun x => by
    rw [h.operator_apply]
    exact map_zero f
  map_add' T S := h.operator_ext fun x => by
    change _ = (h.operator T).val (f x) + (h.operator S).val (f x)
    rw [h.operator_apply, h.operator_apply, h.operator_apply]
    exact map_add f _ _
  commutes' r := h.operator_ext fun x => by
    rw [h.operator_apply]
    change f (r • x) = r • f x
    exact map_smul f r x
  map_star' T := h.operator_ext fun x => by
    have hs : star (h.operator T) = h.operator (star T) := by
      refine Subtype.ext (ContinuousLinearMap.ext fun y => ?_)
      exact DFunLike.congr_fun ((E.isAdjoint_star (h.operator T)).unique
        (h.isAdjoint_conjugate T)) y
    rw [hs]

theorem norm_operator_le (T : M.adjointable) : ‖h.operator T‖ ≤ ‖T‖ :=
  NonUnitalStarAlgHom.norm_apply_le h.operatorHom T

theorem unitary_right (hr : ∀ (x : M.V) (b : C(I, B)), f (M.right b x) = E.right (b t) (f x))
    (a : (fiberModule M t).V) (b : B) :
    h.unitary ((fiberModule M t).right b a) = E.right b (h.unitary a) := by
  refine (dense_evaluation M t).induction_on (p := fun a =>
    h.unitary ((fiberModule M t).right b a) = E.right b (h.unitary a)) a
    (isClosed_eq (h.unitary.continuous.comp ((fiberModule M t).right b).continuous)
      ((E.right b).continuous.comp h.unitary.continuous)) fun x => ?_
  have h1 := evaluation_right M t x (ContinuousMap.const I b)
  rw [show (ContinuousMap.const I b) t = b from rfl] at h1
  rw [← h1, h.unitary_evaluation, h.unitary_evaluation, hr]
  rfl

theorem operator_compact (hr : ∀ (x : M.V) (b : C(I, B)), f (M.right b x) = E.right (b t) (f x))
    {T : M.adjointable} (hT : T.val ∈ M.compactOperators) :
    (h.operator T).val ∈ E.compactOperators := by
  have hF := fiberOperator_compact M t hT
  let L : (fiberModule M t).adjointable →L[ℂ] (E.V →L[ℂ] E.V) :=
    ((compL ℂ E.V (fiberModule M t).V E.V
      (h.unitary.toContinuousLinearEquiv : (fiberModule M t).V →L[ℂ] E.V)).comp
      (((compL ℂ E.V (fiberModule M t).V (fiberModule M t).V).flip
        (h.unitary.symm.toContinuousLinearEquiv : E.V →L[ℂ] (fiberModule M t).V)).comp
          ((fiberModule M t).adjointable.toSubmodule.subtypeL)))
  change L (fiberOperator M t T) ∈ E.compactOperators
  refine (fiberModule M t).mapsTo_compact_of_adjointable E L (fun x y => ?_) hF
  have hL : L ((fiberModule M t).adjointableRankOne x y) =
      E.rankOne (h.unitary x) (h.unitary y) := by
    refine ContinuousLinearMap.ext fun z => ?_
    change h.unitary ((fiberModule M t).rankOne x y (h.unitary.symm z)) = _
    have h1 := h.inner_unitary y (h.unitary.symm z)
    rw [h.unitary.apply_symm_apply] at h1
    rw [(fiberModule M t).rankOne_apply, E.rankOne_apply, h.unitary_right hr, h1]
  rw [hL]
  exact E.rankOne_mem_compact _ _

end IsFiberMap

end Bost.Asymptotic
