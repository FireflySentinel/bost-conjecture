module

public import Bost.LocallyCompact.BanachPairFredholm

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.BanachPair

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

structure CoordinateEquiv (E F : BanachPair 𝕜 B) where
  left : E.Left ≃ₗᵢ[𝕜] F.Left
  right : E.Right ≃ₗᵢ[𝕜] F.Right
  left_action (b : B) (x : E.Left) : left (E.left b x) = F.left b (left x)
  right_action (b : B) (x : E.Right) : right (E.right b x) = F.right b (right x)
  pairing (x : E.Left) (y : E.Right) : F.pairing (left x) (right y) = E.pairing x y

namespace CoordinateEquiv


variable {E F : BanachPair 𝕜 B} (e : CoordinateEquiv E F)

protected def symm : CoordinateEquiv F E where
  left := e.left.symm
  right := e.right.symm
  left_action b x := by
    apply e.left.injective
    rw [e.left.apply_symm_apply, e.left_action, e.left.apply_symm_apply]
  right_action b x := by
    apply e.right.injective
    rw [e.right.apply_symm_apply, e.right_action, e.right.apply_symm_apply]
  pairing x y := by
    rw [← e.pairing, e.left.apply_symm_apply, e.right.apply_symm_apply]

def conjugation {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] (a : V ≃ₗᵢ[𝕜] W) :
    (V →L[𝕜] V) →L[𝕜] (W →L[𝕜] W) :=
  ((ContinuousLinearMap.compL 𝕜 W V W) a.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL 𝕜 W V V).flip a.symm.toLinearIsometry.toContinuousLinearMap)

def transportOperator : E.Operator →L[𝕜] F.Operator :=
  ((conjugation e.left).comp (ContinuousLinearMap.fst 𝕜 _ _)).prod
    ((conjugation e.right).comp (ContinuousLinearMap.snd 𝕜 _ _))

@[simp] theorem transportOperator_left (T : E.Operator) (x : E.Left) :
    (e.transportOperator T).1 (e.left x) = e.left (T.1 x) := by
  change e.left (T.1 (e.left.symm (e.left x))) = e.left (T.1 x)
  rw [e.left.symm_apply_apply]

@[simp] theorem transportOperator_right (T : E.Operator) (x : E.Right) :
    (e.transportOperator T).2 (e.right x) = e.right (T.2 x) := by
  change e.right (T.2 (e.right.symm (e.right x))) = e.right (T.2 x)
  rw [e.right.symm_apply_apply]

@[simp] theorem transportOperator_symm_apply (T : E.Operator) :
    e.symm.transportOperator (e.transportOperator T) = T := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · change e.left.symm ((e.transportOperator T).1 (e.left x)) = T.1 x
    rw [e.transportOperator_left, e.left.symm_apply_apply]
  · change e.right.symm ((e.transportOperator T).2 (e.right x)) = T.2 x
    rw [e.transportOperator_right, e.right.symm_apply_apply]

theorem transportOperator_rankOne (x : E.Right) (y : E.Left) :
    e.transportOperator (E.rankOne x y) = F.rankOne (e.right x) (e.left y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro w
  · obtain ⟨z, rfl⟩ := e.left.surjective w
    rw [e.transportOperator_left, E.rankOne_left, F.rankOne_left, e.pairing, e.left_action]
  · obtain ⟨z, rfl⟩ := e.right.surjective w
    rw [e.transportOperator_right, E.rankOne_right, F.rankOne_right, e.pairing, e.right_action]

theorem transportOperator_mem_compact {T : E.Operator} (hT : T ∈ E.compactOperators) :
    e.transportOperator T ∈ F.compactOperators := by
  have h : Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
      F.compactOperators.comap e.transportOperator.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change e.transportOperator (E.rankOne x y) ∈ F.compactOperators
    rw [e.transportOperator_rankOne]
    exact F.rankOne_mem_compact _ _
  exact closure_minimal h (F.isClosed_compactOperators.preimage e.transportOperator.continuous) hT

theorem transportOperator_mem_compact_iff {T : E.Operator} :
    e.transportOperator T ∈ F.compactOperators ↔ T ∈ E.compactOperators := by
  refine ⟨fun h => ?_, e.transportOperator_mem_compact⟩
  have h' := e.symm.transportOperator_mem_compact h
  rwa [e.transportOperator_symm_apply] at h'

theorem transportOperator_isModuleOperator {T : E.Operator} (hT : E.IsModuleOperator T) :
    F.IsModuleOperator (e.transportOperator T) := by
  constructor
  · intro b x
    obtain ⟨y, rfl⟩ := e.left.surjective x
    rw [← e.left_action, e.transportOperator_left, hT.left_linear, e.left_action, e.transportOperator_left]
  · intro b x
    obtain ⟨y, rfl⟩ := e.right.surjective x
    rw [← e.right_action, e.transportOperator_right, hT.right_linear, e.right_action, e.transportOperator_right]
  · intro x y
    obtain ⟨x, rfl⟩ := e.left.surjective x
    obtain ⟨y, rfl⟩ := e.right.surjective y
    rw [e.transportOperator_left, e.transportOperator_right, e.pairing, e.pairing, hT.pairing]

private theorem norm_conjugation_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] (a : V ≃ₗᵢ[𝕜] W) (T : V →L[𝕜] V) :
    ‖conjugation a T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  change ‖a (T (a.symm x))‖ ≤ ‖T‖ * ‖x‖
  rw [a.norm_map, ← a.symm.norm_map x]
  exact T.le_opNorm _

private theorem norm_transportOperator_le (T : E.Operator) : ‖e.transportOperator T‖ ≤ ‖T‖ :=
  max_le ((norm_conjugation_le e.left T.1).trans (le_max_left _ _))
    ((norm_conjugation_le e.right T.2).trans (le_max_right _ _))

theorem norm_transportOperator (T : E.Operator) : ‖e.transportOperator T‖ = ‖T‖ :=
  le_antisymm (e.norm_transportOperator_le T) (by
    simpa only [e.transportOperator_symm_apply] using e.symm.norm_transportOperator_le (e.transportOperator T))

theorem transportOperator_compose (T S : E.Operator) :
    e.transportOperator (composeOperator T S) =
      composeOperator (e.transportOperator T) (e.transportOperator S) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro w
  · obtain ⟨x, rfl⟩ := e.left.surjective w
    simp only [composeOperator, e.transportOperator_left, mul_apply_eq_comp]
  · obtain ⟨x, rfl⟩ := e.right.surjective w
    simp only [composeOperator, e.transportOperator_right, mul_apply_eq_comp]

def transportModuleOperator (T : E.moduleOperatorAlgebra) : F.moduleOperatorAlgebra :=
  F.moduleOperator (e.transportOperator (E.operatorComponents T)) (e.transportOperator_isModuleOperator T.property)

private theorem norm_transportModuleOperator (T : E.moduleOperatorAlgebra) : ‖e.transportModuleOperator T‖ = ‖T‖ :=
  e.norm_transportOperator (E.operatorComponents T)

local instance (priority := high) moduleOperatorRing (P : BanachPair 𝕜 B) :
    Ring P.moduleOperatorAlgebra :=
  P.moduleOperatorAlgebra.toRing

local instance (priority := high) compactOperatorSemiring (P : BanachPair 𝕜 B) :
    NonUnitalNonAssocSemiring P.compactOperatorAlgebra :=
  NonUnitalSubalgebra.toNonUnitalNonAssocSemiring P.compactOperatorAlgebra

local instance (priority := high) compactOperatorAction (P : BanachPair 𝕜 B) :
    @DistribMulAction 𝕜 P.compactOperatorAlgebra _
      (compactOperatorSemiring P).toAddCommMonoid.toAddMonoid := by
  letI : AddCommGroup P.moduleOperatorAlgebra := (moduleOperatorRing P).toAddCommGroup
  letI : Module 𝕜 P.moduleOperatorAlgebra := P.pairedOperatorAlgebraModule
  exact (Submodule.module P.compactOperatorAlgebra.toSubmodule).toDistribMulAction

def transportCompact :
    @NonUnitalAlgHom 𝕜 𝕜 _ _ (MonoidHom.id 𝕜) E.compactOperatorAlgebra F.compactOperatorAlgebra
      (compactOperatorSemiring E) (compactOperatorAction E)
      (compactOperatorSemiring F) (compactOperatorAction F) where
  toFun T := ⟨e.transportModuleOperator T, TwoSidedIdeal.mem_asIdeal.mpr
    ((F.mem_compactOperatorIdeal _).mpr (e.transportOperator_mem_compact
      ((E.mem_compactOperatorIdeal _).mp (TwoSidedIdeal.mem_asIdeal.mp T.property))))⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    apply F.operatorComponents_injective
    exact map_zero e.transportOperator
  map_add' T S := by
    apply Subtype.ext
    apply Subtype.ext
    apply F.operatorComponents_injective
    exact map_add e.transportOperator (E.operatorComponents T) (E.operatorComponents S)
  map_mul' T S := by
    apply Subtype.ext
    apply Subtype.ext
    apply F.operatorComponents_injective
    exact e.transportOperator_compose (E.operatorComponents T) (E.operatorComponents S)
  map_smul' r T := by
    apply Subtype.ext
    apply Subtype.ext
    apply F.operatorComponents_injective
    exact map_smul e.transportOperator r (E.operatorComponents T)

@[simp] theorem operatorComponents_transportCompact (T : E.compactOperatorAlgebra) :
    F.operatorComponents (e.transportCompact T).val = e.transportOperator (E.operatorComponents T.val) := rfl

theorem transport_operatorComponents_transportCompact_symm (T : F.compactOperatorAlgebra) :
    e.transportOperator (E.operatorComponents (e.symm.transportCompact T).val) =
      F.operatorComponents T.val := by
  rw [e.symm.operatorComponents_transportCompact]
  let S := F.operatorComponents T.val
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · change e.left (e.left.symm (S.1 (e.left (e.left.symm x)))) = S.1 x
    simp only [e.left.apply_symm_apply]
  · change e.right (e.right.symm (S.2 (e.right (e.right.symm x)))) = S.2 x
    simp only [e.right.apply_symm_apply]

theorem transportCompact_isometry : Isometry e.transportCompact :=
  AddMonoidHomClass.isometry_of_norm e.transportCompact fun a => e.norm_transportModuleOperator a

@[simp] theorem transportCompact_symm_apply (T : E.compactOperatorAlgebra) :
    e.symm.transportCompact (e.transportCompact T) = T := by
  apply Subtype.ext
  apply Subtype.ext
  apply E.operatorComponents_injective
  exact e.transportOperator_symm_apply (E.operatorComponents T)

theorem transportCompact_surjective : Function.Surjective e.transportCompact := by
  intro T
  refine ⟨e.symm.transportCompact T, ?_⟩
  exact e.symm.transportCompact_symm_apply T

end CoordinateEquiv

end Bost.Analytic.BanachPair
