module

public import Bost.Lafforgue.Banach.Cycle
public import Bost.Lafforgue.Homotopy.Ops

@[expose] public section

noncomputable section

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (E : BanachPair ℂ ℂ)
  (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)

def scalarPairAction (U : WeightedAction (𝕜 := ℂ) L E.Left)
    (V : WeightedAction (𝕜 := ℂ) L E.Right) (h : ∀ g x y, E.pairing (U.action g x) (V.action g y) = E.pairing x y) :
    WeightedBanachPairAction L E (IsometricAction.trivial : IsometricAction ℂ G ℂ).toMonoidHom where
  leftAction := U
  rightAction := V
  left_compatible g a x := by rw [hL,hL]; exact map_smul _ _ _
  right_compatible g a x := by rw [hR,hR]; exact map_smul _ _ _
  pairing_compatible := h

def scalarRepresentation (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    ℂ →ₙₐ[ℂ] X →L[ℂ] X where
  toFun := ContinuousLinearMap.lsmul ℂ ℂ
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := ContinuousLinearMap.ext fun x => mul_smul a b x

theorem scalarRepresentation_bound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (a : ℂ) :
    ‖scalarRepresentation X a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => (norm_smul a x).le)

def scalarCovariance (U : WeightedAction (𝕜 := ℂ) L E.Left)
    (V : WeightedAction (𝕜 := ℂ) L E.Right) (h : ∀ g x y, E.pairing (U.action g x) (V.action g y) = E.pairing x y) :
    WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ)
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) L E where
  group := scalarPairAction E hL hR U V h
  right :=
    { action := V
      representation := scalarRepresentation E.Right
      representation_bound := scalarRepresentation_bound E.Right
      covariant g a x := map_smul _ _ _ }
  right_group := rfl
  left := ContinuousLinearMap.lsmul ℂ ℂ
  left_bound := scalarRepresentation_bound E.Left
  left_mul a b x := by
    change (a*b) • x = b • a • x
    rw [mul_comm,mul_smul]
  left_covariance g a x := map_smul _ _ _
  module_operator a :=
    { left_linear b x := by
        change a • E.left b x = E.left b (a • x)
        rw [map_smul]
      right_linear b x := by
        change a • E.right b x = E.right b (a • x)
        rw [map_smul]
      pairing x y := by
        change E.pairing (a • x) y = E.pairing x (a • y)
        rw [map_smul, _root_.smul_apply, map_smul] }

include hL in
theorem scalar_dense_left : Dense (leftSpan E Set.univ : Set E.Left) := by
  intro x
  apply subset_closure
  exact Submodule.subset_span ⟨1,Set.mem_univ _,x,by rw [hL,one_smul]⟩

include hR in
theorem scalar_dense_right : Dense (rightSpan E Set.univ : Set E.Right) := by
  intro x
  apply subset_closure
  exact Submodule.subset_span ⟨1,Set.mem_univ _,x,by rw [hR,one_smul]⟩

end Bost.Lafforgue

namespace Bost.Lafforgue

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  (E : BanachPair ℂ ℂ)
  (hL : ∀ a x, E.left a x = a • x) (hR : ∀ a x, E.right a x = a • x)
  (U : WeightedAction (𝕜 := ℂ) L E.Left)
  (V : WeightedAction (𝕜 := ℂ) L E.Right)
  (h : ∀ g x y, E.pairing (U.action g x) (V.action g y) = E.pairing x y)

local notation "P" => scalarCovariance E hL hR U V h

theorem scalarSourceOperator (a : ℂ) : (P).sourceOperator a = a • operatorId E := rfl

theorem scalarDefects (T : E.Operator)
    (hK : ∀ g, (P).group.translate g T-T ∈ E.compactOperators)
    (hC : Continuous fun g => (P).group.translate g T-T) : (P).HasCompactDefects T := by
  constructor
  · intro a
    rw [scalarSourceOperator E hL hR U V h,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right,sub_self]
    exact E.compactOperators.zero_mem
  · intro g a
    rw [scalarSourceOperator E hL hR U V h,compose_smul_right,compose_id_right]
    exact E.compactOperators.smul_mem a (hK g)
  · intro a
    refine (hC.const_smul a).congr fun g => ?_
    rw [scalarSourceOperator E hL hR U V h,compose_smul_right,compose_id_right]
    rfl

end Bost.Lafforgue

namespace Bost.Lafforgue

open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {L : ContinuousLength G} (β : IsometricAction ℂ G B) (E : BanachPair ℂ B)
  (U : WeightedBanachPairAction L E β.toMonoidHom)

def scalarSourceCovariance : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ) β L E where
  group := U
  right :=
    { action := U.rightAction
      representation := scalarRepresentation E.Right
      representation_bound := scalarRepresentation_bound E.Right
      covariant g a x := map_smul _ _ _ }
  right_group := rfl
  left := ContinuousLinearMap.lsmul ℂ ℂ
  left_bound := scalarRepresentation_bound E.Left
  left_mul a b x := by
    change (a*b) • x = b • a • x
    rw [mul_comm,mul_smul]
  left_covariance g a x := map_smul _ _ _
  module_operator a :=
    { left_linear b x := by
        change a • E.left b x = E.left b (a • x)
        rw [map_smul]
      right_linear b x := by
        change a • E.right b x = E.right b (a • x)
        rw [map_smul]
      pairing x y := by
        change E.pairing (a • x) y = E.pairing x (a • y)
        rw [map_smul,smul_apply,map_smul] }

theorem scalarSourceCov_source (a : ℂ) : (scalarSourceCovariance β E U).sourceOperator a = a • operatorId E := rfl

theorem scalarSourceCov_defects (T : E.Operator)
    (hK : ∀ g, U.translate g T-T ∈ E.compactOperators)
    (hC : Continuous fun g => U.translate g T-T) : (scalarSourceCovariance β E U).HasCompactDefects T := by
  constructor
  · intro a
    rw [scalarSourceCov_source,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right,sub_self]
    exact E.compactOperators.zero_mem
  · intro g a
    rw [scalarSourceCov_source,compose_smul_right,compose_id_right]
    exact E.compactOperators.smul_mem a (hK g)
  · intro a
    refine (hC.const_smul a).congr fun g => ?_
    rw [scalarSourceCov_source,compose_smul_right,compose_id_right]
    rfl

end Bost.Lafforgue
