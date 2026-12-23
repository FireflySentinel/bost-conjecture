module

public import Bost.LocallyCompact.HaarBanachOperator
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

@[expose] public section

noncomputable section
open ContinuousLinearMap MulOpposite

namespace Bost.Analytic.BanachPair

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    (E : BanachPair 𝕜 B)

abbrev OperatorProduct := (E.Left →L[𝕜] E.Left)ᵐᵒᵖ × (E.Right →L[𝕜] E.Right)

def operatorComponents (T : E.OperatorProduct) : E.Operator := (unop T.1, T.2)

theorem operatorComponents_injective : Function.Injective E.operatorComponents := by
  intro T S h
  apply Prod.ext
  · exact unop_injective (congrArg (fun P : E.Operator => P.1) h)
  · exact congrArg (fun P : E.Operator => P.2) h

theorem continuous_operatorComponents : Continuous E.operatorComponents :=
  (continuous_unop.comp continuous_fst).prodMk continuous_snd

def moduleOperatorAlgebra : Subalgebra 𝕜 E.OperatorProduct where
  carrier := {T | E.IsModuleOperator (E.operatorComponents T)}
  mul_mem' hT hS := compose_isModuleOperator hT hS
  add_mem' {T S} hT hS := by
    change E.IsModuleOperator (E.operatorComponents T) at hT
    change E.IsModuleOperator (E.operatorComponents S) at hS
    change E.IsModuleOperator (E.operatorComponents T + E.operatorComponents S)
    constructor <;> intro x y
    · simp only [Prod.fst_add, _root_.add_apply, map_add, hT.left_linear, hS.left_linear]
    · simp only [Prod.snd_add, _root_.add_apply, map_add, hT.right_linear, hS.right_linear]
    · simp only [Prod.fst_add, Prod.snd_add, _root_.add_apply, map_add, hT.pairing, hS.pairing]
  algebraMap_mem' r := by
    constructor <;> intro x y
    · change r • E.left x y = E.left x (r • y)
      rw [map_smul]
    · change r • E.right x y = E.right x (r • y)
      rw [map_smul]
    · change E.pairing (r • x) y = E.pairing x (r • y)
      rw [map_smul, _root_.smul_apply, map_smul]
  zero_mem' := by
    constructor <;> intro x y
    · change (0 : E.Left →L[𝕜] E.Left) (E.left x y) = E.left x ((0 : E.Left →L[𝕜] E.Left) y)
      simp
    · change (0 : E.Right →L[𝕜] E.Right) (E.right x y) = E.right x ((0 : E.Right →L[𝕜] E.Right) y)
      simp
    · change E.pairing ((0 : E.Left →L[𝕜] E.Left) x) y = E.pairing x ((0 : E.Right →L[𝕜] E.Right) y)
      simp
  one_mem' := by
    constructor <;> intros <;> rfl

theorem isClosed_moduleOperatorAlgebra : IsClosed (E.moduleOperatorAlgebra : Set E.OperatorProduct) :=
  E.isClosed_isModuleOperator.preimage E.continuous_operatorComponents

def moduleOperator (T : E.Operator) (hT : E.IsModuleOperator T) : E.moduleOperatorAlgebra :=
  ⟨(op T.1, T.2), hT⟩

@[simp] theorem operatorComponents_moduleOperator (T : E.Operator) (hT : E.IsModuleOperator T) :
    E.operatorComponents (E.moduleOperator T hT) = T := rfl

def compactOperatorIdeal : TwoSidedIdeal E.moduleOperatorAlgebra :=
  TwoSidedIdeal.mk' {T | E.operatorComponents T ∈ E.compactOperators}
    E.compactOperators.zero_mem (fun hT hS => E.compactOperators.add_mem hT hS)
    (fun hT => E.compactOperators.neg_mem hT)
    (fun {T _} hS => compose_compact_left T.property hS)
    (fun {_ S} hT => compose_compact_right S.property hT)

@[simp] theorem mem_compactOperatorIdeal (T : E.moduleOperatorAlgebra) :
    T ∈ E.compactOperatorIdeal ↔ E.operatorComponents T ∈ E.compactOperators :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T

theorem isClosed_compactOperatorIdeal : IsClosed (E.compactOperatorIdeal : Set E.moduleOperatorAlgebra) := by
  have h : (E.compactOperatorIdeal : Set E.moduleOperatorAlgebra) =
      (E.operatorComponents ∘ Subtype.val) ⁻¹' (E.compactOperators : Set E.Operator) :=
    Set.ext (E.mem_compactOperatorIdeal)
  rw [h]
  exact E.isClosed_compactOperators.preimage (E.continuous_operatorComponents.comp continuous_subtype_val)

end Bost.Analytic.BanachPair
