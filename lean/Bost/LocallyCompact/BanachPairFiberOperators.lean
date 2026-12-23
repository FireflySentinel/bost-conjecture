module

public import Bost.LocallyCompact.HaarBanachPairMorphism
public import Bost.LocallyCompact.BanachPairFredholm

@[expose] public section

noncomputable section
open ContinuousLinearMap MulOpposite

namespace Bost.Analytic.BanachPair.MapOver


variable {𝕜 B C : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [NonUnitalNormedRing C] [NormedSpace 𝕜 C]
    {f : B →ₙₐ[𝕜] C} {E : BanachPair 𝕜 B} {F : BanachPair 𝕜 C} (h : MapOver f E F)
    (l : F.Left →L[𝕜] E.Left) (r : F.Right →L[𝕜] E.Right)

def compress {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (e : V →L[𝕜] W) (s : W →L[𝕜] V) :
    (V →L[𝕜] V) →L[𝕜] (W →L[𝕜] W) :=
  ((ContinuousLinearMap.compL 𝕜 W V W) e).comp ((ContinuousLinearMap.compL 𝕜 W V V).flip s)

def fiberOperator : E.Operator →L[𝕜] F.Operator :=
  (compress h.left l).prodMap (compress h.right r)

@[simp] theorem fiberOperator_left (T : E.Operator) (x : F.Left) :
    (h.fiberOperator l r T).1 x = h.left (T.1 (l x)) := rfl

@[simp] theorem fiberOperator_right (T : E.Operator) (x : F.Right) :
    (h.fiberOperator l r T).2 x = h.right (T.2 (r x)) := rfl

private theorem norm_compress_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (e : V →L[𝕜] W) (s : W →L[𝕜] V)
    (he : ∀ x, ‖e x‖ ≤ ‖x‖) (hs : ∀ x, ‖s x‖ ≤ ‖x‖) (T : V →L[𝕜] V) :
    ‖compress e s T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  exact (he _).trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs x) (norm_nonneg T)))

theorem norm_fiberOperator_le
    (hle : ∀ x, ‖h.left x‖ ≤ ‖x‖) (hre : ∀ x, ‖h.right x‖ ≤ ‖x‖)
    (hl : ∀ x, ‖l x‖ ≤ ‖x‖) (hr : ∀ x, ‖r x‖ ≤ ‖x‖) : ‖h.fiberOperator l r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  rw [one_mul]
  exact max_le ((norm_compress_le h.left l hle hl T.1).trans (le_max_left _ _))
    ((norm_compress_le h.right r hre hr T.2).trans (le_max_right _ _))

variable (hl : Function.RightInverse l h.left) (hr : Function.RightInverse r h.right)

include hl hr in
theorem fiberOperator_rankOne (x : E.Right) (y : E.Left) :
    h.fiberOperator l r (E.rankOne x y) = F.rankOne (h.right x) (h.left y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · rw [h.fiberOperator_left, h.rankOne_left, hl]
  · rw [h.fiberOperator_right, h.rankOne_right, hr]

include hl hr in
theorem fiberOperator_mem_compact {T : E.Operator} (hT : T ∈ E.compactOperators) :
    h.fiberOperator l r T ∈ F.compactOperators := by
  have hSpan : Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
      F.compactOperators.comap (h.fiberOperator l r).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change h.fiberOperator l r (E.rankOne x y) ∈ F.compactOperators
    rw [h.fiberOperator_rankOne l r hl hr]
    exact F.rankOne_mem_compact _ _
  exact closure_minimal hSpan (F.isClosed_compactOperators.preimage (h.fiberOperator l r).continuous) hT

include hl in
theorem fiberOperator_intertwines_left {T : E.Operator} (hT : T ∈ E.compactOperators) (x : E.Left) :
    (h.fiberOperator l r T).1 (h.left x) = h.left (T.1 x) := by
  let p : E.Operator →L[𝕜] F.Left := ((ContinuousLinearMap.apply 𝕜 F.Left (h.left x)).comp
    (ContinuousLinearMap.fst 𝕜 _ _)).comp (h.fiberOperator l r)
  let q : E.Operator →L[𝕜] F.Left :=
    (h.left.comp (ContinuousLinearMap.apply 𝕜 E.Left x)).comp (ContinuousLinearMap.fst 𝕜 _ _)
  suffices hEq : p T = q T by exact hEq
  have hSpan : Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
      (p - q).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z, y⟩, rfl⟩
    change p (E.rankOne z y) - q (E.rankOne z y) = 0
    rw [sub_eq_zero]
    change h.left ((E.rankOne z y).1 (l (h.left x))) = h.left ((E.rankOne z y).1 x)
    rw [h.rankOne_left, hl, h.rankOne_left]
  have hZero : T ∈ (p - q).ker := closure_minimal hSpan (p - q).isClosed_ker hT
  exact sub_eq_zero.mp (show p T - q T = 0 from hZero)

include hr in
theorem fiberOperator_intertwines_right {T : E.Operator} (hT : T ∈ E.compactOperators) (x : E.Right) :
    (h.fiberOperator l r T).2 (h.right x) = h.right (T.2 x) := by
  let p : E.Operator →L[𝕜] F.Right := ((ContinuousLinearMap.apply 𝕜 F.Right (h.right x)).comp
    (ContinuousLinearMap.snd 𝕜 _ _)).comp (h.fiberOperator l r)
  let q : E.Operator →L[𝕜] F.Right :=
    (h.right.comp (ContinuousLinearMap.apply 𝕜 E.Right x)).comp (ContinuousLinearMap.snd 𝕜 _ _)
  suffices hEq : p T = q T by exact hEq
  have hSpan : Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
      (p - q).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z, y⟩, rfl⟩
    change p (E.rankOne z y) - q (E.rankOne z y) = 0
    rw [sub_eq_zero]
    change h.right ((E.rankOne z y).2 (r (h.right x))) = h.right ((E.rankOne z y).2 x)
    rw [h.rankOne_right, hr, h.rankOne_right]
  have hZero : T ∈ (p - q).ker := closure_minimal hSpan (p - q).isClosed_ker hT
  exact sub_eq_zero.mp (show p T - q T = 0 from hZero)

include hl hr in
theorem fiberOperator_compose {T S : E.Operator}
    (hT : T ∈ E.compactOperators) (hS : S ∈ E.compactOperators) :
    h.fiberOperator l r (composeOperator T S) =
      composeOperator (h.fiberOperator l r T) (h.fiberOperator l r S) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · change h.left (S.1 (T.1 (l x))) =
      (h.fiberOperator l r S).1 (h.left (T.1 (l x)))
    exact (h.fiberOperator_intertwines_left l r hl hS _).symm
  · change h.right (T.2 (S.2 (r x))) =
      (h.fiberOperator l r T).2 (h.right (S.2 (r x)))
    exact (h.fiberOperator_intertwines_right l r hr hT _).symm

theorem compact_components (T : E.compactOperatorAlgebra) :
    E.operatorComponents T.val ∈ E.compactOperators :=
  (E.mem_compactOperatorIdeal _).mp (TwoSidedIdeal.mem_asIdeal.mp T.property)

theorem compact_components_injective :
    Function.Injective (fun T : F.compactOperatorAlgebra => F.operatorComponents T.val) :=
  fun _ _ h => Subtype.ext (Subtype.ext (F.operatorComponents_injective h))

include hl hr in
def fiberCompactValue (T : E.compactOperatorAlgebra) : F.compactOperatorAlgebra :=
  let hT := h.fiberOperator_mem_compact l r hl hr (compact_components T)
  ⟨F.moduleOperator (h.fiberOperator l r (E.operatorComponents T.val)) (F.compact_isModuleOperator hT),
    TwoSidedIdeal.mem_asIdeal.mpr ((F.mem_compactOperatorIdeal _).mpr hT)⟩

private theorem fiberCompactValue_components (T : E.compactOperatorAlgebra) :
    F.operatorComponents (h.fiberCompactValue l r hl hr T).val =
      h.fiberOperator l r (E.operatorComponents T.val) := rfl

include hl hr in
def fiberCompact : E.compactOperatorAlgebra →ₙₐ[𝕜] F.compactOperatorAlgebra where
  toFun := h.fiberCompactValue l r hl hr
  map_zero' := compact_components_injective (map_zero (h.fiberOperator l r))
  map_add' T S := compact_components_injective
    (map_add (h.fiberOperator l r) (E.operatorComponents T.val) (E.operatorComponents S.val))
  map_smul' a T := compact_components_injective
    (map_smul (h.fiberOperator l r) a (E.operatorComponents T.val))
  map_mul' T S := by
    apply compact_components_injective
    change h.fiberOperator l r (composeOperator (E.operatorComponents T.val) (E.operatorComponents S.val)) =
      composeOperator (h.fiberOperator l r (E.operatorComponents T.val))
        (h.fiberOperator l r (E.operatorComponents S.val))
    exact h.fiberOperator_compose l r hl hr (T := E.operatorComponents T.val) (S := E.operatorComponents S.val)
      (compact_components T) (compact_components S)

@[simp] theorem operatorComponents_fiberCompact (T : E.compactOperatorAlgebra) :
    F.operatorComponents (h.fiberCompact l r hl hr T).val =
      h.fiberOperator l r (E.operatorComponents T.val) := h.fiberCompactValue_components l r hl hr T

theorem continuous_fiberCompact : Continuous (h.fiberCompact l r hl hr) := by
  have hc : Continuous (fun T : E.compactOperatorAlgebra => h.fiberOperator l r (E.operatorComponents T.val)) :=
    (h.fiberOperator l r).continuous.comp (E.continuous_operatorComponents.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hp : Continuous (fun T : E.compactOperatorAlgebra =>
      (op (h.fiberOperator l r (E.operatorComponents T.val)).1,
        (h.fiberOperator l r (E.operatorComponents T.val)).2)) :=
    (continuous_op.comp hc.fst).prodMk hc.snd
  exact (hp.subtype_mk _).subtype_mk _

end Bost.Analytic.BanachPair.MapOver
