module

public import Bost.LocallyCompact.InducedModuleOperators
public import Bost.LocallyCompact.InducedEquivariantModule

@[expose] public section

noncomputable section
open ZeroAtInftyContinuousMap ContinuousLinearMap Filter Topology
open scoped ZeroAtInfty

namespace Bost.Analytic.HilbertModule


variable {𝕜 A B X : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [StarModule 𝕜 B] [CompleteSpace B] [TopologicalSpace X] [DiscreteTopology X]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] (M : HilbertModule 𝕜 B)

omit [CompleteSpace B] in
omit [StarModule 𝕜 B] in
theorem inducedFieldOperator_isAdjoint (T S : X → (M.V →L[𝕜] M.V)) {C₁ C₂ : ℝ}
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hT : ∀ x, ‖T x‖ ≤ C₁) (hS : ∀ x, ‖S x‖ ≤ C₂)
    (h : ∀ x, M.IsAdjoint (T x) (S x)) :
    M.inducedSectionHilbertModule.IsAdjoint (M.inducedFieldOperator T h₁ hT) (M.inducedFieldOperator S h₂ hS) := by
  intro v w
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [M.inducedSectionHilbertModule_inner, M.inducedSectionHilbertModule_inner,
    M.inducedFieldOperator_apply, M.inducedFieldOperator_apply]
  exact h x (v x) (w x)

def inducedConstantOperator (T : M.V →L[𝕜] M.V) : C₀(X, M.V) →L[𝕜] C₀(X, M.V) :=
  M.inducedFieldOperator (fun _ => T) (norm_nonneg T) (fun _ => le_rfl)

omit [StarModule 𝕜 B] [CompleteSpace B] in
@[simp] theorem inducedConstantOperator_apply (T : M.V →L[𝕜] M.V) (v : C₀(X, M.V)) (x : X) :
    M.inducedConstantOperator T v x = T (v x) := rfl

omit [CompleteSpace B] in
omit [StarModule 𝕜 B] in
theorem inducedConstantOperator_isAdjoint {T S : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S) :
    (M.inducedSectionHilbertModule (X := X)).IsAdjoint (M.inducedConstantOperator T) (M.inducedConstantOperator S) :=
  M.inducedFieldOperator_isAdjoint (fun _ => T) (fun _ => S) (norm_nonneg _) (norm_nonneg _)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => h)

def inducedConstantAdjointable (T : M.adjointable) : (M.inducedSectionHilbertModule (X := X)).adjointable :=
  ⟨M.inducedConstantOperator T.val, M.inducedConstantOperator (star T).val,
    M.inducedConstantOperator_isAdjoint (M.isAdjoint_star T)⟩

omit [CompleteSpace B] in
@[simp] theorem inducedConstantAdjointable_val (T : M.adjointable) :
    (M.inducedConstantAdjointable (X := X) T).val = M.inducedConstantOperator T.val := rfl

omit [CompleteSpace B] in
theorem inducedConstantAdjointable_star (T : M.adjointable) :
    @star _ (M.inducedSectionAdjointableStarRing (X := X)).toStarMul.toInvolutiveStar.toStar
      (M.inducedConstantAdjointable (X := X) T) = M.inducedConstantAdjointable (star T) := by
  apply Subtype.ext
  exact ((M.inducedSectionHilbertModule (X := X)).isAdjoint_adjointVal _).unique
    (M.inducedConstantOperator_isAdjoint (M.isAdjoint_star T))

def inducedCoefficientRepresentation (ρ : A →ₙₐ[𝕜] (M.V →L[𝕜] M.V)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖) :
    C₀(X, A) →ₙₐ[𝕜] (C₀(X, M.V) →L[𝕜] C₀(X, M.V)) := by
  let F (a : C₀(X, A)) := M.inducedFieldOperator (fun x => ρ (a x)) (norm_nonneg a)
    (fun x => (hρ _).trans (a.toBCF.norm_coe_le_norm x))
  have hF (a : C₀(X, A)) (v : C₀(X, M.V)) (x : X) : F a v x = ρ (a x) (v x) := rfl
  exact
    { toFun := F
      map_zero' := by
        apply ContinuousLinearMap.ext
        intro v
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change F 0 v x = 0
        simp [hF]
      map_add' a b := by
        apply ContinuousLinearMap.ext
        intro v
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change F (a + b) v x = F a v x + F b v x
        simp [hF]
      map_smul' r a := by
        apply ContinuousLinearMap.ext
        intro v
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change F (r • a) v x = r • F a v x
        simp [hF]
      map_mul' a b := by
        apply ContinuousLinearMap.ext
        intro v
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change F (a * b) v x = F a (F b v) x
        simp [hF] }

omit [StarModule 𝕜 B] [CompleteSpace B] in
@[simp] theorem inducedCoefficientRepresentation_apply (ρ : A →ₙₐ[𝕜] (M.V →L[𝕜] M.V))
    (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖) (a : C₀(X, A)) (v : C₀(X, M.V)) (x : X) :
    M.inducedCoefficientRepresentation ρ hρ a v x = ρ (a x) (v x) := rfl

omit [CompleteSpace B] in
omit [StarModule 𝕜 B] in
theorem inducedCoefficientRepresentation_norm_le (ρ : A →ₙₐ[𝕜] (M.V →L[𝕜] M.V))
    (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖) (a : C₀(X, A)) : ‖M.inducedCoefficientRepresentation ρ hρ a‖ ≤ ‖a‖ :=
  M.inducedFieldOperator_norm_le (fun x => ρ (a x)) (norm_nonneg a)
    (fun x => (hρ _).trans (a.toBCF.norm_coe_le_norm x))

omit [StarModule 𝕜 B] [NormedSpace 𝕜 A] [CompleteSpace B] in
theorem inducedOperator_mem_compact_of_bound (T : X → (M.V →L[𝕜] M.V))
    (hT : ∀ x, T x ∈ M.compactOperators) (a : C₀(X, A)) (C : ℝ) (hbound : ∀ x, ‖T x‖ ≤ C * ‖a x‖)
    (Q : C₀(X, M.V) →L[𝕜] C₀(X, M.V)) (hQ : ∀ v x, Q v x = T x (v x)) :
    Q ∈ (M.inducedSectionHilbertModule (X := X)).compactOperators := by
  let F : C₀(X, ↥M.compactOperators) := sectionOfNormBound (fun x => ⟨T x, hT x⟩) a C hbound
  have h : Q = M.inducedCompactFieldOperator F := by
    apply ContinuousLinearMap.ext
    intro v
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact hQ v x
  rw [h]
  exact M.inducedCompactFieldOperator_mem_compact F

theorem continuous_sectionOfNormBound {P V W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedAddCommGroup W] (T : P → X → V) (hT : ∀ x, Continuous (fun p => T p x))
    (a : C₀(X, W)) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ p x, ‖T p x‖ ≤ C * ‖a x‖) :
    Continuous fun p => sectionOfNormBound (T p) a C (hbound p) := by
  classical
  let F (p : P) := sectionOfNormBound (T p) a C (hbound p)
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 4) / (C + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by linarith)
  have hδmul : δ * (C + 1) = ε / 4 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨D, hD⟩ := exists_cutInducedRows_close a hδ
  have htail (x : X) (hx : x ∉ D) : ‖a x‖ ≤ δ := by
    have h := (a - cutInducedRows D a).toBCF.norm_coe_le_norm x
    change ‖a x - cutInducedRows D a x‖ ≤ ‖a - cutInducedRows D a‖ at h
    rw [cutInducedRows_apply, ite_eq_right hx, sub_zero] at h
    exact h.trans hD
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ D, ‖T q x - T p x‖ < ε / 2 := by
    refine (eventually_all_finset D).mpr fun x _ => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hT x).continuousAt (ε / 2) (half_pos hε)
  filter_upwards [he] with q hq
  change dist (F q) (F p) < ε
  rw [dist_eq_norm]
  have hb : ‖F q - F p‖ ≤ ε / 2 := by
    change ‖(F q - F p).toBCF‖ ≤ ε / 2
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change ‖T q x - T p x‖ ≤ ε / 2
    by_cases hx : x ∈ D
    · exact (hq x hx).le
    · calc
        _ ≤ ‖T q x‖ + ‖T p x‖ := norm_sub_le _ _
        _ ≤ C * δ + C * δ := add_le_add ((hbound q x).trans (mul_le_mul_of_nonneg_left (htail x hx) hC))
          ((hbound p x).trans (mul_le_mul_of_nonneg_left (htail x hx) hC))
        _ ≤ ε / 2 := by nlinarith [hδ.le]
  exact hb.trans_lt (half_lt_self hε)

end Bost.Analytic.HilbertModule
