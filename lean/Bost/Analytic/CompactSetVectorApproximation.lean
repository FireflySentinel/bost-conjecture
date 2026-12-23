module

public import Bost.Analytic.C0BaseFiber
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open Set
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {X V : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def elementaryCoefficientSections : Set C₀(X, V) :=
  {F | ∃ (φ : C(X, ℝ)) (hφ : HasCompactSupport φ) (v : V),
    F = compactScalarAction φ hφ (ContinuousMap.const X v)}

theorem exists_c0_approxExtension_mem_span {S : Set X} (hS : IsCompact S) (f : C(S, V)) {M ε : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) (hε : 0 < ε) :
    ∃ F : C₀(X, V), F ∈ Submodule.span ℝ elementaryCoefficientSections ∧
      ‖F‖ ≤ M ∧ ∀ x : S, ‖F x - f x‖ ≤ ε := by
  classical
  let O (x : S) : Set S := {y | ‖f y - f x‖ < ε}
  have hO (x : S) : IsOpen (O x) := isOpen_lt ((f.continuous.sub continuous_const).norm) continuous_const
  choose U hU hEq using fun x : S => isOpen_induced_iff.mp (hO x)
  have hcover : (univ : Set S) ⊆ ⋃ x, O x := fun x _ => mem_iUnion.mpr ⟨x, by simp [O, hε]⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨D, hD⟩ := isCompact_univ.elim_finite_subcover O hO hcover
  let J := {x : S // x ∈ D}
  let W (i : J) := U i.val
  have hW : S ⊆ ⋃ j, W j := by
    intro x hx
    let t : S := ⟨x, hx⟩
    obtain ⟨i, hi, ht⟩ := mem_iUnion₂.mp (hD (mem_univ t))
    refine mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
    change t ∈ Subtype.val ⁻¹' (U i)
    rwa [hEq i]
  obtain ⟨p, hp, hpc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hS W
    (fun i => hU i.val) (locallyFinite_of_finite _) hW
  let F : C₀(X, V) := ∑ i : J, compactScalarAction (p i) (hpc i) (ContinuousMap.const X (f i.val))
  have hF (x : X) : F x = ∑ i : J, p i x • f i.val := by
    let ev : C₀(X, V) →+ V := ⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩
    change ev (∑ i : J, compactScalarAction (p i) (hpc i) (ContinuousMap.const X (f i.val))) = _
    rw [map_sum]
    rfl
  have hsum (x : X) : ∑ i : J, p i x ≤ 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_le_one x
  refine ⟨F, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨p i, hpc i, f i.val, rfl⟩
  · apply (BoundedContinuousFunction.norm_le hM).mpr
    intro x
    change ‖F x‖ ≤ M
    rw [hF]
    calc
      _ ≤ ∑ i : J, ‖p i x • f i.val‖ := norm_sum_le _ _
      _ ≤ ∑ i : J, p i x * M := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i x)]
        exact mul_le_mul_of_nonneg_left (hbound _) (p.nonneg i x)
      _ = (∑ i : J, p i x) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ M := mul_le_of_le_one_left hM (hsum x)
  · intro x
    have h1 : ∑ i : J, p i (x : X) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one x.property
    have he : F x - f x = ∑ i : J, p i (x : X) • (f i.val - f x) := by
      rw [hF]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
    have hgap (i : J) (hi : p i (x : X) ≠ 0) : ‖f i.val - f x‖ ≤ ε := by
      have hxW : (x : X) ∈ W i := hp i (subset_closure hi)
      change x ∈ Subtype.val ⁻¹' (U i.val) at hxW
      rw [hEq i.val] at hxW
      change ‖f x - f i.val‖ < ε at hxW
      simpa only [norm_sub_rev] using hxW.le
    rw [he]
    calc
      _ ≤ ∑ i : J, ‖p i (x : X) • (f i.val - f x)‖ := norm_sum_le _ _
      _ ≤ ∑ i : J, p i (x : X) * ε := Finset.sum_le_sum fun i _ => by
        by_cases hi : p i (x : X) = 0
        · simp only [hi, zero_smul, norm_zero, zero_mul, le_refl]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i x)]
          exact mul_le_mul_of_nonneg_left (hgap i hi) (p.nonneg i x)
      _ = ε := by rw [← Finset.sum_mul, h1, one_mul]

theorem exists_c0_approxExtension {S : Set X} (hS : IsCompact S) (f : C(S, V)) {M ε : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) (hε : 0 < ε) :
    ∃ F : C₀(X, V), ‖F‖ ≤ M ∧ ∀ x : S, ‖F x - f x‖ ≤ ε := by
  obtain ⟨F, _, hF, hclose⟩ := exists_c0_approxExtension_mem_span hS f hM hbound hε
  exact ⟨F, hF, hclose⟩

end Bost.Analytic
