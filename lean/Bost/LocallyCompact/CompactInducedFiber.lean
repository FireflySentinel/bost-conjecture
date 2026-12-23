module

public import Bost.LocallyCompact.CompactInducedCoefficients

@[expose] public section

noncomputable section
open Set Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]

def compactInducedFiberEval : CompactInducedCoefficients β →⋆ₙₐ[𝕜] A where
  toFun f := f.val 1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [IsTopologicalGroup G] in
@[simp] theorem compactInducedFiberEval_apply (f : CompactInducedCoefficients β) :
    compactInducedFiberEval β f = f.val 1 := rfl

omit [IsTopologicalGroup G] in
theorem norm_compactInducedFiberEval_le (f : CompactInducedCoefficients β) : ‖compactInducedFiberEval β f‖ ≤ ‖f‖ :=
  f.val.toBCF.norm_coe_le_norm 1

omit [IsTopologicalGroup G] in
theorem continuous_compactInducedFiberEval : Continuous (compactInducedFiberEval β) :=
  ((BoundedContinuousFunction.evalCLM 𝕜 (1 : G)).continuous.comp isometry_toBCF.continuous).comp
    continuous_subtype_val

theorem compactInducedFiberEval_equivariant (k : K) (f : CompactInducedCoefficients β) :
    compactInducedFiberEval β (compactInducedCoefficientAction β (k : G) f) = β k (compactInducedFiberEval β f) := by
  change f.val ((k : G)⁻¹ * 1) = β k (f.val 1)
  simpa only [one_mul, mul_one, Subgroup.coe_inv, inv_inv] using f.property 1 k⁻¹

variable [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)]

theorem exists_compactInducedFiberCutoff_close (hK : IsCompact (K : Set G)) (f : CompactInducedCoefficients β)
    (hf : compactInducedFiberEval β f = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C₀(G ⧸ K, ℝ), HasCompactSupport φ ∧ φ (QuotientGroup.mk (1 : G)) = 0 ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ ‖f - compactInducedBaseScalar β φ f‖ ≤ ε := by
  let n := compactInducedNormSection β hK f
  let o : G ⧸ K := QuotientGroup.mk 1
  have hn : n o = 0 := by
    change ‖f.val 1‖ = 0
    change f.val 1 = 0 at hf
    rw [hf, norm_zero]
  obtain ⟨D, hD, htail⟩ := hasBasis_cocompact.mem_iff.mp (Metric.tendsto_nhds.mp (zero_at_infty n) ε hε)
  let E := D ∩ (n : G ⧸ K → ℝ) ⁻¹' Ici ε
  have hE : IsCompact E := hD.inter_right (isClosed_Ici.preimage n.continuous)
  have hdis : Disjoint E {o} := disjoint_singleton_right.mpr fun h => by
    have h' : ε ≤ n o := h.2
    exact (hε.not_ge (hn ▸ h'))
  obtain ⟨v, hv, hvo, hvc, hvr⟩ := exists_continuous_one_zero_of_isCompact hE isClosed_singleton hdis
  let φ : C₀(G ⧸ K, ℝ) := ⟨v, hvc.is_zero_at_infty⟩
  refine ⟨φ, hvc, hvo rfl, hvr, ?_⟩
  change ‖(f - compactInducedBaseScalar β φ f).val.toBCF‖ ≤ ε
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro x
  let y : G ⧸ K := QuotientGroup.mk x
  change ‖f.val x - v y • f.val x‖ ≤ ε
  by_cases hy : y ∈ E
  · rw [show v y = 1 from hv hy, one_smul, sub_self, norm_zero]
    exact hε.le
  · have hf' : ‖f.val x‖ ≤ ε := by
      by_cases hyD : y ∈ D
      · exact (lt_of_not_ge (fun h => hy ⟨hyD, h⟩)).le
      · have hd := htail hyD
        change dist ‖f.val x‖ 0 < ε at hd
        exact (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hd.le)
    calc
      _ = ‖(1 - v y) • f.val x‖ := by rw [sub_smul, one_smul]
      _ = (1 - v y) * ‖f.val x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hvr y).2)]
      _ ≤ ‖f.val x‖ := mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hvr y).1)
      _ ≤ ε := hf'

theorem closure_compactInducedBaseScalar_vanishingAt (hK : IsCompact (K : Set G)) :
    closure {g : CompactInducedCoefficients β | ∃ φ : C₀(G ⧸ K, ℝ), φ (QuotientGroup.mk (1 : G)) = 0 ∧
      ∃ f : CompactInducedCoefficients β, g = compactInducedBaseScalar β φ f} =
      {f : CompactInducedCoefficients β | compactInducedFiberEval β f = 0} := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_eq (continuous_compactInducedFiberEval β) continuous_const)
    rintro _ ⟨φ, hφ, f, rfl⟩
    change φ (QuotientGroup.mk (1 : G)) • f.val 1 = 0
    rw [hφ, zero_smul]
  · intro f hf
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨φ, _, hφ, _, h⟩ := exists_compactInducedFiberCutoff_close β hK f hf (half_pos hε)
    refine ⟨compactInducedBaseScalar β φ f, ⟨φ, hφ, f, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact h.trans_lt (half_lt_self hε)

end Bost.Analytic
