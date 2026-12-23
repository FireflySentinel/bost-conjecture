module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap Set
open scoped Topology

namespace Bost.Analytic.HilbertModule

variable {𝕜 B X : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [StarRing B] [CStarRing B] [StarModule 𝕜 B] [TopologicalSpace X] (M : HilbertModule 𝕜 B)

local notation "L" => M.V →L[𝕜] M.V

theorem continuous_rankOne_right (x : M.V) : Continuous fun y => M.rankOne x y := by
  change Continuous fun y => (M.right.flip x).comp (M.innerCLM y)
  exact ((ContinuousLinearMap.compL 𝕜 M.V B M.V) (M.right.flip x)).continuous.comp
    (M.pairingCLM.continuous)

omit [StarModule 𝕜 B] in
theorem continuous_compact_image (U : X → L →L[𝕜] L) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ t, ‖U t‖ ≤ C) (hrank : ∀ x y, Continuous fun t => U t (M.rankOne x y))
    {k : L} (hk : k ∈ M.compactOperators) : Continuous fun t => U t k := by
  let S : Submodule 𝕜 L :=
    { carrier := { k | Continuous fun t => U t k }
      zero_mem' := by
        change Continuous fun t => U t 0
        simp only [map_zero]
        exact continuous_const
      add_mem' := fun {k l} h₁ h₂ => by
        change Continuous (fun t => U t k) at h₁
        change Continuous (fun t => U t l) at h₂
        change Continuous fun t => U t (k + l)
        simp only [map_add]
        exact h₁.add h₂
      smul_mem' := fun s l hl => by
        change Continuous (fun t => U t l) at hl
        change Continuous fun t => U t (s • l)
        simp only [map_smul]
        exact hl.const_smul s }
  have hspan : Submodule.span 𝕜 (range fun p : M.V × M.V => M.rankOne p.1 p.2) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact hrank x y
  have hk' : k ∈ closure (S : Set L) := closure_mono hspan hk
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hδ : 0 < ε / (4 * (C + 1)) := div_pos hε (by positivity)
  obtain ⟨l, hl, hlk⟩ := Metric.mem_closure_iff.mp hk' _ hδ
  have hclose (t : X) : dist (U t k) (U t l) ≤ ε / 4 := by
    rw [dist_eq_norm, ← map_sub]
    have hlk' : ‖k-l‖ ≤ ε / (4 * (C+1)) := by
      simpa only [dist_comm l k, dist_eq_norm] using hlk.le
    have hu : ‖U t‖ ≤ C + 1 := (hU t).trans (by linarith)
    calc
      _ ≤ ‖U t‖ * ‖k-l‖ := (U t).le_opNorm _
      _ ≤ (ε / (4 * (C+1))) * (C+1) := by
        rw [mul_comm ‖U t‖]
        exact mul_le_mul hlk' hu (by positivity) (by positivity)
      _ = ε / 4 := by field_simp
  have hlc : Continuous fun t => U t l := hl
  filter_upwards [Metric.continuousAt_iff'.mp (hlc.continuousAt (x := t₀)) (ε / 2) (half_pos hε)] with t ht
  have h₁ := dist_triangle (U t k) (U t l) (U t₀ k)
  have h₂ := dist_triangle (U t l) (U t₀ l) (U t₀ k)
  have h₃ := hclose t
  have h₄ : dist (U t₀ l) (U t₀ k) ≤ ε / 4 := (dist_comm (U t₀ l) (U t₀ k)).trans_le (hclose t₀)
  linarith

theorem continuous_compact_mul_right (U : X → M.adjointable) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ t, ‖U t‖ ≤ C) (hstar : ∀ y, Continuous fun t => (star (U t)).val y)
    {k : L} (hk : k ∈ M.compactOperators) : Continuous fun t => k * (U t).val := by
  refine M.continuous_compact_image (fun t => (ContinuousLinearMap.mul 𝕜 L).flip (U t).val) hC
    (fun t => (opNorm_le_bound _ (norm_nonneg (U t)) fun S => ?_).trans (hU t)) (fun x y => ?_) hk
  · change ‖S * (U t).val‖ ≤ ‖(U t).val‖ * ‖S‖
    exact (norm_mul_le _ _).trans_eq (mul_comm _ _)
  · change Continuous fun t => M.rankOne x y * (U t).val
    simp only [M.rankOne_mul_adjointable]
    exact (M.continuous_rankOne_right x).comp (hstar y)

omit [StarModule 𝕜 B] in
theorem continuous_rankOne_left (y : M.V) : Continuous fun x => M.rankOne x y := by
  change Continuous fun x => (M.right.flip x).comp (M.innerCLM y)
  exact (((ContinuousLinearMap.compL 𝕜 M.V B M.V).flip (M.innerCLM y)).continuous).comp
    M.right.flip.continuous

theorem continuous_compact_mul_left (U : X → M.adjointable) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ t, ‖U t‖ ≤ C) (hstrong : ∀ x, Continuous fun t => (U t).val x)
    {k : L} (hk : k ∈ M.compactOperators) : Continuous fun t => (U t).val * k := by
  refine M.continuous_compact_image (fun t => ContinuousLinearMap.mul 𝕜 L (U t).val) hC
    (fun t => (opNorm_le_bound _ (norm_nonneg (U t)) fun S => norm_mul_le (U t).val S).trans (hU t))
    (fun x y => ?_) hk
  change Continuous fun t => (U t).val * M.rankOne x y
  simp only [M.adjointable_mul_rankOne]
  exact (M.continuous_rankOne_left y).comp (hstrong x)

end Bost.Analytic.HilbertModule
