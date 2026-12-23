module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open Set

namespace Bost.Analytic

variable {𝕜 J V : Type*} [RCLike 𝕜] [TopologicalSpace J] [CompactSpace J] [T2Space J]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def weightedConstant (f : C(J, 𝕜)) : V →ₗ[𝕜] C(J, V) where
  toFun v := ⟨fun t => f t • v, f.continuous.smul continuous_const⟩
  map_add' x y := ContinuousMap.ext fun t => smul_add (f t) x y
  map_smul' r x := ContinuousMap.ext fun t => smul_comm (f t) r x

omit [CompactSpace J] [T2Space J] in
@[simp] theorem weightedConstant_apply (f : C(J, 𝕜)) (v : V) (t : J) :
    weightedConstant f v t = f t • v := rfl

theorem dense_weightedConstants {K : Set V} (hK : Dense K) :
    Dense (Submodule.span 𝕜 {p : C(J, V) | ∃ (v : V) (_ : v ∈ K) (f : C(J, 𝕜)),
      weightedConstant f v = p} : Set C(J, V)) := by
  classical
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let U (v : K) : Set J := {t | ‖v.val - p t‖ < ε / 2}
  have hU (v : K) : IsOpen (U v) := isOpen_lt (continuous_const.sub p.continuous).norm continuous_const
  have hcover : (univ : Set J) ⊆ ⋃ v, U v := by
    intro t _
    obtain ⟨v, hv, hclose⟩ := Metric.mem_closure_iff.mp (hK (p t)) (ε / 2) (by positivity)
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, by simpa only [U, mem_ofPred_eq, ← dist_eq_norm, dist_comm] using hclose⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let U' (i : ↥F) := U i.val
  have hcover' : (univ : Set J) ⊆ ⋃ i, U' i := fun t ht => by
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hF ht)
    obtain ⟨hvF, hvt⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v, hvF⟩, hvt⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U' (fun i => hU i.val) (locallyFinite_of_finite U') hcover'
  let w (i : ↥F) : C(J, 𝕜) :=
    ⟨fun t => RCLike.ofReal (φ i t), RCLike.continuous_ofReal.comp (φ i).continuous⟩
  let q : C(J, V) := ∑ i, weightedConstant (w i) i.val.val
  have hw (t : J) : ∑ i : ↥F, φ i t = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ t)
  have hw' (t : J) : ∑ i : ↥F, w i t = 1 := by
    change (∑ i : ↥F, (RCLike.ofReal (φ i t) : 𝕜)) = 1
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  have hq (t : J) : q t - p t = ∑ i, w i t • (i.val.val - p t) := by
    simp only [q, ContinuousMap.sum_apply, weightedConstant_apply, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw', one_smul]
  refine ⟨q, Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i.val.val, i.val.property, w i, rfl⟩), ?_⟩
  have hnorm : ‖q - p‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
    change ‖q t - p t‖ ≤ _
    rw [hq]
    calc
      _ ≤ ∑ i, ‖w i t • (i.val.val - p t)‖ := norm_sum_le _ _
      _ ≤ ∑ i : ↥F, φ i t * (ε / 2) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : φ i t = 0
        · simp [w, hi]
        · have hit : t ∈ U i.val := hφ i (subset_closure hi)
          rw [norm_smul]
          change ‖(RCLike.ofReal (φ i t) : 𝕜)‖ * ‖i.val.val - p t‖ ≤ _
          rw [RCLike.norm_ofReal, abs_of_nonneg (φ.nonneg _ _)]
          exact mul_le_mul_of_nonneg_left hit.le (φ.nonneg _ _)
      _ = _ := by rw [← Finset.sum_mul, hw, one_mul]
  rw [dist_comm, dist_eq_norm]
  exact hnorm.trans_lt (by linarith)

end Bost.Analytic
