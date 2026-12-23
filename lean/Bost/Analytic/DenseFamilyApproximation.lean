module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open Set

namespace Bost.Analytic

variable {𝕜 X E V : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem exists_family_approximation_through_closure_of_small (T : E →ₗ[𝕜] V)
    {p : X → V} (hp : Continuous p) {S : Set X} (hS : IsClosed S)
    {ε : ℝ} (hε : 0 < ε) (hd : ∀ x, p x ∈ closure (range T)) (hsmall : ∀ x ∈ S, ‖p x‖ < ε / 2) :
    ∃ q : X → E, Continuous q ∧ (∀ x ∈ S, q x = 0) ∧ (∀ x, ‖T (q x) - p x‖ < ε) := by
  classical
  let U (b : E) : Set X := {x | ‖T b - p x‖ < ε / 2} ∩ if b = 0 then univ else Sᶜ
  have hU (b : E) : IsOpen (U b) := by
    apply (isOpen_lt (continuous_const.sub hp).norm continuous_const).inter
    split
    · exact isOpen_univ
    · exact hS.isOpen_compl
  have hcover : (univ : Set X) ⊆ ⋃ b, U b := by
    intro x _
    by_cases hx : x ∈ S
    · exact mem_iUnion.mpr ⟨0, by simpa [U] using hsmall x hx⟩
    · obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (hd x) (ε / 2) (by positivity)
      have hdist : ‖T b - p x‖ < ε / 2 :=
        (dist_eq_norm (T b) (p x)).symm.trans_lt ((dist_comm (T b) (p x)).trans_lt hb)
      exact mem_iUnion.mpr ⟨b, ⟨hdist, by split <;> simp [hx]⟩⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let W (i : ↥J) := U i.val
  have hW : (univ : Set X) ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨b, hbJ, hb⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨⟨b, hbJ⟩, hb⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ W (fun i => hU i.val) (locallyFinite_of_finite W) hW
  let w (x : X) (i : ↥J) : 𝕜 := algebraMap ℝ 𝕜 (φ i x)
  let q (x : X) := ∑ i : ↥J, w x i • i.val
  have hs (x : X) : ∑ i : ↥J, φ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ x)
  have hs' (x : X) : ∑ i : ↥J, w x i = 1 := by
    simp only [w, ← map_sum, hs, map_one]
  have hφU (x : X) (i : ↥J) (hi : φ i x ≠ 0) : x ∈ U i.val := hφ i (subset_closure hi)
  refine ⟨q, continuous_finsetSum _ (fun i _ =>
    ((algebraMap_isometry ℝ 𝕜).continuous.comp (φ i).continuous).smul continuous_const), ?_, ?_⟩
  · intro x hx
    apply Finset.sum_eq_zero
    intro i _
    by_cases hz : φ i x = 0
    · simp [w, hz]
    · have hi := (hφU x i hz).2
      have hb : i.val = 0 := by by_contra he; simp [he, hx] at hi
      simp [hb]
  · intro x
    have he : T (q x) - p x = ∑ i : ↥J, w x i • (T i.val - p x) := by
      simp only [q, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs', one_smul]
    have hterm (i : ↥J) : ‖w x i • (T i.val - p x)‖ ≤ φ i x * (ε / 2) := by
      by_cases hz : φ i x = 0
      · simp [w, hz]
      · have hn : ‖w x i‖ = φ i x := by
          change ‖((φ i x : ℝ) : 𝕜)‖ = _
          rw [RCLike.norm_ofReal, abs_of_nonneg (φ.nonneg _ _)]
        exact (norm_smul_le _ _).trans (by
          rw [hn]
          exact mul_le_mul_of_nonneg_left (hφU x i hz).1.le (φ.nonneg _ _))
    rw [he]
    calc
      _ ≤ ∑ i : ↥J, ‖w x i • (T i.val - p x)‖ := norm_sum_le _ _
      _ ≤ ∑ i : ↥J, φ i x * (ε / 2) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = ε / 2 := by rw [← Finset.sum_mul, hs, one_mul]
      _ < ε := by linarith

theorem exists_family_approximation_through_dense_of_small (T : E →ₗ[𝕜] V) (hd : DenseRange T)
    {p : X → V} (hp : Continuous p) {S : Set X} (hS : IsClosed S)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ∀ x ∈ S, ‖p x‖ < ε / 2) :
    ∃ q : X → E, Continuous q ∧ (∀ x ∈ S, q x = 0) ∧ (∀ x, ‖T (q x) - p x‖ < ε) :=
  exists_family_approximation_through_closure_of_small T hp hS hε (fun x => hd (p x)) hsmall

theorem exists_family_approximation_through_dense (T : E →ₗ[𝕜] V) (hd : DenseRange T)
    {p : X → V} (hp : Continuous p) {S : Set X} (hS : IsClosed S) (hzero : ∀ x ∈ S, p x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : X → E, Continuous q ∧ (∀ x ∈ S, q x = 0) ∧ (∀ x, ‖T (q x) - p x‖ < ε) := by
  apply exists_family_approximation_through_dense_of_small T hd hp hS hε
  intro x hx
  rw [hzero x hx, norm_zero]
  positivity

theorem exists_family_approximation_through_closure_along (T : E →ₗ[𝕜] V) (hT : Continuous T)
    {p : X → V} (hp : Continuous p) {S : Set X} (hS : IsClosed S) (f₀ : X → E) (hf₀ : Continuous f₀)
    {ε : ℝ} (hε : 0 < ε) (hd : ∀ z, p z ∈ closure (range T)) (hb : ∀ z ∈ S, ‖T (f₀ z) - p z‖ < ε / 2) :
    ∃ f : X → E, Continuous f ∧ (∀ z ∈ S, f z = f₀ z) ∧ (∀ z, ‖T (f z) - p z‖ < ε) := by
  have hb' (z : X) (hz : z ∈ S) : ‖p z - T (f₀ z)‖ < ε / 2 :=
    (norm_sub_rev (p z) (T (f₀ z))).trans_lt (hb z hz)
  have hcl (z : X) : p z - T (f₀ z) ∈ closure (range T) := by
    change p z - T (f₀ z) ∈ closure (LinearMap.range T : Set V)
    rw [← Submodule.topologicalClosure_coe]
    have hp' : p z ∈ (LinearMap.range T).topologicalClosure := by
      change p z ∈ ((LinearMap.range T).topologicalClosure : Set V)
      rw [Submodule.topologicalClosure_coe]
      exact hd z
    exact (LinearMap.range T).topologicalClosure.sub_mem hp'
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self T (f₀ z)))
  obtain ⟨u, hu, huS, huε⟩ := exists_family_approximation_through_closure_of_small T
    (hp.sub (hT.comp hf₀)) hS hε hcl hb'
  refine ⟨fun z => f₀ z + u z, hf₀.add hu,
    fun z hz => (congrArg (f₀ z + ·) (huS z hz)).trans (add_zero _), fun z => ?_⟩
  have he : T (f₀ z + u z) - p z = T (u z) - (p z - T (f₀ z)) := by rw [map_add]; abel
  exact (congrArg (fun x : V => ‖x‖) he).trans_lt (huε z)

theorem exists_family_approximation_through_dense_along (T : E →ₗ[𝕜] V) (hT : Continuous T) (hd : DenseRange T)
    {p : X → V} (hp : Continuous p) {S : Set X} (hS : IsClosed S) (f₀ : X → E) (hf₀ : Continuous f₀)
    {ε : ℝ} (hε : 0 < ε) (hb : ∀ z ∈ S, ‖T (f₀ z) - p z‖ < ε / 2) :
    ∃ f : X → E, Continuous f ∧ (∀ z ∈ S, f z = f₀ z) ∧ (∀ z, ‖T (f z) - p z‖ < ε) :=
  exists_family_approximation_through_closure_along T hT hp hS f₀ hf₀ hε (fun z => hd (p z)) hb

end Bost.Analytic
