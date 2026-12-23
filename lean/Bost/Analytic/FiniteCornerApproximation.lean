module

public import Bost.IdemFix
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section

open scoped BigOperators unitInterval Topology
open Set Filter

namespace Bost.Analytic

variable {𝕜 X Y V : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  (M : Finset Y → Submodule 𝕜 V) (hM : Monotone M)
  (hDense : Dense (⋃ D : Finset Y, (M D : Set V)))

include hM hDense in
theorem exists_finiteCornerApproximation {p : X → V} (hp : Continuous p)
    {E : Set X} (hE : IsClosed E) {v : V} (D₀ : Finset Y) (hv : v ∈ M D₀)
    (hfixed : ∀ x ∈ E, p x = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Finset Y) (q : X → V), D₀ ⊆ D ∧ Continuous q ∧
      (∀ x, q x ∈ M D) ∧ (∀ x ∈ E, q x = v) ∧ (∀ x, ‖q x - p x‖ < ε) := by
  classical
  let J := Σ D : Finset Y, M D
  let c (i : J) : V := i.2.val
  let U (i : J) : Set X := {x | ‖c i - p x‖ < ε / 2} ∩ if c i = v then univ else Eᶜ
  have hU (i : J) : IsOpen (U i) := by
    apply (isOpen_lt (continuous_const.sub hp).norm continuous_const).inter
    by_cases hi : c i = v
    · simp [hi]
    · simpa [hi] using hE.isOpen_compl
  have hcover : (univ : Set X) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ E
    · let i : J := ⟨D₀, ⟨v, hv⟩⟩
      exact mem_iUnion.mpr ⟨i, by
        simp [U, c, i, hfixed x hx, (by linarith : 0 < ε / 2)]⟩
    · obtain ⟨w, hw, hwp⟩ := Metric.mem_closure_iff.mp (hDense (p x)) (ε / 2) (by positivity)
      obtain ⟨D, hwD⟩ := mem_iUnion.mp hw
      refine mem_iUnion.mpr ⟨⟨D, ⟨w, hwD⟩⟩, ?_⟩
      change ‖w - p x‖ < ε / 2 ∧ x ∈ (if w = v then univ else Eᶜ)
      refine ⟨by rwa [← dist_eq_norm, dist_comm], ?_⟩
      split <;> simp [hx]
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let U' (i : ↥F) := U i.val
  have hcover' : (univ : Set X) ⊆ ⋃ i, U' i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hif, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hif⟩, hix⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U' (fun i => hU i.val) (locallyFinite_of_finite U') hcover'
  let D := D₀ ∪ F.biUnion (fun i => i.1)
  let w (x : X) (i : ↥F) : 𝕜 := algebraMap ℝ 𝕜 (φ i x)
  let q (x : X) := ∑ i : ↥F, w x i • c i.val
  have hw (x : X) : ∑ i : ↥F, φ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ x)
  have hw' (x : X) : ∑ i : ↥F, w x i = 1 := by
    simp only [w, ← map_sum, hw, map_one]
  have hc (i : ↥F) : c i.val ∈ M D := hM (fun _ ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.val, i.property, ha⟩)) i.val.2.property
  have hφU (x : X) (i : ↥F) (hi : φ i x ≠ 0) : x ∈ U i.val :=
    hφ i (subset_closure hi)
  have hqdiff (x : X) : q x - p x = ∑ i : ↥F, w x i • (c i.val - p x) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw', one_smul, q]
  refine ⟨D, q, Finset.subset_union_left, ?_,
    fun x => (M D).sum_mem (fun i _ => (M D).smul_mem _ (hc i)), ?_, ?_⟩
  · exact continuous_finsetSum _ (fun i _ =>
      ((algebraMap_isometry ℝ 𝕜).continuous.comp (φ i).continuous).smul continuous_const)
  · intro x hx
    have hi (i : ↥F) : w x i • (c i.val - p x) = 0 := by
      by_cases hz : φ i x = 0
      · simp [w, hz]
      · have hm := (hφU x i hz).2
        have hcv : c i.val = v := by by_contra he; simp [he, hx] at hm
        simp [hcv, hfixed x hx]
    rw [← hfixed x hx, ← sub_eq_zero, hqdiff]
    simp [hi]
  · intro x
    have hb (i : ↥F) : ‖w x i • (c i.val - p x)‖ ≤ φ i x * (ε / 2) := by
      by_cases hz : φ i x = 0
      · simp [w, hz]
      · have hn : ‖w x i‖ = φ i x := by
          change ‖((φ i x : ℝ) : 𝕜)‖ = _
          rw [RCLike.norm_ofReal, abs_of_nonneg (φ.nonneg _ _)]
        exact (norm_smul_le _ _).trans (by
          rw [hn]
          exact mul_le_mul_of_nonneg_left (hφU x i hz).1.le (φ.nonneg _ _))
    rw [hqdiff]
    calc
      ‖∑ i : ↥F, w x i • (c i.val - p x)‖ ≤ ∑ i : ↥F, ‖w x i • (c i.val - p x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : ↥F, φ i x * (ε / 2) := Finset.sum_le_sum (fun i _ => hb i)
      _ = ε / 2 := by rw [← Finset.sum_mul, hw, one_mul]
      _ < ε := by linarith

section Idempotents

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    (S : Finset Y → Subalgebra 𝕜 A) (hS : Monotone S)
    (hClosed : ∀ D, IsClosed (S D : Set A)) (hDenseS : Dense (⋃ D : Finset Y, (S D : Set A)))

omit [CompleteSpace A] in
theorem idemFix_mem_closed {S₀ : Subalgebra 𝕜 A}
    (h₀ : IsClosed (S₀ : Set A)) {p : A} (hp : p ∈ S₀) : idemFix p ∈ S₀ := by
  have hy : p - p * p ∈ S₀ := S₀.sub_mem hp (S₀.mul_mem hp hp)
  have ht : hT (p - p * p) ∈ S₀ := by
    unfold hT
    let u (n : ℕ) := tc n • (p - p * p) ^ n
    change (∑' n, u n) ∈ S₀
    by_cases hu : Summable u
    · exact h₀.mem_of_tendsto hu.hasSum (Eventually.of_forall fun F =>
        S₀.sum_mem fun n _ => S₀.nsmul_mem (S₀.pow_mem hy n) (tc n))
    · rw [tsum_eq_zero_of_not_summable hu]
      exact S₀.zero_mem
  exact S₀.add_mem hp (S₀.mul_mem (S₀.sub_mem (S₀.add_mem hp hp) S₀.one_mem) ht)

include hS hClosed hDenseS in
theorem exists_finiteCornerIdempotentApproximation {p q₀ : X → A}
    (hp : Continuous p) (hq₀ : Continuous q₀) (hI : ∀ x, p x * p x = p x)
    {E : Set X} (hE : IsClosed E) (D₀ : Finset Y) (hD₀ : ∀ x, q₀ x ∈ S D₀)
    (hfixed : EqOn q₀ p E) :
    ∃ (D : Finset Y) (q : X → A) (H : I × X → A), D₀ ⊆ D ∧
      Continuous q ∧ (∀ x, q x ∈ S D) ∧ (∀ x, q x * q x = q x) ∧
      Continuous H ∧ (∀ w, H w * H w = H w) ∧
      (∀ x, H (0, x) = p x) ∧ (∀ x, H (1, x) = q x) ∧ (∀ t x, x ∈ E → H (t, x) = p x) := by
  let K := range p
  have hK : IsCompact K := isCompact_range hp
  have he : ∀ᶠ d in 𝓝 (0 : A), ∀ a ∈ K, 4 * ‖(a + d) - (a + d) * (a + d)‖ < 1 := by
    apply hK.eventually_forall_of_forall_eventually
    rintro a ⟨x, rfl⟩
    let f (w : A × A) := w.2 + w.1
    have hf : Continuous f := continuous_snd.add continuous_fst
    have hz : 4 * ‖f (0, p x) - f (0, p x) * f (0, p x)‖ < (1 : ℝ) := by
      simp [f, hI x]
    exact (continuous_const.mul ((hf.sub (hf.mul hf)).norm)).continuousAt.eventually (gt_mem_nhds hz)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨D, r, hD, hr, hrD, hrE, hrClose⟩ := exists_finiteCornerApproximation
    (fun D => (S D).toSubmodule) (fun _ _ h => hS h) hDenseS (hp.sub hq₀) hE D₀
    ((S D₀).zero_mem) (fun x hx => sub_eq_zero.mpr (hfixed hx).symm) hδ
  let q₁ (x : X) := r x + q₀ x
  have hq₁ : Continuous q₁ := hr.add hq₀
  have hq₁D (x : X) : q₁ x ∈ S D := (S D).add_mem (hrD x) (hS hD (hD₀ x))
  have hq₁E (x : X) (hx : x ∈ E) : q₁ x = p x := by
    simp [q₁, hrE x hx, hfixed hx]
  let c (t : I) : 𝕜 := algebraMap ℝ 𝕜 (t : ℝ)
  let L (w : I × X) := p w.2 + c w.1 • (q₁ w.2 - p w.2)
  have hL : Continuous L := (hp.comp continuous_snd).add
    (((algebraMap_isometry ℝ 𝕜).continuous.comp continuous_subtype_val).comp continuous_fst |>.smul
      ((hq₁.sub hp).comp continuous_snd))
  have hLdef (w : I × X) : 4 * ‖L w - L w * L w‖ < 1 := by
    have hc : ‖c w.1‖ ≤ 1 := by
      change ‖((w.1 : ℝ) : 𝕜)‖ ≤ 1
      rw [RCLike.norm_ofReal, abs_of_nonneg w.1.property.1]
      exact w.1.property.2
    have hd : ‖q₁ w.2 - p w.2‖ < δ := by
      have he : q₁ w.2 - p w.2 = r w.2 - (p w.2 - q₀ w.2) := by dsimp [q₁]; abel
      rw [he]
      exact hrClose w.2
    refine hball (a := c w.1 • (q₁ w.2 - p w.2)) ?_ (p w.2) ⟨w.2, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact ((norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)).trans_lt hd
  have hL₀ (x : X) : L (0, x) = p x := by simp [L, c]
  have hL₁ (x : X) : L (1, x) = q₁ x := by simp [L, c]
  let H (w : I × X) := idemFix (L w)
  let q (x : X) := H (1, x)
  have hH : Continuous H := continuous_idemFix_comp hL hLdef
  have hHidem (w : I × X) : H w * H w = H w := idemFix_mul_self (hLdef w)
  refine ⟨D, q, H, hD, hH.comp (continuous_const.prodMk continuous_id), ?_,
    fun x => hHidem (1, x), hH, hHidem, ?_, fun _ => rfl, ?_⟩
  · intro x
    change idemFix (L (1, x)) ∈ S D
    rw [hL₁]
    exact idemFix_mem_closed (hClosed D) (hq₁D x)
  · intro x
    change idemFix (L (0, x)) = p x
    rw [hL₀, idemFix_of_idem (hI x)]
  · intro t x hx
    have he : L (t, x) = p x := by simp [L, hq₁E x hx]
    change idemFix (L (t, x)) = p x
    rw [he, idemFix_of_idem (hI x)]

end Idempotents

end Bost.Analytic
