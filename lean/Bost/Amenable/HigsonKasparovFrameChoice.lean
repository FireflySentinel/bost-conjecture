module

public import Bost.Amenable.HigsonKasparovDamping
public import Bost.Analytic.EquivariantQuasicentral

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

theorem exists_frame (A : Type*) [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    ∃ d : ℕ → A, (∀ n, star (d n) = d n) ∧ (∀ s : Finset ℕ, ‖∑ n ∈ s, d n * d n‖ ≤ 1) ∧
      ∀ a, Tendsto (fun N => (∑ n ∈ Finset.range N, d n * d n) * a) atTop (𝓝 a) := by
  classical
  let U := Unitization ℂ A
  let : PartialOrder U := CStarAlgebra.spectralOrder _
  let : StarOrderedRing U := CStarAlgebra.spectralOrderedRing _
  let J := unitizationIdeal A
  let x : ℕ → A := denseSeq A
  let δ (n : ℕ) : ℝ := (1 / 2) ^ n
  have hδ (n : ℕ) : 0 < δ n := by positivity
  let W (n : ℕ) : Finset U := (Finset.range (n + 1)).image fun j => (x j : U)
  obtain ⟨u, hu0, hmono, hu, _, _, happ⟩ :=
    Bost.Analytic.exists_monotoneEquivariantQuasicentralSequence J
      (fun _ => StarAlgEquiv.refl ℂ U) (fun _ a ha => ha) (fun _ a ha => ha)
      (fun _ => ∅) W δ hδ (fun n y hy => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_unitizationIdeal A _).mpr (Unitization.fst_inr _ _))
  have hd (n : ℕ) : 0 ≤ u (n + 1) - u n := sub_nonneg.mpr (hmono (Nat.le_succ n))
  let r (n : ℕ) : U := CFC.sqrt (u (n + 1) - u n)
  have hrr (n : ℕ) : r n * r n = u (n + 1) - u n := CFC.sqrt_mul_sqrt_self _ (hd n)
  have hfu (n : ℕ) : (u n).fst = 0 := (mem_unitizationIdeal A _).mp (hu n).1
  have hfr (n : ℕ) : (r n).fst = 0 := by
    have h : (r n).fst * (r n).fst = 0 := by
      rw [← Unitization.fst_mul, hrr]
      change (u (n + 1)).fst - (u n).fst = 0
      rw [hfu, hfu, sub_self]
    exact mul_self_eq_zero.mp h
  let d (n : ℕ) : A := (r n).snd
  have hdr (n : ℕ) : ((d n : A) : U) = r n :=
    Unitization.ext (by rw [Unitization.fst_inr, hfr]) rfl
  have hsa (n : ℕ) : star (d n) = d n := by
    refine Unitization.inr_injective (R := ℂ) ?_
    rw [Unitization.inr_star, hdr]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (u (n + 1) - u n))).star_eq
  have hsum (s : Finset ℕ) : ((∑ n ∈ s, d n * d n : A) : U) = ∑ n ∈ s, (u (n + 1) - u n) := by
    have h : ((∑ n ∈ s, d n * d n : A) : U) = ∑ n ∈ s, ((d n * d n : A) : U) :=
      map_sum (Unitization.inrNonUnitalStarAlgHom ℂ A) _ _
    rw [h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Unitization.inr_mul, hdr, hrr]
  have htel (N : ℕ) : ∑ n ∈ Finset.range N, (u (n + 1) - u n) = u N := by
    rw [Finset.sum_range_sub, hu0, sub_zero]
  have hn (s : Finset ℕ) : ‖∑ n ∈ s, d n * d n‖ ≤ 1 := by
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    have h1 : ∑ n ∈ s, (u (n + 1) - u n) ≤ u N := by
      rw [← htel N]
      exact Finset.sum_le_sum_of_subset_of_nonneg hN fun n _ _ => hd n
    have h0 : 0 ≤ ∑ n ∈ s, (u (n + 1) - u n) := Finset.sum_nonneg fun n _ => hd n
    rw [← Unitization.norm_inr (𝕜 := ℂ), hsum]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0).trans (hu N).2.2.le
  refine ⟨d, hsa, hn, fun a => ?_⟩
  have hx (j : ℕ) : Tendsto (fun N => (∑ n ∈ Finset.range N, d n * d n) * x j) atTop
      (𝓝 (x j)) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    filter_upwards [eventually_ge_atTop j] with N hN
    have h := happ N (x j : U) (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
    rw [norm_sub_rev, ← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub, Unitization.inr_mul,
      hsum, htel]
    exact h
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨b, ⟨j, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq A a) (ε / 3)
    (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hx j) (ε / 3) (by positivity)
  refine ⟨N, fun n hn' => ?_⟩
  set e := ∑ n ∈ Finset.range n, d n * d n with he
  have h1 : dist (e * a) (e * x j) ≤ dist a (x j) := by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _)).trans_eq
      (one_mul _))
  have h2 := hN n hn'
  have h3 := dist_triangle4 (e * a) (e * x j) (x j) a
  rw [dist_comm (x j) a] at h3
  change dist a (x j) < ε / 3 at hab
  linarith

end Bost.Amenable.HigsonKasparov.ProperExtension
