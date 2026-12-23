module

public import Bost.LieQuotient.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.PeterWeyl

theorem eq_one_of_norm_pow_sub_one_le {R : Type*} [NormedRing R] [NormedSpace ℝ R] {a : R}
    {δ : ℝ} (hδ : δ < 1) (h : ∀ n : ℕ, ‖a ^ n - 1‖ ≤ δ) : a = 1 := by
  have key : ∀ m : ℕ, (m : ℝ) * ‖a - 1‖ ≤ δ + m * δ * ‖a - 1‖ := by
    intro m
    have e : m • (a - 1) = (a ^ m - 1) - (∑ k ∈ Finset.range m, (a ^ k - 1)) * (a - 1) := by
      rw [Finset.sum_sub_distrib, sub_mul, geom_sum_mul]
      simp [nsmul_eq_mul]
    have h1 : ‖m • (a - 1)‖ = m * ‖a - 1‖ := by
      rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]
    have h2 : ‖∑ k ∈ Finset.range m, (a ^ k - 1)‖ ≤ m * δ := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) => h k
    calc (m : ℝ) * ‖a - 1‖ = ‖(a ^ m - 1) - (∑ k ∈ Finset.range m, (a ^ k - 1)) * (a - 1)‖ := by
          rw [← e, h1]
      _ ≤ ‖a ^ m - 1‖ + ‖∑ k ∈ Finset.range m, (a ^ k - 1)‖ * ‖a - 1‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ δ + m * δ * ‖a - 1‖ := add_le_add (h m) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  by_contra hne
  have hpos : 0 < ‖a - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (h 0)
  obtain ⟨m, hm⟩ := exists_nat_gt (δ / ((1 - δ) * ‖a - 1‖))
  have hden : 0 < (1 - δ) * ‖a - 1‖ := mul_pos (by linarith) hpos
  rw [div_lt_iff₀ hden] at hm
  nlinarith [key m]

theorem noSmallSubgroups_quotient_ker {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : Type*} [NormedRing R] [NormedSpace ℝ R] (φ : G →* R)
    (hφ : Continuous φ) : NoSmallSubgroups (G ⧸ φ.ker) := by
  refine ⟨(QuotientGroup.mk : G → G ⧸ φ.ker) '' {g | ‖φ g - 1‖ < 1 / 2}, ?_, ?_⟩
  · have h1 : {g : G | ‖φ g - 1‖ < 1 / 2} ∈ 𝓝 (1 : G) :=
      (isOpen_lt (hφ.sub continuous_const).norm continuous_const).mem_nhds (by simp)
    have h2 := (QuotientGroup.isOpenMap_coe (N := φ.ker)).image_mem_nhds h1
    rwa [QuotientGroup.mk_one] at h2
  · intro S hS
    rw [eq_bot_iff]
    intro s hs
    rw [Subgroup.mem_bot]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    have hpow : ∀ n : ℕ, ‖φ g ^ n - 1‖ ≤ 1 / 2 := by
      intro n
      obtain ⟨g', hg', he⟩ := hS (S.pow_mem hs n)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq, MonoidHom.mem_ker] at he
      have : φ g' = φ (g ^ n) := by
        rw [← mul_inv_cancel_left g' (g ^ n), map_mul, he, mul_one]
      rw [← map_pow, ← this]
      exact hg'.le
    have := eq_one_of_norm_pow_sub_one_le (by norm_num) hpow
    exact (QuotientGroup.eq_one_iff g).2 (MonoidHom.mem_ker.2 this)

end Bost.LieQuotient.PeterWeyl
