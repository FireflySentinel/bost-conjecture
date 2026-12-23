module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Group

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient.Gleason

structure WeakGleasonNorm (G : Type*) [Group G] [TopologicalSpace G] where
  nrm : G → ℝ
  C : ℝ
  one_le_C : 1 ≤ C
  nrm_nonneg : ∀ g, 0 ≤ nrm g
  nrm_one : nrm 1 = 0
  nrm_inv : ∀ g, nrm g⁻¹ = nrm g
  nrm_mul_le : ∀ g h, nrm (g * h) ≤ nrm g + nrm h
  hasBasis : (𝓝 (1 : G)).HasBasis (fun r : ℝ => 0 < r) (fun r => {g | nrm g < r})
  escape : ∀ (g : G) (n : ℕ), (n : ℝ) * nrm g ≤ C⁻¹ → (n : ℝ) * nrm g ≤ C * nrm (g ^ n)

structure GleasonNorm (G : Type*) [Group G] [TopologicalSpace G] extends WeakGleasonNorm G where
  comm : ∀ g h : G, nrm g ≤ C⁻¹ → nrm h ≤ C⁻¹ → nrm (g⁻¹ * h⁻¹ * g * h) ≤ C * nrm g * nrm h

namespace WeakGleasonNorm

variable {G : Type*} [Group G] [TopologicalSpace G] (N : WeakGleasonNorm G)

def d (g h : G) : ℝ := N.nrm (g⁻¹ * h)

theorem C_pos : 0 < N.C := lt_of_lt_of_le one_pos N.one_le_C

theorem nrm_pow_le (g : G) (n : ℕ) : N.nrm (g ^ n) ≤ n * N.nrm g := by
  induction n with
  | zero => simp [N.nrm_one]
  | succ n ih =>
    rw [pow_succ]
    calc N.nrm (g ^ n * g) ≤ N.nrm (g ^ n) + N.nrm g := N.nrm_mul_le _ _
      _ ≤ n * N.nrm g + N.nrm g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * N.nrm g := by push_cast; ring

theorem d_nonneg (g h : G) : 0 ≤ N.d g h := N.nrm_nonneg _

theorem d_self (g : G) : N.d g g = 0 := by
  simp [d, N.nrm_one]

theorem d_comm (g h : G) : N.d g h = N.d h g := by
  unfold d
  rw [← N.nrm_inv, mul_inv_rev, inv_inv]

theorem d_triangle (g h k : G) : N.d g k ≤ N.d g h + N.d h k := by
  unfold d
  calc N.nrm (g⁻¹ * k) = N.nrm ((g⁻¹ * h) * (h⁻¹ * k)) := by group
    _ ≤ _ := N.nrm_mul_le _ _

theorem d_mul_left (a g h : G) : N.d (a * g) (a * h) = N.d g h := by
  unfold d
  congr 1
  group

theorem d_one_left (g : G) : N.d 1 g = N.nrm g := by
  simp [d]

theorem escape_bound {g : G} {n : ℕ} {ε : ℝ} (hε : ε ≤ 1 / (2 * N.C ^ 2))
    (h : ∀ k ≤ n, N.nrm (g ^ k) ≤ ε) : (n : ℝ) * N.nrm g ≤ N.C * ε := by
  have hC := N.C_pos
  have hC1 := N.one_le_C
  have hε0 : 0 ≤ ε := by
    have := h 0 (Nat.zero_le _)
    rwa [pow_zero, N.nrm_one] at this
  have hεC : ε * (2 * N.C ^ 2) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hε
  have hstep : (N.C + 1) * ε ≤ N.C⁻¹ := by
    rw [← one_div, le_div_iff₀ hC]
    nlinarith
  have key : ∀ k ≤ n, (k : ℝ) * N.nrm g ≤ N.C⁻¹ := by
    intro k
    induction k with
    | zero => intro _; simp [inv_nonneg.mpr hC.le]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := N.escape g k h1
      have h3 := h k (by omega)
      have h4 := h 1 (by omega)
      rw [pow_one] at h4
      have h5 : (k : ℝ) * N.nrm g ≤ N.C * ε := le_trans h2 (by nlinarith)
      push_cast
      nlinarith
  exact le_trans (N.escape g n (key n le_rfl)) (by nlinarith [h n le_rfl])

end WeakGleasonNorm

end Bost.LieQuotient.Gleason
