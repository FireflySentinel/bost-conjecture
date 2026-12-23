module

public import Bost.Graph.Bott.Estimates

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator Topology.Homotopy
open Matrix MeasureTheory MeasureTheory.Measure WithLp ContinuousMap

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe u w

section Main

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] {X : Type u} [MulAction G X]
  {A : Type w} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.StronglyContinuous]
  {N K : ℕ} {a : Matrix (Fin N) (Fin N) (Statement.TransferAlgebra α μ)}

omit [T2Space G] [MulAction G X] in
theorem shifted_scalar (hB : TowerBoundary.{max u w}) (hI : TowerIsolated.{max u w})
    (w : Fin N → EFin X) (hsupp' : ∀ i, (w i).val.support.ncard ≤ K + 1)
    (hdef0 : ∀ x, 4 * ‖tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x -
      tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x *
      tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x‖ < 1) :
    ∀ x ∈ Outside (tCoord (K + 1)) (thetaB K),
      scalarPart (idemFix (tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x)) =
      idemFix (tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x) := by
  have hL5 := LB_ge K
  have hLpos : 0 < LB K := by linarith
  have hL0 : LB K ≠ 0 := hLpos.ne'
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h3 : LB K * (3 / (4 * LB K)) = 3 / 4 := by
    field_simp
  have htle : ∀ (x : axis ℂ 0 (K + 1) → I) (j : Fin (K + 1)),
      (x (tCoord (K + 1) j) : ℝ) ≤ thetaB K → tParam (LB K) (K + 1) x j ≤ 3 := by
    intro x j hxj
    have h5 := mul_le_mul_of_nonneg_left hxj hLpos.le
    unfold thetaB at h5
    rw [mul_add, h3] at h5
    unfold tParam
    linarith
  have hshb := shift_bounds K w
  intro x hx
  refine scalarPart_idemFix (hdef0 x) ?_
  rcases hx with hx | hx
  · exact hB (LB K) a _ (hshb 0) (K + 1) x hx
  · intro κ κ'
    obtain ⟨j, hj, hgj⟩ := exists_gap_ge (w (orig (K + 1) κ)) (hsupp' _) (Nat.succ_pos K)
    have ht := htle x ⟨j, hj⟩ (hx ⟨j, hj⟩)
    have hsh : 5 ≤ shT K w ((0 : I) : ℝ) j (orig (K + 1) κ) := by
      have hgj' : 1 / ((K : ℝ) + 1) ≤ gap (w (orig (K + 1) κ)) (j + 1) := by
        have h5 := hgj
        push_cast at h5
        exact h5
      have hm : 1 / ((K : ℝ) + 1) ≤ min (gap (w (orig (K + 1) κ)) (j + 1)) 1 := by
        refine le_min hgj' ?_
        rw [div_le_one hK1]
        linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      have h5 : LB K * (1 / ((K : ℝ) + 1)) = 5 := by
        unfold LB
        field_simp
      have h6 := mul_le_mul_of_nonneg_left hm hLpos.le
      unfold shT
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
      linarith
    have hz0 : Psi (tParam (LB K) (K + 1) x ⟨j, hj⟩ -
        shT K w ((0 : I) : ℝ) (⟨j, hj⟩ : Fin (K + 1)) (orig (K + 1) κ)) = 0 := by
      apply Psi_eq_zero
      rw [abs_sub_comm, le_abs]
      left
      change 3 / 2 ≤ shT K w ((0 : I) : ℝ) j (orig (K + 1) κ) - tParam (LB K) (K + 1) x ⟨j, hj⟩
      linarith
    obtain ⟨c', hc', -⟩ := hI (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x (orig (K + 1) κ)
      ⟨⟨j, hj⟩, hz0⟩ κ κ' (Or.inl rfl)
    exact ⟨c', hc'⟩

theorem shifted_allowed (hI : TowerIsolated.{max u w}) (hP : TowerPropagates.{u,w})
    (hA : AllowedIdemFix.{u,w}) (w : Fin N → EFin X) {r : ℝ}
    (hr0 : 0 ≤ r) (hrδ : r < deltaB K)
    (hpr : LocallyCompact.HaarCrossedProduct.Propagates
      (fun i => (show LocallyCompact.ProbabilityPosition X from w i)) r a)
    (hdef0 : ∀ x, 4 * ‖tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x -
      tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x *
      tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x‖ < 1) :
    ∀ x, Allowed α μ (fun κ => w (orig (K + 1) κ)) (tCoord (K + 1)) (thetaB K) x
      (idemFix (tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x)) := by
  have hL5 := LB_ge K
  have hLpos : 0 < LB K := by linarith
  have hL0 : LB K ≠ 0 := hLpos.ne'
  have hrδ' : r * (8 * LB K * ((K : ℝ) + 1) * 6 ^ (K + 1)) < 1 := by
    have h2 := hrδ
    unfold deltaB at h2
    rwa [lt_div_iff₀ (by positivity)] at h2
  have h3 : LB K * (3 / (4 * LB K)) = 3 / 4 := by
    field_simp
  have htge : ∀ (x : axis ℂ 0 (K + 1) → I) (j : Fin (K + 1)),
      thetaB K ≤ (x (tCoord (K + 1) j) : ℝ) → 3 ≤ tParam (LB K) (K + 1) x j := by
    intro x j hxj
    have h5 := mul_le_mul_of_nonneg_left hxj hLpos.le
    unfold thetaB at h5
    rw [mul_add, h3] at h5
    unfold tParam
    linarith
  intro x
  refine hA μ α _ _ _ x (tower (LB K) a (shT K w ((0 : I) : ℝ)) (K + 1) x) ?_ (hdef0 x)
  intro κ κ'
  by_cases hz0 : ∃ j : Fin (K + 1),
      Psi (tParam (LB K) (K + 1) x j - shT K w ((0 : I) : ℝ) j (orig (K + 1) κ)) = 0
  · obtain ⟨c', hc', hc0⟩ := hI (LB K) a _ (K + 1) x (orig (K + 1) κ) hz0 κ κ' (Or.inl rfl)
    rw [hc', fst_algebraMap, snd_algebraMap]
    refine ⟨fun hne k _ => ?_, LocallyCompact.HaarCrossedProduct.supported_zero _⟩
    have hor : orig (K + 1) κ = orig (K + 1) κ' := by
      by_contra hneq
      exact hne (hc0 hneq)
    simp only [hor, translate_one]
  · push Not at hz0
    have hR : ∀ z' : EFin X, dist1 (w (orig (K + 1) κ)) z' ≤ 6 ^ (K + 1) * r →
        ∀ k ∈ active (tCoord (K + 1)) (thetaB K) x,
          top (w (orig (K + 1) κ)) (k + 1) = top z' (k + 1) := by
      intro z' hz' k hk
      have hk' : thetaB K ≤ (x (tCoord (K + 1) k) : ℝ) := (Finset.mem_filter.1 hk).2
      have ht := htge x k hk'
      have hps := abs_lt_of_Psi_ne_zero (hz0 k)
      have hsh : 3 / 2 < shT K w ((0 : I) : ℝ) k (orig (K + 1) κ) := by
        have h5 := (abs_lt.1 hps).2
        linarith
      have hgap : 3 / (2 * LB K) < gap (w (orig (K + 1) κ)) (k + 1) := by
        unfold shT at hsh
        simp only [Set.Icc.coe_zero, sub_zero, one_mul] at hsh
        have h1 : 3 / 2 < LB K * gap (w (orig (K + 1) κ)) (k + 1) :=
          lt_of_lt_of_le hsh (mul_le_mul_of_nonneg_left (min_le_left _ _) hLpos.le)
        rw [div_lt_iff₀ (by positivity)]
        linarith
      apply top_eq_of_dist _ _ (Nat.succ_pos k)
      have hk1 : ((k : ℕ) : ℝ) + 1 ≤ (K : ℝ) + 1 := by
        have h5 : (k : ℕ) + 1 ≤ K + 1 := k.2
        exact_mod_cast h5
      rw [lt_div_iff₀ (by positivity)]
      have h_a : dist1 (w (orig (K + 1) κ)) z' * (2 * (((k : ℕ) + 1 : ℕ) : ℝ)) ≤
          (6 ^ (K + 1) * r) * (2 * ((K : ℝ) + 1)) := by
        push_cast
        exact mul_le_mul hz' (by linarith) (by positivity) (by positivity)
      have h_c := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * LB K)).1 hgap
      by_contra hcon
      push Not at hcon
      have h6 := mul_le_mul_of_nonneg_right (hcon.trans h_a) (by positivity : (0 : ℝ) ≤ 4 * LB K)
      nlinarith
    have hprop := hP μ α (fun i => (show LocallyCompact.ProbabilityPosition X from w i)) r hr0 a
      hpr (LB K) (shT K w ((0 : I) : ℝ)) (K + 1) x κ κ'
    refine ⟨fun hne k hk => ?_, ?_⟩
    · have hd0 : dist1 (w (orig (K + 1) κ)) (w (orig (K + 1) κ')) ≤ 6 ^ (K + 1) * r :=
        hprop.1.resolve_left hne
      rw [translate_one]
      exact hR _ hd0 k hk
    · refine hprop.2.mono fun g hg hgs => hg fun hgS => hgs ?_
      intro k hk
      rw [← top_translate]
      exact hR _ hgS k hk


end Main

end Bost.Graph.Bott
