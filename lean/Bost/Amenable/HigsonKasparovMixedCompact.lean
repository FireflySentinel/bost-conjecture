module

public import Bost.Analytic.HilbertModuleMixedCompact
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Topology.Bases

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.Join

open Bost.Analytic

universe u

variable {B : Type u} [NonUnitalCStarAlgebra B] (M N : HilbertModule.{0, u, u} ℂ B)

theorem norm_adjoint_le (T : M.V →L[ℂ] N.V) (T' : N.V →L[ℂ] M.V)
    (h : ∀ x y, N.inner (T x) y = M.inner x (T' y)) : ‖T'‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have h1 : ‖T' y‖ ^ 2 ≤ (‖T‖ * ‖y‖) * ‖T' y‖ := by
    refine (M.inner_norm (T' y)).symm.trans_le ?_
    rw [← h]
    refine (N.inner_bound _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg y)).trans_eq (by ring)
  rcases eq_or_lt_of_le (norm_nonneg (T' y)) with h0 | h0
  · rw [← h0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [sq] at h1
  exact le_of_mul_le_mul_right h1 h0

theorem mem_mixed_adjoint (T : M.V →L[ℂ] N.V) (T' : N.V →L[ℂ] M.V)
    (h : ∀ x y, N.inner (T x) y = M.inner x (T' y))
    (hT : T ∈ M.mixedCompactOperators N) : T' ∈ N.mixedCompactOperators M := by
  let S : Set (M.V →L[ℂ] N.V) := {R | ∃ R' : N.V →L[ℂ] M.V,
    (∀ x y, N.inner (R x) y = M.inner x (R' y)) ∧ R' ∈ N.mixedCompactOperators M}
  have hflip (R : M.V →L[ℂ] N.V) (R' : N.V →L[ℂ] M.V)
      (hR : ∀ x y, N.inner (R x) y = M.inner x (R' y)) (y : N.V) (x : M.V) :
      N.inner y (R x) = M.inner (R' y) x := by
    rw [← N.inner_star, hR, M.inner_star]
  have hzero : (0 : M.V →L[ℂ] N.V) ∈ S :=
    ⟨0, fun x y => by
      change N.inner 0 y = M.inner x 0
      rw [N.inner_zero_left, M.inner_zero_right], zero_mem _⟩
  have hspan : Submodule.span ℂ (range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) ≤
      { carrier := S
        zero_mem' := hzero
        add_mem' := by
          rintro R Q ⟨R', hR, hRm⟩ ⟨Q', hQ, hQm⟩
          refine ⟨R' + Q', fun x y => ?_, add_mem hRm hQm⟩
          change N.inner (R x + Q x) y = M.inner x (R' y + Q' y)
          rw [N.inner_add_left, M.inner_add, hR, hQ]
        smul_mem' := by
          rintro c R ⟨R', hR, hRm⟩
          refine ⟨star c • R', fun x y => ?_, Submodule.smul_mem _ _ hRm⟩
          change N.inner (c • R x) y = M.inner x (star c • R' y)
          rw [N.inner_smul_left, M.inner_smul, hR] } := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    refine ⟨N.mixedRankOne M q p, fun x y => ?_, N.mixedRankOne_mem_compact M _ _⟩
    change N.inner (N.right (M.inner q x) p) y = M.inner x (M.right (N.inner p y) q)
    rw [N.inner_right_left, M.inner_right, M.inner_star]
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun R hR => ?_
    obtain ⟨Rn, hRn, hlim⟩ := mem_closure_iff_seq_limit.mp hR
    choose Rn' hadj hmem using hRn
    have hc : CauchySeq Rn' := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨K, fun m hm n hn => (lt_of_le_of_lt ?_ (hK m hm n hn))⟩
      rw [dist_eq_norm, dist_eq_norm]
      refine norm_adjoint_le M N (Rn m - Rn n) (Rn' m - Rn' n) fun x y => ?_
      change N.inner (Rn m x - Rn n x) y = M.inner x (Rn' m y - Rn' n y)
      have h1 : N.inner (Rn m x - Rn n x) y = N.inner (Rn m x) y - N.inner (Rn n x) y := by
        rw [← N.inner_star, N.inner_sub_right, star_sub, N.inner_star, N.inner_star]
      rw [h1, M.inner_sub_right, hadj, hadj]
    obtain ⟨R', hR'⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨R', fun x y => ?_, ?_⟩
    · have h1 : Tendsto (fun n => N.inner (Rn n x) y) atTop (𝓝 (N.inner (R x) y)) :=
        ((N.continuous_inner_left y).tendsto _).comp
          (((ContinuousLinearMap.apply ℂ N.V x).continuous.tendsto _).comp hlim)
      have h2 : Tendsto (fun n => M.inner x (Rn' n y)) atTop (𝓝 (M.inner x (R' y))) :=
        ((M.innerCLM x).continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℂ M.V y).continuous.tendsto _).comp hR')
      exact tendsto_nhds_unique h1 (h2.congr fun n => (hadj n x y).symm)
    · exact (show IsClosed (N.mixedCompactOperators M : Set (N.V →L[ℂ] M.V)) from
        Submodule.isClosed_topologicalClosure _).mem_of_tendsto hR'
          (Eventually.of_forall hmem)
  have hsub : (M.mixedCompactOperators N : Set (M.V →L[ℂ] N.V)) ⊆ S :=
    closure_minimal (fun R hR => hspan hR) hclosed
  obtain ⟨R', hadj, hmem⟩ := hsub hT
  have h1 : T' = R' := by
    refine ContinuousLinearMap.ext fun y => M.eq_of_inner_eq fun x => ?_
    rw [← h, hadj]
  exact h1 ▸ hmem

theorem mixed_comp_adjointable (R : M.V →L[ℂ] N.V) (hR : R ∈ M.mixedCompactOperators N)
    (T : M.adjointable) : R.comp T.val ∈ M.mixedCompactOperators N := by
  let L := (ContinuousLinearMap.compL ℂ M.V M.V N.V).flip T.val
  have hs : Submodule.span ℂ (range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) ≤
      (M.mixedCompactOperators N).comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change (M.mixedRankOne N x y).comp T.val ∈ M.mixedCompactOperators N
    rw [M.mixedRankOne_comp_adjointable N T x y]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hR

theorem adjointable_comp_mixed (R : M.V →L[ℂ] N.V) (hR : R ∈ M.mixedCompactOperators N)
    (T : N.adjointable) : T.val.comp R ∈ M.mixedCompactOperators N := by
  let L := ContinuousLinearMap.compL ℂ M.V N.V N.V T.val
  have hs : Submodule.span ℂ (range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) ≤
      (M.mixedCompactOperators N).comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change T.val.comp (M.mixedRankOne N x y) ∈ M.mixedCompactOperators N
    rw [M.adjointable_comp_mixedRankOne N T x y]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hR

theorem isSeparable_mixedCompact [SeparableSpace M.V] [SeparableSpace N.V] :
    IsSeparable (M.mixedCompactOperators N : Set (M.V →L[ℂ] N.V)) := by
  have hc : Continuous fun p : N.V × M.V => M.mixedRankOne N p.1 p.2 := by
    have h1 : Continuous fun p : N.V × M.V => N.right.flip p.1 :=
      N.right.flip.continuous.comp continuous_fst
    have h2 : Continuous fun p : N.V × M.V => M.innerCLM p.2 :=
      M.pairingCLM.continuous.comp continuous_snd
    exact h1.clm_comp h2
  exact ((isSeparable_range hc).span (R := ℂ)).closure

end Bost.Amenable.HigsonKasparov.Join
