module

public import Bost.KK.Gluing.Embedding
public import Bost.KK.HomomorphismHomotopy

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

open Function unitInterval

theorem surjective_of_approx {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F)
    (h : ∀ y, ∃ x, ‖y - f x‖ ≤ (1/2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ 2 * ‖y‖) :
    Surjective f := by
  choose g hg using h
  let r y := y - f (g y)
  intro y
  have hn (n : ℕ) : ‖r^[n] y‖ ≤ (1/2 : ℝ)^n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ',pow_succ',mul_assoc]
      exact (hg _).1.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let u (n : ℕ) := g (r^[n] y)
  have hu : Summable u := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (hg _).2.trans (mul_le_mul_of_nonneg_left (hn n) (by norm_num)))
      (Summable.mul_left _ (Summable.mul_right _ summable_geometric_two)))
  have hsum (n : ℕ) : f (∑ i ∈ Finset.range n, u i) = y - r^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,map_add,ih,iterate_succ_apply',sub_add]
  have hr : Tendsto (fun n : ℕ => r^[n] y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) hn
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).mul_const ‖y‖
  have hf := (f.continuous.tendsto _).comp hu.hasSum.tendsto_sum_nat
  simp only [Function.comp_def,hsum] at hf
  exact ⟨_,(tendsto_nhds_unique hf (tendsto_const_nhds.sub hr)).trans (sub_zero _)⟩

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B : Obj.{u} 𝕜 G} {s t : I}

theorem localize (hst : s ≠ t) (d : C(I,B.alg.carrier)) (b : B.alg.carrier)
    {r : ℝ} (hr : ‖star b * (d t * b)‖ < r) :
    ∃ a : C(I,B.alg.carrier), a s = 0 ∧ a t = b ∧ ∀ u, ‖star (a u) * (d u * a u)‖ ≤ r := by
  let S := {u | r ≤ ‖star b * (d u * b)‖} ∪ {s}
  have hS : IsClosed S := (isClosed_le continuous_const
    (continuous_const.mul (d.continuous.mul continuous_const)).norm).union isClosed_singleton
  have hd : Disjoint S {t} := Set.disjoint_singleton_right.mpr (by
    rintro (h|h)
    · exact hr.not_ge h
    · exact hst (Eq.symm h))
  obtain ⟨φ,hφ,h₁,hI⟩ := exists_continuous_zero_one_of_isClosed hS isClosed_singleton hd
  let a : C(I,B.alg.carrier) := ⟨fun u => (φ u : 𝕜) • b,
    (RCLike.continuous_ofReal.comp φ.continuous).smul continuous_const⟩
  refine ⟨a,?_,?_,?_⟩
  · have h : φ s = 0 := hφ (Or.inr rfl)
    simp [a,h]
  · have h : φ t = 1 := h₁ rfl
    simp [a,h]
  intro u
  by_cases hu : r ≤ ‖star b * (d u * b)‖
  · have h : φ u = 0 := hφ (Or.inl hu)
    simpa [a,h] using (norm_nonneg _).trans hr.le
  change ‖star ((φ u : 𝕜) • b) * (d u * ((φ u : 𝕜) • b))‖ ≤ r
  rw [star_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    norm_smul, norm_smul, norm_star, RCLike.norm_ofReal, abs_of_nonneg (hI u).1]
  apply le_trans (mul_le_of_le_one_left (mul_nonneg (hI u).1 (norm_nonneg _)) (hI u).2)
  exact (mul_le_of_le_one_left (norm_nonneg _) (hI u).2).trans (le_of_not_ge hu)

variable {x : A.Cycle B.path} {y : A.Cycle B}

theorem onto_at (F : CycleMap (B.ev t) x y) (hd : DenseRange F.map)
    (hst : s ≠ t) (S : Submodule 𝕜 x.E.hilbert.V) (hc : IsClosed (S : Set x.E.hilbert.V))
    (hS : ∀ (e : x.E.hilbert.V) (a : C(I,B.alg.carrier)), a s = 0 →
      x.E.hilbert.right a e ∈ S) (v : y.E.hilbert.V) :
    ∃ e ∈ S, F.map e = v := by
  let : CompleteSpace S := hc.completeSpace_coe
  let T := F.map.comp S.subtypeL
  suffices Surjective T by
    obtain ⟨e,he⟩ := this v
    exact ⟨e.val,e.property,he⟩
  apply surjective_of_approx
  intro w
  by_cases hw : w = 0
  · exact ⟨0,by simp [hw],by simp [hw]⟩
  have hp := norm_pos_iff.mpr hw
  have hq : 0 < ‖w‖ / 4 := by positivity
  obtain ⟨e,he⟩ := hd.exists_dist_lt w hq
  obtain ⟨b,hb⟩ := exists_right_near B y.E.hilbert (F.map e) _ hq
  let z := y.E.hilbert.right b (F.map e)
  have hz : ‖w - z‖ < (1/2 : ℝ) * ‖w‖ := by
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at hb
    apply lt_of_le_of_lt (dist_triangle _ (F.map e) _)
    change _ + dist (F.map e) (y.E.hilbert.right b (F.map e)) < _
    linarith
  have hr : ‖star b * (x.E.hilbert.inner e e t * b)‖ < (2 * ‖w‖)^2 := by
    have hs : ‖z‖ < 2 * ‖w‖ := by
      have h := norm_sub_norm_le z w
      rw [norm_sub_rev] at h
      linarith
    have hsq := pow_lt_pow_left₀ hs (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [← y.E.hilbert.inner_norm] at hsq
    dsimp only [z] at hsq
    rw [y.E.hilbert.inner_right_left, y.E.hilbert.inner_right, F.inner] at hsq
    exact hsq
  obtain ⟨a,hs,ht,ha⟩ := localize (B := B) hst _ b hr
  let u : S := ⟨x.E.hilbert.right a e,hS e a hs⟩
  have heq : T u = z := by
    change F.map (x.E.hilbert.right a e) = z
    rw [F.right,B.ev_apply,ht]
  refine ⟨u,heq.symm ▸ hz.le,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  change ‖x.E.hilbert.right a e‖^2 ≤ _
  rw [← x.E.hilbert.inner_norm,x.E.hilbert.inner_right_left,x.E.hilbert.inner_right]
  exact (ContinuousMap.norm_le _ (sq_nonneg _)).mpr ha

theorem onto_separate (F : CycleMap (B.ev t) x y) (hd : DenseRange F.map)
    {z : A.Cycle B} (J : CycleMap (B.ev s) x z) (hst : s ≠ t) (v : y.E.hilbert.V) :
    ∃ e, J.map e = 0 ∧ F.map e = v := by
  apply onto_at F hd hst J.map.ker J.map.isClosed_ker
  intro e a ha
  change J.map (x.E.hilbert.right a e) = 0
  rw [J.right,B.ev_apply,ha,map_zero]
  rfl

theorem onto_eval (F : CycleMap (B.ev t) x y) (hd : DenseRange F.map) :
    Function.Surjective F.map := by
  obtain ⟨s,hs⟩ := exists_ne t
  intro v
  obtain ⟨e,-,he⟩ := onto_at F hd hs ⊤ isClosed_univ (fun _ _ _ => Submodule.mem_top) v
  exact ⟨e,he⟩

def ofEvaluation (e : KasparovFiberEvaluation x.toKasparovCycle t y.toKasparovCycle) :
    CycleMap (B.ev t) x y where
  map := e.map
  right b u := e.right u b
  inner := e.inner
  action := e.action
  grading := e.grading
  rep := e.representation
  operator := e.operator

end Bost.KK.Gluing
