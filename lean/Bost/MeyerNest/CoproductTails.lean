module

public import Bost.KK.Coproduct.Object

@[expose] public noncomputable section

open Set Topology
open scoped Classical ENNReal

namespace Bost.MeyerNest.ClosedInduction

open LocallyCompact

variable {ι : Type*} {A : ι → Type*}
  [∀ i, NonUnitalNormedRing (A i)] [∀ i, NormedSpace ℂ (A i)]
  [∀ i, IsScalarTower ℂ (A i) (A i)] [∀ i, SMulCommClass ℂ (A i) (A i)]

local notation "C" => c0CoefficientSum (𝕜 := ℂ) (A := A)

omit [∀ (i : ι), IsScalarTower ℂ (A i) (A i)] [∀ (i : ι), SMulCommClass ℂ (A i) (A i)] in
theorem exists_finite_tail (x : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ i ∉ s, ‖x.val i‖ < ε := by
  obtain ⟨y,hy,hd⟩ :=
    Metric.mem_closure_iff.mp x.property ε hε
  obtain ⟨s,hs⟩ := hy
  refine ⟨s,fun i hi => ?_⟩
  have hyi : y i = 0 := hs i hi
  have hm := lp.norm_apply_le_norm ENNReal.top_ne_zero (x.val-y) i
  change ‖x.val i-y i‖ ≤ ‖x.val-y‖ at hm
  rw [hyi,sub_zero] at hm
  rw [dist_eq_norm] at hd
  exact hm.trans_lt hd

omit [∀ (i : ι), IsScalarTower ℂ (A i) (A i)] [∀ (i : ι), SMulCommClass ℂ (A i) (A i)] in
theorem mem_c0_of_finite_tails (x : lp A ∞)
    (h : ∀ ε > 0, ∃ s : Finset ι, ∀ i ∉ s, ‖x i‖ < ε) : x ∈ C := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := h (ε/2) (half_pos hε)
  refine ⟨boundedTruncate s x,⟨s,fun i hi => ?_⟩,?_⟩
  · change (if i ∈ s then x i else 0) = 0
    exact ite_eq_right hi
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply lp.norm_le_of_forall_le (half_pos hε).le
  intro i
  change ‖x i - if i ∈ s then x i else 0‖ ≤ ε/2
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,sub_self,norm_zero]
    positivity
  · rw [ite_eq_right hi,sub_zero]
    exact (hs i hi).le

omit [∀ (i : ι), IsScalarTower ℂ (A i) (A i)] [∀ (i : ι), SMulCommClass ℂ (A i) (A i)] in
theorem exists_uniform_finite_tail {D : Set C} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ x ∈ D, ∀ i ∉ s, ‖x.val i‖ < ε := by
  choose s hs using fun x : C => exists_finite_tail x (half_pos hε)
  obtain ⟨t,ht⟩ := hD.elim_finite_subcover
    (fun x : C => Metric.ball x (ε/2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos hε)⟩)
  refine ⟨t.biUnion s,fun x hx i hi => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  have hdist : ‖x.val i-y.val i‖ ≤ dist x y := by
    rw [dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x.val-y.val) i
  have hsmall := hs y i (fun hi' => hi (Finset.mem_biUnion.mpr ⟨y,hy,hi'⟩))
  have hball : dist x y < ε/2 := hxy
  calc
    ‖x.val i‖ ≤ ‖x.val i-y.val i‖ + ‖y.val i‖ := norm_le_norm_sub_add _ _
    _ < ε := by linarith

end Bost.MeyerNest.ClosedInduction
