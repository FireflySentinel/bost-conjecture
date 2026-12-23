module

public import Bost.LocallyCompact.CosetCentre
public import Bost.LocallyCompact.CosetEntropy

@[expose] public section

noncomputable section
open Set Metric

namespace Bost.LocallyCompact

variable {X : Type*} [PseudoMetricSpace X]

def scoreTable (r : ℝ) (F C : Finset X) : (Option C → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun q y := ∑ x : C, q (some x) * centreWindow r x.val y.val
  map_add' x y := by ext z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' t q := by ext z; simp [mul_assoc, Finset.mul_sum]

theorem scoreTable_feasible {r : ℝ} (hr : 0 < r) (P : X →₀ ℝ)
    (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1)
    (z : X) (F C : Finset X) (hF : ∀ y ∈ F, dist y z < 4*r)
    (hC : ∀ x, dist x z < 6*r → x ∈ C) :
    ∃ q : Option C → ℝ, q ∈ probabilityWeights (Option C) ∧
      scoreTable r F C q = (fun y => centreScore r P y.val) := by
  classical
  let q : Option C → ℝ := fun i => match i with
    | none => 1 - ∑ x : C, P x.val
    | some x => P x.val
  have hmass : (∑ x : C, P x.val) ≤ 1 := by
    rw [Finset.sum_coe_sort, ← hP]
    change (∑ x ∈ C, P x) ≤ ∑ x ∈ P.support, P x
    rw [← Finset.sum_filter_of_ne (s := C) (f := P) (p := fun x => x ∈ P.support)
      (fun x _ h => Finsupp.mem_support_iff.mpr h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x _ _ => hn x)
  refine ⟨q, ⟨?_,?_⟩, ?_⟩
  · intro i
    cases i with
    | none => exact sub_nonneg.mpr hmass
    | some x => exact hn x
  · simp [q, Fintype.sum_option]
  · funext y
    change (∑ x : C, P x.val * centreWindow r x.val y.val) = centreScore r P y.val
    rw [Finset.sum_coe_sort (f := fun x => P x * centreWindow r x y.val), centreScore, Finsupp.sum]
    have hzero (x : X) (hx : x ∉ C) : P x * centreWindow r x y.val = 0 := by
      have hxz : 6*r ≤ dist x z := le_of_not_gt fun h => hx (hC x h)
      have hxy : 2*r ≤ dist x y.val := by linarith [dist_triangle x y.val z, hF y.val y.property]
      rw [centreWindow_zero hr hxy, mul_zero]
    calc
      _ = ∑ x ∈ C ∪ P.support, P x * centreWindow r x y.val :=
        Finset.sum_subset (Finset.subset_union_left : C ⊆ C ∪ P.support) fun x _ hx => hzero x hx
      _ = _ := (Finset.sum_subset (Finset.subset_union_right : P.support ⊆ C ∪ P.support) fun x _ hx => by
        rw [Finsupp.notMem_support_iff.mp hx, zero_mul]).symm

theorem exists_cosetScore_fit {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (P : X →₀ ℝ)
    (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1)
    (z : X) (F C : Finset X) [Nonempty F]
    (hF : ∀ y ∈ F, dist y z < 4*r) (hC : ∀ x, dist x z < 6*r → x ∈ C) :
    ∃ q ∈ probabilityWeights (Option C),
      IsMinOn (entropicObjective Λ (scoreTable r F C) (fun y : F => centreScore r P y.val))
        (probabilityWeights (Option C)) q ∧
      ∀ y : F, |scoreTable r F C q y - centreScore r P y.val| ≤
        (Real.log (2*Fintype.card F) + Real.log (Fintype.card (Option C)))/Λ := by
  obtain ⟨q₀,hq₀,he⟩ := scoreTable_feasible hr P hn hP z F C hF hC
  exact exists_entropy_fit hΛ (scoreTable r F C) _ hq₀ he

end Bost.LocallyCompact
