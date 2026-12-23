module

public import Bost.Analytic.HilbertModuleComplete
public import OAI.Analysis.JiangSu.CentralSequences.QuasicentralFinite

@[expose] public section

noncomputable section
open Set
open scoped CStarAlgebra ComplexOrder

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)

local notation "D" => M.adjointable

def compactIdeal : TwoSidedIdeal D :=
  TwoSidedIdeal.mk' {T | T.val ∈ M.compactOperators}
    M.compactOperators.zero_mem
    (fun hT hS => M.compactOperators.add_mem hT hS)
    (fun hT => M.compactOperators.neg_mem hT)
    (fun {T _} hS => M.adjointable_mul_mem_compact T hS)
    (fun {_ S} hT => M.mul_adjointable_mem_compact S hT)

@[simp] theorem mem_compactIdeal (T : D) : T ∈ M.compactIdeal ↔ T.val ∈ M.compactOperators :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T

private theorem adjointableRankOne_star (x y : M.V) : star (M.adjointableRankOne x y) = M.adjointableRankOne y x := by
  apply Subtype.ext
  exact (M.isAdjoint_star (M.adjointableRankOne x y)).unique (M.isAdjoint_rankOne x y)

theorem star_mem_compactIdeal {T : D} (hT : T ∈ M.compactIdeal) : star T ∈ M.compactIdeal := by
  rw [M.mem_compactIdeal] at hT ⊢
  let W := Submodule.span ℂ (range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2)
  have hW : ∀ Z ∈ W, (star Z).val ∈ M.compactOperators := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨⟨x,y⟩,rfl⟩ := hZ
      rw [M.adjointableRankOne_star]
      exact M.rankOne_mem_compact y x
    | zero =>
      rw [star_zero]
      exact M.compactOperators.zero_mem
    | add x y _ _ hx hy =>
      rw [star_add]
      exact M.compactOperators.add_mem hx hy
    | smul r x _ hx =>
      rw [star_smul]
      exact M.compactOperators.smul_mem (star r) hx
  exact closure_minimal hW (M.isClosed_compactOperators.preimage (continuous_subtype_val.comp continuous_star))
    ((M.mem_closure_adjointableRankOne T).mpr hT)

def compactClosedStarIdeal : OAI.Pureness.ClosedStarIdeal D where
  ideal := M.compactIdeal
  star_mem := M.star_mem_compactIdeal
  isClosed := by
    have h : (M.compactIdeal : Set D) = Subtype.val ⁻¹' (M.compactOperators : Set (M.V →L[ℂ] M.V)) :=
      Set.ext (fun T => M.mem_compactIdeal T)
    rw [h]
    exact M.isClosed_compactOperators.preimage continuous_subtype_val

local instance : PartialOrder D := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _

theorem exists_quasicentralCompactContraction (F W : Finset D)
    (hW : ∀ w ∈ W, w.val ∈ M.compactOperators) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : D, e.val ∈ M.compactOperators ∧ 0 ≤ e ∧ e ≤ 1 ∧
      (∀ w ∈ W, ‖w-e*w‖ ≤ ε) ∧ (∀ a ∈ F, ‖a*e-e*a‖ < ε) := by
  obtain ⟨e,he,hpos,hc,hW',hF⟩ := OAI.Quasicentral.exists_quasicentral_contraction M.compactClosedStarIdeal F W
    (fun w hw => (M.mem_compactIdeal w).mpr (hW w hw)) hε
  exact ⟨e,(M.mem_compactIdeal e).mp he,hpos,hc,hW',hF⟩

theorem exists_quasicentralCompactSequence (a w : ℕ → D) (hw : ∀ n, (w n).val ∈ M.compactOperators) :
    ∃ e : ℕ → D, (∀ n, (e n).val ∈ M.compactOperators ∧ 0 ≤ e n ∧ e n ≤ 1) ∧
      (∀ j, Filter.Tendsto (fun n => ‖w j - e n * w j‖) Filter.atTop (nhds 0)) ∧
      (∀ j, Filter.Tendsto (fun n => ‖a j * e n - e n * a j‖) Filter.atTop (nhds 0)) := by
  classical
  let ε (n : ℕ) : ℝ := 1 / (n+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have h (n : ℕ) := M.exists_quasicentralCompactContraction ((Finset.range (n+1)).image a) ((Finset.range (n+1)).image w)
    (fun x hx => by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx; exact hw j) (hε n)
  choose e he hp hc hW hF using h
  refine ⟨e, fun n => ⟨he n,hp n,hc n⟩, ?_, ?_⟩
  · intro j
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [Filter.eventually_ge_atTop j] with n hn
    exact hW n (w j) (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩)
  · intro j
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [Filter.eventually_ge_atTop j] with n hn
    exact (hF n (a j) (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩)).le

end Bost.Analytic.HilbertModule
