module

public import Bost.Almost.FieldSections
public import Bost.Lafforgue.Homotopy.Perturb

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.FieldPair

set_option backward.isDefEq.respectTransparency false

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (P : FieldPair Z)

abbrev fiberPair (z : Z) : BanachPair ℂ ℂ where
  Left := P.L.Fiber z
  Right := P.R.Fiber z
  left := ContinuousLinearMap.lsmul ℂ ℂ
  right := ContinuousLinearMap.lsmul ℂ ℂ
  pairing := P.pair z
  left_mul a b x := mul_smul a b x
  right_mul a b x := by change (a*b) • x = b • a • x; rw [mul_comm,mul_smul]
  pairing_left a x y := by change P.pair z (a • x) y = a*P.pair z x y; rw [map_smul,smul_apply,smul_eq_mul]
  pairing_right a x y := by change P.pair z x (a • y) = P.pair z x y*a; rw [map_smul,smul_eq_mul,mul_comm]
  pairing_bound := P.pair_le z

variable (T : ∀ z, (P.fiberPair z).Operator)
  (C : ℝ) (hC : 0 ≤ C) (hT : ∀ z, ‖T z‖ ≤ C)
  (hL : ∀ c : P.L.Core, ∀ z₀ ε, 0 < ε → ∃ d : P.L.Core, ∀ᶠ z in 𝓝 z₀, ‖(T z).1 (P.L.emb z c)-P.L.emb z d‖ < ε)
  (hR : ∀ c : P.R.Core, ∀ z₀ ε, 0 < ε → ∃ d : P.R.Core, ∀ᶠ z in 𝓝 z₀, ‖(T z).2 (P.R.emb z c)-P.R.emb z d‖ < ε)

def operator : P.toBanachPair.Operator :=
  (P.L.fieldOp (fun z => (T z).1) C hC (fun z => (norm_fst_le (T z)).trans (hT z)) hL,
   P.R.fieldOp (fun z => (T z).2) C hC (fun z => (norm_snd_le (T z)).trans (hT z)) hR)

@[simp] theorem operator_left_apply (x : P.L.sections) (z : Z) : ((P.operator T C hC hT hL hR).1 x).val z = (T z).1 (x.val z) := rfl
@[simp] theorem operator_right_apply (x : P.R.sections) (z : Z) : ((P.operator T C hC hT hL hR).2 x).val z = (T z).2 (x.val z) := rfl

theorem operator_module (hM : ∀ z, (P.fiberPair z).IsModuleOperator (T z)) : P.toBanachPair.IsModuleOperator (P.operator T C hC hT hL hR) where
  left_linear a y := Subtype.ext (lp.ext (funext fun z => map_smul (T z).1 (a z) (y.val z)))
  right_linear a x := Subtype.ext (lp.ext (funext fun z => map_smul (T z).2 (a z) (x.val z)))
  pairing y x := ContinuousMap.ext fun z => (hM z).pairing (y.val z) (x.val z)

omit [T2Space Z] in
theorem rankOne_field_left (x : P.R.sections) (y w : P.L.sections) (z : Z) :
    ((P.toBanachPair.rankOne x y).1 w).val z = ((P.fiberPair z).rankOne (x.val z) (y.val z)).1 (w.val z) := rfl

omit [T2Space Z] in
theorem rankOne_field_right (x w : P.R.sections) (y : P.L.sections) (z : Z) :
    ((P.toBanachPair.rankOne x y).2 w).val z = ((P.fiberPair z).rankOne (x.val z) (y.val z)).2 (w.val z) := rfl

variable (happrox : ∀ ε > 0, ∃ (n : ℕ) (x : Fin n → P.R.sections) (y : Fin n → P.L.sections),
  ∀ z, ‖T z-∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)‖ ≤ ε)

include happrox in
theorem operator_compact : P.operator T C hC hT hL hR ∈ P.toBanachPair.compactOperators := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,x,y,ha⟩ := happrox (ε/2) (half_pos hε)
  let S : P.toBanachPair.Operator := ∑ i, P.toBanachPair.rankOne (x i) (y i)
  refine ⟨S,Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨(x i,y i),rfl⟩),?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖((P.operator T C hC hT hL hR).1-S.1) w‖ ≤ ε/2*‖w‖
    apply P.L.norm_le_of_forall (by positivity)
    intro z
    change ‖P.L.evalSec z (((P.operator T C hC hT hL hR).1-S.1) w)‖ ≤ _
    have he : P.L.evalSec z (((P.operator T C hC hT hL hR).1-S.1) w) =
        ((T z-∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)).1) (w.val z) := by
      simp only [S,Prod.fst_sum,Prod.fst_sub,sub_apply,sum_apply,map_sub,map_sum]
      congr 1

    rw [he]
    exact (((T z-∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)).1).le_opNorm _).trans
      (mul_le_mul ((_root_.norm_fst_le _).trans (ha z)) (P.L.norm_apply_le w.val z) (norm_nonneg _) (by positivity))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖((P.operator T C hC hT hL hR).2-S.2) w‖ ≤ ε/2*‖w‖
    apply P.R.norm_le_of_forall (by positivity)
    intro z
    change ‖P.R.evalSec z (((P.operator T C hC hT hL hR).2-S.2) w)‖ ≤ _
    have he : P.R.evalSec z (((P.operator T C hC hT hL hR).2-S.2) w) =
        ((T z-∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)).2) (w.val z) := by
      simp only [S,Prod.snd_sum,Prod.snd_sub,sub_apply,sum_apply,map_sub,map_sum]
      congr 1

    rw [he]
    exact (((T z-∑ i, (P.fiberPair z).rankOne ((x i).val z) ((y i).val z)).2).le_opNorm _).trans
      (mul_le_mul ((_root_.norm_snd_le _).trans (ha z)) (P.R.norm_apply_le w.val z) (norm_nonneg _) (by positivity))

end Bost.Lafforgue.FieldPair
