module

public import Bost.Analytic.HilbertModuleDominatedLimit
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

@[expose] public section

noncomputable section
open ContinuousLinearMap
open scoped CStarAlgebra

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (M : HilbertModule ℂ B)

local notation "D" => M.adjointable
local instance hilbertPositiveOrder : PartialOrder D := CStarAlgebra.spectralOrder D
local instance hilbertPositiveStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D

theorem nonneg_iff_inner_apply_nonneg (T : D) (hT : IsSelfAdjoint T) :
    0 ≤ T ↔ ∀ x : M.V, 0 ≤ M.inner x (T.val x) := by
  refine ⟨fun h x => M.inner_apply_nonneg_of_nonneg T h x,fun h => ?_⟩
  let S := T⁻
  let R := CFC.sqrt S
  have hS : 0 ≤ S := CFC.negPart_nonneg T
  have hSstar : star S = S := (IsSelfAdjoint.of_nonneg hS).star_eq
  have hR : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).star_eq
  have hR₂ : R*R = S := CFC.sqrt_mul_sqrt_self _ hS
  have hTS : T*S = -(S*S) := by
    conv_lhs => rw [← CFC.posPart_sub_negPart T hT]
    rw [sub_mul, CFC.posPart_mul_negPart, zero_sub]
  have hRS : R*S = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have hp : 0 ≤ M.inner (S.val x) (T.val (S.val x)) := h (S.val x)
    have he : T.val (S.val x) = -S.val (S.val x) :=
      congrArg (fun U : D => U.val x) hTS
    rw [he,show M.inner (S.val x) (-S.val (S.val x)) = -M.inner (S.val x) (S.val (S.val x)) from
      map_neg (M.innerLinear (S.val x)) _] at hp
    have ha := M.isAdjoint_star R (S.val x) (R.val (S.val x))
    rw [hR] at ha
    change M.inner ((R*S).val x) ((R*S).val x) = M.inner (S.val x) ((R*R).val (S.val x)) at ha
    rw [hR₂] at ha
    have hUpper : M.inner ((R*S).val x) ((R*S).val x) ≤ 0 := ha.symm ▸ neg_nonneg.mp hp
    have hLower : 0 ≤ M.inner ((R*S).val x) ((R*S).val x) := by
      obtain ⟨b,hb⟩ := M.inner_positive ((R*S).val x)
      rw [hb]
      exact star_mul_self_nonneg b
    have hZero := le_antisymm hUpper hLower
    have hn : ‖(R*S).val x‖^2 = 0 := ((M.inner_norm _).symm.trans (by rw [hZero,norm_zero]))
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((R*S).val x)])
  have hS₂ : S*S = 0 := calc
    _ = (R*R)*S := congrArg (· * S) hR₂.symm
    _ = R*(R*S) := mul_assoc _ _ _
    _ = 0 := by rw [hRS,mul_zero]
  have hn : ‖S‖*‖S‖ = 0 := by rw [← CStarRing.norm_star_mul_self,hSstar,hS₂,norm_zero]
  exact (CFC.negPart_eq_zero_iff T hT).mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

theorem adjointableRankOne_self_nonneg (x : M.V) : 0 ≤ M.adjointableRankOne x x := by
  let R := M.adjointableRankOne x x
  have hR : IsSelfAdjoint R := by
    apply Subtype.ext
    exact (M.isAdjoint_star R).unique (M.isAdjoint_rankOne x x)
  apply (M.nonneg_iff_inner_apply_nonneg R hR).mpr
  intro y
  change 0 ≤ M.inner y (M.right (M.inner x y) x)
  rw [M.inner_right, ← M.inner_star x y]
  exact star_mul_self_nonneg _

omit [PartialOrder B] [StarOrderedRing B] in
theorem adjointableRankOne_conjugate (S : D) (x y : M.V) :
    S*M.adjointableRankOne x y*star S = M.adjointableRankOne (S.val x) (S.val y) := by
  apply Subtype.ext
  change (S.val * M.rankOne x y) * (star S).val = M.rankOne (S.val x) (S.val y)
  rw [M.adjointable_mul_rankOne,M.rankOne_mul_adjointable,star_star]

omit [PartialOrder B] [StarOrderedRing B] in
theorem adjointableRankOne_smul_self (z : ℂ) (x : M.V) :
    M.adjointableRankOne (z • x) (z • x) = (star z*z) • M.adjointableRankOne x x := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  change M.right (M.inner (z • x) y) (z • x) = (star z*z) • M.right (M.inner x y) x
  rw [M.inner_smul_left,map_smul (M.right (star z • M.inner x y)),map_smul M.right,
    smul_apply,smul_smul,mul_comm z (star z)]

end Bost.Analytic.HilbertModule
