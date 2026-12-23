module

public import Bost.Amenable.HigsonKasparovBottApproximants
public import Bost.Amenable.HigsonKasparovRealCoordinates

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

theorem norm_bottOp (x : StageSpace m) : ‖bottOp x‖ = bottRadius x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (bottRadius_nonneg x)).mp
  rw [pow_two,← CStarRing.norm_star_mul_self,(isSelfAdjoint_bottOp x).star_eq,bottOp_sq,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_one,mul_one]

theorem norm_clOp (v : Vec m) : ‖clOp v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp
  rw [pow_two,← CStarRing.norm_star_mul_self,star_clOp,clOp_sq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),norm_one,mul_one]

def bottWeight (x : StageSpace m) : ℝ := Real.sqrt (1+(bottRadius x)^2)

theorem bottWeight_pos (x : StageSpace m) : 0 < bottWeight x := Real.sqrt_pos.mpr (by positivity)

theorem one_le_bottWeight (x : StageSpace m) : 1 ≤ bottWeight x := by
  rw [bottWeight,Real.le_sqrt (by norm_num) (by positivity),one_pow]
  linarith [sq_nonneg (bottRadius x)]

theorem bottRadius_le_weight (x : StageSpace m) : bottRadius x ≤ bottWeight x := by
  rw [bottWeight,Real.le_sqrt (bottRadius_nonneg x) (by positivity)]
  linarith

def normalizedBott (x : StageSpace m) : SpinOps m := (bottWeight x)⁻¹ • bottOp x

theorem continuous_normalizedBott (m : ℕ) : Continuous (normalizedBott (m:=m)) := by
  have h : Continuous (bottWeight (m:=m)) := (continuous_const.add ((continuous_bottRadius m).pow 2)).sqrt
  exact (h.inv₀ (fun x => (bottWeight_pos x).ne')).smul (continuous_bottOp m)

theorem norm_normalizedBott_le (x : StageSpace m) : ‖normalizedBott x‖ ≤ 1 := by
  rw [normalizedBott,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (bottWeight_pos x).le),
    norm_bottOp]
  exact (inv_mul_le_iff₀ (bottWeight_pos x)).mpr (by simpa only [mul_one] using bottRadius_le_weight x)

theorem bottWeight_lipschitz (x y : StageSpace m) :
    |bottWeight x-bottWeight y| ≤ |bottRadius x-bottRadius y| := by
  have h₁ := bottRadius_le_weight x
  have h₂ := bottRadius_le_weight y
  have hs₁ : (bottWeight x)^2=1+(bottRadius x)^2 := Real.sq_sqrt (by positivity)
  have hs₂ : (bottWeight y)^2=1+(bottRadius y)^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < bottWeight x+bottWeight y := add_pos (bottWeight_pos x) (bottWeight_pos y)
  have he : (bottWeight x-bottWeight y)*(bottWeight x+bottWeight y) =
    (bottRadius x-bottRadius y)*(bottRadius x+bottRadius y) := by nlinarith
  have he' := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (add_nonneg (bottRadius_nonneg x) (bottRadius_nonneg y))] at he'
  apply le_of_mul_le_mul_right _ hs
  rw [he']
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg _)

theorem normalizedBott_difference_bound (x y : StageSpace m) :
    ‖normalizedBott x-normalizedBott y‖ ≤ 2*‖bottOp x-bottOp y‖/(bottWeight x) := by
  let a := bottWeight x
  let b := bottWeight y
  have ha : 0 < a := bottWeight_pos x
  have hb : 0 < b := bottWeight_pos y
  have he : normalizedBott x-normalizedBott y =
      a⁻¹ • (bottOp x-bottOp y)+(a⁻¹-b⁻¹) • bottOp y := by
    change a⁻¹ • bottOp x-b⁻¹ • bottOp y =
      a⁻¹ • (bottOp x-bottOp y)+(a⁻¹-b⁻¹) • bottOp y
    apply ContinuousLinearMap.ext
    intro z
    change a⁻¹ • bottOp x z-b⁻¹ • bottOp y z = a⁻¹ • (bottOp x z-bottOp y z)+(a⁻¹-b⁻¹) • bottOp y z
    rw [smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),norm_bottOp y]
  have hd : |a-b| ≤ ‖bottOp x-bottOp y‖ := by
    refine (bottWeight_lipschitz x y).trans ?_
    rw [← norm_bottOp x,← norm_bottOp y]
    exact abs_norm_sub_norm_le (bottOp x) (bottOp y)
  have hi : |a⁻¹-b⁻¹| = |a-b|/(a*b) := by
    rw [inv_sub_inv ha.ne' hb.ne',abs_div,abs_mul,abs_of_pos ha,abs_of_pos hb,abs_sub_comm]
  rw [hi]
  have hterm : |a-b|/(a*b)*bottRadius y ≤ a⁻¹*‖bottOp x-bottOp y‖ := by
    have hb' : bottRadius y ≤ b := bottRadius_le_weight y
    have hpos : 0 < a*b := mul_pos ha hb
    calc
      _ ≤ ‖bottOp x-bottOp y‖/(a*b)*b :=
        mul_le_mul (div_le_div_of_nonneg_right hd hpos.le) hb' (bottRadius_nonneg y) (by positivity)
      _ = _ := by field_simp
  have hsum := add_le_add (le_refl (a⁻¹*‖bottOp x-bottOp y‖)) hterm
  refine hsum.trans_eq ?_
  ring

end Bost.Amenable.HigsonKasparov
