module

public import Bost.KK.RealCStar.Sqrt
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.RealCStar

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem continuous_sqrtSeq (n : ℕ) : Continuous fun x : D => sqrtSeq x n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_id.add (ih.mul ih)).const_smul _

theorem sqrtSeq_uniform : TendstoUniformlyOn (fun (n : ℕ) (x : D) => sqrtSeq x n) sqrtLim atTop
    {x : D | ‖x‖ ≤ 1} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have ht := tendsto_sum_nat_add (fun n => sqrtScal (n+1)-sqrtScal n)
  have he := Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [he] with n hn x hx
  rw [dist_eq_norm] at hn
  have hd := dist_le_tsum_of_dist_le_of_tendsto (fun n => sqrtScal (n+1)-sqrtScal n)
    (f := sqrtSeq x) (fun n => by rw [dist_comm,dist_eq_norm]; exact norm_sqrtSeq_succ_sub hx n)
    summable_sqrtScal_sub (tendsto_sqrtSeq hx) n
  rw [dist_comm]
  refine hd.trans_lt ?_
  have hEq : (∑' m : ℕ, (sqrtScal (n+m+1)-sqrtScal (n+m))) =
      (∑' m : ℕ, (sqrtScal (m+n+1)-sqrtScal (m+n))) := tsum_congr (fun m => by rw [Nat.add_comm n m])
  rw [hEq]
  exact (le_abs_self _).trans_lt (by simpa only [sub_zero,Real.norm_eq_abs] using hn)

theorem continuousOn_sqrtLim : ContinuousOn (sqrtLim (R := D)) {x : D | ‖x‖ ≤ 1} :=
  sqrtSeq_uniform.continuousOn ((Eventually.of_forall fun n => (continuous_sqrtSeq n).continuousOn).frequently)

theorem sqrtLim_zero : sqrtLim (0 : D) = 0 := by
  have h (n : ℕ) : sqrtSeq (0 : D) n = 0 := by induction n with
    | zero => rfl
    | succ n ih => simp [sqrtSeq,ih]
  have hT : Tendsto (sqrtSeq (0 : D)) atTop (𝓝 (0 : D)) := by
    rw [show sqrtSeq (0:D) = (fun _ : ℕ => (0 : D)) from funext h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_sqrtSeq (by simp : ‖(0 : D)‖ ≤ 1)) hT

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [CompleteSpace D] [CompleteSpace R] in
theorem map_sqrtSeq (φ : D →ₐ[ℝ] R) (x : D) (n : ℕ) : φ (sqrtSeq x n) = sqrtSeq (φ x) n := by
  induction n with
  | zero => exact map_zero φ
  | succ n ih => simp [sqrtSeq,ih]

theorem map_sqrtLim (φ : D →ₐ[ℝ] R) (hφ : Continuous φ) {x : D} (hx : ‖x‖ ≤ 1)
    (hφx : ‖φ x‖ ≤ 1) : φ (sqrtLim x) = sqrtLim (φ x) := by
  apply tendsto_nhds_unique (hφ.continuousAt.tendsto.comp (tendsto_sqrtSeq hx))
  exact (tendsto_sqrtSeq hφx).congr (fun n => (map_sqrtSeq φ x n).symm)

def inverseSqrtOneSub (x : D) : D := (1 - sqrtLim x) * Ring.inverse (1-x)

theorem inverseSqrtOneSub_zero : inverseSqrtOneSub (0 : D) = 1 := by simp [inverseSqrtOneSub,sqrtLim_zero]

theorem continuousOn_inverseSqrtOneSub : ContinuousOn (inverseSqrtOneSub (D := D)) {x : D | ‖x‖ < 1} := by
  unfold inverseSqrtOneSub
  have hle : {x : D | ‖x‖ < 1} ⊆ {x : D | ‖x‖ ≤ 1} := fun x hx => (show ‖x‖ < 1 from hx).le
  refine (continuousOn_const.sub (continuousOn_sqrtLim.mono hle)).mul ?_
  intro x hx
  have hU : IsUnit (1-x) := isUnit_one_sub_of_norm_lt_one hx
  have hC := NormedRing.inverse_continuousAt hU.unit
  rw [hU.unit_spec] at hC
  exact (hC.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt

theorem inverseSqrtOneSub_mul_self (x : D) (hx : ‖x‖ < 1) :
    inverseSqrtOneSub x * inverseSqrtOneSub x * (1-x) = 1 := by
  let S := 1-sqrtLim x
  let U := Ring.inverse (1-x)
  have hSS : S*S=1-x := one_sub_sqrtLim_mul_self hx.le
  have hU := isUnit_one_sub_of_norm_lt_one hx
  have hSU : Commute S U := by
    have hC : Commute S (1-x) := hSS ▸ (Commute.refl S).mul_right (Commute.refl S)
    have hC' : Commute S (hU.unit : D) := by rw [hU.unit_spec]; exact hC
    have h := hC'.units_inv_right
    have he : U = ↑hU.unit⁻¹ := (congrArg Ring.inverse hU.unit_spec).symm.trans (Ring.inverse_unit hU.unit)
    rw [he]
    exact h
  change S*U*(S*U)*(1-x)=1
  calc S*U*(S*U)*(1-x) = S*(U*S)*U*(1-x) := by noncomm_ring
    _ = S*S*(U*(U*(1-x))) := by rw [hSU.symm.eq]; noncomm_ring
    _ = 1 := by rw [Ring.inverse_mul_cancel _ hU,mul_one,hSS,Ring.mul_inverse_cancel _ hU]

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem commute_inverse_of_unit {x y : D} (h : Commute x y) (hu : IsUnit y) :
    Commute x (Ring.inverse y) := by
  have h' : Commute x (hu.unit : D) := by rw [hu.unit_spec]; exact h
  have he : Ring.inverse y = ↑hu.unit⁻¹ := (congrArg Ring.inverse hu.unit_spec).symm.trans (Ring.inverse_unit hu.unit)
  rw [he]
  exact h'.units_inv_right

theorem commute_inverseSqrtOneSub {x y : D} (hx : ‖x‖ < 1) (h : Commute y x) :
    Commute y (inverseSqrtOneSub x) :=
  ((Commute.one_right y).sub_right (commute_sqrtLim hx.le h)).mul_right
    (commute_inverse_of_unit ((Commute.one_right y).sub_right h) (isUnit_one_sub_of_norm_lt_one hx))

theorem inverseSqrtOneSub_sa [StarRing D] [StarModule ℝ D] [ContinuousStar D]
    {x : D} (hx : ‖x‖ < 1) (h : IsSelfAdjoint x) : IsSelfAdjoint (inverseSqrtOneSub x) := by
  let S := 1-sqrtLim x
  have hS : IsSelfAdjoint S := (IsSelfAdjoint.one D).sub (isSelfAdjoint_sqrtLim hx.le h)
  have hU : IsSelfAdjoint (Ring.inverse (1-x)) := ((IsSelfAdjoint.one D).sub h).ringInverse
  have hC : Commute S (1-x) := (one_sub_sqrtLim_mul_self hx.le) ▸ (Commute.refl S).mul_right (Commute.refl S)
  rw [IsSelfAdjoint,inverseSqrtOneSub,show 1-sqrtLim x = S from rfl,star_mul,hS.star_eq,hU.star_eq]
  exact (commute_inverse_of_unit hC (isUnit_one_sub_of_norm_lt_one hx)).symm.eq

omit [CompleteSpace D] [CompleteSpace R] in
theorem map_inverse_of_isUnit (φ : D →ₐ[ℝ] R) (x : D) (hx : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) := by
  have he : Ring.inverse x = ↑hx.unit⁻¹ := (congrArg Ring.inverse hx.unit_spec).symm.trans (Ring.inverse_unit hx.unit)
  have hm : ↑(Units.map φ.toMonoidHom hx.unit) = φ x := congrArg φ hx.unit_spec
  calc φ (Ring.inverse x) = φ ↑hx.unit⁻¹ := congrArg φ he
    _ = Ring.inverse ↑(Units.map φ.toMonoidHom hx.unit) := (Ring.inverse_unit (Units.map φ.toMonoidHom hx.unit)).symm
    _ = _ := congrArg Ring.inverse hm

theorem map_inverseSqrtOneSub (φ : D →ₐ[ℝ] R) (hφ : Continuous φ) {x : D} (hx : ‖x‖ < 1)
    (hφx : ‖φ x‖ < 1) : φ (inverseSqrtOneSub x) = inverseSqrtOneSub (φ x) := by
  simp only [inverseSqrtOneSub,map_mul,map_sub,map_one,map_sqrtLim φ hφ hx.le hφx.le,
    map_inverse_of_isUnit φ (1-x) (isUnit_one_sub_of_norm_lt_one hx)]

end Bost.KK.RealCStar
