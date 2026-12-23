module

public import Bost.KK.Bott11.Osc.Resolvent
public import Bost.KK.Bott11.Osc.Family
public import Bost.KK.BottResolventPositive

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology
open ContinuousLinearMap MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

theorem cutoff_basis (b : ℝ) (i : Index) :
    BottResolvent.cutoff (𝕜 := ℝ) rFamily b (basis i) =
      (2 / Real.pi * (Real.arctan (b / Real.sqrt (1 + energy i)) / Real.sqrt (1 + energy i))) •
        diracBasis i := by
  let d := Real.sqrt (1 + energy i)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith [energy_nonneg i])
  have hd2 : d ^ 2 = 1 + energy i := Real.sq_sqrt (by linarith [energy_nonneg i])
  rw [BottResolvent.cutoff_apply _ continuous_rFamily]
  have h (t : ℝ) : rFamily t (basis i) = (1 / d ^ 2 * (1 + (t / d) ^ 2)⁻¹) • diracBasis i := by
    rw [rFamily, resolventD_basis, lam_sq]
    congr 1
    have hh : d ^ 2 * (1 + (t / d) ^ 2) = 1 + t ^ 2 + energy i := by
      field_simp
      nlinarith
    rw [← hh, mul_inv, one_div]
  simp only [h]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) hd.ne', zero_div,
    integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
  change (2 / Real.pi : ℝ) • ((1 / d ^ 2 * (d • Real.arctan (b / d))) • diracBasis i) =
    (2 / Real.pi * (Real.arctan (b / d) / d)) • diracBasis i
  rw [smul_smul, smul_eq_mul]
  congr 1
  field_simp

theorem norm_cutoff_le (b : ℝ) (hb : 0 ≤ b) :
    ‖BottResolvent.cutoff (𝕜 := ℝ) rFamily b‖ ≤ 2 := by
  let g (t : ℝ) : ℝ := 2 / Real.pi * (Real.arctan (b / Real.sqrt (1 + t)) / Real.sqrt (1 + t))
  have hg : ∀ t, 0 ≤ t → Real.sqrt t * |g t| ≤ 1 := by
    intro t ht
    have hd : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
    have hA : 0 ≤ Real.arctan (b / Real.sqrt (1 + t)) :=
      Real.arctan_nonneg.mpr (div_nonneg hb hd.le)
    have hB : 2 / Real.pi * Real.arctan (b / Real.sqrt (1 + t)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (b / Real.sqrt (1 + t))).le
        (by positivity : 0 ≤ 2 / Real.pi)
      refine h.trans_eq ?_
      field_simp
    have hC : Real.sqrt t / Real.sqrt (1 + t) ≤ 1 :=
      (div_le_one hd).mpr (Real.sqrt_le_sqrt (by linarith))
    have e : Real.sqrt t * |g t| = (2 / Real.pi * Real.arctan (b / Real.sqrt (1 + t))) *
        (Real.sqrt t / Real.sqrt (1 + t)) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hA hd.le))]
      change Real.sqrt t * (2 / Real.pi * (Real.arctan (b / Real.sqrt (1 + t)) /
        Real.sqrt (1 + t))) = _
      ring
    rw [e]
    exact (mul_le_mul hB hC (div_nonneg (Real.sqrt_nonneg _) hd.le) zero_le_one).trans_eq
      (one_mul 1)
  let P : Profile := ⟨g, 1, zero_le_one, hg⟩
  have e : BottResolvent.cutoff (𝕜 := ℝ) rFamily b = ladder P := by
    refine ext_basis fun i => ?_
    rw [cutoff_basis, ladder_basis_dirac]
  rw [e]
  exact (norm_ladder_le P).trans_eq one_add_one_eq_two

theorem cutoff_strong (x : HZ) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (𝕜 := ℝ) rFamily b x) atTop (𝓝 (operator x)) := by
  have hbasis (i : Index) : Tendsto (fun b : ℝ =>
      BottResolvent.cutoff (𝕜 := ℝ) rFamily b (basis i)) atTop (𝓝 (operator (basis i))) := by
    have hd : 0 < Real.sqrt (1 + energy i) :=
      Real.sqrt_pos.mpr (by linarith [energy_nonneg i])
    have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hd)
    have h' := ((h.div_const (Real.sqrt (1 + energy i))).const_mul (2 / Real.pi)).smul_const
      (diracBasis i)
    have e : 2 / Real.pi * (Real.pi / 2 / Real.sqrt (1 + energy i)) =
        (Real.sqrt (1 + energy i))⁻¹ := by
      field_simp
    rw [e] at h'
    have eF : operator (basis i) = (Real.sqrt (1 + energy i))⁻¹ • diracBasis i :=
      ladder_basis_dirac boundedProfile i
    rw [eF]
    simpa only [cutoff_basis, Function.comp_def, id_eq] using h'
  have hspan (y : HZ) (hy : y ∈ Submodule.span ℝ (Set.range basis)) : Tendsto (fun b : ℝ =>
      BottResolvent.cutoff (𝕜 := ℝ) rFamily b y) atTop (𝓝 (operator y)) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hbasis i
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul c y _ hy => simpa only [map_smul] using hy.const_smul c
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / (3 * (2 + ‖operator‖)) := by positivity
  have hx : x ∈ closure (Submodule.span ℝ (Set.range basis) : Set HZ) := by
    rw [← Submodule.topologicalClosure_coe, basis_dense]
    exact Set.mem_univ x
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx _ hδ
  rw [dist_eq_norm] at hxy
  filter_upwards [Metric.tendsto_nhds.mp (hspan y hy) (ε / 3) (by positivity),
    eventually_ge_atTop (0 : ℝ)] with b hb hb0
  rw [dist_eq_norm] at hb ⊢
  have h1 := (BottResolvent.cutoff (𝕜 := ℝ) rFamily b).le_of_opNorm_le (norm_cutoff_le b hb0)
    (x - y)
  have h2 := operator.le_opNorm (y - x)
  have e : BottResolvent.cutoff (𝕜 := ℝ) rFamily b x - operator x =
      BottResolvent.cutoff (𝕜 := ℝ) rFamily b (x - y) +
        (BottResolvent.cutoff (𝕜 := ℝ) rFamily b y - operator y) + operator (y - x) := by
    rw [map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_sub_rev y x] at h2
  have h3 : (2 + ‖operator‖) * ‖x - y‖ < ε / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hxy
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3)]
    nlinarith
  nlinarith

def correction : HZ →L[ℝ] HZ := (4 : ℝ) • ((2 / Real.pi) • ∫ t in Set.Ioi 0, qFamily t)

theorem correction_compact : IsCompactOperator correction := by
  have h := BottResolvent.integral_compact (𝕜 := ℝ) qFamily integrable_qFamily continuous_qFamily
    (fun t => resolvent_compact (lam t) (lam_pos t))
  exact (h.smul (2 / Real.pi)).smul (4 : ℝ)

theorem operator_positive :
    (clifford * operator + operator * clifford + correction).IsPositive := by
  have h := BottResolvent.bounded_transform_positive (𝕜 := ℝ) clifford qFamily rFamily operator 4
    continuous_qFamily continuous_rFamily integrable_qFamily cutoff_strong (fun t => by
      rw [RCLike.ofReal_real_eq_id]
      exact resolvent_positive (lam t) (lam_pos t))
  rw [RCLike.ofReal_real_eq_id] at h
  exact h

end Bost.KK.Bott11.Osc
