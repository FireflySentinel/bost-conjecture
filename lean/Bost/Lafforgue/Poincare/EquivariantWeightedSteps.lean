module

public import Bost.Lafforgue.Poincare.EquivariantInterpolationSteps
public import Bost.Lafforgue.Poincare.TransposeActions

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

structure ShellSteps (ι : Type*) [Fintype ι] where
  cell : ι → Set V
  measurable_cell : ∀ i, MeasurableSet (cell i)
  disjoint_cells : Pairwise fun i j => Disjoint (cell i) (cell j)
  finite_measure : ∀ i, C.vol (cell i) ≠ ∞
  direction : ι → Lam V
  direction_norm : ∀ i, ‖direction i‖ = 1
  radius : ι → ℝ
  radius_error : ∀ i x, x ∈ cell i → |‖x‖-radius i| ≤ 1

variable {C} {ι : Type*} [Fintype ι]

theorem ShellSteps.wt_bounds (H : C.ShellSteps ι) (s : ℝ) (i : ι) (x : V) (hx : x ∈ H.cell i) :
    Real.exp (-(s*H.radius i)-|s|) ≤ wt s x ∧ wt s x ≤ Real.exp (-(s*H.radius i)+|s|) := by
  have he : |s*(‖x‖-H.radius i)| ≤ |s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (H.radius_error i x hx)
  obtain ⟨h₁,h₂⟩ := abs_le.1 he
  exact ⟨Real.exp_le_exp.2 (by linarith),Real.exp_le_exp.2 (by linarith)⟩

theorem ShellSteps.memLp (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) (c : ι → ℂ) :
    MemLp (fun x => wt s x • stepForm H.cell H.direction c x) p C.vol := by
  refine stepForm_weighted_memLp C.vol H.cell H.measurable_cell H.finite_measure H.direction c p hp
    (wt s) (sch_continuous_wt s).aestronglyMeasurable (fun i => Real.exp (-(s*H.radius i)+|s|)) (fun _ => (Real.exp_pos _).le) ?_
  intro i x hx
  rw [abs_of_nonneg (show 0 ≤ wt s x from (Real.exp_pos _).le)]
  exact (H.wt_bounds s i x hx).2

noncomputable def ShellSteps.wLp (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ι → ℂ) : C.wLp s p :=
  ⟨C.ambOf (stepForm H.cell H.direction c),C.p336_ambOf_mem_of_memLp (H.memLp s p Fact.out c)⟩

theorem ShellSteps.wLp_coe (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ι → ℂ) :
    (H.wLp s p c : C.Amb) = C.ambOf (stepForm H.cell H.direction c) := rfl

theorem ShellSteps.wLp_ae (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ι → ℂ) :
    ((H.wLp s p c : C.Amb) : V → Lam V) =ᵐ[C.vol] stepForm H.cell H.direction c :=
  C.pt_coe_ambOf (stepForm_aesm C.vol H.cell H.measurable_cell H.direction c)

noncomputable def ShellSteps.mass (H : C.ShellSteps ι) (s p : ℝ) (c : ι → ℂ) : ℝ :=
  ∑ i,(C.vol (H.cell i)).toReal * (‖c i‖^p*Real.exp (-(s*H.radius i*p)))

theorem ShellSteps.mass_nonneg (H : C.ShellSteps ι) (s p : ℝ) (c : ι → ℂ) :
    0 ≤ H.mass s p c := Finset.sum_nonneg fun i _ => by positivity

theorem ShellSteps.norm_rpow (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (c : ι → ℂ) :
    ‖H.wLp s p c‖^p.toReal = ∫ x, ‖wt s x • stepForm H.cell H.direction c x‖^p.toReal ∂C.vol := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [C.norm_wLp,eLpNorm_congr_ae ((H.wLp_ae s p c).mono fun x h => congrArg (fun v : Lam V => wt s x • v) h)]
  rw [(H.memLp s p Fact.out c).eLpNorm_eq_integral_rpow_norm hp0 hpt,ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_mul (integral_nonneg fun _ => by positivity),inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem ShellSteps.mass_bounds (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (c : ι → ℂ) :
    Real.exp (-|s| * p.toReal)*H.mass s p.toReal c ≤ ‖H.wLp s p c‖^p.toReal ∧
      ‖H.wLp s p c‖^p.toReal ≤ Real.exp (|s| * p.toReal)*H.mass s p.toReal c := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt
  rw [H.norm_rpow s hpt c]
  have he := stepForm_weighted_integral_bounds C.vol H.cell H.measurable_cell H.disjoint_cells H.finite_measure H.direction H.direction_norm c hp
    (wt s) (sch_continuous_wt s).aestronglyMeasurable (fun _ => (Real.exp_pos _).le)
    (fun i => Real.exp (-(s*H.radius i)-|s|)) (fun i => Real.exp (-(s*H.radius i)+|s|))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (fun i x hx => H.wt_bounds s i x hx)
  have h₁ : (∑ i,(C.vol (H.cell i)).toReal *((Real.exp (-(s*H.radius i)-|s|))^p.toReal*‖c i‖^p.toReal)) =
      Real.exp (-|s| * p.toReal)*H.mass s p.toReal c := by
    rw [ShellSteps.mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_mul]
    have h : (-(s*H.radius i)-|s|)*p.toReal = -(s*H.radius i*p.toReal)+(-|s| * p.toReal) := by ring
    rw [h,Real.exp_add]
    ring
  have h₂ : (∑ i,(C.vol (H.cell i)).toReal *((Real.exp (-(s*H.radius i)+|s|))^p.toReal*‖c i‖^p.toReal)) =
      Real.exp (|s| * p.toReal)*H.mass s p.toReal c := by
    rw [ShellSteps.mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_mul]
    have h : (-(s*H.radius i)+|s|)*p.toReal = -(s*H.radius i*p.toReal)+(|s| * p.toReal) := by ring
    rw [h,Real.exp_add]
    ring
  exact ⟨h₁ ▸ he.1,h₂ ▸ he.2⟩

theorem ShellSteps.norm_le_exp_of_mass_le_one (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (c : ι → ℂ) (hc : H.mass s p.toReal c ≤ 1) :
    ‖H.wLp s p c‖ ≤ Real.exp |s| := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.exp_pos _).le hp).1
  rw [← Real.exp_mul]
  exact (H.mass_bounds s hpt c).2.trans (by
    simpa using mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)

theorem ShellSteps.mass_le_exp_mul_norm (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (c : ι → ℂ) :
    H.mass s p.toReal c ≤ Real.exp (|s| * p.toReal)*‖H.wLp s p c‖^p.toReal := by
  have h := mul_le_mul_of_nonneg_left ((H.mass_bounds s hpt c).1) (Real.exp_pos (|s| * p.toReal)).le
  rwa [← mul_assoc,← Real.exp_add,show |s| * p.toReal+(-|s| * p.toReal)=0 by ring,Real.exp_zero,one_mul] at h

theorem ShellSteps.wLp_smul (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ι → ℂ) (a : ℂ) : H.wLp s p (a • c) = a • H.wLp s p c := by
  apply Subtype.ext
  change C.ambOf (stepForm H.cell H.direction (a • c)) = a • C.ambOf (stepForm H.cell H.direction c)
  rw [← C.pt_ambOf_smul a (stepForm_aesm C.vol H.cell H.measurable_cell H.direction c)]
  congr 1
  simp only [stepForm_as_sum,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

end Chart

end Bost.Lafforgue
