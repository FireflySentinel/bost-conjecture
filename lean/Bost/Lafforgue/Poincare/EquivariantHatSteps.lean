module

public import Bost.Lafforgue.Poincare.EquivariantWeightedSteps

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable {C : Chart V Q} {ι : Type*} [Fintype ι]

noncomputable def ShellSteps.hatWeight (H : C.ShellSteps ι) : Option ι → ℝ
  | none => 1
  | some i => (C.vol (H.cell i)).toReal

noncomputable def ShellSteps.hatRadius (H : C.ShellSteps ι) : Option ι → ℝ
  | none => 0
  | some i => H.radius i

noncomputable def ShellSteps.hatStep (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : Option ι → ℂ) : ℂ × C.wLp s p := (c none,H.wLp s p (fun i => c (some i)))

noncomputable def ShellSteps.hatMass (H : C.ShellSteps ι) (s p : ℝ) (c : Option ι → ℂ) : ℝ :=
  ∑ i,H.hatWeight i * (‖c i‖^p * Real.exp (-(s*H.hatRadius i*p)))

theorem ShellSteps.hatMass_eq (H : C.ShellSteps ι) (s p : ℝ) (c : Option ι → ℂ) :
    H.hatMass s p c = ‖c none‖^p+H.mass s p (fun i => c (some i)) := by
  rw [ShellSteps.hatMass,Fintype.sum_option]
  simp [ShellSteps.hatWeight,ShellSteps.hatRadius,ShellSteps.mass]

theorem ShellSteps.hatNorm_le_exp_of_mass_le_one (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (c : Option ι → ℂ) (hc : H.hatMass s p.toReal c ≤ 1) :
    ‖H.hatStep s p c‖ ≤ Real.exp |s| := by
  rw [H.hatMass_eq] at hc
  have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt
  have h1 : ‖c none‖^p.toReal ≤ 1 := (le_add_of_nonneg_right (H.mass_nonneg _ _ _)).trans hc
  have h2 : H.mass s p.toReal (fun i => c (some i)) ≤ 1 := by linarith [Real.rpow_nonneg (norm_nonneg (c none)) p.toReal]
  change max ‖c none‖ ‖H.wLp s p (fun i => c (some i))‖ ≤ _
  apply max_le
  · have h : ‖c none‖ ≤ 1 := (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hp).1 (by simpa only [Real.one_rpow] using h1)
    exact h.trans (Real.one_le_exp_iff.2 (abs_nonneg _))
  · exact H.norm_le_exp_of_mass_le_one s hpt _ h2

theorem ShellSteps.hatMass_le_norm (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (c : Option ι → ℂ) :
    H.hatMass s p.toReal c ≤ (1+Real.exp (|s| * p.toReal))*‖H.hatStep s p c‖^p.toReal := by
  rw [H.hatMass_eq]
  let x := H.hatStep s p c
  have h1 : ‖c none‖ ≤ ‖x‖ := le_max_left _ _
  have h2 : ‖H.wLp s p (fun i => c (some i))‖ ≤ ‖x‖ := le_max_right _ _
  calc
    _ ≤ ‖x‖^p.toReal + Real.exp (|s| * p.toReal)*‖x‖^p.toReal := by
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) h1 ENNReal.toReal_nonneg)
        ((H.mass_le_exp_mul_norm s hpt _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h2 ENNReal.toReal_nonneg) (Real.exp_pos _).le))
    _ = _ := by ring

theorem ShellSteps.wLp_sum [DecidableEq ι] (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ι → ℂ) :
    H.wLp s p c = ∑ i,c i • H.wLp s p (fun j => if j=i then 1 else 0) := by
  classical
  apply Subtype.ext
  rw [H.wLp_coe]
  rw [Submodule.coe_sum]
  have hraw (i : ι) : stepForm H.cell H.direction (fun j => if j=i then 1 else 0) = (H.cell i).indicator (fun _ => H.direction i) := by
    funext x
    unfold stepForm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hsm (i : ι) : ((c i • H.wLp s p (fun j => if j=i then 1 else 0) : C.wLp s p) : C.Amb) =
      C.ambOf (c i • (H.cell i).indicator (fun _ => H.direction i)) := by
    rw [Submodule.coe_smul]
    rw [H.wLp_coe]
    rw [hraw,C.pt_ambOf_smul _ (aestronglyMeasurable_const.indicator (H.measurable_cell i))]
  simp only [hsm]
  have he : C.ambOf (∑ i,c i • (H.cell i).indicator (fun _ => H.direction i)) =
      ∑ i,C.ambOf (c i • (H.cell i).indicator (fun _ => H.direction i)) := by
    generalize (Finset.univ : Finset ι) = S
    induction S using Finset.induction_on with
    | empty => simp [C.ambOf_zero]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,C.pt_ambOf_add,ih]
      · exact (aestronglyMeasurable_const.indicator (H.measurable_cell i)).const_smul _
      · exact Finset.aestronglyMeasurable_sum _ fun i _ => (aestronglyMeasurable_const.indicator (H.measurable_cell i)).const_smul _
  rw [stepForm_as_sum,he]

noncomputable def ShellSteps.hatAtom (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Option ι) :
    ℂ × C.wLp s p := by
  classical
  exact H.hatStep s p (fun j => if j=i then 1 else 0)

theorem ShellSteps.hatAtom_sum (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Option ι → ℂ) :
    H.hatStep s p c = ∑ i,c i • H.hatAtom s p i := by
  classical
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [ShellSteps.hatAtom,ShellSteps.hatStep,Prod.fst_sum,smul_eq_mul]
  · rw [Prod.snd_add,Prod.snd_sum]
    simp only [Prod.smul_snd]
    change H.wLp s p (fun i => c (some i)) = c none • H.wLp s p (fun i => if some i=none then 1 else 0) +
        ∑ i,c (some i) • H.wLp s p (fun j => if some j=some i then 1 else 0)
    simp only [reduceCtorEq,ite_false,Option.some.injEq]
    have h0 : H.wLp s p (fun _ => 0) = 0 := by
      apply Subtype.ext
      rw [H.wLp_coe,Submodule.coe_zero,← C.ambOf_zero]
      congr 1
      funext x
      simp [stepForm]
    rw [h0,smul_zero,zero_add]
    exact H.wLp_sum s p _

theorem ShellSteps.hatStep_embed_independent (H : C.ShellSteps ι) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (c : Option ι → ℂ) : C.hatEmbed s p (H.hatStep s p c) = C.hatEmbed t q (H.hatStep t q c) := by
  rw [C.hatEmbed_apply,C.hatEmbed_apply]
  apply Prod.ext
  · rfl
  · change (H.wLp s p (fun i => c (some i)) : C.Amb) = (H.wLp t q (fun i => c (some i)) : C.Amb)
    rw [H.wLp_coe,H.wLp_coe]

theorem ShellSteps.hatAtom_embed_independent (H : C.ShellSteps ι) (s t : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (i : Option ι) : C.hatEmbed s p (H.hatAtom s p i) = C.hatEmbed t q (H.hatAtom t q i) := by
  classical
  unfold ShellSteps.hatAtom
  apply H.hatStep_embed_independent

theorem ShellSteps.hatStep_smul (H : C.ShellSteps ι) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : Option ι → ℂ) (a : ℂ) : H.hatStep s p (a • c) = a • H.hatStep s p c := by
  exact Prod.ext rfl (H.wLp_smul s p (fun i => c (some i)) a)

noncomputable def stepNormalization (s p : ℝ) : ℝ := (1+Real.exp (|s| * p))^(p⁻¹)

theorem stepNormalization_pos (s p : ℝ) : 0 < stepNormalization s p := Real.rpow_pos_of_pos (by positivity) _

theorem stepNormalization_rpow (s : ℝ) {p : ℝ} (hp : 0 < p) :
    stepNormalization s p ^ p = 1+Real.exp (|s| * p) := by
  rw [stepNormalization,← Real.rpow_mul (by positivity),inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem ShellSteps.normalizedMass_le_one (H : C.ShellSteps ι) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (c : Option ι → ℂ) (hx : H.hatStep s p c ≠ 0) :
    let D := stepNormalization s p.toReal * ‖H.hatStep s p c‖
    ∑ i,H.hatWeight i * ‖(c i/D)*(Real.exp (-(s*H.hatRadius i)):ℂ)‖^p.toReal ≤ 1 := by
  dsimp only
  let D := stepNormalization s p.toReal * ‖H.hatStep s p c‖
  have hD : 0 < D := mul_pos (stepNormalization_pos _ _) (norm_pos_iff.2 hx)
  have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt
  have hDpow : D^p.toReal = (1+Real.exp (|s| * p.toReal))*‖H.hatStep s p c‖^p.toReal := by
    rw [show D = stepNormalization s p.toReal*‖H.hatStep s p c‖ from rfl,
      Real.mul_rpow (stepNormalization_pos _ _).le (norm_nonneg _),stepNormalization_rpow _ hp]
  have he (i : Option ι) :
      H.hatWeight i * ‖(c i/D)*(Real.exp (-(s*H.hatRadius i)):ℂ)‖^p.toReal =
        (D^p.toReal)⁻¹ * (H.hatWeight i*(‖c i‖^p.toReal*Real.exp (-(s*H.hatRadius i*p.toReal)))) := by
    rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hD.le,abs_of_nonneg (Real.exp_pos _).le,Real.mul_rpow (div_nonneg (norm_nonneg _) hD.le) (Real.exp_pos _).le,
      Real.div_rpow (norm_nonneg _) hD.le,← Real.exp_mul]
    rw [show -(s*H.hatRadius i)*p.toReal = -(s*H.hatRadius i*p.toReal) by ring]
    ring
  change (∑ i,H.hatWeight i * ‖(c i/D)*(Real.exp (-(s*H.hatRadius i)):ℂ)‖^p.toReal) ≤ 1
  simp only [he,← Finset.mul_sum]
  change (D^p.toReal)⁻¹ * H.hatMass s p.toReal c ≤ 1
  rw [← div_eq_inv_mul,div_le_iff₀ (Real.rpow_pos_of_pos hD _),one_mul,hDpow]
  exact H.hatMass_le_norm s hpt c


end Chart

end Bost.Lafforgue
