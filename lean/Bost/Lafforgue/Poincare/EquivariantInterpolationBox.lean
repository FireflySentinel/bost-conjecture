module

public import Bost.Lafforgue.Poincare.EquivariantInterpolationMain
public import Bost.Lafforgue.Poincare.EquivariantCommonApprox
public import Bost.Lafforgue.Poincare.EquivariantRawResidual
public import Bost.Lafforgue.Poincare.EquivariantParameterResidual

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

theorem stepNormalization_le (s p : ℝ) (hp : 1 ≤ p) : Chart.stepNormalization s p ≤ 2*Real.exp |s| := by
  unfold Chart.stepNormalization
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have he : 1 ≤ Real.exp (|s| * p) := Real.one_le_exp_iff.2 (mul_nonneg (abs_nonneg _) hp0.le)
  calc
    _ ≤ (2*Real.exp (|s| * p))^p⁻¹ := Real.rpow_le_rpow (by positivity) (by linarith) (inv_nonneg.2 hp0.le)
    _ = 2^p⁻¹*Real.exp |s| := by rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,← Real.exp_mul,mul_assoc,mul_inv_cancel₀ hp0.ne',mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (inv_le_one_of_one_le₀ hp)) (Real.exp_pos _).le

noncomputable def interpExponent (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r⁻¹

theorem interpExponent_toReal {r : ℝ} (hr : 0 < r) : (interpExponent r).toReal = r⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.2 hr.le)

theorem interpExponent_lt_top (r : ℝ) : interpExponent r ≠ ∞ := ENNReal.ofReal_ne_top

theorem interpExponent_one_lt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 1 < interpExponent r := by
  rw [interpExponent,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hr)]
  exact (one_lt_inv₀ hr).2 hr1

theorem interpExponent_inv {r : ℝ} (hr : 0 < r) : (interpExponent r)⁻¹ = ENNReal.ofReal r := by
  rw [interpExponent,ENNReal.ofReal_inv_of_pos hr,inv_inv]

theorem interpExponent_conjugate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (interpExponent r).HolderConjugate (interpExponent (1-r)) := by
  constructor
  rw [interpExponent_inv hr,interpExponent_inv (sub_pos.2 hr1),← ENNReal.ofReal_add hr.le (sub_nonneg.2 hr1.le)]
  simp

theorem interpExponent_recover {p : ℝ≥0∞} (_hp1 : 1 < p) (hpt : p ≠ ∞) : interpExponent p.toReal⁻¹ = p := by
  rw [interpExponent,inv_inv,ENNReal.ofReal_toReal hpt]

theorem inv_toReal_mem_Ioo {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ∞) : p.toReal⁻¹ ∈ Ioo (0:ℝ) 1 := by
  have hp : 1 < p.toReal := by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  exact ⟨inv_pos.2 (zero_lt_one.trans hp),inv_lt_one_of_one_lt₀ hp⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

def interpRegion (x : ℝ × ℝ) : Prop := x.2 ∈ Ioo (0:ℝ) 1 ∧ 0 < x.1 ∧
  ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv*x.2 < x.1

omit [MeasurableSpace V] [BorelSpace V] in
theorem interpRegion_region {x : ℝ × ℝ} (hx : C.interpRegion x) : C.region x.1 (interpExponent x.2) := by
  refine ⟨interpExponent_one_lt hx.1.1 hx.1.2,interpExponent_lt_top _,hx.2.1,?_⟩
  rw [interpExponent_toReal hx.1.1,← div_eq_mul_inv,lt_div_iff₀ hx.1.1]
  exact hx.2.2

omit [MeasurableSpace V] [BorelSpace V] in
theorem region_interpRegion {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) : C.interpRegion (s,p.toReal⁻¹) := by
  refine ⟨inv_toReal_mem_Ioo hz.1 hz.2.1,hz.2.2.1,?_⟩
  have hp : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans hz.1)) hz.2.1
  rw [← div_eq_mul_inv,div_lt_iff₀ hp]
  exact hz.2.2.2

omit [MeasurableSpace V] [BorelSpace V] in
theorem isOpen_interpRegion : IsOpen {x : ℝ × ℝ | C.interpRegion x} := by
  have h₁ : IsOpen {x : ℝ × ℝ | x.2 ∈ Ioo (0:ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have h₂ : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_Ioi.preimage continuous_fst
  have h₃ : IsOpen {x : ℝ × ℝ | ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv*x.2 < x.1} :=
    isOpen_lt (continuous_const.mul continuous_snd) continuous_fst
  exact h₁.inter (h₂.inter h₃)

noncomputable def CompatibleOperator.normAt (T : C.CompatibleOperator) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if hx : C.interpRegion x then
    letI : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1.1 hx.1.2).le⟩
    ‖T.op x.1 (interpExponent x.2) (C.interpRegion_region hx)‖ else 0

theorem CompatibleOperator.normAt_eq (T : C.CompatibleOperator) {x : ℝ × ℝ} (hx : C.interpRegion x) :
    letI : Fact (1 ≤ interpExponent x.2) := ⟨(interpExponent_one_lt hx.1.1 hx.1.2).le⟩
    T.normAt C x = ‖T.op x.1 (interpExponent x.2) (C.interpRegion_region hx)‖ := by
  rw [CompatibleOperator.normAt,dite_eq_left hx]

theorem CompatibleOperator.normAt_interpolate (T : C.CompatibleOperator) {x y z : ℝ × ℝ}
    (hx : C.interpRegion x) (hy : C.interpRegion y) (hz : C.interpRegion z)
    {θ H M N : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hs : (1-θ)*x.1+θ*y.1=z.1)
    (hr : (1-θ)*x.2+θ*y.2=z.2) (hH₀ : |x.1| ≤ H) (hH₁ : |y.1| ≤ H) (hHz : |z.1| ≤ H)
    (hM : T.normAt C x ≤ M) (hN : T.normAt C y ≤ N) (hM0 : 0 < M) (hN0 : 0 < N) :
    T.normAt C z ≤ (8*Real.exp (4*H))*M^(1-θ)*N^θ := by
  let p := interpExponent z.2
  let q := interpExponent (1-z.2)
  let p₀ := interpExponent x.2
  let q₀ := interpExponent (1-x.2)
  let p₁ := interpExponent y.2
  let q₁ := interpExponent (1-y.2)
  let : p.HolderConjugate q := interpExponent_conjugate hz.1.1 hz.1.2
  let : p₀.HolderConjugate q₀ := interpExponent_conjugate hx.1.1 hx.1.2
  let : p₁.HolderConjugate q₁ := interpExponent_conjugate hy.1.1 hy.1.2
  let : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let : Fact (1 ≤ p₀) := ⟨ENNReal.HolderConjugate.one_le p₀ q₀⟩
  let : Fact (1 ≤ q₀) := ⟨ENNReal.HolderConjugate.one_le q₀ p₀⟩
  let : Fact (1 ≤ p₁) := ⟨ENNReal.HolderConjugate.one_le p₁ q₁⟩
  let : Fact (1 ≤ q₁) := ⟨ENNReal.HolderConjugate.one_le q₁ p₁⟩
  have hpθ : (1-θ)*(p.toReal/p₀.toReal)+θ*(p.toReal/p₁.toReal)=1 := by
    dsimp [p,p₀,p₁]
    rw [interpExponent_toReal hz.1.1,interpExponent_toReal hx.1.1,interpExponent_toReal hy.1.1,div_inv_eq_mul,div_inv_eq_mul]
    calc
      _ = z.2⁻¹*((1-θ)*x.2+θ*y.2) := by ring
      _ = 1 := by rw [hr,inv_mul_cancel₀ hz.1.1.ne']
  have hqθ : (1-θ)*(q.toReal/q₀.toReal)+θ*(q.toReal/q₁.toReal)=1 := by
    dsimp [q,q₀,q₁]
    rw [interpExponent_toReal (sub_pos.2 hz.1.2),interpExponent_toReal (sub_pos.2 hx.1.2),interpExponent_toReal (sub_pos.2 hy.1.2),div_inv_eq_mul,div_inv_eq_mul]
    calc
      _ = (1-z.2)⁻¹*(1-((1-θ)*x.2+θ*y.2)) := by ring
      _ = 1 := by rw [hr,inv_mul_cancel₀ (sub_pos.2 hz.1.2).ne']
  have hM' : ‖T.op x.1 p₀ (C.interpRegion_region hx)‖ ≤ M := (T.normAt_eq C hx) ▸ hM
  have hN' : ‖T.op y.1 p₁ (C.interpRegion_region hy)‖ ≤ N := (T.normAt_eq C hy) ▸ hN
  rw [T.normAt_eq C hz]
  have h := C.weighted_operator_interpolation (p := p) (q := q) (p₀ := p₀) (q₀ := q₀) (p₁ := p₁) (q₁ := q₁)
    (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _) (interpExponent_lt_top _)
    (interpExponent_one_lt (sub_pos.2 hz.1.2) (by linarith [hz.1.1])) hθ hθ' hs hpθ hqθ
    (T.op z.1 p (C.interpRegion_region hz)) (T.op x.1 p₀ (C.interpRegion_region hx)) (T.op y.1 p₁ (C.interpRegion_region hy))
    T.raw (T.embed _ _ _) (T.embed _ _ _) (T.embed _ _ _) hM' hN'
  have hp : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono (interpExponent_lt_top _) Fact.out
  have hq : 1 ≤ q.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono (interpExponent_lt_top _) Fact.out
  have hP : stepNormalization z.1 p.toReal ≤ 2*Real.exp H := (stepNormalization_le _ _ hp).trans (by gcongr)
  have hQ : stepNormalization (-z.1) q.toReal ≤ 2*Real.exp H := (stepNormalization_le _ _ hq).trans (by rw [abs_neg]; gcongr)
  have hQ0 : 0 ≤ stepNormalization (-z.1) q.toReal := (stepNormalization_pos _ _).le
  refine h.trans ?_
  calc
    _ ≤ (2*Real.exp H)*(2*Real.exp H)*(2*M*Real.exp (2*H))^(1-θ)*(2*N*Real.exp (2*H))^θ := by
      gcongr
    _ = _ := by
      rw [show 2*M*Real.exp (2*H) = (2*Real.exp (2*H))*M by ring,
        show 2*N*Real.exp (2*H) = (2*Real.exp (2*H))*N by ring,
        Real.mul_rpow (by positivity) hM0.le,Real.mul_rpow (by positivity) hN0.le]
      have he : (2*Real.exp (2*H))^(1-θ)*(2*Real.exp (2*H))^θ = 2*Real.exp (2*H) := by rw [← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one]
      rw [show (4*H) = H+H+2*H by ring,Real.exp_add,Real.exp_add]
      nlinarith only [congrArg (fun a => (2*Real.exp H)*(2*Real.exp H)*a*M^(1-θ)*N^θ) he]

end Chart

end Bost.Lafforgue
