module

public import Bost.Lafforgue.Poincare.EquivariantWeightGeo

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem sch_T_local_mono {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {F G : V → ℝ≥0∞} (y : V) (h : ∀ z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2), F z ≤ G z) :
    C.schT O j F y ≤ C.schT O j G y := by
  let H := (C.schBall y (Real.sqrt 2 + Real.sqrt 2)).indicator F
  have hFG : H ≤ G := fun z => by
    change (C.schBall y (Real.sqrt 2 + Real.sqrt 2)).indicator F z ≤ G z
    by_cases hz : z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2)
    · rw [indicator_of_mem hz]
      exact h z hz
    · rw [indicator_of_notMem hz]
      exact zero_le
  have he : C.schT O j F y = C.schT O j H y := by
    unfold schT
    apply lintegral_congr
    intro xs
    by_cases hx : xs ∈ C.schS j y (Real.sqrt 2)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      apply C.sch_chain_local hO j xs (c := y) (ρ := Real.sqrt 2) (R := Real.sqrt 2 + Real.sqrt 2) hx le_rfl
      · intro z hz
        exact (indicator_of_mem hz F).symm
      · show C.dist y y ≤ _
        rw [C.dist_self]
        positivity
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [he]
  exact C.sch_T_mono hO j hFG y

theorem sch_T_norm_bound {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ) :
    ∃ E : ℝ≥0∞, E ≠ ∞ ∧ ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ F : V → ℝ≥0∞, Measurable F →
      eLpNorm (C.schT O j F) p C.vol ≤ E * eLpNorm F p C.vol := by
  obtain ⟨E,hE,hb⟩ := C.sch_T_bound hO j
  refine ⟨E,hE,fun p hp hpt F hF => ?_⟩
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (C.sch_measurable_T hO j hF).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hF.aestronglyMeasurable]
  simp only [enorm_eq_self]
  refine (ENNReal.rpow_le_rpow (hb p.toReal hq1 F hF) (by positivity : 0 ≤ 1/p.toReal)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p.toReal), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem sch_sum_weighted_bound {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (S : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (s : ℝ) (p : ℝ≥0∞), |s| ≤ S → 1 ≤ p → p ≠ ∞ →
      ∀ f : V → Lam V, Measurable f → eLpNorm (fun y => ENNReal.ofReal (wt s y) *
        ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y) p C.vol ≤
        M * eLpNorm (fun z => wt s z • f z) p C.vol := by
  choose E hE hb using fun j => C.sch_T_norm_bound hO j
  let e := ENNReal.ofReal (Real.exp (S*3))
  let M₀ := ∑ j ∈ Finset.range (Module.finrank ℝ V+1), E j
  refine ⟨e*M₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun j _ => hE j),
    fun s p hs hp hpt f hf => ?_⟩
  let F := fun z => ‖f z‖ₑ
  let W := fun z => ENNReal.ofReal (wt s z) * F z
  have hF : Measurable F := hf.enorm
  have hW : Measurable W := (ENNReal.measurable_ofReal.comp (sch_continuous_wt s).measurable).mul hF
  let Y := fun y => ENNReal.ofReal (wt s y) * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j F y
  let Z : V → ℝ≥0∞ := ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j W
  have hY : Measurable Y := (ENNReal.measurable_ofReal.comp (sch_continuous_wt s).measurable).mul
    (Finset.measurable_sum _ fun j _ => C.sch_measurable_T hO j hF)
  have he : ENNReal.ofReal (Real.exp (|s| * 3)) ≤ e :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hyz (y : V) : Y y ≤ e * Z y := by
    simp only [Y,Z,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (C.sch_T_weight hO j s F y).trans (mul_le_mul_left he _)
  have hnormW : eLpNorm W p C.vol = eLpNorm (fun z => wt s z • f z) p C.vol := by
    have hc : AEStronglyMeasurable (fun z => wt s z • f z) C.vol := (sch_continuous_wt s).aestronglyMeasurable.smul hf.aestronglyMeasurable
    rw [← eLpNorm_enorm _ hc]
    congr 1
    funext z
    exact (sch_enorm_wt_smul s z (f z)).symm
  change eLpNorm Y p C.vol ≤ e*M₀*eLpNorm (fun z => wt s z • f z) p C.vol
  rw [← hnormW]
  calc eLpNorm Y p C.vol ≤ eLpNorm (fun z => e * Z z) p C.vol :=
      eLpNorm_mono_enorm hY.aestronglyMeasurable fun y => by simpa only [enorm_eq_self] using hyz y
    _ = e * eLpNorm Z p C.vol := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp)
    _ ≤ e * (∑ j ∈ Finset.range (Module.finrank ℝ V+1), eLpNorm (C.schT O j W) p C.vol) := by
      gcongr
      simpa only [Z] using (eLpNorm_sum_le (μ := C.vol) (f := fun j => C.schT O j W) (s := Finset.range (Module.finrank ℝ V+1)) hp)
    _ ≤ e * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), E j * eLpNorm W p C.vol := by
      gcongr with j hj
      exact hb j p hp hpt W hW
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc]

theorem sch_commutator_pointwise {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O)
    (P : (V → Lam V) → V → Lam V) (K : ℝ≥0∞)
    (hP : ∀ f y, ‖P f y‖ₑ ≤ K * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y)
    (hadd : ∀ (f g : V → Lam V), LocallyIntegrable f C.vol → LocallyIntegrable g C.vol →
      P (f+g) =ᵐ[C.vol] P f+P g) (hsmul : ∀ (a : ℂ) (f : V → Lam V), P (a • f) = a • P f)
    (m : V → ℝ) (f : V → Lam V) (hf : LocallyIntegrable f C.vol)
    (hmf : LocallyIntegrable (fun z => (m z : ℂ) • f z) C.vol) (δ : ℝ) (hδ : 0 < δ)
    (hosc : ∀ y z, C.dist y z ≤ Real.sqrt 2 + Real.sqrt 2 → f z ≠ 0 → |m z - m y| ≤ δ) :
    ∀ᵐ y ∂C.vol, ‖P (fun z => (m z : ℂ) • f z) y - (m y : ℂ) • P f y‖ₑ ≤
      ENNReal.ofReal (3*δ) * (K * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y) := by
  let mf := fun z => (m z : ℂ) • f z
  have hlin (q : ℚ) : P (mf + (-((q : ℝ) : ℂ)) • f) =ᵐ[C.vol] P mf + (-((q : ℝ) : ℂ)) • P f := by
    have h := hadd mf ((-((q : ℝ) : ℂ)) • f) hmf (hf.smul _)
    rw [hsmul] at h
    exact h
  filter_upwards [ae_all_iff.2 hlin] with y hy
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show m y - δ < m y + δ by linarith)
  let a : ℂ := ((q:ℝ):ℂ)
  have hq : ‖a - (m y : ℂ)‖ ≤ δ := by
    change ‖((q:ℝ):ℂ) - (m y : ℂ)‖ ≤ δ
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let F := mf + (-a) • f
  let B := ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y
  have hF (z : V) (hz : z ∈ C.schBall y (Real.sqrt 2 + Real.sqrt 2)) :
      ‖F z‖ₑ ≤ ENNReal.ofReal (2*δ) * ‖f z‖ₑ := by
    change ‖(m z : ℂ) • f z + (-a) • f z‖ₑ ≤ _
    rw [← add_smul, ← sub_eq_add_neg, enorm_smul]
    by_cases hzero : f z = 0
    · have hzero' : ‖(0 : Lam V)‖ₑ = 0 := enorm_zero
      rw [hzero, hzero', mul_zero, mul_zero]
    · have hop := hosc y z hz hzero
      have h1 : ‖(m z : ℂ) - (m y : ℂ)‖ ≤ δ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hop
      have h2 : ‖(m z : ℂ) - a‖ ≤ 2*δ := by
        calc ‖(m z : ℂ) - a‖ = ‖((m z : ℂ) - (m y : ℂ)) - (a - (m y : ℂ))‖ := by congr 1; ring
          _ ≤ ‖(m z : ℂ) - (m y : ℂ)‖ + ‖a - (m y : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2*δ := by linarith [h1,hq]
      rw [← ofReal_norm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
  have hT : ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖F z‖ₑ) y ≤ ENNReal.ofReal (2*δ) * B := by
    change _ ≤ ENNReal.ofReal (2*δ) * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← C.sch_T_const_mul hO j ENNReal.ofReal_ne_top]
    exact C.sch_T_local_mono hO j y hF
  have hPF : ‖P F y‖ₑ ≤ ENNReal.ofReal (2*δ) * (K*B) := by
    calc _ ≤ K * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖F z‖ₑ) y := hP F y
      _ ≤ K * (ENNReal.ofReal (2*δ) * B) := mul_le_mul_right hT _
      _ = _ := by ring
  have hqP : ‖(a-(m y : ℂ)) • P f y‖ₑ ≤ ENNReal.ofReal δ * (K*B) := by
    rw [enorm_smul, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hq) (hP f y)
  have hhy : P F y = P mf y + (-a) • P f y := hy q
  have he : P mf y - (m y : ℂ) • P f y = P F y + (a-(m y : ℂ)) • P f y := by
    rw [hhy, add_assoc, ← add_smul, show -a + (a - (m y : ℂ)) = -(m y : ℂ) by ring, neg_smul, sub_eq_add_neg]
  change ‖P mf y - (m y : ℂ) • P f y‖ₑ ≤ _
  rw [he]
  calc _ ≤ ‖P F y‖ₑ + ‖(a - (m y : ℂ)) • P f y‖ₑ := enorm_add_le _ _
    _ ≤ ENNReal.ofReal (2*δ) * (K*B) + ENNReal.ofReal δ * (K*B) := add_le_add hPF hqP
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hδ.le, show 2*δ+δ = 3*δ by ring]

theorem sch_weightRatio_commutator_far {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O)
    (P : (V → Lam V) → V → Lam V) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hP : ∀ f y, ‖P f y‖ₑ ≤ K * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y)
    (hadd : ∀ (f g : V → Lam V), LocallyIntegrable f C.vol → LocallyIntegrable g C.vol → P (f+g) =ᵐ[C.vol] P f+P g)
    (hsmul : ∀ (a : ℂ) (f : V → Lam V), P (a • f) = a • P f)
    (haesm : ∀ f : V → Lam V, AEStronglyMeasurable f C.vol → AEStronglyMeasurable (P f) C.vol)
    (S A ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ (s α : ℝ) (p : ℝ≥0∞) (g : Q),
      |s| ≤ S → |α| ≤ A → ‖g • (0 : V)‖ ≤ ρ → C.region s p → ∀ f : V → Lam V,
      Measurable f → MemLp (fun z => wt s z • f z) p C.vol → (∀ z, ‖z‖ ≤ R → f z = 0) →
      eLpNorm (fun y => wt s y • (P (fun z => C.weightRatio α g z • f z) y - C.weightRatio α g y • P f y)) p C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun z => wt s z • f z) p C.vol := by
  obtain ⟨M,hM,hMb⟩ := C.sch_sum_weighted_bound hO S
  let δ := ε / (3 * (1+K.toReal*M.toReal))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,hR⟩ := C.weightRatio_oscillation A ρ (Real.sqrt 2+Real.sqrt 2) δ hδ
  refine ⟨R,fun s α p g hs hα hg hz f hfm hf hfR => ?_⟩
  let m := fun z => Real.exp (α * C.weightDelta g z)
  let mf := fun z => (m z : ℂ) • f z
  have hm : Continuous fun z => (m z : ℂ) := C.continuous_weightRatio α g
  have hmfm : AEStronglyMeasurable mf C.vol := hm.aestronglyMeasurable.smul hfm.aestronglyMeasurable
  have hmf : MemLp (fun z => wt s z • mf z) p C.vol := hf.of_le_mul
    ((sch_continuous_wt s).aestronglyMeasurable.smul hmfm) (.of_forall fun z => by
      change ‖wt s z • ((m z : ℂ) • f z)‖ ≤ Real.exp (A*(ρ+1)) * ‖wt s z • f z‖
      rw [smul_comm, norm_smul]
      exact mul_le_mul_of_nonneg_right (C.weightRatio_bound A ρ α g z hα hg) (norm_nonneg _))
  have hosc (y z : V) (hzy : C.dist y z ≤ Real.sqrt 2+Real.sqrt 2) (hzero : f z ≠ 0) : |m z - m y| ≤ δ := by
    have hzR : R < ‖z‖ := lt_of_not_ge (fun h => hzero (hfR z h))
    have hb := hR α g z y hα hzR.le hg (by simpa only [C.dist_comm z y] using hzy)
    change ‖((m y : ℂ) - (m z : ℂ))‖ ≤ δ at hb
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hb
    exact hb
  have hpt := C.sch_commutator_pointwise hO P K hP hadd hsmul m f
    (C.locallyIntegrable_of_memLp_wt hz.1.le hz.2.1 hf) (C.locallyIntegrable_of_memLp_wt hz.1.le hz.2.1 hmf) δ hδ hosc
  let J := fun y => ENNReal.ofReal (wt s y) * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y
  have hpt' : ∀ᵐ y ∂C.vol, ‖wt s y • (P mf y - (m y : ℂ) • P f y)‖ₑ ≤ (ENNReal.ofReal (3*δ)*K) * J y := by
    filter_upwards [hpt] with y hy
    rw [sch_enorm_wt_smul]
    calc _ ≤ ENNReal.ofReal (wt s y) * (ENNReal.ofReal (3*δ) * (K * ∑ j ∈ Finset.range (Module.finrank ℝ V+1), C.schT O j (fun z => ‖f z‖ₑ) y)) :=
      mul_le_mul_right hy _
      _ = _ := by dsimp [J]; ring
  have hme : AEStronglyMeasurable (fun y => wt s y • (P mf y - (m y : ℂ) • P f y)) C.vol :=
    (sch_continuous_wt s).aestronglyMeasurable.smul ((haesm mf hmfm).sub (hm.aestronglyMeasurable.smul (haesm f hfm.aestronglyMeasurable)))
  have hnorm := eLpNorm_mono_enorm_ae (p := p) (g := fun y => (ENNReal.ofReal (3*δ)*K)*J y) hme (hpt'.mono fun y hy => by simpa only [enorm_eq_self] using hy)
  have hcoeff : ENNReal.ofReal (3*δ)*K*M ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    have hp' : 0 < 3 * (1+K.toReal*M.toReal) := by positivity
    calc _ = (3*ε*K.toReal*M.toReal)/(3*(1+K.toReal*M.toReal)) := by ring
      _ ≤ ε := (div_le_iff₀ hp').2 (by nlinarith [hε.le])
  change eLpNorm (fun y => wt s y • (P mf y - (m y : ℂ) • P f y)) p C.vol ≤ _
  calc _ ≤ eLpNorm (fun y => (ENNReal.ofReal (3*δ)*K) * J y) p C.vol := hnorm
    _ = (ENNReal.ofReal (3*δ)*K) * eLpNorm J p C.vol := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hz.1)
    _ ≤ (ENNReal.ofReal (3*δ)*K) * (M * eLpNorm (fun z => wt s z • f z) p C.vol) := mul_le_mul_right (hMb s p hs hz.1.le hz.2.1 f hfm) _
    _ = (ENNReal.ofReal (3*δ)*K*M) * eLpNorm (fun z => wt s z • f z) p C.vol := by ring
    _ ≤ _ := mul_le_mul_left hcoeff _

theorem Kraw_weightRatio_commutator_far (S A ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ (s α : ℝ) (p : ℝ≥0∞) (g : Q),
      |s| ≤ S → |α| ≤ A → ‖g • (0 : V)‖ ≤ ρ → C.region s p → ∀ f : V → Lam V,
      Measurable f → MemLp (fun z => wt s z • f z) p C.vol → (∀ z, ‖z‖ ≤ R → f z = 0) →
      eLpNorm (fun y => wt s y • (C.Kraw (fun z => C.weightRatio α g z • f z) y - C.weightRatio α g y • C.Kraw f y)) p C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun z => wt s z • f z) p C.vol := by
  obtain ⟨K,hK,hP⟩ := C.sch_enorm_Kraw_le
  obtain ⟨c,r,hc,hr,hb⟩ := C.Kraw_bound
  exact C.sch_weightRatio_commutator_far (Or.inl rfl) C.Kraw K hK hP
    (fun f g hf hg => C.sch_Kraw_add_local hf hg) (C.Kraw_smul)
    (fun f hf => (hb 0 2 f (by norm_num) (by simp) hf).1) S A ρ ε hε

theorem Eraw_weightRatio_commutator_far (S A ρ ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ (s α : ℝ) (p : ℝ≥0∞) (g : Q),
      |s| ≤ S → |α| ≤ A → ‖g • (0 : V)‖ ≤ ρ → C.region s p → ∀ f : V → Lam V,
      Measurable f → MemLp (fun z => wt s z • f z) p C.vol → (∀ z, ‖z‖ ≤ R → f z = 0) →
      eLpNorm (fun y => wt s y • (C.Eraw (fun z => C.weightRatio α g z • f z) y - C.weightRatio α g y • C.Eraw f y)) p C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun z => wt s z • f z) p C.vol := by
  obtain ⟨K,hK,hP⟩ := C.sch_enorm_Eraw_le
  obtain ⟨c,r,hc,hr,hb⟩ := C.Eraw_bound
  have hadd (f g : V → Lam V) (hf : LocallyIntegrable f C.vol) (hg : LocallyIntegrable g C.vol) :
      C.Eraw (f+g) =ᵐ[C.vol] C.Eraw f + C.Eraw g := by
    have he := C.sch_Eloc_unfrm_add_local hf hg
    simp only [Eraw, he, C.pt_frmT_add]
    exact EventuallyEq.rfl
  exact C.sch_weightRatio_commutator_far (Or.inr rfl) C.Eraw K hK hP hadd (C.Eraw_smul)
    (fun f hf => (hb 0 2 f (by norm_num) (by simp) hf).1) S A ρ ε hε

end Chart

end Bost.Lafforgue
