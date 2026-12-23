module

public import Bost.Lafforgue.Poincare.EquivariantWeightLocal

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem tailR_zero_center (R : ℝ) (f : V → Lam V) (x : V) :
    C.tailR 0 R f x = ‖x‖ₑ * ∫⁻ t in {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1-t)*‖x‖}, ‖f (t • x)‖ₑ := by
  rw [tailR, C.dist_zero_left, ofReal_norm]
  simp only [C.geod_zero_left]

omit [MeasurableSpace V] [BorelSpace V] in
theorem tailR_zero_zero (f : V → Lam V) (x : V) : C.tailR 0 0 f x = ‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖f (t • x)‖ₑ := by
  rw [C.tailR_zero_center]
  congr 1
  have he : {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ 0 ≤ (1-t)*‖x‖} = Ioc (0 : ℝ) 1 := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h,mul_nonneg (sub_nonneg.mpr h.2) (norm_nonneg x)⟩⟩
  rw [he]

omit [MeasurableSpace V] [BorelSpace V] in
theorem Iraw_commutator_pointwise (c : ℝ≥0∞)
    (hI : ∀ (f : V → Lam V) (x : V), ‖C.Iraw f x‖ₑ ≤ c * ‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖f (t • x)‖ₑ)
    (m : V → ℂ) (hm : Continuous m) (B δ R : ℝ) (_hB : 0 ≤ B) (_hδ : 0 ≤ δ)
    (hmB : ∀ z, ‖m z‖ ≤ B) (f : V → Lam V) (hf : Continuous f)
    (hosc : ∀ x z, C.dist x z ≤ R → f z ≠ 0 → ‖m z - m x‖ ≤ δ) (x : V) :
    ‖C.Iraw (fun z => m z • f z) x - m x • C.Iraw f x‖ₑ ≤
      c * (ENNReal.ofReal δ * C.tailR 0 0 f x + ENNReal.ofReal (2*B) * C.tailR 0 R f x) := by
  let F := fun z => (m z - m x) • f z
  have hF : F = (fun z => m z • f z) + (-m x) • f := by
    funext z
    simp only [F, sub_eq_add_neg, add_smul, Pi.add_apply, Pi.smul_apply]
  have hIeq : C.Iraw F x = C.Iraw (fun z => m z • f z) x - m x • C.Iraw f x := by
    have h1 : Continuous (fun z : V => m z • f z) := hm.smul hf
    have h2 : Continuous ((-m x) • f) := hf.const_smul _
    rw [hF, C.Iraw_add h1 h2, C.Iraw_smul, Pi.add_apply, Pi.smul_apply, neg_smul, sub_eq_add_neg]
  let T := {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ R ≤ (1-t)*‖x‖}
  have hT : MeasurableSet T := measurableSet_Ioc.inter
    (measurableSet_le measurable_const ((measurable_const.sub measurable_id).mul measurable_const))
  let G := fun t : ℝ => ‖f (t • x)‖ₑ
  have hG : Measurable G := (continuous_enorm.comp (hf.comp (continuous_id.smul continuous_const))).measurable
  have hpt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖F (t • x)‖ₑ ≤ ENNReal.ofReal δ * G t +
      ENNReal.ofReal (2*B) * T.indicator G t := by
    change ‖(m (t • x) - m x) • f (t • x)‖ₑ ≤ _
    rw [enorm_smul]
    by_cases htail : t ∈ T
    · rw [indicator_of_mem htail]
      have h : ‖m (t • x)-m x‖ ≤ 2*B := by linarith [norm_sub_le (m (t • x)) (m x),hmB (t • x),hmB x]
      rw [← ofReal_norm]
      exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _).trans (le_add_of_nonneg_left zero_le)
    · rw [indicator_of_notMem htail,mul_zero,add_zero]
      by_cases hzero : f (t • x) = 0
      · have hg0 : G t = 0 := by
          change ‖f (t • x)‖ₑ = 0
          rw [hzero]
          exact enorm_zero
        exact (show ‖m (t • x)-m x‖ₑ * G t ≤ ENNReal.ofReal δ * G t from by rw [hg0,mul_zero,mul_zero])
      · have hdist := C.dist_geod 0 x 1 t ⟨zero_le_one,le_rfl⟩ (Ioc_subset_Icc_self ht)
        rw [C.geod_at_one,C.geod_zero_left,C.dist_zero_left,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hdist
        have hlt : (1-t)*‖x‖ < R := lt_of_not_ge (fun h => htail ⟨ht,h⟩)
        have h := hosc x (t • x) (hdist.trans_le hlt.le) hzero
        rw [← ofReal_norm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  have hi : ∫⁻ t in Ioc (0 : ℝ) 1, ‖F (t • x)‖ₑ ≤ ENNReal.ofReal δ * (∫⁻ t in Ioc (0 : ℝ) 1, G t) +
      ENNReal.ofReal (2*B) * (∫⁻ t in T, G t) := by
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans_eq ?_
    have hmG : Measurable fun t : ℝ => ENNReal.ofReal δ * G t := measurable_const.mul hG
    rw [lintegral_add_left hmG,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hT,Measure.restrict_restrict_of_subset (fun t ht => ht.1)]
  rw [← hIeq]
  calc ‖C.Iraw F x‖ₑ ≤ c * ‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖F (t • x)‖ₑ := hI F x
    _ ≤ c * ‖x‖ₑ * (ENNReal.ofReal δ * (∫⁻ t in Ioc (0 : ℝ) 1, G t) + ENNReal.ofReal (2*B) * (∫⁻ t in T,G t)) := mul_le_mul_right hi _
    _ = _ := by
      rw [C.tailR_zero_zero,C.tailR_zero_center]
      change _ = c * (ENNReal.ofReal δ * (‖x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1,G t) + ENNReal.ofReal (2*B) * (‖x‖ₑ * ∫⁻ t in T,G t))
      ring

theorem Iraw_weightRatio_commutator_far (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (A ρ ε : ℝ) (hε : 0 < ε) : ∃ N : ℝ,
    ∀ z ∈ K, ∀ (α : ℝ) (g : Q), |α| ≤ A → ‖g • (0 : V)‖ ≤ ρ → ∀ f : V → Lam V,
      Continuous f → (∀ x, ‖x‖ ≤ N → f x = 0) →
      eLpNorm (fun y => wt z.1 y • (C.Iraw (fun x => C.weightRatio α g x • f x) y - C.weightRatio α g y • C.Iraw f y)) z.2 C.vol ≤
        ENNReal.ofReal ε * eLpNorm (fun y => wt z.1 y • f y) z.2 C.vol := by
  obtain ⟨η,hη,M,hM,hT⟩ := C.tailR_bound K hK hKr 0
  obtain ⟨c,hc,hI⟩ := C.Iraw_enorm_le
  let D := c*M
  have hD : D ≠ ∞ := ENNReal.mul_ne_top hc hM
  let B := Real.exp (|A| * (|ρ|+1))
  have hB : 0 < B := Real.exp_pos _
  let δ := ε/2/(1+D.toReal)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlim : Tendsto (fun R : ℝ => 2*B*D.toReal*Real.exp (-(η*R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => η*R) atTop atTop := tendsto_id.const_mul_atTop hη
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2*B*D.toReal)
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.1 (hlim.eventually (Iic_mem_nhds (half_pos hε)))
  let R := max R₁ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hRs : 2*B*D.toReal*Real.exp (-(η*R)) ≤ ε/2 := hR₁ R (le_max_left _ _)
  obtain ⟨N,hN⟩ := C.weightRatio_oscillation A ρ R δ hδ
  refine ⟨max N 1,fun z hz α g hα hg f hf hfN => ?_⟩
  have hpr := hKr z hz
  have hp0 := zero_lt_one.trans hpr.1
  let m := C.weightRatio α g
  have hm : Continuous m := C.continuous_weightRatio α g
  have hmB (x : V) : ‖m x‖ ≤ B := C.weightRatio_bound |A| |ρ| α g x (hα.trans (le_abs_self A)) (hg.trans (le_abs_self ρ))
  have hosc (x w : V) (h : C.dist x w ≤ R) (hw : f w ≠ 0) : ‖m w - m x‖ ≤ δ := by
    have hwN : max N 1 < ‖w‖ := lt_of_not_ge fun h => hw (hfN _ h)
    rw [norm_sub_rev]
    exact hN α g w x hα ((le_max_left _ _).trans hwN.le) hg (by simpa only [C.dist_comm w x] using h)
  let U := fun y => ENNReal.ofReal (wt z.1 y) * C.tailR 0 0 f y
  let T := fun y => ENNReal.ofReal (wt z.1 y) * C.tailR 0 R f y
  have hp (y : V) : ‖wt z.1 y • (C.Iraw (fun x => m x • f x) y - m y • C.Iraw f y)‖ₑ ≤
      c * ENNReal.ofReal δ * U y + c * ENNReal.ofReal (2*B) * T y := by
    rw [sch_enorm_wt_smul]
    refine (mul_le_mul_right (C.Iraw_commutator_pointwise c hI m hm B δ R hB.le hδ.le hmB f hf hosc y) _).trans_eq ?_
    dsimp [U,T]
    ring
  have hmF : Continuous fun x => m x • f x := hm.smul hf
  have hme : AEStronglyMeasurable (fun y => wt z.1 y • (C.Iraw (fun x => m x • f x) y - m y • C.Iraw f y)) C.vol :=
    ((sch_continuous_wt z.1).smul ((C.continuous_Iraw hmF).sub (hm.smul (C.continuous_Iraw hf)))).aestronglyMeasurable
  let F := eLpNorm (fun y => wt z.1 y • f y) z.2 C.vol
  have hzero (w : V) (hw : ‖w‖ ≤ (0:ℝ)+1) : f w = 0 := hfN w (by linarith [le_max_right N 1])
  have hUb : eLpNorm U z.2 C.vol ≤ M*F := by
    have hb := hT 0 le_rfl (0 : V) (by rw [norm_zero]) z hz f hf hzero
    simpa only [mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one,U,F] using hb
  have hTb : eLpNorm T z.2 C.vol ≤ M*ENNReal.ofReal (Real.exp (-(η*R)))*F := hT R hR0 0 (by rw [norm_zero]) z hz f hf hzero
  have hcoeffU : ENNReal.ofReal δ * D ≤ ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul hδ.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hε.le]
  have hcoeffT : ENNReal.ofReal (2*B)*D*ENNReal.ofReal (Real.exp (-(η*R))) ≤ ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hRs
  change eLpNorm (fun y => wt z.1 y • (C.Iraw (fun x => m x • f x) y - m y • C.Iraw f y)) z.2 C.vol ≤ ENNReal.ofReal ε * F
  calc _ ≤ eLpNorm (fun y => c * ENNReal.ofReal δ * U y + c * ENNReal.ofReal (2*B) * T y) z.2 C.vol :=
        eLpNorm_mono_enorm hme fun y => (hp y).trans_eq (enorm_eq_self _).symm
    _ ≤ eLpNorm (fun y => c*ENNReal.ofReal δ*U y) z.2 C.vol + eLpNorm (fun y => c*ENNReal.ofReal (2*B)*T y) z.2 C.vol := eLpNorm_add_le hpr.1.le
    _ = c*ENNReal.ofReal δ*eLpNorm U z.2 C.vol+c*ENNReal.ofReal (2*B)*eLpNorm T z.2 C.vol := by rw [eLpNorm_const_mul_ennreal_of_pos hp0, eLpNorm_const_mul_ennreal_of_pos hp0]
    _ ≤ c*ENNReal.ofReal δ*(M*F)+c*ENNReal.ofReal (2*B)*(M*ENNReal.ofReal (Real.exp (-(η*R)))*F) := by gcongr
    _ = ENNReal.ofReal δ*D*F + ENNReal.ofReal (2*B)*D*ENNReal.ofReal (Real.exp (-(η*R)))*F := by dsimp [D]; ring
    _ ≤ ENNReal.ofReal (ε/2)*F + ENNReal.ofReal (ε/2)*F := by gcongr
    _ = _ := by rw [← add_mul,← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end Chart

end Bost.Lafforgue
