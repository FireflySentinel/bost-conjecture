module

public import Bost.Lafforgue.Poincare.Compact
public import Bost.Lafforgue.Poincare.ActionBase

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

noncomputable def rhoP (A : V) : ℝ := Real.sqrt (‖A‖ ^ 2 + 1)

noncomputable def thetaRaw (α : ℝ) (f : V → Lam V) (A : V) : Lam V :=
  ((Real.exp (-(α * rhoP A)) : ℝ) : ℂ) • f A

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem th_continuous_rhoP : Continuous (rhoP (V := V)) := by
  unfold rhoP
  fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem th_rhoP_bounds (A : V) : ‖A‖ ≤ rhoP A ∧ rhoP A ≤ ‖A‖ + 1 := by
  unfold rhoP
  constructor
  · calc ‖A‖ = Real.sqrt (‖A‖ ^ 2) := (Real.sqrt_sq (norm_nonneg A)).symm
      _ ≤ Real.sqrt (‖A‖ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg A]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem th_continuous_thetaScalar (α : ℝ) :
    Continuous fun A : V => ((Real.exp (-(α * rhoP A)) : ℝ) : ℂ) := by
  have := th_continuous_rhoP (V := V)
  fun_prop

omit [MeasurableSpace V] [BorelSpace V] in
theorem th_thetaRaw_neg (α : ℝ) (f : V → Lam V) : thetaRaw (-α) (thetaRaw α f) = f := by
  funext A
  simp only [thetaRaw]
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  have h : -(-α * rhoP A) + -(α * rhoP A) = 0 := by ring
  rw [h, Real.exp_zero, Complex.ofReal_one, one_smul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem th_thetaRaw_zero (f : V → Lam V) : thetaRaw 0 f = f := by
  funext A
  simp [thetaRaw]

omit [MeasurableSpace V] [BorelSpace V] in
theorem th_norm_wt_thetaRaw (s α : ℝ) (f : V → Lam V) (A : V) :
    ‖wt (s - α) A • thetaRaw α f A‖ ≤ Real.exp |α| * ‖wt s A • f A‖ := by
  have hb := th_rhoP_bounds A
  simp only [thetaRaw, wt, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h1 : α * (‖A‖ - rhoP A) ≤ |α| := by
    calc α * (‖A‖ - rhoP A) ≤ |α * (‖A‖ - rhoP A)| := le_abs_self _
      _ = |α| * |‖A‖ - rhoP A| := abs_mul _ _
      _ ≤ |α| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith
      _ = |α| := mul_one _
  linarith

namespace Chart

variable (C : Chart V Q)

noncomputable def thetaAmb (α : ℝ) (f : C.Amb) : C.Amb := C.ambOf (thetaRaw α f)

theorem th_aesm_thetaRaw (α : ℝ) {f : V → Lam V} (hf : AEStronglyMeasurable f C.vol) :
    AEStronglyMeasurable (thetaRaw α f) C.vol :=
  (th_continuous_thetaScalar α).aestronglyMeasurable.smul hf

theorem th_coe_thetaAmb (α : ℝ) (f : C.Amb) :
    ((C.thetaAmb α f : C.Amb) : V → Lam V) =ᵐ[C.vol] thetaRaw α (f : V → Lam V) :=
  C.pt_coe_ambOf (C.th_aesm_thetaRaw α f.aestronglyMeasurable)

theorem th_thetaAmb_add (α : ℝ) (f g : C.Amb) :
    C.thetaAmb α (f + g) = C.thetaAmb α f + C.thetaAmb α g := by
  have hf := C.th_aesm_thetaRaw α f.aestronglyMeasurable
  have hg := C.th_aesm_thetaRaw α g.aestronglyMeasurable
  unfold thetaAmb
  rw [← C.pt_ambOf_add hf hg]
  refine C.pt_ambOf_congr (C.th_aesm_thetaRaw α (f + g).aestronglyMeasurable) ?_
  filter_upwards [AEEqFun.coeFn_add f g] with A hA
  simp only [thetaRaw, Pi.add_apply, hA, smul_add]

theorem th_thetaAmb_smul (α : ℝ) (c : ℂ) (f : C.Amb) :
    C.thetaAmb α (c • f) = c • C.thetaAmb α f := by
  have hf := C.th_aesm_thetaRaw α f.aestronglyMeasurable
  unfold thetaAmb
  rw [← C.pt_ambOf_smul c hf]
  refine C.pt_ambOf_congr (C.th_aesm_thetaRaw α (c • f).aestronglyMeasurable) ?_
  filter_upwards [AEEqFun.coeFn_smul c f] with A hA
  simp only [thetaRaw, Pi.smul_apply, hA, smul_comm c]

theorem th_thetaAmb_zero (α : ℝ) : C.thetaAmb α 0 = 0 := by
  have h := C.th_thetaAmb_add α 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun u => u - C.thetaAmb α 0) h
  simp only [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

theorem th_thetaAmb_zero_left (f : C.Amb) : C.thetaAmb 0 f = f := by
  unfold thetaAmb
  rw [th_thetaRaw_zero, C.pt_ambOf_coe]

theorem thetaAmb_mem {s : ℝ} {p : ℝ≥0∞} (α : ℝ) {f : C.Amb} (hf : f ∈ C.wLp s p) :
    C.thetaAmb α f ∈ C.wLp (s - α) p := by
  rw [C.pt_mem_wLp_iff] at hf ⊢
  refine hf.of_le_mul (c := Real.exp |α|) ?_ ?_
  · exact (by unfold wt; fun_prop : Continuous fun A : V => wt (s - α) A).aestronglyMeasurable.smul
      (C.thetaAmb α f).aestronglyMeasurable
  · filter_upwards [C.th_coe_thetaAmb α f] with A hA
    rw [hA]
    exact th_norm_wt_thetaRaw s α _ A

theorem thetaAmb_neg (α : ℝ) (f : C.Amb) : C.thetaAmb (-α) (C.thetaAmb α f) = f := by
  conv_rhs => rw [← C.pt_ambOf_coe f]
  change C.ambOf (thetaRaw (-α) ((C.thetaAmb α f : C.Amb) : V → Lam V)) = _
  refine C.pt_ambOf_congr
    (C.th_aesm_thetaRaw (-α) (C.thetaAmb α f).aestronglyMeasurable) ?_
  filter_upwards [C.th_coe_thetaAmb α f] with A hA
  simp only [thetaRaw] at hA ⊢
  rw [hA, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  have h : -(-α * rhoP A) + -(α * rhoP A) = 0 := by ring
  rw [h, Real.exp_zero, Complex.ofReal_one, one_smul]

theorem th_norm_le_of_ae {s s' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : C.wLp s p) (g : C.wLp s' p)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ A ∂C.vol,
      ‖wt s' A • ((g : C.Amb) : V → Lam V) A‖ ≤ c * ‖wt s A • ((f : C.Amb) : V → Lam V) A‖) :
    ‖g‖ ≤ c * ‖f‖ := by
  rw [C.norm_wLp, C.norm_wLp]
  have hm : AEStronglyMeasurable (fun A => wt s' A • ((g : C.Amb) : V → Lam V) A) C.vol :=
    (by unfold wt; fun_prop : Continuous fun A : V => wt s' A).aestronglyMeasurable.smul
      (g : C.Amb).aestronglyMeasurable
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm h p
  have hfin : eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol ≠ ∞ :=
    ((C.pt_mem_wLp_iff _).1 f.2).eLpNorm_ne_top
  calc (eLpNorm (fun A => wt s' A • ((g : C.Amb) : V → Lam V) A) p C.vol).toReal
      ≤ (ENNReal.ofReal c * eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p
          C.vol).toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    _ = c * (eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

theorem th_norm_theta_le {s s' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : ℝ) (h : s' = s - α)
    (f : C.wLp s p) (g : C.wLp s' p) (hg : (g : C.Amb) = C.thetaAmb α f) :
    ‖g‖ ≤ Real.exp |α| * ‖f‖ := by
  refine C.th_norm_le_of_ae f g (Real.exp_pos _).le ?_
  filter_upwards [C.th_coe_thetaAmb α f] with A hA
  rw [hg, hA, h]
  exact th_norm_wt_thetaRaw s α _ A

noncomputable def th_thetaL {s s' : ℝ} (α : ℝ) (p : ℝ≥0∞) (h : s' = s - α) :
    C.wLp s p →ₗ[ℂ] C.wLp s' p where
  toFun f := ⟨C.thetaAmb α f, h ▸ C.thetaAmb_mem α f.2⟩
  map_add' f g := Subtype.ext (C.th_thetaAmb_add α f g)
  map_smul' c f := Subtype.ext (C.th_thetaAmb_smul α c f)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem th_norm_pair_le {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {c : ℝ} (hc : 1 ≤ c) (a : ℂ) (u : E) (v : F) (h : ‖v‖ ≤ c * ‖u‖) :
    ‖((a, v) : ℂ × F)‖ ≤ c * ‖((a, u) : ℂ × E)‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖a‖ ≤ max ‖a‖ ‖u‖ := le_max_left _ _
      _ ≤ c * max ‖a‖ ‖u‖ :=
          le_mul_of_one_le_left (le_trans (norm_nonneg _) (le_max_left _ _)) hc
  · exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))

noncomputable def th_thIn (t α : ℝ) (p : ℝ≥0∞) : (ℂ × C.wLp t p) →ₗ[ℂ] (ℂ × C.wLp (t + α) p) :=
  LinearMap.prodMap LinearMap.id (C.th_thetaL (-α) p (by ring))

noncomputable def th_thOut (t α : ℝ) (p : ℝ≥0∞) : (ℂ × C.wLp (t + α) p) →ₗ[ℂ] (ℂ × C.wLp t p) :=
  LinearMap.prodMap LinearMap.id (C.th_thetaL α p (by ring))

theorem th_norm_thIn {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℂ × C.wLp t p) :
    ‖C.th_thIn t α p x‖ ≤ Real.exp |α| * ‖x‖ := by
  have h := th_norm_pair_le (Real.one_le_exp (abs_nonneg α)) x.1 x.2
    (C.th_thetaL (-α) p (by ring : t + α = t - -α) x.2)
    (by rw [← abs_neg α]; exact C.th_norm_theta_le (-α) (by ring) x.2 _ rfl)
  exact h

theorem th_norm_thOut {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : ℂ × C.wLp (t + α) p) :
    ‖C.th_thOut t α p y‖ ≤ Real.exp |α| * ‖y‖ :=
  th_norm_pair_le (Real.one_le_exp (abs_nonneg α)) y.1 y.2
    (C.th_thetaL α p (by ring : t = t + α - α) y.2)
    (C.th_norm_theta_le α (by ring) y.2 _ rfl)

theorem th_coe_thetaL {s s' : ℝ} (α : ℝ) (p : ℝ≥0∞) (h : s' = s - α) (f : C.wLp s p) :
    ((C.th_thetaL α p h f : C.wLp s' p) : C.Amb) = C.thetaAmb α f :=
  rfl

theorem th_thIn_apply {t α : ℝ} {p : ℝ≥0∞} (x : ℂ × C.wLp t p) :
    C.th_thIn t α p x = (x.1, C.th_thetaL (-α) p (by ring) x.2) :=
  LinearMap.prodMap_apply _ _ _

theorem th_thOut_apply {t α : ℝ} {p : ℝ≥0∞} (y : ℂ × C.wLp (t + α) p) :
    C.th_thOut t α p y = (y.1, C.th_thetaL α p (by ring) y.2) :=
  LinearMap.prodMap_apply _ _ _

theorem th_thIn_thOut {t α : ℝ} {p : ℝ≥0∞} (y : ℂ × C.wLp (t + α) p) :
    C.th_thIn t α p (C.th_thOut t α p y) = y := by
  rw [th_thIn_apply, th_thOut_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only
  rw [th_coe_thetaL, th_coe_thetaL]
  exact C.thetaAmb_neg α _

noncomputable def JAAmb (α : ℝ) (x : ℂ × C.Amb) : ℂ × C.Amb :=
  ((C.JAmb (x.1, C.thetaAmb (-α) x.2)).1, C.thetaAmb α (C.JAmb (x.1, C.thetaAmb (-α) x.2)).2)

theorem JAAmb_zero : C.JAAmb 0 = C.JAmb := by
  funext x
  simp only [JAAmb, neg_zero, C.th_thetaAmb_zero_left]

def regionA (t α : ℝ) (p : ℝ≥0∞) : Prop := 0 ≤ t ∧ 0 ≤ α ∧ C.region (t + α) p

theorem JAAmb_mem {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : ℂ × C.wLp t p) : (C.JAAmb α (x.1, (x.2 : C.Amb))).2 ∈ C.wLp t p := by
  have h3 := C.thetaAmb_mem α (C.JAmb_mem hz.2.2 (C.th_thIn t α p x))
  rw [add_sub_cancel_right] at h3
  exact h3

noncomputable def JAlin {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) :
    (ℂ × C.wLp t p) →ₗ[ℂ] (ℂ × C.wLp t p) where
  toFun x := ((C.JAAmb α (x.1, (x.2 : C.Amb))).1, ⟨(C.JAAmb α (x.1, (x.2 : C.Amb))).2,
    C.JAAmb_mem hz x⟩)
  map_add' x y := by
    show C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p (x + y))) =
      C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p x)) +
        C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p y))
    simp only [map_add]
  map_smul' c x := by
    show C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p (c • x))) =
      c • C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p x))
    simp only [map_smul]

theorem th_JAlin_eq {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : ℂ × C.wLp t p) :
    C.JAlin hz x = C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p x)) :=
  rfl

theorem exists_JAlin_bound {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) :
    ∃ M : ℝ, ∀ x, ‖C.JAlin hz x‖ ≤ M * ‖x‖ := by
  obtain ⟨M, hM⟩ := C.exists_Jlin_bound hz.2.2
  refine ⟨Real.exp |α| * (|M| * Real.exp |α|), fun x => ?_⟩
  rw [C.th_JAlin_eq hz]
  have he := (Real.exp_pos |α|).le
  calc ‖C.th_thOut t α p (C.Jlin hz.2.2 (C.th_thIn t α p x))‖
      ≤ Real.exp |α| * ‖C.Jlin hz.2.2 (C.th_thIn t α p x)‖ := C.th_norm_thOut _
    _ ≤ Real.exp |α| * (|M| * ‖C.th_thIn t α p x‖) := by
        refine mul_le_mul_of_nonneg_left ((hM _).trans ?_) he
        exact mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
    _ ≤ Real.exp |α| * (|M| * (Real.exp |α| * ‖x‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ he
        exact mul_le_mul_of_nonneg_left (C.th_norm_thIn x) (abs_nonneg M)
    _ = Real.exp |α| * (|M| * Real.exp |α|) * ‖x‖ := by ring

open Classical in
noncomputable def JAop (t α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ℂ × C.wLp t p) →L[ℂ] (ℂ × C.wLp t p) :=
  if hz : C.regionA t α p then
    (C.JAlin hz).mkContinuous (Classical.choose (C.exists_JAlin_bound hz))
      (Classical.choose_spec (C.exists_JAlin_bound hz))
  else 0

theorem JAop_apply {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : ℂ × C.wLp t p) :
    (C.JAop t α p x).1 = (C.JAAmb α (x.1, (x.2 : C.Amb))).1 ∧
      ((C.JAop t α p x).2 : C.Amb) = (C.JAAmb α (x.1, (x.2 : C.Amb))).2 := by
  simp only [JAop, dite_eq_left hz, LinearMap.mkContinuous_apply]
  exact ⟨rfl, rfl⟩

theorem th_JAop_eq {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : ℂ × C.wLp t p) :
    C.JAop t α p x = C.th_thOut t α p (C.Jop (t + α) p (C.th_thIn t α p x)) := by
  have h := C.JAop_apply hz x
  have j := C.Jop_apply hz.2.2 (C.th_thIn t α p x)
  simp only [th_thIn_apply, th_coe_thetaL] at j
  simp only [th_thOut_apply]
  refine Prod.ext (h.1.trans ?_) (Subtype.ext (h.2.trans ?_))
  · simp only [th_thIn_apply, j.1, JAAmb]
  · simp only [th_thIn_apply, th_coe_thetaL, j.2, JAAmb]

theorem th_norm_JAop_le {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (M : ℝ)
    (hM : ∀ y, ‖C.Jop (t + α) p y‖ ≤ M * ‖y‖) (x : ℂ × C.wLp t p) :
    ‖C.JAop t α p x‖ ≤ Real.exp |α| * (|M| * Real.exp |α|) * ‖x‖ := by
  rw [C.th_JAop_eq hz]
  have he := (Real.exp_pos |α|).le
  calc ‖C.th_thOut t α p (C.Jop (t + α) p (C.th_thIn t α p x))‖
      ≤ Real.exp |α| * ‖C.Jop (t + α) p (C.th_thIn t α p x)‖ := C.th_norm_thOut _
    _ ≤ Real.exp |α| * (|M| * ‖C.th_thIn t α p x‖) := by
        refine mul_le_mul_of_nonneg_left ((hM _).trans ?_) he
        exact mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
    _ ≤ Real.exp |α| * (|M| * (Real.exp |α| * ‖x‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ he
        exact mul_le_mul_of_nonneg_left (C.th_norm_thIn x) (abs_nonneg M)
    _ = Real.exp |α| * (|M| * Real.exp |α|) * ‖x‖ := by ring

theorem JAop_bound (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2.2)) (x : ℂ × C.wLp z.1 z.2.2),
      ‖C.JAop z.1 z.2.1 z.2.2 x‖ ≤ M * ‖x‖ := by
  have hφ : Continuous fun z : ℝ × ℝ × ℝ≥0∞ => (z.1 + z.2.1, z.2.2) := by fun_prop
  have hKr' : ∀ w ∈ (fun z : ℝ × ℝ × ℝ≥0∞ => (z.1 + z.2.1, z.2.2)) '' K, C.region w.1 w.2 := by
    intro w hw
    refine hw.elim fun z hz => ?_
    rw [← hz.2]
    exact (hKr z hz.1).2.2
  refine (C.Jop_bound _ (hK.image hφ) hKr').elim fun M hM => ?_
  have hc : Continuous fun z : ℝ × ℝ × ℝ≥0∞ => |z.2.1| :=
    continuous_abs.comp (continuous_fst.comp continuous_snd)
  refine (hK.image hc).bddAbove.elim fun B hB => ?_
  refine ⟨Real.exp B * (|M| * Real.exp B), fun z hz hf x => ?_⟩
  have hαB : |z.2.1| ≤ B := hB ⟨z, hz, rfl⟩
  have heB : Real.exp |z.2.1| ≤ Real.exp B := Real.exp_le_exp.2 hαB
  have hM' : ∀ y, ‖C.Jop (z.1 + z.2.1) z.2.2 y‖ ≤ M * ‖y‖ :=
    fun y => hM (z.1 + z.2.1, z.2.2) ⟨z, hz, rfl⟩ hf y
  refine (C.th_norm_JAop_le (hKr z hz) M hM' x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  have h0 : 0 ≤ Real.exp |z.2.1| := (Real.exp_pos _).le
  have h1 : |M| * Real.exp |z.2.1| ≤ |M| * Real.exp B :=
    mul_le_mul_of_nonneg_left heB (abs_nonneg M)
  exact mul_le_mul heB h1 (mul_nonneg (abs_nonneg M) h0) (Real.exp_pos _).le

noncomputable def th_Th (t α : ℝ) (p : ℝ≥0∞) :
    ((ℂ × C.wLp t p) × (ℂ × C.wLp t p)) →ₗ[ℂ] ((ℂ × C.wLp (t + α) p) × (ℂ × C.wLp (t + α) p)) :=
  LinearMap.prodMap (C.th_thIn t α p) (C.th_thIn t α p)

theorem Ehat_iff_Eamb {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) : x ∈ C.Ehat s p ↔
    x.2.1 = 0 ∧ ((x.1.2 : C.Amb), (x.2.2 : C.Amb) - x.1.1 • C.oneAmb) ∈ C.Eamb s p := by
  constructor
  · rintro ⟨h0, b, hb, h⟩
    exact ⟨h0, Submodule.mem_map.mpr ⟨(x.1.2,b), h, Prod.ext rfl hb⟩⟩
  · rintro ⟨h0, h⟩
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp h
    have h1 : w.1 = x.1.2 := Subtype.ext (congrArg Prod.fst he)
    have h2 : (w.2 : C.Amb) = (x.2.2 : C.Amb) - x.1.1 • C.oneAmb := congrArg Prod.snd he
    exact ⟨h0,w.2,h2,by rw [← h1]; exact hw⟩

noncomputable def EhatA (t α : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ ((ℂ × C.wLp t p) × (ℂ × C.wLp t p)) :=
  Submodule.comap (C.th_Th t α p) (C.Ehat (t + α) p)

theorem th_mem_EhatA_iff {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : (ℂ × C.wLp t p) × (ℂ × C.wLp t p)) :
    x ∈ C.EhatA t α p ↔ (C.th_thIn t α p x.1, C.th_thIn t α p x.2) ∈ C.Ehat (t + α) p := by
  simp only [EhatA, Submodule.mem_comap, th_Th, LinearMap.prodMap_apply]

theorem th_carrier_iff {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : (ℂ × C.wLp t p) × (ℂ × C.wLp t p)) :
    x ∈ C.EhatA t α p ↔ x.2.1 = 0 ∧
      (C.thetaAmb (-α) x.1.2, C.thetaAmb (-α) x.2.2 - x.1.1 • C.oneAmb) ∈ C.Eamb (t + α) p := by
  rw [C.th_mem_EhatA_iff x, C.Ehat_iff_Eamb]
  simp only [C.th_thIn_apply, C.th_coe_thetaL]

theorem th_thIn_JAop {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : ℂ × C.wLp t p) : C.th_thIn t α p (C.JAop t α p x) =
      C.Jop (t + α) p (C.th_thIn t α p x) := by
  exact (congrArg (C.th_thIn t α p) (C.th_JAop_eq hz x)).trans (C.th_thIn_thOut _)

theorem JAop_mem_EhatA {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : (ℂ × C.wLp t p) × (ℂ × C.wLp t p)) (hx : x ∈ C.EhatA t α p) :
    (C.JAop t α p x.1, x.1 - C.JAop t α p x.2) ∈ C.EhatA t α p := by
  have hx' := (C.th_mem_EhatA_iff x).1 hx
  have h := C.Jop_mem_Ehat hz.2.2 _ hx'
  apply (C.th_mem_EhatA_iff _).2
  have h1 := C.th_thIn_JAop hz x.1
  have h2 := (map_sub (C.th_thIn t α p) x.1 (C.JAop t α p x.2)).trans
    (congrArg (fun w => C.th_thIn t α p x.1 - w) (C.th_thIn_JAop hz x.2))
  have he : (C.th_thIn t α p (C.JAop t α p x.1), C.th_thIn t α p (x.1 - C.JAop t α p x.2)) =
      (C.Jop (t + α) p (C.th_thIn t α p x.1), C.th_thIn t α p x.1 - C.Jop (t + α) p (C.th_thIn t α p x.2)) := Prod.ext h1 h2
  exact he.symm ▸ h

theorem mem_EhatA_d {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p)
    (x : (ℂ × C.wLp t p) × (ℂ × C.wLp t p)) (hx : x ∈ C.EhatA t α p) :
    (x.2, 0) ∈ C.EhatA t α p := by
  have hx' := (C.th_mem_EhatA_iff x).1 hx
  have h := C.mem_Ehat_d hz.2.2 _ hx'
  apply (C.th_mem_EhatA_iff _).2
  have he : (C.th_thIn t α p x.2, C.th_thIn t α p 0) = (C.th_thIn t α p x.2, 0) :=
    Prod.ext rfl (map_zero (C.th_thIn t α p))
  exact he.symm ▸ h

noncomputable def daugAF (α : ℝ) (y : ℂ × (V → Lam V)) : ℂ × (V → Lam V) :=
  (0, thetaRaw α (C.frmT (daug (y.1, C.unfrm (thetaRaw (-α) y.2))).2))

theorem th_integral_continuousAt (f : V → Lam V) (hf : Continuous f) (hc : HasCompactSupport f)
    (s0 r0 : ℝ) (hr0 : 0 < r0) :
    ContinuousAt (fun y : ℝ × ℝ => ∫ A, ‖wt y.1 A • f A‖ ^ y.2 ∂C.vol) (s0, r0) := by
  obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn
    (f := fun A : V => ‖A‖) continuous_norm.continuousOn
  obtain ⟨Mf, hMf⟩ := hf.bounded_above_of_compact_support hc
  obtain ⟨B, hB1, hBM⟩ : ∃ B : ℝ, 1 ≤ B ∧ Real.exp ((|s0| + 1) * R) * Mf ≤ B :=
    ⟨max _ 1, le_max_right _ _, le_max_left _ _⟩
  have hwc : ∀ y : ℝ × ℝ, Continuous fun A : V => ‖wt y.1 A • f A‖ := by
    intro y
    unfold wt
    fun_prop
  refine continuousAt_of_dominated
    (bound := Set.indicator (tsupport f) fun _ => B ^ (r0 + 1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      ((hwc y).measurable.pow_const y.2).aestronglyMeasurable
  · have e1 : ∀ᶠ y in 𝓝 ((s0, r0) : ℝ × ℝ), y.1 ∈ Ioo (s0 - 1) (s0 + 1) :=
      continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    have e2 : ∀ᶠ y in 𝓝 ((s0, r0) : ℝ × ℝ), y.2 ∈ Ioo 0 (r0 + 1) :=
      continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hr0 (by linarith))
    filter_upwards [e1, e2] with y hy1 hy2
    refine ae_of_all _ fun A => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hA : A ∈ tsupport f
    · rw [Set.indicator_of_mem hA]
      have hAR : ‖A‖ ≤ R := by simpa using hR A hA
      have hy : |y.1| ≤ |s0| + 1 := by
        rw [abs_le]
        constructor <;> linarith [hy1.1, hy1.2, neg_abs_le s0, le_abs_self s0]
      have hw : wt y.1 A ≤ Real.exp ((|s0| + 1) * R) := by
        unfold wt
        refine Real.exp_le_exp.2 ?_
        calc -(y.1 * ‖A‖) ≤ |y.1| * ‖A‖ := by
              have := neg_abs_le y.1
              nlinarith [norm_nonneg A]
          _ ≤ (|s0| + 1) * R :=
              mul_le_mul hy hAR (norm_nonneg A) (by positivity)
      have hle : ‖wt y.1 A • f A‖ ≤ B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by unfold wt; exact Real.exp_pos _)]
        exact (mul_le_mul hw (hMf A) (norm_nonneg _) (Real.exp_pos _).le).trans hBM
      calc ‖wt y.1 A • f A‖ ^ y.2 ≤ B ^ y.2 :=
            Real.rpow_le_rpow (norm_nonneg _) hle hy2.1.le
        _ ≤ B ^ (r0 + 1) := Real.rpow_le_rpow_of_exponent_le hB1 hy2.2.le
    · rw [image_eq_zero_of_notMem_tsupport hA, smul_zero, norm_zero,
        Real.zero_rpow hy2.1.ne']
      rw [Set.indicator_of_notMem hA]
  · refine (integrableOn_const ?_).integrable_indicator (isClosed_tsupport f).measurableSet
    exact (hc.isCompact.measure_lt_top).ne
  · refine ae_of_all _ fun A => ?_
    have hb : Continuous fun y : ℝ × ℝ => ‖wt y.1 A • f A‖ := by
      unfold wt
      fun_prop
    exact hb.continuousAt.rpow continuousAt_snd (Or.inr hr0)

theorem continuousOn_norm (f : V → Lam V) (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (fun z : ℝ × ℝ≥0∞ => (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal)
      {z | 1 ≤ z.2 ∧ z.2 ≠ ∞} := by
  set S := {z : ℝ × ℝ≥0∞ | 1 ≤ z.2 ∧ z.2 ≠ ∞}
  have hpos : ∀ z ∈ S, 0 < z.2.toReal := fun z hz =>
    ENNReal.toReal_pos (zero_lt_one.trans_le hz.1).ne' hz.2
  have hwc : ∀ s, Continuous fun A : V => wt s A • f A := by
    intro s
    unfold wt
    fun_prop
  have heq : ∀ z ∈ S, (∫ A, ‖wt z.1 A • f A‖ ^ z.2.toReal ∂C.vol) ^ z.2.toReal⁻¹ =
      (eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol).toReal := by
    intro z hz
    have hmem : MemLp (fun A => wt z.1 A • f A) z.2 C.vol := by
      refine (hwc z.1).memLp_of_hasCompactSupport ?_
      refine hc.mono ?_
      intro A hA
      simp only [Function.mem_support] at hA ⊢
      intro h0
      apply hA
      rw [h0, smul_zero]
    rw [hmem.eLpNorm_eq_integral_rpow_norm (zero_lt_one.trans_le hz.1).ne' hz.2,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun A => Real.rpow_nonneg (norm_nonneg _) _) _)]
  refine ContinuousOn.congr ?_ fun z hz => (heq z hz).symm
  have hT : ContinuousOn (fun z : ℝ × ℝ≥0∞ => z.2.toReal) S :=
    ENNReal.continuousOn_toReal.comp continuousOn_snd fun z hz => hz.2
  have hφ : ContinuousOn (fun z : ℝ × ℝ≥0∞ => (z.1, z.2.toReal)) S :=
    continuousOn_fst.prodMk hT
  have hG : ContinuousOn (fun z : ℝ × ℝ≥0∞ => ∫ A, ‖wt z.1 A • f A‖ ^ z.2.toReal ∂C.vol) S :=
    fun z hz => ContinuousAt.comp_continuousWithinAt (x := z)
      (f := fun z : ℝ × ℝ≥0∞ => (z.1, z.2.toReal))
      (C.th_integral_continuousAt f hf hc z.1 z.2.toReal (hpos z hz)) (hφ z hz)
  have hE : ContinuousOn (fun z : ℝ × ℝ≥0∞ => z.2.toReal⁻¹) S :=
    hT.inv₀ fun z hz => (hpos z hz).ne'
  exact hG.rpow hE fun z hz => Or.inr (inv_pos.2 (hpos z hz))

end Chart

end Bost.Lafforgue
