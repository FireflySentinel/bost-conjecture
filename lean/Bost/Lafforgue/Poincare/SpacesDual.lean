module

public import Bost.Lafforgue.Poincare.ActionBase
public import Bost.Lafforgue.Poincare.Geom
public import Bost.Lafforgue.Poincare.SpacesDualRiesz

@[expose] public section

open Set Filter Topology MeasureTheory ComplexConjugate
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue

section LamAlg

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem Lam.bil_comm (a b : Lam V) : Lam.bil V a b = Lam.bil V b a := by
  simp only [Lam.bil, mul_comm]

theorem Lam.bil_add_left (a b c : Lam V) :
    Lam.bil V (a + b) c = Lam.bil V a c + Lam.bil V b c := by
  simp only [Lam.bil, WithLp.ofLp_add, Pi.add_apply, Submodule.coe_add, add_mul,
    Finset.sum_add_distrib]

theorem Lam.bil_smul_left (r : ℂ) (a b : Lam V) : Lam.bil V (r • a) b = r * Lam.bil V a b := by
  simp only [Lam.bil, WithLp.ofLp_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem Lam.bil_add_right (a b c : Lam V) :
    Lam.bil V a (b + c) = Lam.bil V a b + Lam.bil V a c := by
  rw [Lam.bil_comm, Lam.bil_add_left, Lam.bil_comm V b, Lam.bil_comm V c]

theorem Lam.bil_smul_right (r : ℂ) (a b : Lam V) : Lam.bil V a (r • b) = r * Lam.bil V a b := by
  rw [Lam.bil_comm, Lam.bil_smul_left, Lam.bil_comm]

theorem Lam.bil_rsmul_left (r : ℝ) (a b : Lam V) :
    Lam.bil V (r • a) b = (r : ℂ) * Lam.bil V a b := by
  rw [← Lam.bil_smul_left]
  congr 1

theorem Lam.bil_rsmul_right (r : ℝ) (a b : Lam V) :
    Lam.bil V a (r • b) = (r : ℂ) * Lam.bil V a b := by
  rw [Lam.bil_comm, Lam.bil_rsmul_left, Lam.bil_comm]

noncomputable def Alt.cj {k : ℕ} (ω : Alt V k) : Alt V k :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap ω

theorem altCoords_cj {k : ℕ} (ω : Alt V k) (s : Fin k → Fin (Module.finrank ℝ V)) :
    WithLp.ofLp (altCoords V k (Alt.cj V ω)) s = conj (WithLp.ofLp (altCoords V k ω) s) := by
  simp [altCoords, Alt.cj, Complex.conj_ofReal]

noncomputable def Fib.cj {k : ℕ} (x : Fib V k) : Fib V k :=
  ⟨WithLp.toLp 2 fun s => conj (WithLp.ofLp (x : EuclideanSpace ℂ _) s), by
    obtain ⟨ω, hω⟩ := x.2
    refine ⟨Alt.cj V ω, ?_⟩
    ext s
    rw [altCoords_cj, hω]⟩

noncomputable def Lam.cj (a : Lam V) : Lam V :=
  WithLp.toLp 2 fun k => Fib.cj V (WithLp.ofLp a k)

theorem Lam.cj_apply (a : Lam V) (k : Fin (Module.finrank ℝ V + 1))
    (s : Fin (k : ℕ) → Fin (Module.finrank ℝ V)) :
    WithLp.ofLp ((WithLp.ofLp (Lam.cj V a) k : Fib V k) : EuclideanSpace ℂ _) s =
      conj (WithLp.ofLp ((WithLp.ofLp a k : Fib V k) : EuclideanSpace ℂ _) s) := rfl

theorem Lam.inner_eq (a b : Lam V) :
    ⟪a, b⟫_ℂ = ∑ k : Fin (Module.finrank ℝ V + 1), ∑ s : Fin (k : ℕ) → Fin (Module.finrank ℝ V),
      conj (WithLp.ofLp ((WithLp.ofLp a k : Fib V k) : EuclideanSpace ℂ _) s) *
        WithLp.ofLp ((WithLp.ofLp b k : Fib V k) : EuclideanSpace ℂ _) s := by
  simp only [PiLp.inner_apply, Submodule.coe_inner, RCLike.inner_apply']

theorem Lam.bil_cj_left (a b : Lam V) : Lam.bil V (Lam.cj V a) b = ⟪a, b⟫_ℂ := by
  rw [Lam.inner_eq]
  rfl

theorem Lam.cj_cj (a : Lam V) : Lam.cj V (Lam.cj V a) = a := by
  ext k s
  simp only [Lam.cj_apply, Complex.conj_conj]

theorem Lam.bil_eq_inner (a b : Lam V) : Lam.bil V a b = ⟪Lam.cj V a, b⟫_ℂ := by
  rw [← Lam.bil_cj_left, Lam.cj_cj]

theorem Lam.inner_cj (a b : Lam V) : ⟪Lam.cj V a, Lam.cj V b⟫_ℂ = conj ⟪a, b⟫_ℂ := by
  rw [← Lam.bil_eq_inner, Lam.bil_comm, Lam.bil_cj_left, inner_conj_symm]

theorem Lam.norm_cj (a : Lam V) : ‖Lam.cj V a‖ = ‖a‖ := by
  have h : ‖Lam.cj V a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), Lam.inner_cj,
      RCLike.conj_re]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem Lam.cj_sub (a b : Lam V) : Lam.cj V (a - b) = Lam.cj V a - Lam.cj V b := by
  ext k s
  simp only [Lam.cj_apply, WithLp.ofLp_sub, Pi.sub_apply, Submodule.coe_sub, map_sub]

theorem Lam.continuous_cj : Continuous (Lam.cj V) := by
  refine (Isometry.of_dist_eq fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← Lam.cj_sub, Lam.norm_cj]

theorem Lam.norm_bil_le (a b : Lam V) : ‖Lam.bil V a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [Lam.bil_eq_inner, ← Lam.norm_cj V a]
  exact norm_inner_le_norm _ _

theorem Lam.continuous_bil : Continuous fun x : Lam V × Lam V => Lam.bil V x.1 x.2 := by
  simp only [Lam.bil_eq_inner]
  exact Continuous.inner (𝕜 := ℂ) ((Lam.continuous_cj V).comp continuous_fst) continuous_snd

theorem Lam.bil_sum_smul_left {ι : Type*} (t : Finset ι) (c : ι → ℂ) (d : ι → Lam V)
    (x : Lam V) : Lam.bil V (∑ i ∈ t, c i • d i) x = ∑ i ∈ t, c i * Lam.bil V (d i) x := by
  rw [show Lam.bil V (∑ i ∈ t, c i • d i) x = (AddMonoidHom.mk' (fun a => Lam.bil V a x)
    fun a b => Lam.bil_add_left V a b x) (∑ i ∈ t, c i • d i) from rfl, map_sum]
  simp [Lam.bil_smul_left]

theorem Lam.exists_ne_zero : ∃ a : Lam V, a ≠ 0 := by
  let k0 : Fin (Module.finrank ℝ V + 1) := ⟨0, Nat.succ_pos _⟩
  let c : Alt V 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℂ)
  have hc : c ≠ 0 := by
    intro h
    have := congrArg (fun φ : Alt V 0 => φ Fin.elim0) h
    simp [c] at this
  let x : Fib V k0 := toFib V 0 c
  have hx : x ≠ 0 := fun h => hc ((toFib V 0).map_eq_zero_iff.1 h)
  refine ⟨WithLp.toLp 2 (Pi.single k0 x), fun h => hx ?_⟩
  have := congrArg (fun a : Lam V => WithLp.ofLp a k0) h
  simpa using this

end LamAlg

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wt_neg_mul (s : ℝ) (A : V) : wt (-s) A * wt s A = 1 := by
  rw [wt, wt, ← Real.exp_add, show -(-s * ‖A‖) + -(s * ‖A‖) = 0 by ring, Real.exp_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem bil_wt (s : ℝ) (A : V) (a b : Lam V) :
    Lam.bil V (wt (-s) A • a) (wt s A • b) = Lam.bil V a b := by
  rw [Lam.bil_rsmul_left, Lam.bil_rsmul_right, ← mul_assoc, ← Complex.ofReal_mul,
    wt_neg_mul, Complex.ofReal_one, one_mul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem dual_pt {ι : Type*} [Fintype ι] (s : ℝ) (A : V) (c : ι → ℂ) (d : ι → Lam V)
    (y : Lam V) : ∑ i, c i * ⟪d i, wt s A • y⟫_ℂ =
      Lam.bil V (Real.exp ((-s) * ‖A‖) • ∑ i, c i • Lam.cj V (d i)) y := by
  rw [Lam.bil_rsmul_left, Lam.bil_sum_smul_left, Finset.mul_sum]
  simp only [← Lam.bil_cj_left, Lam.bil_rsmul_right, wt, neg_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Chart

variable (C : Chart V Q)

theorem integrable_bil {s : ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q] {w f : C.Amb}
    (hw : w ∈ C.wLp (-s) q) (hf : f ∈ C.wLp s p) :
    Integrable (fun z => Lam.bil V ((w : V → Lam V) z) ((f : V → Lam V) z)) C.vol := by
  have hw' : MemLp (fun A => wt (-s) A • (w : V → Lam V) A) q C.vol := hw
  have hf' : MemLp (fun A => wt s A • (f : V → Lam V) A) p C.vol := hf
  have h := MemLp.of_bilin (r := 1) (Lam.bil V) 1 hw' hf' (Lam.continuous_bil V)
    (ae_of_all _ fun z => by
      rw [one_mul, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, coe_nnnorm]
      exact Lam.norm_bil_le V _ _)
  rw [memLp_one_iff_integrable] at h
  exact h.congr (ae_of_all _ fun z => bil_wt s z _ _)

theorem norm_integral_bil_le {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (w : C.wLp (-s) q) (f : C.wLp s p) :
    ‖∫ z, Lam.bil V (((w : C.Amb) : V → Lam V) z) (((f : C.Amb) : V → Lam V) z) ∂C.vol‖ ≤
      ‖w‖ * ‖f‖ := by
  have hw : MemLp (fun A => wt (-s) A • ((w : C.Amb) : V → Lam V) A) q C.vol := w.2
  have hf : MemLp (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol := f.2
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := q) (q := p) (r := 1) (Lam.bil V) 1
    (Lam.continuous_bil V) hw.aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using Lam.norm_bil_le V _ _)
  simp only [bil_wt, ENNReal.coe_one, one_mul] at hle
  rw [C.norm_wLp, C.norm_wLp, ← ENNReal.toReal_mul]
  calc _ ≤ ∫ z, ‖Lam.bil V (((w : C.Amb) : V → Lam V) z) (((f : C.Amb) : V → Lam V) z)‖
        ∂C.vol := norm_integral_le_integral_norm _
    _ = _ := by
        have hm := (C.integrable_bil w.2 f.2).aestronglyMeasurable
        rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hm]
    _ ≤ _ := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top hf.eLpNorm_ne_top) hle

theorem exists_norm_pos (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ f : C.wLp s p, 0 < ‖f‖ := by
  obtain ⟨a, ha⟩ := Lam.exists_ne_zero V
  have := C.vol_isOpenPosMeasure
  have hS : MeasurableSet (Metric.ball (0 : V) 1) := measurableSet_ball
  have hSfin : C.vol (Metric.ball (0 : V) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hSpos : C.vol (Metric.ball (0 : V) 1) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero _ (Metric.nonempty_ball.2 one_pos)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ⟨(C.wEquiv s p).symm (indicatorConstLp p hS hSfin a), ?_⟩
  change 0 < ‖C.wEquiv s p ((C.wEquiv s p).symm (indicatorConstLp p hS hSfin a))‖
  rw [LinearEquiv.apply_symm_apply, norm_indicatorConstLp hp0 hp]
  exact mul_pos (norm_pos_iff.2 ha)
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos hSpos hSfin) _)

theorem norm_le_of_bil {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (w : C.wLp (-s) q) (M : ℝ)
    (h : ∀ f : C.wLp s p, ‖∫ z, Lam.bil V (((w : C.Amb) : V → Lam V) z)
      (((f : C.Amb) : V → Lam V) z) ∂C.vol‖ ≤ M * ‖f‖) : ‖w‖ ≤ M := by
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hr := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  obtain ⟨hpr1, hsum⟩ := Real.holderConjugate_iff.1 hr
  obtain ⟨hqr1, -⟩ := Real.holderConjugate_iff.1 hr.symm
  set pr := p.toReal
  set qr := q.toReal
  have hqr0 : qr ≠ 0 := (zero_lt_one.trans hqr1).ne'
  have hconj : (qr - 1) * pr = qr := by
    have h1 : pr ≠ 0 := (zero_lt_one.trans hpr1).ne'
    field_simp at hsum
    linarith
  have hM : 0 ≤ M := by
    obtain ⟨f0, hf0⟩ := C.exists_norm_pos s p hp
    have h0 : 0 * ‖f0‖ ≤ M * ‖f0‖ := by
      rw [zero_mul]
      exact (norm_nonneg _).trans (h f0)
    exact le_of_mul_le_mul_right h0 hf0
  set W : V → Lam V := fun A => wt (-s) A • ((w : C.Amb) : V → Lam V) A with hWdef
  have hW : MemLp W q C.vol := w.2
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ z, ‖W z‖ ^ qr ∂C.vol := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hIdef ▸ integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hnw : ‖w‖ = I ^ qr⁻¹ := by
    rw [C.norm_wLp, hW.eLpNorm_eq_integral_rpow_norm hq0 hq, ← hIdef,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  rw [hnw]
  rcases hI0.eq_or_lt with hI | hI
  · rw [← hI, Real.zero_rpow (inv_ne_zero hqr0)]
    exact hM
  set G : V → Lam V := fun z => (‖W z‖ ^ (qr - 2)) • Lam.cj V (W z) with hGdef
  have hGm : AEStronglyMeasurable G C.vol :=
    (hW.aestronglyMeasurable.norm.aemeasurable.pow_const (qr - 2)).aestronglyMeasurable.smul
      ((Lam.continuous_cj V).comp_aestronglyMeasurable hW.aestronglyMeasurable)
  have hGn : ∀ z, ‖G z‖ = ‖W z‖ ^ (qr - 1) := by
    intro z
    rw [hGdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Lam.norm_cj]
    by_cases hz : ‖W z‖ = 0
    · rw [hz, Real.zero_rpow (sub_pos.2 hqr1).ne', mul_zero]
    · rw [← Real.rpow_add_one hz]
      ring_nf
  have hGp : (fun z => ‖G z‖ ^ pr) = fun z => ‖W z‖ ^ qr := by
    funext z
    rw [hGn, ← Real.rpow_mul (norm_nonneg _), hconj]
  have hG : MemLp G p C.vol := by
    refine (memLp_norm_rpow_iff hGm hp0 hp).1 ?_
    rw [ENNReal.div_self hp0 hp, hGp]
    exact hW.norm_rpow hq0 hq
  have hbil : ∀ z, Lam.bil V (W z) (G z) = ((‖W z‖ ^ qr : ℝ) : ℂ) := by
    intro z
    have e : ‖W z‖ ^ (qr - 2) * ‖W z‖ ^ (2 : ℕ) = ‖W z‖ ^ qr := by
      by_cases hz : ‖W z‖ = 0
      · rw [hz, Real.zero_rpow hqr0]
        simp
      · rw [← Real.rpow_natCast, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
        norm_num
    rw [hGdef, Lam.bil_rsmul_right, Lam.bil_comm, Lam.bil_cj_left, inner_self_eq_norm_sq_to_K,
      ← e, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have hnf : ‖(C.wEquiv s p).symm (hG.toLp G)‖ = I ^ pr⁻¹ := by
    change ‖C.wEquiv s p ((C.wEquiv s p).symm (hG.toLp G))‖ = _
    rw [LinearEquiv.apply_symm_apply, Lp.norm_toLp, hG.eLpNorm_eq_integral_rpow_norm hp0 hp, hGp,
      ← hIdef, ENNReal.toReal_ofReal (Real.rpow_nonneg hI0 _)]
  have hint : ∫ z, Lam.bil V (((w : C.Amb) : V → Lam V) z)
      ((((C.wEquiv s p).symm (hG.toLp G) : C.wLp s p) : C.Amb) z) ∂C.vol =
        ∫ z, ((‖W z‖ ^ qr : ℝ) : ℂ) ∂C.vol := by
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_wInvAmb s (hG.toLp G), hG.coeFn_toLp] with z h1 h2
    change Lam.bil V _ (((C.wInvAmb s (hG.toLp G) : C.Amb) : V → Lam V) z) = _
    rw [h1, h2, ← hbil, Lam.bil_rsmul_right, hWdef, Lam.bil_rsmul_left]
    congr 2
    rw [wt, neg_mul, neg_neg]
  have h1 : ‖∫ z, ((‖W z‖ ^ qr : ℝ) : ℂ) ∂C.vol‖ ≤ M * I ^ pr⁻¹ := by
    calc _ = ‖∫ z, Lam.bil V (((w : C.Amb) : V → Lam V) z)
          ((((C.wEquiv s p).symm (hG.toLp G) : C.wLp s p) : C.Amb) z) ∂C.vol‖ := by rw [hint]
      _ ≤ M * ‖(C.wEquiv s p).symm (hG.toLp G)‖ := h _
      _ = M * I ^ pr⁻¹ := by rw [hnf]
  have hre : ∫ z, ((‖W z‖ ^ qr : ℝ) : ℂ) ∂C.vol = (I : ℂ) := by
    rw [hIdef]
    exact integral_complex_ofReal
  rw [hre, Complex.norm_real, Real.norm_of_nonneg hI0] at h1
  have key : I ^ pr⁻¹ * I ^ qr⁻¹ ≤ I ^ pr⁻¹ * M := by
    rw [← Real.rpow_add hI, hsum, Real.rpow_one, mul_comm]
    exact h1
  exact le_of_mul_le_mul_left key (Real.rpow_pos_of_pos hI _)

noncomputable local instance (k : ℕ) : NormedSpace ℂ (Fib V k) :=
  SubmoduleClass.toNormedSpace (R := ℂ) _

noncomputable local instance : NormedSpace ℂ (Lam V) := inferInstance

noncomputable def lamSing (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lam V) :
    Lp ℂ p C.vol →L[ℂ] Lp (Lam V) p C.vol :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).compLpL p C.vol

theorem coeFn_lamSing (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lam V) (φ : Lp ℂ p C.vol) :
    (C.lamSing p a φ : V → Lam V) =ᵐ[C.vol] fun z => (φ : V → ℂ) z • a :=
  ContinuousLinearMap.coeFn_compLp _ _

noncomputable def lamCoord (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lam V) :
    Lp (Lam V) p C.vol →L[ℂ] Lp ℂ p C.vol :=
  (innerSL ℂ a).compLpL p C.vol

theorem coeFn_lamCoord (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lam V) (F : Lp (Lam V) p C.vol) :
    (C.lamCoord p a F : V → ℂ) =ᵐ[C.vol] fun z => ⟪a, (F : V → Lam V) z⟫_ℂ :=
  ContinuousLinearMap.coeFn_compLp _ _

theorem dual_rep_ae {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (b : ι → Lam V) (g : ι → V → ℂ) (W : V → Lam V)
    (hWdef : ∀ z, W z = ∑ i, g i z • Lam.cj V (b i)) (hW : MemLp W q C.vol) (f : C.wLp s p) :
    (fun z => ∑ i, g i z * (C.lamCoord p (b i) (C.wEquiv s p f) : V → ℂ) z) =ᵐ[C.vol]
      fun z => Lam.bil V ((((C.wInv (-s) (hW.toLp W) : C.wLp (-s) q) : C.Amb) : V → Lam V) z)
        (((f : C.Amb) : V → Lam V) z) := by
  filter_upwards [C.wEquiv_apply s p f, C.coeFn_wInvAmb (-s) (hW.toLp W), hW.coeFn_toLp,
    ae_all_iff.2 fun i => C.coeFn_lamCoord p (b i) (C.wEquiv s p f)] with z hF hw1 hw2 hφ
  have e1 : ∑ i, g i z * (C.lamCoord p (b i) (C.wEquiv s p f) : V → ℂ) z =
      ∑ i, g i z * ⟪b i, wt s z • ((f : C.Amb) : V → Lam V) z⟫_ℂ :=
    Finset.sum_congr rfl fun i _ => by rw [hφ i, hF]
  have e2 : ((C.wInvAmb (-s) (hW.toLp W) : C.Amb) : V → Lam V) z =
      Real.exp ((-s) * ‖z‖) • ∑ i, g i z • Lam.cj V (b i) := by
    rw [hw1, hw2, hWdef]
  exact e1.trans ((dual_pt s z (fun i => g i z) b _).trans
    (congrArg (fun a => Lam.bil V a (((f : C.Amb) : V → Lam V) z)) e2.symm))

theorem lamDec {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (Lam V)) (F : Lp (Lam V) p C.vol) :
    F = ∑ i, C.lamSing p (b i) (C.lamCoord p (b i) F) := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ z ∂C.vol, ∀ i, (C.lamSing p (b i) (C.lamCoord p (b i) F) : V → Lam V) z =
      (C.lamCoord p (b i) F : V → ℂ) z • b i :=
    ae_all_iff.2 fun i => C.coeFn_lamSing p (b i) _
  have h2 : ∀ᵐ z ∂C.vol, ∀ i, (C.lamCoord p (b i) F : V → ℂ) z = ⟪b i, F z⟫_ℂ :=
    ae_all_iff.2 fun i => C.coeFn_lamCoord p (b i) F
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
    C.lamSing p (b i) (C.lamCoord p (b i) F), h1, h2] with z hs h1 h2
  rw [hs, Finset.sum_apply]
  simp only [h1, h2]
  exact (b.sum_repr' (F z)).symm

theorem lp_rep_sum {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {ι : Type*} [Fintype ι]
    (L : Lp (Lam V) p C.vol →L[ℂ] ℂ) (b : OrthonormalBasis ι ℂ (Lam V)) (g : ι → V → ℂ)
    (hgq : ∀ i, MemLp (g i) q C.vol)
    (hgrep : ∀ i (φ : Lp ℂ p C.vol), L (C.lamSing p (b i) φ) = ∫ z, g i z * φ z ∂C.vol)
    (F : Lp (Lam V) p C.vol) :
    L F = ∫ z, ∑ i, g i z * (C.lamCoord p (b i) F : V → ℂ) z ∂C.vol := by
  have hi : ∀ i, Integrable (fun z => g i z * (C.lamCoord p (b i) F : V → ℂ) z) C.vol :=
    fun i => (hgq i).integrable_mul (Lp.memLp _)
  calc
    L F = L (∑ i, C.lamSing p (b i) (C.lamCoord p (b i) F)) := congrArg L (C.lamDec b F)
    _ = ∑ i, L (C.lamSing p (b i) (C.lamCoord p (b i) F)) :=
      _root_.map_sum L.toLinearMap (fun i => C.lamSing p (b i) (C.lamCoord p (b i) F)) Finset.univ
    _ = _ := (Finset.sum_congr rfl (fun i _ => hgrep i _)).trans (integral_finsetSum _ (fun i _ => hi i)).symm

theorem exists_dual_rep {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (ℓ : C.wLp s p →L[ℂ] ℂ) :
    ∃ w : C.wLp (-s) q, (∀ f : C.wLp s p, ℓ f = ∫ z, Lam.bil V (((w : C.Amb) : V → Lam V) z)
      (((f : C.Amb) : V → Lam V) z) ∂C.vol) ∧ ‖w‖ ≤ ‖ℓ‖ := by
  let e : C.wLp s p ≃ₗᵢ[ℂ] Lp (Lam V) p C.vol := ⟨C.wEquiv s p, fun _ => rfl⟩
  let L : Lp (Lam V) p C.vol →L[ℂ] ℂ := ℓ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hLF : ∀ f : C.wLp s p, ℓ f = L (C.wEquiv s p f) := fun f => by
    change ℓ f = ℓ (e.symm (e f))
    exact congrArg ℓ (e.symm_apply_apply f).symm
  clear_value L
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ (Lam V))) ℂ (Lam V), True :=
    ⟨stdOrthonormalBasis ℂ (Lam V), trivial⟩
  have hg : ∀ i, ∃ g : V → ℂ, MemLp g q C.vol ∧ ∀ φ : Lp ℂ p C.vol,
      L (C.lamSing p (b i) φ) = ∫ z, g z * φ z ∂C.vol := fun i =>
    exists_lp_dual_rep hp1 hp (L.comp (C.lamSing p (b i)))
  choose g hgq hgrep using hg
  obtain ⟨W, hWdef⟩ : ∃ W : V → Lam V, ∀ z, W z = ∑ i, g i z • Lam.cj V (b i) :=
    ⟨_, fun _ => rfl⟩
  have hW : MemLp W q C.vol := by
    rw [show W = fun z => ∑ i, g i z • Lam.cj V (b i) from funext hWdef]
    exact memLp_finsetSum _ fun i _ =>
      (ContinuousLinearMap.toSpanSingleton ℂ (Lam.cj V (b i))).comp_memLp' (hgq i)
  have key : ∀ w : C.wLp (-s) q, w = C.wInv (-s) (hW.toLp W) → ∀ f : C.wLp s p,
      ℓ f = ∫ z, Lam.bil V (((w : C.Amb) : V → Lam V) z) (((f : C.Amb) : V → Lam V) z)
        ∂C.vol := by
    rintro w rfl f
    exact (hLF f).trans ((C.lp_rep_sum L b g hgq hgrep _).trans
      (integral_congr_ae (C.dual_rep_ae b g W hWdef hW f)))
  have hrep := key _ rfl
  exact ⟨_, hrep, C.norm_le_of_bil hp1 hp _ ‖ℓ‖ fun f =>
    (congrArg norm (hrep f).symm).trans_le (ℓ.le_opNorm f)⟩

end Chart

end Bost.Lafforgue
