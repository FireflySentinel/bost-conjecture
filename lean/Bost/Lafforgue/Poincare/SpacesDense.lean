module

public import Bost.Lafforgue.Poincare.ActionBase
public import Bost.Lafforgue.Poincare.Cartan
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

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
theorem dense_isTest_unfrm {ψ : V → Lam V} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hc : HasCompactSupport ψ) : (C.unfrm ψ).IsTest := by
  intro k
  by_cases hk : k < Module.finrank ℝ V + 1
  · have e : C.unfrm ψ k = fun A => ((toFib V k).symm (WithLp.ofLp (ψ A) ⟨k, hk⟩)).compContinuousLinearMap
        (C.frame A : V →L[ℝ] V) := by
      funext A
      simp only [unfrm, hk, ↓reduceDIte]
    rw [e]
    refine ⟨?_, ?_⟩
    · have hL : Continuous fun x : Fib V k => ((toFib V k).symm x : Alt V k) :=
        LinearMap.continuous_of_finiteDimensional (toFib V k).symm.toLinearMap
      let L : Fib V k →L[ℝ] Alt V k := ⟨((toFib V k).symm.toLinearMap).restrictScalars ℝ, hL⟩
      exact CartanCalc.contDiff_cclm (L.contDiff.comp ((contDiff_piLp 2).1 hψ ⟨k, hk⟩))
        C.contDiff_frame
    · refine hc.mono ?_
      intro A hA
      rw [Function.mem_support] at hA ⊢
      intro h0
      apply hA
      ext v
      simp [h0]
  · have e : C.unfrm ψ k = 0 := by
      funext A
      simp only [unfrm, hk, ↓reduceDIte, Pi.zero_apply]
    rw [e]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

theorem dense_approx {u : V → Lam V} (hu : Continuous u) (huc : HasCompactSupport u) (s : ℝ)
    (p : ℝ≥0∞) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : V → Lam V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (fun A => wt s A • ψ A - u A) p C.vol ≤ ENNReal.ofReal η := by
  obtain ⟨R, hR⟩ := huc.isCompact.isBounded.subset_closedBall (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let h : V → Lam V := (fun A : V => Real.exp (s * ‖A‖)) • u
  have hcont : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).smul hu
  have hhc : HasCompactSupport h := huc.smul_left
  let M : ℝ := Real.exp (|s| * (|R| + 2))
  let c : ℝ≥0∞ := C.vol (Metric.ball 0 (|R| + 2)) ^ (p.toReal⁻¹)
  have hc : c ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) measure_ball_lt_top.ne
  have hM : 0 < M := Real.exp_pos _
  let δ : ℝ := η / ((c.toReal + 1) * M)
  have hδ : 0 < δ := by positivity
  obtain ⟨φ, hφ, hφh⟩ := (hhc.uniformContinuous_of_continuous hcont).exists_contDiff_dist_le hδ
  refine ⟨fun A => χ A • φ A, χ.contDiff.smul hφ, χ.hasCompactSupport.smul_right, ?_⟩
  have hχh : ∀ A, χ A • h A = h A := by
    intro A
    by_cases hA : u A = 0
    · simp [h, hA]
    · have hA' : A ∈ Metric.closedBall (0 : V) χ.rIn :=
        Metric.closedBall_subset_closedBall (show R ≤ |R| + 1 by linarith [le_abs_self R])
          (hR (subset_tsupport u (Function.mem_support.2 hA)))
      rw [χ.one_of_mem_closedBall hA', one_smul]
  have hD : ∀ A, wt s A • (χ A • φ A) - u A = (wt s A * χ A) • (φ A - h A) := by
    intro A
    have hu' : u A = wt s A • h A := by
      simp only [h, Pi.smul_apply', smul_smul, wt_mul_exp, one_smul]
    rw [smul_sub, mul_smul, mul_smul, hχh A, ← hu']
  have hwt : Continuous fun A : V => wt s A := by
    unfold wt
    fun_prop
  have hmeas : AEStronglyMeasurable (fun A => wt s A • (χ A • φ A) - u A) C.vol :=
    ((hwt.smul (χ.continuous.smul hφ.continuous)).sub hu).aestronglyMeasurable
  have hout : ∀ A, A ∉ Metric.ball (0 : V) (|R| + 2) → wt s A • (χ A • φ A) - u A = 0 := by
    intro A hA
    have h0 : χ A = 0 := by
      rw [← Function.notMem_support, χ.support_eq]
      exact hA
    rw [hD A, h0, mul_zero, zero_smul]
  have hbound : ∀ A, ‖wt s A • (χ A • φ A) - u A‖ ≤ M * δ := by
    intro A
    by_cases hA : A ∈ Metric.ball (0 : V) (|R| + 2)
    · rw [hD A, norm_smul, ← _root_.dist_eq_norm]
      have hwM : wt s A ≤ M := by
        unfold wt
        apply Real.exp_le_exp.2
        have h1 : ‖A‖ < |R| + 2 := by simpa using hA
        have h2 : -(s * ‖A‖) ≤ |s| * ‖A‖ := by
          have := neg_le_abs (s * ‖A‖)
          rwa [abs_mul, abs_norm] at this
        nlinarith [abs_nonneg s, norm_nonneg A]
      have hw0 : 0 ≤ wt s A := (Real.exp_pos _).le
      have hwc : ‖wt s A * χ A‖ ≤ M := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 χ.nonneg)]
        calc wt s A * χ A ≤ wt s A * 1 := mul_le_mul_of_nonneg_left χ.le_one hw0
          _ ≤ M := by rw [mul_one]; exact hwM
      exact mul_le_mul hwc (hφh A).le _root_.dist_nonneg hM.le
    · rw [hout A hA, norm_zero]
      positivity
  have hsupp : Function.support (fun A => wt s A • (χ A • φ A) - u A) ⊆
      Metric.ball (0 : V) (|R| + 2) := by
    intro A hA
    by_contra hAB
    exact hA (hout A hAB)
  refine (eLpNorm_restrict_eq_of_support_subset (p := p) hmeas hsupp).symm.trans_le ?_
  refine (eLpNorm_le_of_ae_bound hmeas.restrict (Filter.Eventually.of_forall hbound)).trans ?_
  rw [Measure.restrict_apply_univ]
  change c * ENNReal.ofReal (M * δ) ≤ ENNReal.ofReal η
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have h1 : M * δ = η / (c.toReal + 1) := by
    simp only [δ]
    field_simp
  rw [h1, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := c)]

theorem dense_test {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {f : C.wLp s p | ∃ ω : TForm V, ω.IsTest ∧ (f : C.Amb) = C.ambOf (C.frmT ω)} := by
  refine Metric.dense_iff.2 fun f ε hε => ?_
  have hF : MemLp (fun A => wt s A • ((f : C.Amb) : V → Lam V) A) p C.vol :=
    (C.pt_mem_wLp_iff _).1 f.2
  obtain ⟨u, huc, huF, hu, -⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le hp
    (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε / 4)).ne'
  obtain ⟨ψ, hψ, hψc, hψu⟩ := C.dense_approx hu huc s p (by positivity : (0 : ℝ) < ε / 4)
  have hω := C.dense_isTest_unfrm hψ hψc
  have hb := C.pt_test_mem _ hω s p
  rw [C.frmT_unfrm] at hb
  refine ⟨⟨C.ambOf ψ, hb⟩, ?_, C.unfrm ψ, hω, by rw [C.frmT_unfrm]⟩
  rw [Metric.mem_ball, _root_.dist_comm, _root_.dist_eq_norm, C.norm_wLp,
    show ((f - ⟨C.ambOf ψ, hb⟩ : C.wLp s p) : C.Amb) = (f : C.Amb) - C.ambOf ψ from rfl]
  have hψm : AEStronglyMeasurable ψ C.vol := hψ.continuous.aestronglyMeasurable
  have hsym : eLpNorm (fun A => u A - wt s A • ψ A) p C.vol =
      eLpNorm (fun A => wt s A • ψ A - u A) p C.vol :=
    eLpNorm_sub_comm u (fun A => wt s A • ψ A) p C.vol
  have hae : (fun A => wt s A • (((f : C.Amb) - C.ambOf ψ : C.Amb) : V → Lam V) A) =ᵐ[C.vol]
      (fun A => wt s A • ((f : C.Amb) : V → Lam V) A - u A) + fun A => u A - wt s A • ψ A := by
    filter_upwards [AEEqFun.coeFn_sub (f : C.Amb) (C.ambOf ψ), C.pt_coe_ambOf hψm] with A h1 h2
    simp only [h1, Pi.sub_apply, h2, Pi.add_apply, smul_sub, sub_add_sub_cancel]
  have hle : eLpNorm (fun A => wt s A • (((f : C.Amb) - C.ambOf ψ : C.Amb) : V → Lam V) A) p
      C.vol ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_congr_ae hae]
    calc eLpNorm ((fun A => wt s A • ((f : C.Amb) : V → Lam V) A - u A) +
          fun A => u A - wt s A • ψ A) p C.vol
        ≤ eLpNorm (fun A => wt s A • ((f : C.Amb) : V → Lam V) A - u A) p C.vol +
          eLpNorm (fun A => u A - wt s A • ψ A) p C.vol := eLpNorm_add_le Fact.out
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := add_le_add huF (hsym ▸ hψu)
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_lt (by linarith)

end Chart

end Bost.Lafforgue
