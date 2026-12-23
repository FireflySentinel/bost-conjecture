module

public import Bost.Lafforgue.Poincare.EquivariantRankKernel
public import Bost.Lafforgue.Poincare.EquivariantConvFiniteInput

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem cutConvRaw_zero_cutoff {m : V → ℝ} {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (f : V → Lam V) (x : V) (hx : R < ‖x‖) :
    C.cutConvRaw m φ f x = 0 := by rw [cutConvRaw,hm0 x hx,Complex.ofReal_zero,zero_smul]

theorem cutConv_kernelBall_integral {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {m : V → ℝ} (_hm : Continuous m) {R : ℝ} (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (f : C.wLp s p) (x : V) {R' : ℝ} (hR' : R+φ.rOut ≤ R') :
    ∫ z : Ball V R', C.cutConvKernel m φ (x,z) (C.wLpBallOp hz R' f z) ∂ballMeasure R' =
      C.cutConvRaw m φ (f : C.Amb) x := by
  have hf := C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2
  rw [integral_congr_ae ((C.wLpBallOp_ae hz R' f).mono fun z h => congrArg (C.cutConvKernel m φ (x,z)) h),
    ballMeasure,integral_subtype_comap (μ := (volume : Measure V)) (s := Metric.closedBall (0:V) R') measurableSet_closedBall (fun z => C.cutConvKernel m φ (x,z) ((f : C.Amb) z)),
    C.cutConvRaw_kernel_integral m φ hf]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hyn : R' < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.2 h)
  have hxy : (x,y) ∉ Metric.closedBall (0:V) R ×ˢ Metric.closedBall (0:V) (R+φ.rOut) :=
    fun h => hyn.not_ge ((mem_closedBall_zero_iff.1 h.2).trans hR')
  rw [C.cutConvKernel_zero_outside hm0 φ (x,y) hxy,zero_apply]

theorem cutConvOp_rankSum_approx {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {m : V → ℝ} (hm : Continuous m) {R : ℝ} (hR : 0 < R) (hm0 : ∀ x, R < ‖x‖ → m x = 0)
    (φ : ContDiffBump (0:V)) (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : C.wLp s p →L[ℂ] C.wLp s p, IsRankSum F ∧ ‖P-F‖ < ε := by
  let R' := R+φ.rOut
  let A := Ball V (R+1)
  let Z := Ball V R'
  let : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let L : Z × V → Lam V →L[ℂ] Lam V := fun q => C.cutConvKernel m φ (q.2,q.1)
  have hL : Continuous L := (C.cutConvKernel_continuous hm φ).comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  let K : A × Z → Lam V →L[ℂ] Lam V := fun q => L (q.2,q.1)
  have hK : Continuous K := hL.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  let I := C.wLpBallOp hz R'
  let J := kernelOp K hK (ballMeasure R')
  let O := (C.boundedWOp hz).comp (ballExtendOp (R+1) (by positivity))
  have hEq : P = O.comp (J.comp I) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    have hm' : Continuous (C.cutConvRaw m φ (f : C.Amb)) := C.cutConvRaw_continuous hm φ (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2)
    have hAeq : (P f : C.Amb) = C.ambOf (C.cutConvRaw m φ (f : C.Amb)) :=
      AEEqFun.ext ((hP f).trans (C.pt_coe_ambOf hm'.aestronglyMeasurable).symm)
    rw [hAeq]
    change C.ambOf (C.cutConvRaw m φ (f : C.Amb)) = C.ambOf (ballExtendOp (R+1) (by positivity) (J (I f)))
    congr 1
    funext x
    rw [ballExtendOp_apply]
    have hj (z : A) : J (I f) z = C.cutConvRaw m φ (f : C.Amb) z := C.cutConv_kernelBall_integral hz hm hm0 φ f z le_rfl
    rw [hj]
    by_cases hx : ‖x‖ ≤ R
    · rw [ballCut_eq_one (by linarith : ‖x‖ ≤ R+1-1),Complex.ofReal_one,one_smul,ballRetract_apply_inside (by positivity) x (by linarith)]
    · rw [C.cutConvRaw_zero_cutoff hm0 φ _ _ (lt_of_not_ge hx)]
      by_cases hx' : ‖x‖ ≤ R+1
      · rw [ballRetract_apply_inside (by positivity) x hx',C.cutConvRaw_zero_cutoff hm0 φ _ _ (lt_of_not_ge hx),smul_zero]
      · rw [ballCut_eq_zero (lt_of_not_ge hx').le,Complex.ofReal_zero,zero_smul]
  let δ := ε/((‖O‖+1)*(‖I‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨J',hJ',hJnorm⟩ := kernelOp_rankSum_approx A (isCompact_closedBall _ _) L hL (ballMeasure R') δ hδ
  refine ⟨O.comp (J'.comp I),hJ'.comp O I,?_⟩
  have he : P-O.comp (J'.comp I) = O.comp ((J-J').comp I) := by
    rw [hEq]
    apply ContinuousLinearMap.ext
    intro x
    change O (J (I x))-O (J' (I x)) = O (J (I x)-J' (I x))
    rw [map_sub]
  rw [he]
  have hJnorm' : ‖J-J'‖ < δ := hJnorm
  calc _ ≤ ‖O‖*‖(J-J').comp I‖ := opNorm_comp_le _ _
    _ ≤ ‖O‖*(‖J-J'‖*‖I‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg O)
    _ ≤ ‖O‖*(δ*‖I‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJnorm'.le (norm_nonneg I)) (norm_nonneg O)
    _ < ε := by
      dsimp [δ]
      rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg O,norm_nonneg I,mul_nonneg (norm_nonneg O) (norm_nonneg I)]

end Chart

end Bost.Lafforgue
