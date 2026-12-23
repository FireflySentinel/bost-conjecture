module

public import Bost.Lafforgue.Poincare.EquivariantHatWeightCompact
public import Bost.Lafforgue.Poincare.EquivariantSmoothPartition

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

theorem sqrt_sq_add_one_diff_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a ≤ b+d) : Real.sqrt (a^2+1) ≤ Real.sqrt (b^2+1)+d := by
  rw [Real.sqrt_le_left (by positivity)]
  have hb' : b ≤ Real.sqrt (b^2+1) := by
    calc b = Real.sqrt (b^2) := (Real.sqrt_sq hb).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sq_sqrt (show 0 ≤ b^2+1 by positivity),mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+d by positivity),
    mul_nonneg (sub_nonneg.mpr hb') hd]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_sub_le (u v x : V) :
    |C.rhoCenter u x-C.rhoCenter v x| ≤ C.dist u v := by
  rw [abs_le]
  have h1 : C.rhoCenter u x ≤ C.rhoCenter v x+C.dist u v :=
    sqrt_sq_add_one_diff_le (C.sch_dist_nonneg _ _) (C.sch_dist_nonneg _ _) (C.sch_dist_nonneg _ _)
      (by linarith [C.dist_triangle u v x])
  have h2 : C.rhoCenter v x ≤ C.rhoCenter u x+C.dist u v :=
    sqrt_sq_add_one_diff_le (C.sch_dist_nonneg _ _) (C.sch_dist_nonneg _ _) (C.sch_dist_nonneg _ _)
      (by linarith [C.dist_triangle v u x,C.dist_comm v u])
  exact ⟨by linarith,by linarith⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_sub_le (g h : Q) (x : V) :
    |C.weightDelta g x-C.weightDelta h x| ≤ C.dist (g • (0:V)) (h • (0:V)) := by
  simp only [weightDelta,sub_sub_sub_cancel_right]
  exact C.rhoCenter_sub_le _ _ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem realWeightRatio_eventually_uniform (z₀ : ℝ × Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ x : V, |C.realWeightRatio z.1 z.2 x-C.realWeightRatio z₀.1 z₀.2 x| ≤ ε := by
  let ρ := ‖z₀.2 • (0:V)‖+1
  let A := |z₀.1|+1
  let M := A*(ρ+1)
  have hM : 0 ≤ M := by dsimp [M,A,ρ]; positivity
  obtain ⟨δ,hδ,hδb⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn :
      UniformContinuousOn Real.exp (Icc (-M) M)) ε hε
  have hα : Continuous fun z : ℝ × Q => |z.1| := continuous_fst.abs
  have hg : Continuous fun z : ℝ × Q => ‖z.2 • (0:V)‖ :=
    (C.continuous_smul.comp (continuous_snd.prodMk continuous_const)).norm
  have hdist : Continuous fun z : ℝ × Q => C.dist (z.2 • (0:V)) (z₀.2 • (0:V)) :=
    (C.continuous_dist.comp ((C.continuous_smul.comp (continuous_snd.prodMk continuous_const)).prodMk continuous_const))
  have hsmall : Continuous fun z : ℝ × Q => |z.1-z₀.1| * (ρ+1) + |z₀.1| * C.dist (z.2 • (0:V)) (z₀.2 • (0:V)) :=
    ((continuous_fst.sub continuous_const).abs.mul continuous_const).add (continuous_const.mul hdist)
  have h0 := hsmall.tendsto z₀
  simp only [sub_self,abs_zero,zero_mul,C.dist_self,mul_zero,add_zero] at h0
  filter_upwards [(hα.tendsto z₀).eventually (Iic_mem_nhds (lt_add_one _)),
    (hg.tendsto z₀).eventually (Iic_mem_nhds (lt_add_one _)),h0.eventually (Iio_mem_nhds hδ)] with z hzα hzg hzs x
  have hDb : |C.weightDelta z.2 x| ≤ ρ+1 := by
    exact (C.weightDelta_bound z.2 x).trans (by dsimp [ρ] at hzg ⊢; linarith)
  have hDb₀ : |C.weightDelta z₀.2 x| ≤ ρ+1 := by
    exact (C.weightDelta_bound z₀.2 x).trans (by dsimp [ρ]; linarith)
  have hz1 : z.1*C.weightDelta z.2 x ∈ Icc (-M) M := by
    apply abs_le.1
    rw [abs_mul]
    exact mul_le_mul hzα hDb (abs_nonneg _) (by dsimp [A]; positivity)
  have hz0 : z₀.1*C.weightDelta z₀.2 x ∈ Icc (-M) M := by
    apply abs_le.1
    rw [abs_mul]
    exact mul_le_mul (by dsimp [A]; linarith) hDb₀ (abs_nonneg _) (by dsimp [A]; positivity)
  have he : z.1*C.weightDelta z.2 x-z₀.1*C.weightDelta z₀.2 x =
      (z.1-z₀.1)*C.weightDelta z.2 x+z₀.1*(C.weightDelta z.2 x-C.weightDelta z₀.2 x) := by ring
  have hDiff : Dist.dist (z.1*C.weightDelta z.2 x) (z₀.1*C.weightDelta z₀.2 x) < δ := by
    rw [Real.dist_eq,he]
    refine (abs_add_le _ _).trans_lt ?_
    simp only [abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hDb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (C.weightDelta_sub_le z.2 z₀.2 x) (abs_nonneg _))).trans_lt hzs
  have h := hδb _ hz1 _ hz0 hDiff
  rw [Real.dist_eq] at h
  exact h.le

theorem pointFieldOp_sub_norm_le {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (F G : V → Lam V →L[ℂ] Lam V) (hF : Continuous F) (hG : Continuous G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAb : ∀ x, ‖F x‖ ≤ A) (hBb : ∀ x, ‖G x‖ ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, ‖F x-G x‖ ≤ ε) :
    ‖C.pointFieldOp (s := s) (p := p) F hF hA hAb-C.pointFieldOp G hG hB hBb‖ ≤ ε := by
  apply opNorm_le_bound _ hε
  intro f
  let P := C.pointFieldOp (s := s) (p := p) F hF hA hAb
  let Q := C.pointFieldOp (s := s) (p := p) G hG hB hBb
  change ‖P f-Q f‖ ≤ ε*‖f‖
  apply C.th_norm_le_of_ae f (P f-Q f) hε
  rw [Submodule.coe_sub]
  filter_upwards [C.pointFieldOp_coe F hF hA hAb f,C.pointFieldOp_coe G hG hB hBb f,AEEqFun.coeFn_sub (P f : C.Amb) (Q f : C.Amb)] with x hx hy hz
  rw [hz,Pi.sub_apply,hx,hy]
  change ‖wt s x • ((F x-G x) ((f : C.Amb) x))‖ ≤ _
  rw [norm_smul,norm_smul]
  calc _ ≤ ‖wt s x‖*(ε*‖(f : C.Amb) x‖) := mul_le_mul_of_nonneg_left (((F x-G x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem hatWeightOp_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (z₀ : ℝ × Q) :
    ContinuousAt (fun z : ℝ × Q => C.hatWeightOp (s := s) (p := p) z.1 z.2) z₀ := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [C.realWeightRatio_eventually_uniform z₀ (half_pos hε)] with z hz
  rw [dist_eq_norm]
  have he (x : V) : ‖scalarField (V := V) (C.realWeightRatio z.1 z.2) x-
      scalarField (C.realWeightRatio z₀.1 z₀.2) x‖ ≤ ε/2 := by
    have he : scalarField (V := V) (C.realWeightRatio z.1 z.2) x-scalarField (C.realWeightRatio z₀.1 z₀.2) x =
      scalarField (fun x => C.realWeightRatio z.1 z.2 x-C.realWeightRatio z₀.1 z₀.2 x) x := by
      ext v
      simp [scalarField,sub_smul]
    rw [he]
    exact (scalarField_bound _ _).trans (hz x)
  let P := C.weightFormOp (s := s) (p := p) z.1 z.2
  let U := C.weightFormOp (s := s) (p := p) z₀.1 z₀.2
  have hPU : ‖P-U‖ ≤ ε/2 := C.pointFieldOp_sub_norm_le _ _ _ _ _ _ _ _ (half_pos hε).le he
  refine (opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt (half_lt_self hε)
  change max ‖x.1-x.1‖ ‖P x.2-U x.2‖ ≤ _
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  exact ((P-U).le_opNorm _).trans (mul_le_mul hPU (le_max_right _ _) (norm_nonneg _) (half_pos hε).le)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_smooth_pair :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V × V => C.rhoCenter z.2 z.1) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : V × V => C.dist z.2 z.1 ^ 2) := C.contDiff_dist_sq.comp (contDiff_snd.prodMk contDiff_fst)
  exact (h.add (contDiff_const (c := (1:ℝ)))).sqrt (fun z => by positivity)

omit [MeasurableSpace V] [BorelSpace V] in
theorem rhoCenter_fderiv_continuous_pair :
    Continuous (fun z : V × V => fderiv ℝ (C.rhoCenter z.2) z.1) :=
  continuous_kernel_partial_fderiv (C.rhoCenter_smooth_pair.of_le (by simp))

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_fderiv_framed_continuous :
    Continuous (fun z : (ℝ × Q) × V =>
      (fderiv ℝ (C.realWeightRatio z.1.1 z.1.2) z.2).comp ((C.frame z.2).symm : V →L[ℝ] V)) := by
  let u := fun z : (ℝ × Q) × V => z.1.2 • (0:V)
  have hu : Continuous u := C.continuous_smul.comp (continuous_fst.snd.prodMk continuous_const)
  have hρ : Continuous (fun z : V × V => C.rhoCenter z.2 z.1) := C.rhoCenter_smooth_pair.continuous
  have hd : Continuous (fun z : (ℝ × Q) × V => C.weightDelta z.1.2 z.2) :=
    (hρ.comp (continuous_snd.prodMk hu)).sub (th_continuous_rhoP.comp continuous_snd)
  have hD : Continuous (fun z : (ℝ × Q) × V => fderiv ℝ (C.weightDelta z.1.2) z.2) := by
    have he (z : (ℝ × Q) × V) : fderiv ℝ (C.weightDelta z.1.2) z.2 =
        fderiv ℝ (C.rhoCenter (u z)) z.2 - fderiv ℝ rhoP z.2 :=
      fderiv_sub ((C.differentiable_rhoCenter z.1.2) z.2) (differentiable_rhoP z.2)
    simp only [he]
    exact (C.rhoCenter_fderiv_continuous_pair.comp (continuous_snd.prodMk hu)).sub
      (((contDiff_rhoP (V := V)).continuous_fderiv (by simp)).comp continuous_snd)
  have hf : Continuous (fun z : (ℝ × Q) × V => fderiv ℝ (C.realWeightRatio z.1.1 z.1.2) z.2) := by
    have he (z : (ℝ × Q) × V) : fderiv ℝ (C.realWeightRatio z.1.1 z.1.2) z.2 =
        (z.1.1*Real.exp (z.1.1*C.weightDelta z.1.2 z.2)) • fderiv ℝ (C.weightDelta z.1.2) z.2 :=
      C.weightRatio_real_fderiv z.1.1 z.1.2 z.2
    simp only [he]
    exact (continuous_fst.fst.mul (Real.continuous_exp.comp (continuous_fst.fst.mul hd))).smul hD
  exact hf.clm_comp (C.contDiff_frame_symm.continuous.comp continuous_snd)

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightRatio_fderiv_eventually_uniform (z₀ : ℝ × Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ x : V,
      ‖((fderiv ℝ (C.realWeightRatio z.1 z.2) x-fderiv ℝ (C.realWeightRatio z₀.1 z₀.2) x).comp
        ((C.frame x).symm : V →L[ℝ] V))‖ ≤ ε := by
  let A := |z₀.1|+1
  let ρ := ‖z₀.2 • (0:V)‖+1
  obtain ⟨R,hR⟩ := C.weightRatio_real_fderiv_far A ρ (ε/2) (half_pos hε)
  let K := Metric.closedBall (0:V) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let F := fun z : (ℝ × Q) × V =>
      (fderiv ℝ (C.realWeightRatio z.1.1 z.1.2) z.2).comp ((C.frame z.2).symm : V →L[ℝ] V)
  have hF : Continuous F := C.weightRatio_fderiv_framed_continuous
  have hcont : Continuous fun z : (ℝ × Q) × V => ‖F z-F (z₀,z.2)‖ :=
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
  have hloc := hK.eventually_forall_of_forall_eventually (P := fun z x => ‖F (z,x)-F (z₀,x)‖ < ε) (fun x _ => by
    have h := hcont.tendsto (z₀,x)
    simp only [sub_self,norm_zero] at h
    exact h.eventually_lt_const hε)
  have ha : Continuous (fun z : ℝ × Q => |z.1|) := continuous_fst.abs
  have hg : Continuous (fun z : ℝ × Q => ‖z.2 • (0:V)‖) :=
    (C.continuous_smul.comp (continuous_snd.prodMk continuous_const)).norm
  filter_upwards [hloc,(ha.tendsto z₀).eventually (Iic_mem_nhds (lt_add_one _)),(hg.tendsto z₀).eventually (Iic_mem_nhds (lt_add_one _))] with z hz ha hg x
  rw [ContinuousLinearMap.sub_comp]
  change ‖F (z,x)-F (z₀,x)‖ ≤ ε
  by_cases hx : ‖x‖ ≤ R
  · exact (hz x (mem_closedBall_zero_iff.2 hx)).le
  · have h1 : ‖F (z,x)‖ ≤ ε/2 := hR z.1 z.2 x ha (lt_of_not_ge hx).le hg
    have h2 : ‖F (z₀,x)‖ ≤ ε/2 := hR z₀.1 z₀.2 x (le_add_of_nonneg_right zero_le_one)
      (lt_of_not_ge hx).le (le_add_of_nonneg_right zero_le_one)
    exact (norm_sub_le _ _).trans (by linarith)


omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_sub (β γ : V → V →L[ℝ] ℝ) (x : V) :
    C.wedgeField (β-γ) x = C.wedgeField β x-C.wedgeField γ x := by
  apply ContinuousLinearMap.ext
  intro v
  change C.wedgeRaw (β-γ) (fun _ => v) x =
    C.wedgeRaw β (fun _ => v) x-C.wedgeRaw γ (fun _ => v) x
  let ω := C.unfrm (fun _ => v)
  have he : TForm.wedge (β-γ) ω = TForm.wedge β ω-TForm.wedge γ ω := by
    funext k y
    cases k with
    | zero => exact (sub_self (0 : Alt V 0)).symm
    | succ k =>
      change wedge1 (β y-γ y) (ω k y) = wedge1 (β y) (ω k y)-wedge1 (γ y) (ω k y)
      have h : (β y-γ y).smulRight (ω k y) = (β y).smulRight (ω k y)-(γ y).smulRight (ω k y) := by
        ext v
        simp only [smulRight_apply,sub_apply,sub_smul]
      simp only [wedge1,h,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,map_sub]
  simp only [wedgeRaw,ω] at *
  rw [he,C.pt_frmT_sub,Pi.sub_apply]

theorem weightWedgeOp_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (z₀ : ℝ × Q) :
    ContinuousAt (fun z : ℝ × Q => C.weightWedgeOp (s := s) (p := p) z.1 z.2) z₀ := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let K := Classical.choose C.wedgeField_bound
  have hK : 0 ≤ K := (Classical.choose_spec C.wedgeField_bound).1
  let δ := ε/(2*(K+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [C.weightRatio_fderiv_eventually_uniform z₀ hδ] with z hz
  rw [dist_eq_norm]
  let β := fderiv ℝ (C.realWeightRatio z.1 z.2)
  let γ := fderiv ℝ (C.realWeightRatio z₀.1 z₀.2)
  have he (x : V) : ‖C.wedgeField β x-C.wedgeField γ x‖ ≤ K*δ := by
    rw [← C.wedgeField_sub]
    exact ((Classical.choose_spec C.wedgeField_bound).2 (β-γ) x).trans
      (mul_le_mul_of_nonneg_left (hz x) hK)
  refine (C.pointFieldOp_sub_norm_le _ _ _ _ _ _ _ _ (mul_nonneg hK hδ.le) he).trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

theorem hatWeightDefect_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (z₀ : ℝ × Q) :
    ContinuousAt (fun z : ℝ × Q => C.hatWeightDefect hz z.1 z.2) z₀ := by
  let A := fun z : ℝ × Q => C.hatWeightOp (s := s) (p := p) z.1 z.2
  let v := ((0:ℂ),C.oneW hz)
  have hv : ContinuousAt (fun z => (A z v).2) z₀ := ((C.hatWeightOp_continuousAt (s := s) (p := p) z₀).clm_apply continuousAt_const).snd
  let L := fun z : ℝ × Q => (ContinuousLinearMap.id ℂ ℂ).smulRight (C.oneW hz-(A z v).2)
  have hL : ContinuousAt L z₀ := ((ContinuousLinearMap.smulRightL ℂ ℂ (C.wLp s p) (ContinuousLinearMap.id ℂ ℂ)).continuous.continuousAt).comp
    (continuousAt_const.sub hv)
  let B := fun z : ℝ × Q => (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp ((L z).comp (ContinuousLinearMap.fst ℂ ℂ (C.wLp s p)))
  have hB : ContinuousAt B z₀ := continuousAt_const.clm_comp (hL.clm_comp continuousAt_const)
  let W := fun z : ℝ × Q => C.hatFormLift (C.weightWedgeOp (s := s) (p := p) z.1 z.2)
  have hW : ContinuousAt W z₀ := continuousAt_const.clm_comp ((C.weightWedgeOp_continuousAt (s := s) (p := p) z₀).clm_comp continuousAt_const)
  have he (z : ℝ × Q) : C.hatWeightDefect hz z.1 z.2 = B z+W z :=
    C.hatWeightDefect_decompose hz z.1 z.2
  exact (hB.add hW).congr (.of_forall fun z => (he z).symm)


end Chart

end Bost.Lafforgue
