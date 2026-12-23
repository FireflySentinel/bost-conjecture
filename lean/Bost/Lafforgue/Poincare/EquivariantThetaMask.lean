module

public import Bost.Lafforgue.Poincare.EquivariantCommonApprox
public import Bost.Lafforgue.Poincare.EquivariantRawResidual
public import Bost.Lafforgue.Poincare.EquivariantParameterWeight

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

noncomputable def thetaMask (R β : ℝ) (x : V) : ℝ := 1+GraphCutoff.cut R x*(Real.exp (-(β*rhoP x))-1)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_smooth_pair (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × V => thetaMask R z.1 z.2) := by
  exact contDiff_const.add ((GraphCutoff.contDiff_cut R).comp contDiff_snd |>.mul
    (((contDiff_fst.mul ((Chart.contDiff_rhoP (V := V)).comp contDiff_snd)).neg.exp).sub contDiff_const))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_smooth (R β : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (thetaMask (V := V) R β) :=
  (thetaMask_smooth_pair R).comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_zero (R : ℝ) : thetaMask (V := V) R 0 = 1 := by funext x; simp [thetaMask]

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_outside {R : ℝ} (hR : 0 < R) (β : ℝ) (x : V) (hx : 2*R < ‖x‖) : thetaMask R β x = 1 := by
  simp [thetaMask,GraphCutoff.cut_eq_zero hR hx.le]

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_deriv_outside {R : ℝ} (hR : 0 < R) (β : ℝ) (x : V) (hx : 2*R < ‖x‖) : fderiv ℝ (thetaMask R β) x = 0 := by
  have h : thetaMask R β =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (Ioi_mem_nhds hx)] with y hy
    exact thetaMask_outside hR β y hy
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_framed_continuous (R : ℝ) : Continuous (fun z : ℝ × V =>
    (fderiv ℝ (thetaMask R z.1) z.2).comp ((C.frame z.2).symm : V →L[ℝ] V)) := by
  have h₀ : ContDiff ℝ 1 (fun z : V × ℝ => thetaMask R z.2 z.1) :=
    ((thetaMask_smooth_pair (V := V) R).comp (contDiff_snd.prodMk contDiff_fst)).of_le (by simp)
  have h : Continuous (fun z : ℝ × V => fderiv ℝ (thetaMask R z.1) z.2) :=
    (continuous_kernel_partial_fderiv h₀).comp (continuous_snd.prodMk continuous_fst)
  exact h.clm_comp (C.contDiff_frame_symm.continuous.comp continuous_snd)

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_bounds {R : ℝ} (hR : 0 < R) (β : ℝ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    (∀ x : V, |thetaMask R β x| ≤ A) ∧ ∀ x : V, ‖(fderiv ℝ (thetaMask R β) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ B := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:V) (2*R)).exists_bound_of_continuousOn (thetaMask_smooth R β).continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:V) (2*R)).exists_bound_of_continuousOn
    (((C.thetaMask_framed_continuous R).comp (continuous_const.prodMk continuous_id) : Continuous (fun x : V =>
      (fderiv ℝ (thetaMask R β) x).comp ((C.frame x).symm : V →L[ℝ] V))).continuousOn)
  refine ⟨max 1 A,max 0 B,le_max_of_le_left zero_le_one,le_max_left _ _,?_ ,?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ 2*R
    · exact (hA x (mem_closedBall_zero_iff.2 hx)).trans (le_max_right _ _)
    · rw [thetaMask_outside hR β x (lt_of_not_ge hx),abs_one]; exact le_max_left _ _
  · intro x
    by_cases hx : ‖x‖ ≤ 2*R
    · exact (hB x (mem_closedBall_zero_iff.2 hx)).trans (le_max_right _ _)
    · rw [thetaMask_deriv_outside hR β x (lt_of_not_ge hx),zero_comp,norm_zero]; exact le_max_left _ _

noncomputable def thetaMaskOp {R : ℝ} (hR : 0 < R) (β : ℝ) : C.CompatibleOperator := by
  let A := Classical.choose (C.thetaMask_bounds hR β)
  let B := Classical.choose (Classical.choose_spec (C.thetaMask_bounds hR β))
  have h := Classical.choose_spec (Classical.choose_spec (C.thetaMask_bounds hR β))
  exact ⟨C.hatMultiplierAmb (thetaMask R β),fun s p _ _ => C.hatScalarMulOp _ (thetaMask_smooth R β).continuous h.1 h.2.2.1,
    fun s p inst hz x => C.hatScalarMulOp_embed_raw _ _ _ _ x⟩

noncomputable def thetaMaskDefect {R : ℝ} (hR : 0 < R) (β : ℝ) : C.CompatibleOperator := by
  let A := Classical.choose (C.thetaMask_bounds hR β)
  let B := Classical.choose (Classical.choose_spec (C.thetaMask_bounds hR β))
  have h := Classical.choose_spec (Classical.choose_spec (C.thetaMask_bounds hR β))
  exact ⟨C.hatMultiplierDefectAmb (thetaMask R β),fun s p _ hz => C.hatMultiplierDefect hz _ (thetaMask_smooth R β) h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun s p inst hz x => C.hatMultiplierDefect_embed_raw hz _ _ _ _ _ _ x⟩

theorem thetaMask_graph {R : ℝ} (hR : 0 < R) (β : ℝ) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    CommutatorOn (C.Ehat s p) ((C.thetaMaskOp hR β).op s p hz) ((C.thetaMaskDefect hR β).op s p hz) :=
  C.hatScalarMul_graph hz _ (thetaMask_smooth R β) _ _ _ _

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaMask_uniform_zero {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 (0:ℝ), (∀ x : V, |thetaMask R β x-1| ≤ ε) ∧
      ∀ x : V, ‖(fderiv ℝ (thetaMask R β) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ ε := by
  let K := Metric.closedBall (0:V) (2*R)
  let F := fun z : ℝ × V => (fderiv ℝ (thetaMask R z.1) z.2).comp ((C.frame z.2).symm : V →L[ℝ] V)
  have hF := (C.thetaMask_framed_continuous R).norm
  have hM : Continuous (fun z : ℝ × V => |thetaMask R z.1 z.2-1|) := ((thetaMask_smooth_pair (V := V) R).continuous.sub continuous_const).abs
  have hK : IsCompact K := isCompact_closedBall _ _
  have h₁ := hK.eventually_forall_of_forall_eventually (P := fun β x => |thetaMask R β x-1| < ε) (fun x _ => by
    have h := hM.tendsto (0,x)
    simp only [thetaMask_zero,Pi.one_apply,sub_self,abs_zero] at h
    exact h.eventually_lt_const hε)
  have h₂ := hK.eventually_forall_of_forall_eventually (P := fun β x => ‖F (β,x)‖ < ε) (fun x _ => by
    have h := hF.tendsto (0,x)
    simp only [thetaMask_zero,fderiv_one,Pi.zero_apply,zero_comp,norm_zero] at h
    exact h.eventually_lt_const hε)
  filter_upwards [h₁,h₂] with β h₁ h₂
  constructor <;> intro x <;> by_cases hx : ‖x‖ ≤ 2*R
  · exact (h₁ x (mem_closedBall_zero_iff.2 hx)).le
  · rw [thetaMask_outside hR β x (lt_of_not_ge hx),sub_self,abs_zero]; exact hε.le
  · exact (h₂ x (mem_closedBall_zero_iff.2 hx)).le
  · rw [thetaMask_deriv_outside hR β x (lt_of_not_ge hx),zero_comp,norm_zero]; exact hε.le

theorem thetaMaskOp_sub_id_bound {R : ℝ} (hR : 0 < R) (β : ℝ) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x : V, |thetaMask R β x-1| ≤ ε) :
    ‖(C.thetaMaskOp hR β).op s p hz-ContinuousLinearMap.id ℂ _‖ ≤ ε := by
  apply opNorm_le_bound _ hε
  intro x
  let M := (C.thetaMaskOp hR β).op s p hz
  change max ‖(M x).1-x.1‖ ‖(M x).2-x.2‖ ≤ ε*‖x‖
  have he : (M x).1 = x.1 := rfl
  rw [he,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hε)
  apply C.th_norm_le_of_ae x.2 ((M x).2-x.2) hε
  have hM : (((M x).2 : C.Amb) : V → Lam V) =ᵐ[C.vol] fun v => (thetaMask R β v:ℂ) • (x.2 : C.Amb) v := by
    apply C.pt_coe_ambOf
    exact ((Complex.continuous_ofReal.comp (thetaMask_smooth R β).continuous).aestronglyMeasurable.smul (x.2 : C.Amb).aestronglyMeasurable)
  rw [Submodule.coe_sub]
  filter_upwards [hM,AEEqFun.coeFn_sub ((M x).2 : C.Amb) (x.2 : C.Amb)] with z hz hsub
  rw [hsub,Pi.sub_apply,hz]
  have he : (thetaMask R β z:ℂ) • (x.2 : C.Amb) z-(x.2 : C.Amb) z = ((thetaMask R β z:ℂ)-1) • (x.2 : C.Amb) z := by rw [sub_smul,one_smul]
  rw [he,norm_smul,norm_smul,norm_smul]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ |wt s z| *(ε*‖(x.2 : C.Amb) z‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

theorem thetaMaskOp_tendsto_id {R : ℝ} (hR : 0 < R) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    Tendsto (fun β => (C.thetaMaskOp hR β).op s p hz) (𝓝 0) (𝓝 (ContinuousLinearMap.id ℂ _)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [C.thetaMask_uniform_zero hR (half_pos hε)] with β hβ
  rw [dist_eq_norm]
  exact (C.thetaMaskOp_sub_id_bound hR β hz (half_pos hε).le hβ.1).trans_lt (half_lt_self hε)

theorem thetaMaskDefect_tendsto_zero {R : ℝ} (hR : 0 < R) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    Tendsto (fun β => (C.thetaMaskDefect hR β).op s p hz) (𝓝 0) (𝓝 0) := by
  let K := Classical.choose C.wedgeField_bound
  have hK : 0 ≤ K := (Classical.choose_spec C.wedgeField_bound).1
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(2*(K+‖C.oneW hz‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [C.thetaMask_uniform_zero hR hδ] with β hβ
  rw [dist_eq_norm,sub_zero]
  let M := (C.thetaMaskOp hR β).op s p hz
  let W := (C.thetaMaskDefect hR β).op s p hz
  have hM := C.thetaMaskOp_sub_id_bound hR β hz hδ.le hβ.1
  have hOne : ‖C.oneW hz - (M (0,C.oneW hz)).2‖ ≤ δ*‖C.oneW hz‖ := by
    have h := ((M-ContinuousLinearMap.id ℂ _).le_opNorm (0,C.oneW hz)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    change max ‖(M (0,C.oneW hz)).1-0‖ ‖(M (0,C.oneW hz)).2-C.oneW hz‖ ≤ δ*max ‖(0:ℂ)‖ ‖C.oneW hz‖ at h
    rw [norm_zero,max_eq_right (norm_nonneg _)] at h
    rw [norm_sub_rev]
    exact (le_max_right _ _).trans h
  have hW (x : ℂ × C.wLp s p) : ‖W x‖ ≤ (K*δ+δ*‖C.oneW hz‖)*‖x‖ := by
    let A := Classical.choose (C.thetaMask_bounds hR β)
    let B := Classical.choose (Classical.choose_spec (C.thetaMask_bounds hR β))
    have h := Classical.choose_spec (Classical.choose_spec (C.thetaMask_bounds hR β))
    let W' := C.wedgeMulOp (s := s) (p := p) (fderiv ℝ (thetaMask R β)) ((thetaMask_smooth R β).continuous_fderiv (by simp)) h.2.1 h.2.2.2
    let W'' := C.wedgeMulOp (s := s) (p := p) (fderiv ℝ (thetaMask R β)) ((thetaMask_smooth R β).continuous_fderiv (by simp)) hδ.le hβ.2
    have he : W' = W'' := by
      apply ContinuousLinearMap.ext
      intro f
      apply Subtype.ext
      rw [C.wedgeMulOp_amb_raw,C.wedgeMulOp_amb_raw]
    have hW' : ‖W'‖ ≤ K*δ := by rw [he]; exact C.norm_wedgeMulOp_le _ _ _ _
    change max ‖(0:ℂ)‖ ‖W' x.2+x.1 • (C.oneW hz-(M (0,C.oneW hz)).2)‖ ≤ _
    rw [norm_zero,max_eq_right (norm_nonneg _)]
    calc
      _ ≤ ‖W' x.2‖+‖x.1‖*‖C.oneW hz-(M (0,C.oneW hz)).2‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ (K*δ)*‖x‖+(δ*‖C.oneW hz‖)*‖x‖ := add_le_add ((W'.le_opNorm _).trans (mul_le_mul hW' (le_max_right _ _) (norm_nonneg _) (by positivity)))
        (by rw [mul_comm (δ*‖C.oneW hz‖)]; exact mul_le_mul (le_max_left _ _) hOne (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  refine (opNorm_le_bound _ (by positivity) hW).trans_lt ?_
  dsimp [δ]
  rw [← mul_div_assoc,div_mul_eq_mul_div,← add_div,div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hK hε.le,mul_nonneg (norm_nonneg (C.oneW hz)) hε.le]

theorem thetaMaskOp_zero {R : ℝ} (hR : 0 < R) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (C.thetaMaskOp hR 0).op s p hz = ContinuousLinearMap.id ℂ _ := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (C.thetaMaskOp_sub_id_bound hR 0 hz (le_refl _) (fun x => by simp [thetaMask_zero])) (norm_nonneg _)

theorem thetaMaskDefect_zero {R : ℝ} (hR : 0 < R) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    (C.thetaMaskDefect hR 0).op s p hz = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply C.hatEmbed_injective s p
  rw [(C.thetaMaskDefect hR 0).embed s p hz,zero_apply,map_zero]
  change C.hatMultiplierDefectAmb (thetaMask R 0) (C.hatEmbed s p x) = 0
  rw [thetaMask_zero]
  unfold hatMultiplierDefectAmb multiplierAmb
  simp only [fderiv_one]
  apply Prod.ext
  · rfl
  change C.ambOf (C.wedgeRaw 0 (x.2 : C.Amb))+x.1 • (C.oneAmb-C.ambOf (fun y => (1:ℂ) • C.oneAmb y)) = 0
  have hw : C.wedgeRaw (0 : V → V →L[ℝ] ℝ) (x.2 : C.Amb) = 0 := by
    funext z
    have he : C.wedgeField (0 : V → V →L[ℝ] ℝ) z = 0 := by
      calc
        _ = C.wedgeField ((0 : V → V →L[ℝ] ℝ)-0) z := by rw [sub_self]
        _ = 0 := by rw [C.wedgeField_sub,sub_self]
    rw [← C.wedgeField_apply,he,zero_apply,Pi.zero_apply]
  rw [hw,C.ambOf_zero]
  simp only [one_smul,C.pt_ambOf_coe,sub_self]
  rw [C.amb_smul_zero,add_zero]


end Chart

end Bost.Lafforgue
