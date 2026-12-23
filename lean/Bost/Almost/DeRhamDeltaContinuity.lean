module

public import Bost.Almost.DeRhamCorrectionCovariance

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem deltaWedgeOp_tendsto_one : Tendsto (C.deltaWedgeOp (s := s) (p := p)) (𝓝 (1 : Q)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let κ := Classical.choose C.wedgeField_bound
  have hκ : 0 ≤ κ := (Classical.choose_spec C.wedgeField_bound).1
  let δ := ε/(2*(κ+1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hz : C.weightDelta (1 : Q) = fun _ => 0 := by
    funext x
    unfold weightDelta
    rw [C.rhoCenter_eq,inv_one,one_smul,sub_self]
  have h₀ : C.realWeightRatio 1 (1 : Q) = fun _ => 1 := by
    funext x
    simp only [realWeightRatio,hz,mul_zero,Real.exp_zero]
  have hpar : Tendsto (fun g : Q => ((1:ℝ),g)) (𝓝 (1 : Q)) (𝓝 (1,1)) :=
    (continuous_const.prodMk continuous_id).tendsto (1 : Q)
  have hg : Tendsto (fun g : Q => ‖g • (0 : V)‖) (𝓝 (1 : Q)) (𝓝 0) := by
    have hc : Continuous fun g : Q => g • (0 : V) := C.continuous_smul.comp (continuous_id.prodMk continuous_const)
    have h := hc.norm.tendsto (1 : Q)
    simpa only [one_smul,norm_zero] using h
  filter_upwards [hpar.eventually (C.weightRatio_fderiv_eventually_uniform (1,1)
      (show 0 < Real.exp (-2)*δ from mul_pos (Real.exp_pos _) hδ)),
    hg.eventually_lt_const (show (0:ℝ) < 1 from zero_lt_one)] with g hr hg'
  have hD (x : V) : ‖(fderiv ℝ (C.weightDelta g) x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ δ := by
    have hh := hr x
    change ‖((fderiv ℝ (C.realWeightRatio 1 g) x-fderiv ℝ (C.realWeightRatio 1 (1 : Q)) x).comp
      ((C.frame x).symm : V →L[ℝ] V))‖ ≤ Real.exp (-2)*δ at hh
    rw [h₀,fderiv_const_apply,sub_zero] at hh
    have hr : fderiv ℝ (C.realWeightRatio 1 g) x = Real.exp (C.weightDelta g x) • fderiv ℝ (C.weightDelta g) x := by
      have h := C.weightRatio_real_fderiv 1 g x
      have he : C.realWeightRatio 1 g = fun x => Real.exp (C.weightDelta g x) := by
        funext x
        simp only [realWeightRatio,one_mul]
      rw [he]
      simpa only [one_mul] using h
    rw [hr,ContinuousLinearMap.smul_comp,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    have hmag := C.weightDelta_bound g x
    have hge : Real.exp (-2) ≤ Real.exp (C.weightDelta g x) := Real.exp_le_exp.mpr (by
      have h := neg_le_of_abs_le (hmag.trans (show ‖g • (0:V)‖+1 ≤ 2 by linarith))
      simpa only [neg_sub] using h)
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hh) (Real.exp_pos _)
  have hW (x : V) : ‖C.wedgeField (fderiv ℝ (C.weightDelta g)) x‖ ≤ κ*δ :=
    ((Classical.choose_spec C.wedgeField_bound).2 _ x).trans (mul_le_mul_of_nonneg_left (hD x) hκ)
  rw [dist_zero_right]
  have hF : ‖C.deltaWedgeOp (s := s) (p := p) g‖ ≤ κ*δ := by
    apply opNorm_le_bound _ (mul_nonneg hκ hδ.le)
    intro f
    apply C.th_norm_le_of_ae f (C.deltaWedgeOp g f) (mul_nonneg hκ hδ.le)
    filter_upwards [C.deltaWedgeOp_coe g f] with y hy
    rw [hy,norm_smul,norm_smul]
    calc
      _ ≤ ‖wt s y‖ * ((κ*δ)*‖(f : C.Amb) y‖) :=
        mul_le_mul_of_nonneg_left (((C.wedgeField (fderiv ℝ (C.weightDelta g)) y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hW y) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  refine hF.trans_lt ?_
  dsimp only [δ]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hκ hε.le]


local notation "Y" => C.wLp s p
local notation "φ" => C.chartConjugation (s := s) (p := p)
local notation "W" => C.rhoWedgeOp s p
local notation "δ" => C.deltaWedgeOp (s := s) (p := p)

theorem chartConjugation_comp (g h : Q) (A : Y →L[ℂ] Y) :
    φ (g*h) A=φ g (φ h A) := by
  apply ContinuousLinearMap.ext
  intro x
  change C.chartAct s p (g*h) (A (C.chartAct s p (g*h)⁻¹ x)) =
    C.chartAct s p g (C.chartAct s p h (A (C.chartAct s p h⁻¹ (C.chartAct s p g⁻¹ x))))
  have hm (a b : Q) (y : Y) : C.chartAct s p (a*b) y=C.chartAct s p a (C.chartAct s p b y) :=
    Subtype.ext (C.pt_actAmb_mul a b y.val).symm
  have h1 := (congrArg (fun j : Q => C.chartAct s p j x) (mul_inv_rev g h)).trans (hm h⁻¹ g⁻¹ x)
  exact (hm g h _).trans (congrArg (fun v => C.chartAct s p g (C.chartAct s p h (A v))) h1)

theorem chartConjugation_continuous_op (g : Q) : Continuous (φ g) :=
  (C.chartActEquiv s p g).arrowCongr (C.chartActEquiv s p g) |>.continuous

theorem deltaWedgeOp_mul_aux {R : Type*} [Ring R] (F G H : R →+* R) (W₀ δg δh δgh : R)
    (h₁ : F W₀=W₀+δg) (h₂ : G W₀=W₀+δh) (h₃ : H W₀=W₀+δgh) (h₄ : H W₀=F (G W₀)) :
    δgh=δg+F δh := by
  rw [h₃,h₂,map_add,h₁,add_assoc] at h₄
  exact add_left_cancel h₄

theorem deltaWedgeOp_mul (g h : Q) : δ (g*h)=δ g+φ g (δ h) :=
  deltaWedgeOp_mul_aux (φ g).toRingHom (φ h).toRingHom (φ (g*h)).toRingHom W (δ g) (δ h) (δ (g*h))
    (C.chartConjugation_W (s := s) (p := p) g) (C.chartConjugation_W (s := s) (p := p) h) (C.chartConjugation_W (s := s) (p := p) (g*h))
    (C.chartConjugation_comp (s := s) (p := p) g h W)

variable [IsTopologicalGroup Q]

theorem continuous_cocycle_aux {R : Type*} [NormedRing R] (D : Q → R) (F : Q → R →+* R)
    (h₁ : Tendsto D (𝓝 1) (𝓝 0)) (hF : ∀ g, Continuous (F g))
    (hm : ∀ g h, D (g*h)=D g+F g (D h)) : Continuous D := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have hG : Tendsto (fun h : Q => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    have hc : Continuous (fun h : Q => g⁻¹*h) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hc.tendsto g
  have hδ := h₁.comp hG
  have hF' := ((hF g).tendsto 0).comp hδ
  have hsum := (tendsto_const_nhds (x := D g)).add hF'
  rw [Function.comp_def,map_zero,add_zero] at hsum
  exact hsum.congr' (Eventually.of_forall (fun h => by
    have h' := hm g (g⁻¹*h)
    simpa only [Function.comp_apply,← mul_assoc,mul_inv_cancel,one_mul] using h'.symm))

theorem deltaWedgeOp_continuous : Continuous δ :=
  continuous_cocycle_aux δ (fun g => (φ g).toRingHom) (C.deltaWedgeOp_tendsto_one (s := s) (p := p))
    (C.chartConjugation_continuous_op (s := s) (p := p)) (C.deltaWedgeOp_mul (s := s) (p := p))

end Bost.Lafforgue.Chart
