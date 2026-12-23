module

public import Bost.Almost.DeRhamGroupOperator
public import Bost.Almost.DiracUnitaryContinuity
public import Bost.Almost.DeRhamPhase
public import Bost.Lafforgue.Poincare.EquivariantCompactDual
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

@[expose] public section

noncomputable section
open Set Topology Filter MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local instance deRhamGroupContinuityExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamGroupContinuityInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamGroupContinuityComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem hilbertPointField_norm_le_of (s : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B D : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (hD : 0 ≤ D) (hPD : ∀ x, ‖P x‖ ≤ D) :
    ‖C.hilbertPointField s P hP hB hPb‖ ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [C.hilbertPointField_coe s P hP hB hPb x] with y hy
  rw [hy]
  exact ((P y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPD y) (norm_nonneg _))

theorem deRhamHilbertGroupOperator_norm (g : Q) : ‖C.deRhamHilbertGroupOperator g‖ ≤ 1 :=
  (C.deRhamHilbertAct g).toLinearIsometry.norm_toContinuousLinearMap_le

theorem hilbertDeltaWedge_tendsto_one : Tendsto C.hilbertDeltaWedge (𝓝 (1 : Q)) (𝓝 0) := by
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
  have hF : ‖C.hilbertDeltaWedge g‖ ≤ κ*δ := C.hilbertPointField_norm_le_of 0 _ _ _ _ (mul_nonneg hκ hδ.le) hW
  refine hF.trans_lt ?_
  dsimp only [δ]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hκ hε.le]

private theorem unitary_linearIsometryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : H ≃ₗᵢ[ℂ] H) : e.toLinearIsometry.toContinuousLinearMap ∈ unitary (H →L[ℂ] H) := by
  let A := e.toLinearIsometry.toContinuousLinearMap
  let B := e.symm.toLinearIsometry.toContinuousLinearMap
  have he : star A = B := by
    rw [star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left]
    change ⟪x,e y⟫_ℂ = ⟪e.symm x,y⟫_ℂ
    rw [← e.inner_map_map (e.symm x) y,e.apply_symm_apply]
  apply Unitary.mem_iff.mpr
  change star A*A=1 ∧ A*star A=1
  rw [he]
  constructor <;> apply ContinuousLinearMap.ext <;> intro x
  · exact e.symm_apply_apply x
  · exact e.apply_symm_apply x

theorem deRhamHilbertUnitary (g : Q) : C.deRhamHilbertGroupOperator g ∈ unitary (L2 →L[ℂ] L2) :=
  @unitary_linearIsometryEquiv L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) (C.deRhamHilbertAct g)

def deRhamHilbertGroupHom : Q →* unitary (L2 →L[ℂ] L2) where
  toFun g := ⟨C.deRhamHilbertGroupOperator g,C.deRhamHilbertUnitary g⟩
  map_one' := Subtype.ext (ContinuousLinearMap.ext (C.deRhamHilbertAct_one))
  map_mul' g h := Subtype.ext (ContinuousLinearMap.ext (C.deRhamHilbertAct_mul g h))

def deRhamHilbertConjugation (g : Q) : (L2 →L[ℂ] L2) ≃⋆ₐ[ℂ] (L2 →L[ℂ] L2) :=
  Unitary.conjStarAlgAut ℂ (L2 →L[ℂ] L2) (C.deRhamHilbertGroupHom g)

theorem deRhamHilbertConjugation_eq (g : Q) (B : L2 →L[ℂ] L2) : C.deRhamHilbertConjugation g B =
    C.deRhamHilbertGroupOperator g*B*C.deRhamHilbertGroupOperator g⁻¹ := by
  change C.deRhamHilbertGroupOperator g*B*star (C.deRhamHilbertGroupOperator g) = _
  rw [C.deRhamHilbertGroupOperator_star]

variable [IsTopologicalGroup Q]

omit [IsTopologicalGroup Q] in
theorem twistedExteriorGroupDefect_norm_le (s : ℝ) (g : Q) :
    ‖C.twistedExteriorGroupDefect s g‖ ≤ |s| * ‖C.hilbertDeltaWedge g‖ := by
  rw [twistedExteriorGroupDefect,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
  exact mul_le_of_le_one_right (norm_nonneg _) (C.deRhamHilbertGroupOperator_norm g)

theorem twistedDiracGroupDefect_norm_tendsto_one (s : ℝ) :
    Tendsto (fun g : Q => ‖C.twistedDiracGroupDefect s g‖) (𝓝 1) (𝓝 0) := by
  have hD := (C.hilbertDeltaWedge_tendsto_one).norm
  rw [norm_zero] at hD
  have hInv : Tendsto (fun g : Q => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using continuous_inv.tendsto (1 : Q)
  have hsum : Tendsto (fun g : Q => |s| *‖C.hilbertDeltaWedge g‖ + |s| *‖C.hilbertDeltaWedge g⁻¹‖) (𝓝 1) (𝓝 0) := by
    have h := (hD.const_mul |s|).add ((hD.comp hInv).const_mul |s|)
    simpa only [Function.comp_apply,mul_zero,zero_add] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsum.eventually_lt_const hε] with g hg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine (norm_sub_le _ _).trans_lt ?_
  have hstar : ‖star (C.twistedExteriorGroupDefect s g⁻¹)‖ = ‖C.twistedExteriorGroupDefect s g⁻¹‖ :=
    @norm_star (L2 →L[ℂ] L2) _ _ _ _
  rw [hstar]
  exact (add_le_add (C.twistedExteriorGroupDefect_norm_le s g)
    (C.twistedExteriorGroupDefect_norm_le s g⁻¹)).trans_lt hg

variable {s : ℝ} (hs : C.region s 2)

theorem continuous_deRhamHilbertConjugation_btr :
    Continuous (fun g => C.deRhamHilbertConjugation g (Dirac.btr (C.twistedDirac_selfAdjoint hs))) := by
  let T : L2 →ₗ.[ℂ] L2 := C.twistedDirac hs
  let hT := C.twistedDirac_selfAdjoint hs
  exact @Dirac.continuous_unitaryConjugate_btr L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) Q _ _ _
    C.deRhamHilbertGroupHom T hT (C.twistedDiracGroupDefect s) C.deRhamHilbertGroupOperator_norm
    (C.twistedDiracGroupDefect_norm_tendsto_one s) (fun g x hx => C.twistedDiracGroupCovariant hs g hx)

theorem deRhamHilbertPhase_conjugate_continuous :
    Continuous (fun g => C.deRhamHilbertConjugation g (C.deRhamHilbertPhase hs)) := by
  let T : L2 →ₗ.[ℂ] L2 := C.twistedDirac hs
  let hT := C.twistedDirac_selfAdjoint hs
  have hP := @Dirac.continuous_unitaryConjugate_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) Q _ _ _
    C.deRhamHilbertGroupHom (Dirac.kernelProjection hT) (Dirac.kernelProjection_isSelfAdjoint hT)
    (@Dirac.kernelProjection_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
      (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) T hT
      (C.twistedDirac_kernel_finiteDimensional hs)) C.deRhamHilbertGroupOperator_norm C.deRhamHilbertAct_continuous
  exact Dirac.continuous_transformed_phase hT C.deRhamHilbertConjugation (C.twistedDirac_gap hs)
    (C.continuous_deRhamHilbertConjugation_btr hs) hP

end Bost.Lafforgue.Chart
