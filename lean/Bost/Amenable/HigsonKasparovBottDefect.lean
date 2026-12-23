module

public import Bost.Amenable.HigsonKasparovBottApproximants
public import Bost.Amenable.HigsonKasparovLocalStageUnit

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap
open scoped ZeroAtInfty MultiplierAlgebra

namespace Bost.Amenable.HigsonKasparov

def bottDefectScalar : C₀(ℝ,ℂ) where
  toFun x := ((1+x^2)⁻¹ : ℝ)
  continuous_toFun := by
    have h : Continuous (fun x : ℝ => 1+x^2) := continuous_const.add (continuous_id.pow 2)
    exact Complex.continuous_ofReal.comp (h.inv₀ (fun x => by positivity))
  zero_at_infty' := by
    have hx : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
      simp only [← Real.norm_eq_abs]
      exact tendsto_norm_cocompact_atTop
    have h : Tendsto (fun x : ℝ => 1+x^2) (cocompact ℝ) atTop := by
      apply tendsto_atTop_mono (fun x => ?_) hx
      nlinarith [abs_nonneg x, sq_abs x]
    have he := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp h)
    simpa only [Complex.ofReal_zero,Function.comp_def] using he

theorem norm_bottDefectScalar_le : ‖bottDefectScalar‖ ≤ 1 := by
  change ‖bottDefectScalar.toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro x
  change ‖(((1+x^2)⁻¹ : ℝ):ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

theorem bottScalar_square_defect (x : ℝ) :
    (bottBoundedScalar x)^2+(1+x^2)⁻¹=1 := by
  rw [bottBoundedScalar,div_pow,Real.sq_sqrt (by positivity)]
  have h : 1+x^2 ≠ 0 := by positivity
  field_simp
  ring

def bottUnitApproximant (n : ℕ) : C₀(ℝ,ℂ) :=
  bottApproximant n*bottApproximant n + bottDefectScalar

theorem norm_bottUnitApproximant_le (n : ℕ) : ‖bottUnitApproximant n‖ ≤ 2 := by
  rw [bottUnitApproximant]
  have h : ‖bottApproximant n*bottApproximant n‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_mul (norm_bottApproximant_le n) (norm_bottApproximant_le n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (norm_add_le _ _).trans (by linarith [h,norm_bottDefectScalar_le])

theorem locallyUniformUnit_bottUnitApproximant : LocallyUniformUnit (fun n x => bottUnitApproximant n x) := by
  intro K hK ε hε
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_abs.continuousOn
  have h : Tendsto (fun n : ℕ => max 0 R/(n+1:ℝ)) atTop (𝓝 0) := by
    have he := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max 0 R)
    simpa only [mul_one_div,mul_zero] using he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun n hn x hx => ?_⟩
  have hxR : |x| ≤ max 0 R := (hR (mem_image_of_mem abs hx)).trans (le_max_right _ _)
  have h₁ : ‖bottApproximant n x-(bottBoundedScalar x:ℂ)‖ < ε/2 :=
    (bottApproximant_error n x).trans_lt ((div_le_div_of_nonneg_right hxR (by positivity)).trans_lt (hN n hn))
  have hu : (bottBoundedScalar x:ℂ)*(bottBoundedScalar x:ℂ)+bottDefectScalar x = 1 := by
    change ((bottBoundedScalar x:ℝ):ℂ)*((bottBoundedScalar x:ℝ):ℂ)+((1+x^2)⁻¹:ℝ) = 1
    rw [← Complex.ofReal_mul,← Complex.ofReal_add,← pow_two,bottScalar_square_defect,Complex.ofReal_one]
  have h₂ : ‖bottApproximant n x‖ ≤ 1 :=
    ((bottApproximant n).toBCF.norm_coe_le_norm x).trans (norm_bottApproximant_le n)
  have h₃ : ‖(bottBoundedScalar x:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_bottBoundedScalar_le x
  change ‖bottApproximant n x*bottApproximant n x+bottDefectScalar x-1‖ < ε
  rw [← hu,add_sub_add_right_eq_sub]
  have he : bottApproximant n x*bottApproximant n x-(bottBoundedScalar x:ℂ)*(bottBoundedScalar x:ℂ) =
    (bottApproximant n x-(bottBoundedScalar x:ℂ))*bottApproximant n x+(bottBoundedScalar x:ℂ)*(bottApproximant n x-(bottBoundedScalar x:ℂ)) := by ring
  rw [he]
  calc
    _ ≤ ‖(bottApproximant n x-(bottBoundedScalar x:ℂ))*bottApproximant n x‖+
      ‖(bottBoundedScalar x:ℂ)*(bottApproximant n x-(bottBoundedScalar x:ℂ))‖ := norm_add_le _ _
    _ ≤ 2*‖bottApproximant n x-(bottBoundedScalar x:ℂ)‖ := by
      refine add_le_add (norm_mul_le _ _) (norm_mul_le _ _) |>.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg (bottApproximant n x-(bottBoundedScalar x:ℂ))),
        mul_le_mul_of_nonneg_right h₃ (norm_nonneg (bottApproximant n x-(bottBoundedScalar x:ℂ)))]
    _ < ε := by linarith

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def globalBottDefect : HilbertAlgebra H :=
  hilbertStageInclude H (affineOriginStage H) (bottFunction bottDefectScalar)

def globalBottUnitApproximant (n : ℕ) : HilbertAlgebra H :=
  hilbertStageInclude H (affineOriginStage H) (bottFunction (bottUnitApproximant n))

theorem globalBottUnitApproximant_eq (n : ℕ) :
    globalBottUnitApproximant H n = globalBottApproximant H n*globalBottApproximant H n+globalBottDefect H := by
  let P := affineOriginStage H
  let F := finiteBottMap (finiteAffineDim H P)
  change hilbertStageInclude H P (F (bottApproximant n*bottApproximant n+bottDefectScalar)) =
    hilbertStageInclude H P (F (bottApproximant n))*hilbertStageInclude H P (F (bottApproximant n))+
      hilbertStageInclude H P (F bottDefectScalar)
  rw [map_add,map_mul,map_add,map_mul]

theorem norm_globalBottUnitApproximant_le (n : ℕ) : ‖globalBottUnitApproximant H n‖ ≤ 2 := by
  rw [globalBottUnitApproximant,norm_hilbertStageInclude]
  exact (norm_bottFunction_le _).trans (norm_bottUnitApproximant_le n)

theorem tendsto_globalBottUnit_stage (P : FiniteAffineStage H) (f : finiteAffineAlg P) :
    Tendsto (fun n => globalBottUnitApproximant H n*hilbertStageInclude H P f) atTop (𝓝 (hilbertStageInclude H P f)) := by
  obtain ⟨Q,h₁,h₂⟩ := exists_ge_ge (affineOriginStage H) P
  let b (n : ℕ) : finiteAffineAlg Q := finiteAffineTransition h₁ (bottFunction (bottUnitApproximant n))
  let a := finiteAffineTransition h₂ f
  have hb : ∀ n, ‖b n‖ ≤ 2 := fun n => (norm_finiteAffineTransition h₁ _).trans_le
    ((norm_bottFunction_le _).trans (norm_bottUnitApproximant_le n))
  have hloc : LocallyUniformUnit (fun n x => b n x) :=
    locallyUniformUnit_affineTransition h₁ (locallyUniformUnit_bottFunction locallyUniformUnit_bottUnitApproximant _)
  have h := tendsto_mul_stage_of_locallyUniformUnit hloc 2 (by norm_num) hb a
  have hi : Isometry (hilbertStageInclude H Q) := Isometry.of_dist_eq (hilbertStageInclude_dist Q)
  have h' := hi.continuous.tendsto a |>.comp h
  have he (n : ℕ) : globalBottUnitApproximant H n*hilbertStageInclude H P f = hilbertStageInclude H Q (b n*a) := by
    rw [globalBottUnitApproximant,← hilbertStageInclude_map H _ Q h₁,← hilbertStageInclude_map H P Q h₂,map_mul]
  change Tendsto (fun n => hilbertStageInclude H Q (b n*a)) atTop (𝓝 (hilbertStageInclude H Q a)) at h'
  simp_rw [← he] at h'
  simpa only [a,hilbertStageInclude_map] using h'

theorem tendsto_globalBottUnit (x : HilbertAlgebra H) :
    Tendsto (fun n => globalBottUnitApproximant H n*x) atTop (𝓝 x) := by
  let T := StrictLimit.left (globalBottUnitApproximant H)
  have hT := StrictLimit.norm_left (globalBottUnitApproximant H) 2 (by norm_num) (norm_globalBottUnitApproximant_le H)
  have hc : ∀ x, CauchySeq (fun n => T n x) := by
    apply StrongLimit.cauchy_all_of_dense T 2 (by norm_num) hT (dense_hilbertStageIncludes H)
    intro y hy
    obtain ⟨P,f,rfl⟩ := mem_iUnion.mp hy
    exact (tendsto_globalBottUnit_stage H P f).cauchySeq
  let L := StrongLimit.operator T 2 hT hc
  have he : L = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    have hcont : IsClosed {z : HilbertAlgebra H | L z=z} := isClosed_eq L.continuous continuous_id
    apply hcont.closure_subset_iff.mpr _ (dense_hilbertStageIncludes H y)
    intro z hz
    obtain ⟨P,f,rfl⟩ := mem_iUnion.mp hz
    exact tendsto_nhds_unique (StrongLimit.tendsto_operator T 2 hT hc _) (tendsto_globalBottUnit_stage H P f)
  have h := StrongLimit.tendsto_operator T 2 hT hc x
  change Tendsto (fun n => globalBottUnitApproximant H n*x) atTop (𝓝 (L x)) at h
  rw [he,one_apply_eq_self] at h
  exact h

theorem globalBottTransform_square (x : HilbertAlgebra H) :
    (globalBottTransform H).fst ((globalBottTransform H).fst x) = x-globalBottDefect H*x := by
  let F := globalBottTransform H
  let u := globalBottApproximant H
  let T := StrictLimit.left u
  have hT := StrictLimit.norm_left u 1 zero_le_one (norm_globalBottApproximant H)
  have hu : Tendsto (fun n => u n*x) atTop (𝓝 (F.fst x)) :=
    StrictLimit.tendsto_left u 1 zero_le_one (norm_globalBottApproximant H) _ _ x
  have hp := StrongLimit.tendsto_apply_of_tendsto T 1 hT (globalBottApproximant_cauchy_left H)
    (fun n => u n*x) hu
  have h := (tendsto_globalBottUnit H x).sub_const (globalBottDefect H*x)
  apply tendsto_nhds_unique hp
  have he (n : ℕ) : globalBottUnitApproximant H n*x-globalBottDefect H*x = T n (u n*x) := by
    rw [globalBottUnitApproximant_eq,add_mul,add_sub_cancel_right]
    exact mul_assoc _ _ _
  simpa only [he] using h

theorem globalBottApproximant_star (n : ℕ) :
    star (globalBottApproximant H n) = globalBottApproximant H n := by
  let P := affineOriginStage H
  let F := finiteBottMap (finiteAffineDim H P)
  change star (hilbertStageInclude H P (F (bottApproximant n))) = _
  rw [← map_star,← map_star]
  have he : star (bottApproximant n) = bottApproximant n := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change star ((bottBoundedScalar x*bottCutoff n x:ℝ):ℂ) = _
    exact Complex.conj_ofReal _
  rw [he]
  rfl

theorem globalBottTransform_selfAdjoint : IsSelfAdjoint (globalBottTransform H) :=
  StrictLimit.multiplier_selfAdjoint _ _ _ _ _ _ (globalBottApproximant_star H)

end Bost.Amenable.HigsonKasparov
