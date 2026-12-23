module

public import Bost.Amenable.HigsonKasparovDeformationFourier
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
open MeasureTheory Filter Set ContinuousLinearMap

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (f : E →ᵇ ℂ) (hf : HasCompactSupport f) (k : E → V) (hk : Continuous k)
variable (M : ℝ) (hM : ∀ t, ‖k t‖ ≤ M)

def window : L2 E := (f.continuous.memLp_of_hasCompactSupport hf).toLp _

theorem window_ae : ⇑(window f hf) =ᵐ[volume] f := MemLp.coeFn_toLp _

omit [CompleteSpace V] in
include hf hk hM in
theorem field_memLp (v : V) : MemLp (fun t => f t * ⟪k t,v⟫_ℂ) 2 volume := by
  apply (f.continuous.memLp_of_hasCompactSupport hf).of_le_mul (c := M*‖v‖) ((f.continuous.mul (hk.inner continuous_const)).aestronglyMeasurable)
  exact .of_forall fun t => by
    change ‖f t * ⟪k t,v⟫_ℂ‖ ≤ _
    rw [norm_mul,mul_comm ‖f t‖]
    exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))) (norm_nonneg _)

def fieldValue (v : V) : L2 E := (field_memLp f hf k hk M hM v).toLp _

omit [CompleteSpace V] in
theorem fieldValue_ae (v : V) : ⇑(fieldValue f hf k hk M hM v) =ᵐ[volume] fun t => f t * ⟪k t,v⟫_ℂ := MemLp.coeFn_toLp _

def fieldLin : V →ₗ[ℂ] L2 E where
  toFun := fieldValue f hf k hk M hM
  map_add' v w := by
    apply Lp.ext
    filter_upwards [fieldValue_ae f hf k hk M hM (v+w),fieldValue_ae f hf k hk M hM v,fieldValue_ae f hf k hk M hM w,Lp.coeFn_add (fieldValue f hf k hk M hM v) (fieldValue f hf k hk M hM w)] with t h h1 h2 h3
    change fieldValue f hf k hk M hM (v+w) t = (fieldValue f hf k hk M hM v + fieldValue f hf k hk M hM w) t
    rw [h,h3,Pi.add_apply,h1,h2,inner_add_right,mul_add]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [fieldValue_ae f hf k hk M hM (a • v),fieldValue_ae f hf k hk M hM v,Lp.coeFn_smul a (fieldValue f hf k hk M hM v)] with t h h1 h2
    change fieldValue f hf k hk M hM (a • v) t = (a • fieldValue f hf k hk M hM v) t
    rw [h,h2,Pi.smul_apply,h1,inner_smul_right,smul_eq_mul]
    ring

def fieldOp : V →L[ℂ] L2 E :=
  (fieldLin f hf k hk M hM).mkContinuous (M*‖window f hf‖) fun v => by
    have h : ‖fieldValue f hf k hk M hM v‖ ≤ (M*‖v‖)*‖window f hf‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [fieldValue_ae f hf k hk M hM v,window_ae f hf] with t h1 h2
      rw [h1,h2,norm_mul,mul_comm ‖f t‖]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))) (norm_nonneg _)
    exact h.trans_eq (by ring)

omit [CompleteSpace V] in
theorem fieldOp_ae (v : V) : ⇑(fieldOp f hf k hk M hM v) =ᵐ[volume] fun t => f t * ⟪k t,v⟫_ℂ := fieldValue_ae f hf k hk M hM v

omit [CompleteSpace V] in
theorem fieldOp_compact : IsCompactOperator (fieldOp f hf k hk M hM) := by
  classical
  let A := fieldOp f hf k hk M hM
  apply (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ) (M₁ := V) (M₂ := L2 E)).closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  let δ := ε / (2*(‖window f hf‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,_,hs,hcover⟩ := (hf.image hk).finite_cover_balls hδ
  let U := Submodule.span ℂ s
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hs
  let P := U.starProjection
  let B := A.comp P
  have hP : IsCompactOperator P := by
    have h := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := U)).2 inferInstance
    exact (h.comp_clm U.orthogonalProjectionOnto).clm_comp U.subtypeL
  have hB : IsCompactOperator B := hP.clm_comp A
  refine ⟨B,hB,?_⟩
  rw [dist_eq_norm]
  have hn : ‖A-B‖ ≤ δ*‖window f hf‖ := by
    apply opNorm_le_bound _ (mul_nonneg hδ.le (norm_nonneg _)) fun v => ?_
    have h : ‖(A-B) v‖ ≤ (δ*‖v‖)*‖window f hf‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [fieldOp_ae f hf k hk M hM v,fieldOp_ae f hf k hk M hM (P v),Lp.coeFn_sub (A v) (B v),window_ae f hf] with t h1 h2 h3 h4
      change ‖(A v-B v) t‖ ≤ _
      rw [h3,Pi.sub_apply]
      change ‖A v t-A (P v) t‖ ≤ _
      rw [h1,h2,h4,← mul_sub,← U.inner_starProjection_left_eq_right,← inner_sub_left,norm_mul,mul_comm ‖f t‖]
      by_cases ht : t ∈ tsupport f
      · obtain ⟨z,hz,hzt⟩ := Set.mem_iUnion₂.1 (hcover ⟨t,ht,rfl⟩)
        have hp : ‖k t - P (k t)‖ ≤ δ := by
          rw [← dist_eq_norm,U.dist_starProjection_eq_infDist]
          exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hz)).trans (Metric.mem_ball.1 hzt).le
        exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _)
      · have hz : f t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [hz]
    exact h.trans_eq (by ring)
  refine hn.trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg (window f hf)]

end Bost.Amenable.HigsonKasparov.Deformation
