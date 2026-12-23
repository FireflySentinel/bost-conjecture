module

public import Bost.Amenable.HigsonKasparovDeformationNorm
public import Bost.Amenable.HigsonKasparovDeformationTensorCore

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem continuous_symbolTensor_left (y : C₀(W × W,ℂ)) :
    Continuous fun x : C₀(V × V,ℂ) => symbolTensor e x y := by
  refine (LipschitzWith.of_dist_le_mul (K:=‖y‖₊) fun x x' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z => ?_
  rw [dist_eq_norm,coe_nnnorm]
  change ‖x ((e z.1).fst,(e z.2).fst)*y ((e z.1).snd,(e z.2).snd)-x' ((e z.1).fst,(e z.2).fst)*y ((e z.1).snd,(e z.2).snd)‖≤_
  rw [← sub_mul,norm_mul,mul_comm,← dist_eq_norm]
  exact mul_le_mul (y.toBCF.norm_coe_le_norm _)
    (BoundedContinuousFunction.dist_coe_le_dist (f:=x.toBCF) (g:=x'.toBCF) _) dist_nonneg
    (norm_nonneg _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem continuous_symbolTensor_right (x : C₀(V × V,ℂ)) :
    Continuous fun y : C₀(W × W,ℂ) => symbolTensor e x y := by
  refine (LipschitzWith.of_dist_le_mul (K:=‖x‖₊) fun y y' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z => ?_
  rw [dist_eq_norm,coe_nnnorm]
  change ‖x ((e z.1).fst,(e z.2).fst)*y ((e z.1).snd,(e z.2).snd)-x ((e z.1).fst,(e z.2).fst)*y' ((e z.1).snd,(e z.2).snd)‖≤_
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  exact mul_le_mul (x.toBCF.norm_coe_le_norm _)
    (BoundedContinuousFunction.dist_coe_le_dist (f:=y.toBCF) (g:=y'.toBCF) _) dist_nonneg
    (norm_nonneg _)

theorem continuous_fieldTensor_left (c : Time →ᵇ Operators W) :
    Continuous fun b : Time →ᵇ Operators V => fieldTensor e b c := by
  refine (LipschitzWith.of_dist_le_mul (K:=‖c‖₊) fun b b' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
  rw [dist_eq_norm,coe_nnnorm,mul_comm]
  change ‖operatorTensor e (b t) (c t)-operatorTensor e (b' t) (c t)‖≤_
  have h : operatorTensor e (b t) (c t)-operatorTensor e (b' t) (c t)=
      operatorTensor e (b t-b' t) (c t) := by
    rw [sub_eq_iff_eq_add,← operatorTensor_add_left e,sub_add_cancel]
  rw [h]
  refine (norm_operatorTensor_le e _ _).trans (mul_le_mul ?_ (c.norm_coe_le_norm t)
    (norm_nonneg (c t)) dist_nonneg)
  rw [← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist t

theorem continuous_fieldTensor_right (b : Time →ᵇ Operators V) :
    Continuous fun c : Time →ᵇ Operators W => fieldTensor e b c := by
  refine (LipschitzWith.of_dist_le_mul (K:=‖b‖₊) fun c c' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
  rw [dist_eq_norm,coe_nnnorm]
  change ‖operatorTensor e (b t) (c t)-operatorTensor e (b t) (c' t)‖≤_
  have h : operatorTensor e (b t) (c t)-operatorTensor e (b t) (c' t)=
      operatorTensor e (b t) (c t-c' t) := by
    rw [sub_eq_iff_eq_add,← operatorTensor_add_right e,sub_add_cancel]
  rw [h]
  refine (norm_operatorTensor_le e _ _).trans (mul_le_mul (b.norm_coe_le_norm t) ?_
    (norm_nonneg (c t-c' t)) ((norm_nonneg (b t)).trans (b.norm_coe_le_norm t)))
  rw [← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist t

theorem continuous_sectionTensor_left (y : Section W) :
    Continuous fun x : Section V => sectionTensor e x y :=
  ((continuous_symbolTensor_left e y.1).comp continuous_fst).prodMk
    ((continuous_fieldTensor_left e y.2).comp continuous_snd)

theorem continuous_sectionTensor_right (x : Section V) :
    Continuous fun y : Section W => sectionTensor e x y :=
  ((continuous_symbolTensor_right e x.1).comp continuous_fst).prodMk
    ((continuous_fieldTensor_right e x.2).comp continuous_snd)

theorem sectionTensor_deformation {x : Section V} {y : Section W} (hx : x ∈ deformationAlgebra)
    (hy : y ∈ deformationAlgebra) : sectionTensor e x y ∈ deformationAlgebra := by
  let S : Set (Section V) := ((deformationCore : NonUnitalStarSubalgebra ℂ (Section V)) :
    Set (Section V))
  let T : Set (Section W) := ((deformationCore : NonUnitalStarSubalgebra ℂ (Section W)) :
    Set (Section W))
  let U : Set (Section E) := closure
    ((deformationCore : NonUnitalStarSubalgebra ℂ (Section E)) :
      Set (Section E))
  have hU : IsClosed U := isClosed_closure
  have hx' : x∈closure S := hx
  have hy' : y∈closure T := hy
  have h₁ : ∀ a∈S, closure T ⊆ (fun b => sectionTensor e a b) ⁻¹' U := fun a ha =>
    closure_minimal (fun b hb => sectionTensor_core e ha hb)
      (hU.preimage (continuous_sectionTensor_right e a))
  have h₂ : closure S ⊆ (fun a => sectionTensor e a y) ⁻¹' U :=
    closure_minimal (fun a ha => h₁ a ha hy')
      (hU.preimage (continuous_sectionTensor_left e y))
  exact h₂ hx'

end Bost.Amenable.HigsonKasparov.Deformation
