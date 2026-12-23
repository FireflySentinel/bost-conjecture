module

public import Bost.Amenable.HigsonKasparovDeformationSection
public import Bost.Amenable.HigsonKasparovDeformationTensorQuantize

@[expose] public noncomputable section

open Filter Topology Set ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : E ≃ₗᵢ[ℝ] WithLp 2 (V × W))

def phaseSplit : E × E ≃ₜ (V × V) × (W × W) :=
  ((splittingHomeomorph e).prodCongr (splittingHomeomorph e)).trans
    (Homeomorph.prodProdProdComm V W V W)

def symbolTensor (x : C₀(V × V,ℂ)) (y : C₀(W × W,ℂ)) :
    C₀(E × E,ℂ) :=
  (c0ExternalProduct x y).comp (phaseSplit e).toCocompactMap

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem symbolTensor_apply (x : C₀(V × V,ℂ)) (y : C₀(W × W,ℂ)) (ξ η : E) :
    symbolTensor e x y (ξ,η)=x ((e ξ).fst,(e η).fst)*y ((e ξ).snd,(e η).snd) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem norm_symbolTensor_le (x : C₀(V × V,ℂ)) (y : C₀(W × W,ℂ)) :
    ‖symbolTensor e x y‖≤‖x‖*‖y‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  change ‖x ((e z.1).fst,(e z.2).fst)*y ((e z.1).snd,(e z.2).snd)‖≤_
  rw [norm_mul]
  exact mul_le_mul (x.toBCF.norm_coe_le_norm _) (y.toBCF.norm_coe_le_norm _) (norm_nonneg _)
    (norm_nonneg _)

theorem norm_fieldTensor_apply_le (b : Time →ᵇ Operators V) (c : Time →ᵇ Operators W) (t : Time) :
    ‖operatorTensor e (b t) (c t)‖≤‖b‖*‖c‖ :=
  (norm_operatorTensor_le e _ _).trans (mul_le_mul (b.norm_coe_le_norm t) (c.norm_coe_le_norm t)
    (norm_nonneg (c t)) ((norm_nonneg (b t)).trans (b.norm_coe_le_norm t)))

def fieldTensor (b : Time →ᵇ Operators V) (c : Time →ᵇ Operators W) :
    Time →ᵇ Operators E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => operatorTensorCLM e (b t) (c t))
    (((operatorTensorCLM e).continuous.comp b.continuous).clm_apply c.continuous)
    (‖b‖*‖c‖) (norm_fieldTensor_apply_le e b c)

def sectionTensor (x : Section V) (y : Section W) : Section E :=
  (symbolTensor e x.1 y.1,fieldTensor e x.2 y.2)

theorem sectionTensor_add_left (x x' : Section V) (y : Section W) :
    sectionTensor e (x+x') y=sectionTensor e x y+sectionTensor e x' y := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    exact add_mul _ _ _
  · apply BoundedContinuousFunction.ext
    intro t
    exact operatorTensor_add_left e _ _ _

theorem sectionTensor_add_right (x : Section V) (y y' : Section W) :
    sectionTensor e x (y+y')=sectionTensor e x y+sectionTensor e x y' := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    exact mul_add _ _ _
  · apply BoundedContinuousFunction.ext
    intro t
    exact operatorTensor_add_right e _ _ _

theorem sectionTensor_smul_left (a : ℂ) (x : Section V) (y : Section W) :
    sectionTensor e (a • x) y=a • sectionTensor e x y := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change (a*x.1 ((e z.1).fst,(e z.2).fst))*y.1 ((e z.1).snd,(e z.2).snd)=
      a*(x.1 ((e z.1).fst,(e z.2).fst)*y.1 ((e z.1).snd,(e z.2).snd))
    exact mul_assoc _ _ _
  · apply BoundedContinuousFunction.ext
    intro t
    exact operatorTensor_smul_left e _ _ _

theorem sectionTensor_smul_right (a : ℂ) (x : Section V) (y : Section W) :
    sectionTensor e x (a • y)=a • sectionTensor e x y := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    change x.1 ((e z.1).fst,(e z.2).fst)*(a*y.1 ((e z.1).snd,(e z.2).snd))=
      a*(x.1 ((e z.1).fst,(e z.2).fst)*y.1 ((e z.1).snd,(e z.2).snd))
    exact mul_left_comm _ _ _
  · apply BoundedContinuousFunction.ext
    intro t
    exact operatorTensor_smul_right e _ _ _

theorem sectionTensor_mul (x x' : Section V) (y y' : Section W) :
    sectionTensor e (x*x') (y*y')=sectionTensor e x y*sectionTensor e x' y' := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    exact mul_mul_mul_comm _ _ _ _
  · apply BoundedContinuousFunction.ext
    intro t
    exact operatorTensor_mul e _ _ _ _

theorem sectionTensor_star (x : Section V) (y : Section W) :
    sectionTensor e (star x) (star y)=star (sectionTensor e x y) := by
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    exact (star_mul' _ _).symm
  · apply BoundedContinuousFunction.ext
    intro t
    exact operatorTensor_star e _ _

theorem norm_sectionTensor_le (x : Section V) (y : Section W) :
    ‖sectionTensor e x y‖≤‖x‖*‖y‖ := by
  refine max_le ((norm_symbolTensor_le e _ _).trans
    (mul_le_mul (_root_.norm_fst_le x) (_root_.norm_fst_le y) (norm_nonneg y.1)
      ((norm_nonneg x.1).trans (_root_.norm_fst_le x)))) ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  exact (norm_fieldTensor_apply_le e x.2 y.2 t).trans
    (mul_le_mul (_root_.norm_snd_le x) (_root_.norm_snd_le y) (norm_nonneg y.2)
      ((norm_nonneg x.2).trans (_root_.norm_snd_le x)))

end Bost.Amenable.HigsonKasparov.Deformation
