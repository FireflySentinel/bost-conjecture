module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
open MeasureTheory Filter ContinuousLinearMap

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E] 
variable {𝕜 : Type*} [RCLike 𝕜]
abbrev FunctionL2 (E 𝕜 : Type*) [MeasureSpace E] [RCLike 𝕜] := Lp 𝕜 2 (volume : Measure E)

theorem mul_memLp (f : E →ᵇ 𝕜) (x : FunctionL2 E 𝕜) : MemLp (fun t => f t*x t) 2 volume :=
  (Lp.memLp x).of_le_mul (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
    (.of_forall fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _))

def mulValue (f : E →ᵇ 𝕜) (x : FunctionL2 E 𝕜) : FunctionL2 E 𝕜 := (mul_memLp f x).toLp _

theorem mulValue_ae (f : E →ᵇ 𝕜) (x : FunctionL2 E 𝕜) :
    ⇑(mulValue f x) =ᵐ[volume] fun t => f t*x t := (mul_memLp f x).coeFn_toLp

def mulLin (f : E →ᵇ 𝕜) : FunctionL2 E 𝕜 →ₗ[𝕜] FunctionL2 E 𝕜 where
  toFun := mulValue f
  map_add' x y := by
    apply Lp.ext
    filter_upwards [mulValue_ae f (x+y),mulValue_ae f x,mulValue_ae f y,Lp.coeFn_add x y,Lp.coeFn_add (mulValue f x) (mulValue f y)] with t h h1 h2 h3 h4
    change mulValue f (x+y) t = (mulValue f x + mulValue f y) t
    rw [h,h3,h4,Pi.add_apply,Pi.add_apply,h1,h2,mul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [mulValue_ae f (c • x),mulValue_ae f x,Lp.coeFn_smul c x,Lp.coeFn_smul c (mulValue f x)] with t h h1 h2 h3
    change mulValue f (c • x) t = (c • mulValue f x) t
    rw [h,h2,h3,Pi.smul_apply,Pi.smul_apply,h1,smul_eq_mul,smul_eq_mul]
    ring

def mulOp (f : E →ᵇ 𝕜) : FunctionL2 E 𝕜 →L[𝕜] FunctionL2 E 𝕜 :=
  (mulLin f).mkContinuous ‖f‖ fun x => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mulValue_ae f x] with t ht
    change ‖mulValue f x t‖ ≤ _
    rw [ht,norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)

theorem mulOp_ae (f : E →ᵇ 𝕜) (x : FunctionL2 E 𝕜) :
    ⇑(mulOp f x) =ᵐ[volume] fun t => f t*x t := mulValue_ae f x

theorem mulOp_norm (f : E →ᵇ 𝕜) : ‖mulOp f‖ ≤ ‖f‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem mulOp_add (f g : E →ᵇ 𝕜) : mulOp (f+g) = mulOp f+mulOp g := by
  ext1 x
  apply Lp.ext
  filter_upwards [mulOp_ae (f+g) x,mulOp_ae f x,mulOp_ae g x,Lp.coeFn_add (mulOp f x) (mulOp g x)] with t h h1 h2 h3
  change mulOp (f+g) x t = (mulOp f x + mulOp g x) t
  rw [h,h3,Pi.add_apply,h1,h2,BoundedContinuousFunction.add_apply,add_mul]

theorem mulOp_smul (a : 𝕜) (f : E →ᵇ 𝕜) : mulOp (a • f) = a • mulOp f := by
  ext1 x
  apply Lp.ext
  filter_upwards [mulOp_ae (a • f) x,mulOp_ae f x,Lp.coeFn_smul a (mulOp f x)] with t h h1 h2
  simp [h,h1,h2,mul_assoc,smul_eq_mul]

theorem mulOp_mul (f g : E →ᵇ 𝕜) : mulOp (f*g) = mulOp f*mulOp g := by
  ext1 x
  apply Lp.ext
  filter_upwards [mulOp_ae (f*g) x,mulOp_ae f (mulOp g x),mulOp_ae g x] with t h h1 h2
  change mulOp (f*g) x t = mulOp f (mulOp g x) t
  simp [h,h1,h2,mul_assoc]

theorem mulOp_one : mulOp (1 : E →ᵇ 𝕜) = 1 := by
  ext1 x
  apply Lp.ext
  filter_upwards [mulOp_ae (1 : E →ᵇ 𝕜) x] with t h
  simpa using h

theorem mulOp_star (f : E →ᵇ 𝕜) : mulOp (star f) = star (mulOp f) := by
  rw [star_eq_adjoint,eq_adjoint_iff]
  intro x y
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae (star f) x,mulOp_ae f y] with t h h'
  simp [h,h',RCLike.inner_apply,mul_assoc,mul_left_comm]

def mulOpCLM : (E →ᵇ 𝕜) →L[𝕜] (FunctionL2 E 𝕜 →L[𝕜] FunctionL2 E 𝕜) :=
  (show (E →ᵇ 𝕜) →ₗ[𝕜] (FunctionL2 E 𝕜 →L[𝕜] FunctionL2 E 𝕜) from { toFun := mulOp, map_add' := mulOp_add, map_smul' := mulOp_smul }).mkContinuous 1 (fun f => by change ‖mulOp f‖ ≤ 1 * ‖f‖; rw [one_mul]; exact mulOp_norm f)

end Bost.Amenable.HigsonKasparov.Deformation
