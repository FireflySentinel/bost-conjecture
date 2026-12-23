module

public import Bost.Amenable.Spinor
public import Bost.Amenable.HigsonKasparovTwoPoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

open scoped InnerProductSpace

abbrev RealVec (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev SpinOps (m : ℕ) := Fock m →L[ℂ] Fock m
abbrev StageSpace (m : ℕ) := ℝ × (RealVec m × RealVec m)

variable {m : ℕ}

def clOp (v : Vec m) : SpinOps m := LinearMap.toContinuousLinearMap (cl v)

theorem clOp_apply (v : Vec m) (x : Fock m) : clOp v x = cl v x := rfl

theorem star_clOp (v : Vec m) : star (clOp v) = clOp v := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    clOp_apply,clOp_apply,inner_cl]

theorem clOp_sq (v : Vec m) : clOp v * clOp v = ‖v‖^2 • (1 : SpinOps m) := by
  have h := cl_mul_cl v v
  rw [← two_smul ℂ (cl v * cl v),← two_smul ℂ (inner ℂ v v),smul_assoc] at h
  have h₂ : cl v * cl v = inner ℂ v v • 1 := (smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0)) h
  rw [inner_self_eq_norm_sq_to_K] at h₂
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun T : Module.End ℂ (Fock m) => T x) h₂
  change cl v (cl v x) = ‖v‖^2 • x
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  exact hx.trans (congrArg (fun c : ℂ => c • x) (Complex.ofReal_pow ‖v‖ 2).symm)

def clOpRealLinear (m : ℕ) : Vec m →ₗ[ℝ] SpinOps m where
  toFun := clOp
  map_add' v w := by
    have h : cl (v+w) = cl v + cl w := by
      unfold cl
      rw [map_add,anv_add]
      abel
    exact (congrArg (fun T : Module.End ℂ (Fock m) => LinearMap.toContinuousLinearMap T) h).trans
      (map_add LinearMap.toContinuousLinearMap _ _)
  map_smul' c v := by
    have h : cl (c • v) = (c:ℂ) • cl v := by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),cl,cl,map_smul,anv_smul,smul_add]
      exact congrArg (fun z : ℂ => (c:ℂ) • crv v + z • anv v) (Complex.conj_ofReal c)
    change clOp (c • v) = c • clOp v
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    exact (congrArg (fun T : Module.End ℂ (Fock m) => LinearMap.toContinuousLinearMap T) h).trans
      (map_smul LinearMap.toContinuousLinearMap _ _)

theorem continuous_clOp (m : ℕ) : Continuous (clOp (m:=m)) :=
  (clOpRealLinear m).continuous_of_finiteDimensional

def spinParity (m : ℕ) : SpinOps m := LinearMap.toContinuousLinearMap (par m)

theorem spinParity_apply (x : Fock m) : spinParity m x = par m x := rfl

theorem star_spinParity (m : ℕ) : star (spinParity m) = spinParity m := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    spinParity_apply,spinParity_apply,inner_par]

theorem spinParity_sq (m : ℕ) : spinParity m * spinParity m = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun T : Module.End ℂ (Fock m) => T x) (par_mul_par (m:=m))
  simpa only [mul_apply_eq_comp,spinParity_apply,one_apply_eq_self,
    Module.End.mul_apply,Module.End.one_apply] using h

theorem spinParity_clOp (v : Vec m) : spinParity m * clOp v = -(clOp v * spinParity m) := by
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun T : Module.End ℂ (Fock m) => T x) (par_cl v)
  simpa only [mul_apply_eq_comp,clOp_apply,spinParity_apply,neg_apply,
    Module.End.mul_apply,LinearMap.neg_apply] using h

def complexPosition (v w : RealVec m) : Vec m :=
  WithLp.toLp 2 fun j => ⟨w j,v j⟩

theorem continuous_complexPosition (m : ℕ) :
    Continuous fun x : RealVec m × RealVec m => complexPosition x.1 x.2 := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  have he (x : RealVec m × RealVec m) : Complex.mk (x.2 j) (x.1 j) =
      (x.2 j : ℂ) + (x.1 j : ℂ) * Complex.I := by apply Complex.ext <;> simp
  simp only [he]
  exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_snd)).add
    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_fst)).mul continuous_const)

theorem norm_sq_complexPosition (v w : RealVec m) : ‖complexPosition v w‖^2 = ‖v‖^2 + ‖w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq (𝕜:=ℂ) (complexPosition v w),EuclideanSpace.real_norm_sq_eq v,
    EuclideanSpace.real_norm_sq_eq w,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖Complex.mk (w i) (v i)‖^2 = (v i)^2 + (w i)^2
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

def bottOp (x : StageSpace m) : SpinOps m :=
  (x.1 : ℂ) • spinParity m + clOp (complexPosition x.2.1 x.2.2)

theorem continuous_bottOp (m : ℕ) : Continuous (bottOp (m:=m)) :=
  ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const).add
    ((continuous_clOp m).comp ((continuous_complexPosition m).comp continuous_snd))

def bottRadius (x : StageSpace m) : ℝ := Real.sqrt (x.1^2 + ‖x.2.1‖^2 + ‖x.2.2‖^2)

theorem bottRadius_nonneg (x : StageSpace m) : 0 ≤ bottRadius x := Real.sqrt_nonneg _

theorem bottRadius_sq (x : StageSpace m) : (bottRadius x)^2 = x.1^2 + ‖x.2.1‖^2 + ‖x.2.2‖^2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_bottRadius (m : ℕ) : Continuous (bottRadius (m:=m)) := by
  unfold bottRadius
  fun_prop

theorem isSelfAdjoint_bottOp (x : StageSpace m) : IsSelfAdjoint (bottOp x) := by
  change star (bottOp x) = bottOp x
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℂ
  intro b
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  let v := complexPosition x.2.1 x.2.2
  change ⟪a,(x.1:ℂ) • par m b + cl v b⟫_ℂ = ⟪(x.1:ℂ) • par m a + cl v a,b⟫_ℂ
  rw [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_par,inner_cl]

theorem bottOp_sq (x : StageSpace m) : bottOp x * bottOp x = (bottRadius x)^2 • (1 : SpinOps m) := by
  have hsmul : ((↑(x.1*x.1) : ℂ) • (1 : SpinOps m)) = x.1^2 • (1 : SpinOps m) := by
    rw [pow_two]
    exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) (x.1*x.1) (1 : SpinOps m)).symm
  rw [bottOp,add_mul,mul_add,mul_add,smul_mul_smul_comm,smul_mul_assoc,mul_smul_comm,spinParity_sq,
    spinParity_clOp,clOp_sq,norm_sq_complexPosition,bottRadius_sq,smul_neg,← Complex.ofReal_mul,hsmul]
  calc
    _ = x.1^2 • (1 : SpinOps m) + (‖x.2.1‖^2+‖x.2.2‖^2) • (1 : SpinOps m) := by abel
    _ = (x.1^2 + (‖x.2.1‖^2+‖x.2.2‖^2)) • (1 : SpinOps m) :=
      (add_smul (x.1^2) (‖x.2.1‖^2+‖x.2.2‖^2) (1 : SpinOps m)).symm
    _ = _ := congrArg (fun r : ℝ => r • (1 : SpinOps m)) (add_assoc _ _ _).symm

end Bost.Amenable.HigsonKasparov
