module

public import Bost.KK.Bott11.Algebra
public import Bost.KK.BottScalarCycle

@[expose] public noncomputable section

open scoped ZeroAtInfty ComplexConjugate

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence BottScalarCycle BottTensor Criterion.Universal
open Factorization.Kernel

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

abbrev Cy := (Complexify.obj X).alg.carrier

abbrev val (f : sub X) (t : ℝ × ℝ) : Cy X := f.1 t

theorem val_ext {f g : sub X} (h : ∀ t, val X f t = val X g t) : f = g :=
  Subtype.ext (ZeroAtInftyContinuousMap.ext h)

theorem val_reflect (f : sub X) (x y : ℝ) : val X f (x, -y) = (form X).conj (val X f (x, y)) :=
  f.2 x y

structure Multiplier where
  toFun : ℝ × ℝ → ℂ
  continuous : Continuous toFun
  norm_le (t : ℝ × ℝ) : ‖toFun t‖ ≤ 1
  reflect (x y : ℝ) : toFun (x, -y) = conj (toFun (x, y))

def Multiplier.conjugate (m : Multiplier) : Multiplier where
  toFun t := conj (m.toFun t)
  continuous := Complex.continuous_conj.comp m.continuous
  norm_le t := (RCLike.norm_conj _).trans_le (m.norm_le t)
  reflect x y := congrArg conj (m.reflect x y)

theorem Multiplier.norm_smul_le (m : Multiplier) (t : ℝ × ℝ) (b : Cy X) : ‖m.toFun t • b‖ ≤ ‖b‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg b) (m.norm_le t)

def mulElement (m : Multiplier) (f : sub X) : sub X :=
  ⟨{ toFun := fun t => m.toFun t • val X f t
     continuous_toFun := m.continuous.smul f.1.continuous
     zero_at_infty' := by
       have h : Filter.Tendsto (fun t => ‖val X f t‖) (Filter.cocompact (ℝ × ℝ)) (nhds 0) := by
         simpa using (show Filter.Tendsto (fun t => val X f t) (Filter.cocompact (ℝ × ℝ)) (nhds 0)
           from f.1.zero_at_infty').norm
       exact squeeze_zero_norm (fun t => m.norm_smul_le X t _) h }, fun x y => by
    change m.toFun (x, -y) • val X f (x, -y) = (form X).conj (m.toFun (x, y) • val X f (x, y))
    rw [(form X).conj_smul, m.reflect, val_reflect]⟩

theorem val_mulElement (m : Multiplier) (f : sub X) (t : ℝ × ℝ) :
    val X (mulElement X m f) t = m.toFun t • val X f t := rfl

theorem norm_mulElement_le (m : Multiplier) (f : sub X) : ‖mulElement X m f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun t =>
    (m.norm_smul_le X t _).trans (f.1.toBCF.norm_coe_le_norm t)

def mulCLM (m : Multiplier) : sub X →L[ℝ] sub X :=
  LinearMap.mkContinuous
    { toFun := mulElement X m
      map_add' := fun f g => val_ext X fun t => smul_add (m.toFun t) (val X f t) (val X g t)
      map_smul' := fun r f => val_ext X fun t => by
        change m.toFun t • (r • val X f t) = r • (m.toFun t • val X f t)
        exact smul_comm _ _ _ } 1
    (fun f => by rw [one_mul]; exact norm_mulElement_le X m f)

abbrev planeModule : HilbertModule ℝ (planeObj X).alg.carrier :=
  selfHilbertModule (𝕜 := ℝ) (B := (planeObj X).alg.carrier)

theorem mulCLM_isAdjoint (m : Multiplier) :
    (planeModule X).IsAdjoint (mulCLM X m) (mulCLM X m.conjugate) := fun f g => by
  change star (mulElement X m f) * (show sub X from g) =
    star (show sub X from f) * mulElement X m.conjugate g
  refine val_ext X fun t => ?_
  change star (m.toFun t • val X f t) * val X g t = star (val X f t) * (conj (m.toFun t) • val X g t)
  rw [star_smul, smul_mul_assoc, mul_smul_comm]
  rfl

def mulMultiplier (m : Multiplier) : (planeModule X).adjointable :=
  ⟨mulCLM X m, mulCLM X m.conjugate, mulCLM_isAdjoint X m⟩

theorem val_mulMultiplier (m : Multiplier) (f : sub X) (t : ℝ × ℝ) :
    val X ((mulMultiplier X m).val f) t = m.toFun t • val X f t := rfl

def constElement (a : X.alg.carrier) (f : sub X) : sub X :=
  ⟨{ toFun := fun t => (form X).ι a * val X f t
     continuous_toFun := continuous_const.mul f.1.continuous
     zero_at_infty' := by
       have h := (show Filter.Tendsto (fun t => val X f t) (Filter.cocompact (ℝ × ℝ)) (nhds 0)
         from f.1.zero_at_infty').const_mul ((form X).ι a)
       rwa [mul_zero] at h }, fun x y => by
    change (form X).ι a * val X f (x, -y) = (form X).conj ((form X).ι a * val X f (x, y))
    rw [(form X).conj_mul, (form X).conj_ι, val_reflect]⟩

theorem val_sub (f g : sub X) (t : ℝ × ℝ) : val X (f - g) t = val X f t - val X g t := rfl

theorem val_neg (f : sub X) (t : ℝ × ℝ) : val X (-f) t = -val X f t := rfl

theorem val_mul (f g : sub X) (t : ℝ × ℝ) : val X (f * g) t = val X f t * val X g t := rfl

theorem val_constElement (a : X.alg.carrier) (f : sub X) (t : ℝ × ℝ) :
    val X (constElement X a f) t = (form X).ι a * val X f t := rfl

theorem norm_constElement_le (a : X.alg.carrier) (f : sub X) :
    ‖constElement X a f‖ ≤ ‖a‖ * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg f))).2 fun t =>
    (norm_mul_le ((form X).ι a) (val X f t)).trans
      (mul_le_mul ((form X).norm_ι a).le (f.1.toBCF.norm_coe_le_norm t) (norm_nonneg _)
        (norm_nonneg _))

def constCLM (a : X.alg.carrier) : sub X →L[ℝ] sub X :=
  LinearMap.mkContinuous
    { toFun := constElement X a
      map_add' := fun f g => val_ext X fun t => mul_add ((form X).ι a) (val X f t) (val X g t)
      map_smul' := fun r f => val_ext X fun t => by
        change (form X).ι a * (r • val X f t) = r • ((form X).ι a * val X f t)
        rw [← algebraMap_smul ℂ r (val X f t), mul_smul_comm, algebraMap_smul] } ‖a‖
    (norm_constElement_le X a)

theorem constCLM_isAdjoint (a : X.alg.carrier) :
    (planeModule X).IsAdjoint (constCLM X a) (constCLM X (star a)) := fun f g => by
  change star (constElement X a f) * (show sub X from g) =
    star (show sub X from f) * constElement X (star a) g
  refine val_ext X fun t => ?_
  change star ((form X).ι a * val X f t) * val X g t =
    star (val X f t) * ((form X).ι (star a) * val X g t)
  rw [star_mul, map_star, mul_assoc]

def constHom : X.alg.carrier →⋆ₙₐ[ℝ] (planeModule X).adjointable where
  toFun a := ⟨constCLM X a, constCLM X (star a), constCLM_isAdjoint X a⟩
  map_smul' r a := Subtype.ext <| ContinuousLinearMap.ext fun f => val_ext X fun t => by
    change (form X).ι (r • a) * val X f t = r • ((form X).ι a * val X f t)
    rw [(form X).ι_smul, smul_mul_assoc, ← Complex.coe_algebraMap, algebraMap_smul]
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun f => val_ext X fun t => by
    change (form X).ι 0 * val X f t = 0
    rw [map_zero, zero_mul]
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun f => val_ext X fun t => by
    change (form X).ι (a + b) * val X f t = (form X).ι a * val X f t + (form X).ι b * val X f t
    rw [map_add, add_mul]
  map_mul' a b := Subtype.ext <| ContinuousLinearMap.ext fun f => val_ext X fun t => by
    change (form X).ι (a * b) * val X f t = (form X).ι a * ((form X).ι b * val X f t)
    rw [map_mul, mul_assoc]
  map_star' a := Subtype.ext (((planeModule X).isAdjoint_star
    ⟨constCLM X a, constCLM X (star a), constCLM_isAdjoint X a⟩).unique (constCLM_isAdjoint X a)).symm

theorem norm_constHom_le (a : X.alg.carrier) : ‖constHom X a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun f => norm_constElement_le X a f

def radial (t : ℝ × ℝ) : ℝ := (1 + t.1 ^ 2 + t.2 ^ 2)⁻¹

theorem radial_den (t : ℝ × ℝ) : 0 < 1 + t.1 ^ 2 + t.2 ^ 2 := by positivity

theorem continuous_radial : Continuous radial :=
  (by fun_prop : Continuous fun t : ℝ × ℝ => 1 + t.1 ^ 2 + t.2 ^ 2).inv₀ fun t => (radial_den t).ne'

theorem radial_nonneg (t : ℝ × ℝ) : 0 ≤ radial t := inv_nonneg.2 (radial_den t).le

def coordinate (t : ℝ × ℝ) : ℂ := (t.1 : ℂ) + (t.2 : ℂ) * Complex.I

def bottFunction : Multiplier where
  toFun t := (Real.sqrt (radial t) : ℂ) * coordinate t
  continuous := by
    have h := continuous_radial.sqrt
    unfold coordinate
    fun_prop
  norm_le t := by
    have hs : ‖coordinate t‖ ^ 2 = t.1 ^ 2 + t.2 ^ 2 := by
      rw [Complex.sq_norm]
      simp [coordinate, Complex.normSq_apply, sq]
    have h : ‖(Real.sqrt (radial t) : ℂ) * coordinate t‖ ^ 2 ≤ 1 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (radial_nonneg t), hs, radial, inv_mul_le_iff₀ (radial_den t)]
      linarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h
  reflect x y := by
    simp [coordinate, radial, map_add, map_mul]

theorem bottFunction_conj_mul (t : ℝ × ℝ) :
    conj (bottFunction.toFun t) * bottFunction.toFun t = 1 - (radial t : ℂ) := by
  have hs : conj (coordinate t) * coordinate t = ((t.1 ^ 2 + t.2 ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
    simp [coordinate, Complex.normSq_apply, sq]
  have hr : (Real.sqrt (radial t) : ℂ) * (Real.sqrt (radial t) : ℂ) = (radial t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (radial_nonneg t)]
  have h : radial t * (t.1 ^ 2 + t.2 ^ 2) = 1 - radial t := by
    have := (radial_den t).ne'
    unfold radial
    field_simp
    ring
  change conj ((Real.sqrt (radial t) : ℂ) * coordinate t) *
    ((Real.sqrt (radial t) : ℂ) * coordinate t) = _
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, hr, hs, ← Complex.ofReal_mul, h,
    Complex.ofReal_sub, Complex.ofReal_one]

def radialElement (a : X.alg.carrier) : sub X :=
  ⟨{ toFun := fun t => (radial t : ℂ) • (form X).ι a
     continuous_toFun := (Complex.continuous_ofReal.comp continuous_radial).smul continuous_const
     zero_at_infty' := by
       have h : Filter.Tendsto radial (Filter.cocompact (ℝ × ℝ)) (nhds 0) := by
         have hn : Filter.Tendsto (fun t : ℝ × ℝ => 1 + ‖t‖ ^ 2) (Filter.cocompact (ℝ × ℝ))
             Filter.atTop :=
           Filter.tendsto_atTop_add_const_left _ 1
             ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
         refine squeeze_zero radial_nonneg (fun t => ?_) (tendsto_inv_atTop_zero.comp hn)
         refine inv_anti₀ (by positivity) ?_
         have hle : ‖t‖ ^ 2 ≤ t.1 ^ 2 + t.2 ^ 2 := by
           rw [Prod.norm_def]
           rcases max_cases ‖t.1‖ ‖t.2‖ with ⟨he, -⟩ | ⟨he, -⟩ <;>
             rw [he, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg t.1, sq_nonneg t.2]
         linarith
       have h' := (Complex.continuous_ofReal.tendsto 0).comp h
       rw [Complex.ofReal_zero] at h'
       simpa using h'.smul_const ((form X).ι a) }, fun x y => by
    change (radial (x, -y) : ℂ) • (form X).ι a = (form X).conj ((radial (x, y) : ℂ) • (form X).ι a)
    rw [(form X).conj_smul, (form X).conj_ι, Complex.conj_ofReal]
    simp only [radial, neg_sq]⟩

theorem val_constHom (a : X.alg.carrier) (f : sub X) (t : ℝ × ℝ) :
    val X ((constHom X a).val f) t = (form X).ι a * val X f t := rfl

theorem val_radialElement (a : X.alg.carrier) (t : ℝ × ℝ) :
    val X (radialElement X a) t = (radial t : ℂ) • (form X).ι a := rfl

theorem bott_square (a : X.alg.carrier) (f : sub X) :
    (mulMultiplier X bottFunction.conjugate).val ((mulMultiplier X bottFunction).val
        ((constHom X a).val f)) - (constHom X a).val f = -(radialElement X a * f) := by
  change mulElement X bottFunction.conjugate (mulElement X bottFunction (constElement X a f)) -
    constElement X a f = -(radialElement X a * f)
  refine val_ext X fun t => ?_
  rw [val_sub, val_neg, val_mul, val_radialElement]
  change conj (bottFunction.toFun t) • (bottFunction.toFun t • ((form X).ι a * val X f t)) -
    (form X).ι a * val X f t = -(((radial t : ℂ) • (form X).ι a) * val X f t)
  rw [smul_smul, bottFunction_conj_mul, sub_smul, one_smul, smul_mul_assoc]
  abel

theorem bott_square' (a : X.alg.carrier) (f : sub X) :
    (mulMultiplier X bottFunction).val ((mulMultiplier X bottFunction.conjugate).val
        ((constHom X a).val f)) - (constHom X a).val f = -(radialElement X a * f) := by
  rw [← bott_square X a f]
  change mulElement X bottFunction (mulElement X bottFunction.conjugate (constElement X a f)) -
      constElement X a f =
    mulElement X bottFunction.conjugate (mulElement X bottFunction (constElement X a f)) -
      constElement X a f
  refine congrArg (· - constElement X a f) (val_ext X fun t => ?_)
  change bottFunction.toFun t • (conj (bottFunction.toFun t) • ((form X).ι a * val X f t)) =
    conj (bottFunction.toFun t) • (bottFunction.toFun t • ((form X).ι a * val X f t))
  exact smul_comm _ _ _

theorem mulElement_act (m : Multiplier) (g : G) (f : sub X) :
    mulElement X m ((planeObj X).alg.action g f) =
      (planeObj X).alg.action g (mulElement X m f) :=
  val_ext X fun t =>
    ((Complexify.obj X).alg.action.smul_toMonoidHom g (m.toFun t) (val X f t)).symm

theorem constElement_act (a : X.alg.carrier) (g : G) (f : sub X) :
    (planeObj X).alg.action g (constElement X a f) =
      constElement X (X.alg.action g a) ((planeObj X).alg.action g f) := by
  refine val_ext X fun t => ?_
  change (Complexify.obj X).alg.action g ((form X).ι a * val X f t) =
    (form X).ι (X.alg.action g a) * (Complexify.obj X).alg.action g (val X f t)
  exact (map_mul ((Complexify.obj X).alg.action g) _ _).trans
    (congrArg (· * (Complexify.obj X).alg.action g (val X f t)) (compat X g a))

end Bost.KK.Bott11
