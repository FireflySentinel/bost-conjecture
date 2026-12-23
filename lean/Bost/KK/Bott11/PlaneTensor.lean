module

public import Bost.KK.Bott11.BottElement
public import Bost.KK.Bott11.CommutativeNorm
public import Bost.KK.RealTensor.Object
public import Bost.KK.ScalarIndex.Object
public import Bost.MeyerNest.KKCone
public import Bost.Analytic.C0CoefficientTensor

@[expose] public noncomputable section

open CategoryTheory Filter Topology Set Complex
open scoped ZeroAtInfty TensorProduct ComplexConjugate

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence ScalarIndex MeyerNest

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

abbrev unitObj : Obj.{u} ℝ PUnit.{1} := scalarObj ℝ PUnit

abbrev unitPlane : Obj.{u} ℝ PUnit.{1} := planeObj unitObj

def oneElement : (unitObj.{u}).alg.carrier := ULift.up 1

def unitVector : Cy (unitObj.{u}) := (form unitObj).ι oneElement

theorem unitVector_mul : unitVector.{u} * unitVector = unitVector := by
  unfold unitVector
  rw [← map_mul]
  exact congrArg _ (ULift.down_injective (mul_one (1 : ℝ)))

theorem star_unitVector : star unitVector.{u} = unitVector := by
  unfold unitVector
  rw [← map_star]
  exact congrArg _ (ULift.down_injective (star_trivial (1 : ℝ)))

theorem norm_unitVector : ‖unitVector.{u}‖ = 1 := by
  unfold unitVector
  rw [(form unitObj).norm_ι]
  exact norm_one (α := ℝ)

theorem unitVector_ne_zero : unitVector.{u} ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_unitVector]; exact one_ne_zero)

def toC (w : Cy (unitObj.{u})) : ℂ :=
  (((form unitObj).re w).down : ℂ) + (((form unitObj).im w).down : ℂ) * I

theorem toC_smul_unit (w : Cy (unitObj.{u})) : toC w • unitVector = w := by
  have h (x : (unitObj.{u}).alg.carrier) : (form unitObj).ι x = (x.down : ℂ) • unitVector := by
    have hx : x = x.down • oneElement := ULift.down_injective (mul_one x.down).symm
    exact (congrArg (form unitObj).ι hx).trans ((form unitObj).ι_smul x.down oneElement)
  conv_rhs => rw [← (form unitObj).decompose w, h, h]
  rw [toC, add_smul, mul_comm, mul_smul]

theorem toC_eq {c : ℂ} {w : Cy (unitObj.{u})} (h : c • unitVector = w) : toC w = c :=
  smul_left_injective ℂ unitVector_ne_zero ((toC_smul_unit w).trans h.symm)

theorem toC_conj (w : Cy (unitObj.{u})) : toC ((form unitObj).conj w) = conj (toC w) := by
  refine toC_eq ?_
  conv_rhs => rw [← toC_smul_unit w, (form unitObj).conj_smul]
  rw [unitVector, (form unitObj).conj_ι]

theorem norm_toC (w : Cy (unitObj.{u})) : ‖toC w‖ = ‖w‖ := by
  conv_rhs => rw [← toC_smul_unit w, norm_smul, norm_unitVector, mul_one]

def toCHom : Cy (unitObj.{u}) →⋆ₙₐ[ℂ] ℂ where
  toFun := toC
  map_smul' c w := toC_eq (by rw [MonoidHom.id_apply, smul_eq_mul, mul_smul, toC_smul_unit])
  map_zero' := toC_eq (zero_smul ℂ _)
  map_add' w z := toC_eq (by rw [add_smul, toC_smul_unit, toC_smul_unit])
  map_mul' w z := toC_eq (by
    conv_rhs => rw [← toC_smul_unit w, ← toC_smul_unit z, smul_mul_smul_comm, unitVector_mul])
  map_star' w := toC_eq (by
    conv_rhs => rw [← toC_smul_unit w, star_smul, star_unitVector])

theorem continuous_toC : Continuous (toC.{u}) :=
  (AddMonoidHomClass.isometry_of_norm toCHom norm_toC).continuous

theorem toC_real_smul (r : ℝ) (w : Cy (unitObj.{u})) : toC (r • w) = r • toC w := by
  have h : r • w = (r : ℂ) • w := (algebraMap_smul ℂ r w).symm
  rw [h]
  exact (map_smul toCHom (r : ℂ) w).trans (by rw [Complex.real_smul]; rfl)

def valHom : (unitPlane.{u}).alg.carrier →⋆ₙₐ[ℝ] C₀(ℝ × ℝ, ℂ) where
  toFun d :=
    ⟨⟨fun t => toC (val unitObj d t), continuous_toC.comp d.1.continuous⟩, by
      have h := (continuous_toC.{u}.tendsto 0).comp d.1.zero_at_infty'
      rwa [show toC (0 : Cy (unitObj.{u})) = 0 from map_zero toCHom] at h⟩
  map_smul' r d := ZeroAtInftyContinuousMap.ext fun t => toC_real_smul r (val unitObj d t)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero toCHom
  map_add' d e := ZeroAtInftyContinuousMap.ext fun t =>
    map_add toCHom (val unitObj d t) (val unitObj e t)
  map_mul' d e := ZeroAtInftyContinuousMap.ext fun t =>
    map_mul toCHom (val unitObj d t) (val unitObj e t)
  map_star' d := ZeroAtInftyContinuousMap.ext fun t => map_star toCHom (val unitObj d t)

theorem valHom_apply (d : (unitPlane.{u}).alg.carrier) (t : ℝ × ℝ) :
    valHom d t = toC (val unitObj d t) := rfl

theorem valHom_reflect (d : (unitPlane.{u}).alg.carrier) (x y : ℝ) :
    valHom d (x, -y) = conj (valHom d (x, y)) := by
  exact (congrArg toC (val_reflect unitObj d x y)).trans (toC_conj _)

def reflectPlane : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)

def plusPart (g : C₀(ℝ × ℝ, ℂ)) : (unitPlane.{u}).alg.carrier :=
  ⟨⟨⟨fun t => ((g t + conj (g (reflectPlane t))) / 2) • unitVector,
      ((g.continuous.add (continuous_conj.comp
        (g.continuous.comp reflectPlane.continuous))).div_const 2).smul continuous_const⟩, by
    have h₁ : Tendsto (fun t => g t) (cocompact (ℝ × ℝ)) (𝓝 0) := g.zero_at_infty'
    have h₂ := h₁.comp reflectPlane.toCocompactMap.cocompact_tendsto'
    have h := ((h₁.add ((continuous_conj.tendsto 0).comp h₂)).div_const 2).smul_const
      (unitVector.{u})
    rw [map_zero, add_zero, zero_div, zero_smul] at h
    exact h⟩, fun x y => by
    change ((g (x, -y) + conj (g (x, - -y))) / 2) • unitVector =
      (form unitObj).conj (((g (x, y) + conj (g (x, -y))) / 2) • unitVector)
    have hu : (form unitObj).conj unitVector.{u} = unitVector := (form unitObj).conj_ι _
    rw [(form unitObj).conj_smul, hu, neg_neg, map_div₀, map_add, conj_conj, map_ofNat, add_comm]⟩

theorem valHom_plusPart (g : C₀(ℝ × ℝ, ℂ)) (t : ℝ × ℝ) :
    valHom (plusPart.{u} g) t = (g t + conj (g (reflectPlane t))) / 2 :=
  toC_eq rfl

def kappa : (Complexify.obj unitPlane.{u}).alg.carrier →⋆ₙₐ[ℂ] C₀(ℝ × ℝ, ℂ) :=
  extendReal (form unitPlane) valHom

theorem kappa_form (d : (unitPlane.{u}).alg.carrier) : kappa ((form unitPlane).ι d) = valHom d := by
  rw [kappa, extendReal_apply, (form unitPlane).re_ι, (form unitPlane).im_ι, map_zero, smul_zero,
    add_zero]

theorem kappa_injective : Function.Injective (kappa.{u}) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h (t : ℝ × ℝ) : valHom ((form unitPlane).re w) t +
      I * valHom ((form unitPlane).im w) t = 0 :=
    congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f t) hw
  have h' (x y : ℝ) : valHom ((form unitPlane).re w) (x, y) -
      I * valHom ((form unitPlane).im w) (x, y) = 0 := by
    have hc := congrArg conj (h (x, -y))
    rw [map_add, map_mul, conj_I, map_zero, valHom_reflect, valHom_reflect, conj_conj, conj_conj,
      neg_mul, ← sub_eq_add_neg] at hc
    exact hc
  have hz (d : (unitPlane.{u}).alg.carrier) (hd : ∀ t, valHom d t = 0) : d = 0 := by
    refine val_ext unitObj fun t => ?_
    have h0 : val unitObj d t = 0 := by
      rw [← toC_smul_unit (val unitObj d t), ← valHom_apply, hd, zero_smul]
    exact h0
  have h₁ : (form unitPlane).re w = 0 := hz _ fun ⟨x, y⟩ => by
    linear_combination (h (x, y) + h' x y) / 2
  have h₂ : (form unitPlane).im w = 0 := hz _ fun ⟨x, y⟩ => by
    have hI : I * valHom ((form unitPlane).im w) (x, y) = 0 := by
      linear_combination (h (x, y) - h' x y) / 2
    exact (mul_eq_zero.1 hI).resolve_left I_ne_zero
  rw [← (form unitPlane).decompose w, h₁, h₂, map_zero, smul_zero, add_zero]

theorem kappa_surjective : Function.Surjective (kappa.{u}) := by
  intro f
  refine ⟨(form unitPlane).ι (plusPart f) + I • (form unitPlane).ι (plusPart (-I • f)), ?_⟩
  rw [map_add, map_smul, kappa_form, kappa_form]
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  change valHom (plusPart f) t + I * valHom (plusPart (-I • f)) t = f t
  rw [valHom_plusPart, valHom_plusPart]
  change (f t + conj (f (reflectPlane t))) / 2 +
    I * ((-I * f t + conj (-I * f (reflectPlane t))) / 2) = f t
  rw [map_mul, map_neg, conj_I, neg_neg]
  linear_combination (-(f t - conj (f (reflectPlane t))) / 2) * I_mul_I

def kappaEquiv : (Complexify.obj unitPlane.{u}).alg.carrier ≃⋆ₐ[ℂ] C₀(ℝ × ℝ, ℂ) :=
  StarAlgEquiv.ofBijective kappa ⟨kappa_injective, kappa_surjective⟩

variable {G : Type v} [Group G] [TopologicalSpace G] (A : Obj.{u} ℝ G)

theorem norm_val_le (f : (planeObj A).alg.carrier) (t : ℝ × ℝ) : ‖val A f t‖ ≤ ‖f‖ :=
  f.1.toBCF.norm_coe_le_norm t

def planeTmul (d : (unitPlane.{u}).alg.carrier) (a : A.alg.carrier) : (planeObj A).alg.carrier :=
  ⟨⟨⟨fun t => valHom d t • (form A).ι a, (valHom d).continuous.smul continuous_const⟩, by
    have h := (show Tendsto (fun t => valHom d t) (cocompact (ℝ × ℝ)) (𝓝 0) from
      (valHom d).zero_at_infty').smul_const ((form A).ι a)
    rwa [zero_smul] at h⟩, fun x y => by
    change valHom d (x, -y) • (form A).ι a = (form A).conj (valHom d (x, y) • (form A).ι a)
    rw [(form A).conj_smul, (form A).conj_ι, valHom_reflect]⟩

theorem val_planeTmul (d : (unitPlane.{u}).alg.carrier) (a : A.alg.carrier) (t : ℝ × ℝ) :
    val A (planeTmul A d a) t = valHom d t • (form A).ι a := rfl

def planeBilinear : (unitPlane.{u}).alg.carrier →ₗ[ℝ] A.alg.carrier →ₗ[ℝ]
    (planeObj A).alg.carrier :=
  LinearMap.mk₂ ℝ (planeTmul A)
    (fun d e a => val_ext A fun t => by
      change valHom (d + e) t • (form A).ι a = valHom d t • (form A).ι a + valHom e t • (form A).ι a
      rw [map_add, ← add_smul]
      rfl)
    (fun r d a => val_ext A fun t => by
      change valHom (r • d) t • (form A).ι a = r • (valHom d t • (form A).ι a)
      have h (z : Cy A) : r • z = (r : ℂ) • z := (algebraMap_smul ℂ r z).symm
      rw [map_smul, h, smul_smul, ← Complex.real_smul]
      rfl)
    (fun d a b => val_ext A fun t => by
      change valHom d t • (form A).ι (a + b) = valHom d t • (form A).ι a + valHom d t • (form A).ι b
      rw [map_add, smul_add])
    (fun r d a => val_ext A fun t => by
      change valHom d t • (form A).ι (r • a) = r • (valHom d t • (form A).ι a)
      have h (z : Cy A) : r • z = (r : ℂ) • z := (algebraMap_smul ℂ r z).symm
      rw [(form A).ι_smul, h, smul_comm])

def planeLinear : (unitPlane.{u}).alg.carrier ⊗[ℝ] A.alg.carrier →ₗ[ℝ] (planeObj A).alg.carrier :=
  TensorProduct.lift (planeBilinear A)

def evaluationPair {C : Type u} [NonUnitalCStarAlgebra C] (j : Cy A →⋆ₙₐ[ℂ] C)
    (e : ℂ →⋆ₙₐ[ℂ] C) (h : ∀ c x, e c * j x = j (c • x)) (h' : ∀ c x, j x * e c = j (c • x))
    (t : ℝ × ℝ) : RealTensor.Pair (unitPlane.{u}).alg.carrier A.alg.carrier where
  C := C
  left :=
    { toFun := fun d => e (valHom d t)
      map_smul' := fun r d => by
        change e (valHom (r • d) t) = (r : ℂ) • e (valHom d t)
        rw [map_smul, ZeroAtInftyContinuousMap.smul_apply, Complex.real_smul, ← smul_eq_mul,
          map_smul]
      map_zero' := by rw [map_zero, ZeroAtInftyContinuousMap.zero_apply, map_zero]
      map_add' := fun d d' => by rw [map_add, ZeroAtInftyContinuousMap.add_apply, map_add]
      map_mul' := fun d d' => by rw [map_mul, ZeroAtInftyContinuousMap.mul_apply, map_mul]
      map_star' := fun d => by rw [map_star, ZeroAtInftyContinuousMap.star_apply, map_star] }
  right :=
    { toFun := fun a => j ((form A).ι a)
      map_smul' := fun r a => by
        change j ((form A).ι (r • a)) = (r : ℂ) • j ((form A).ι a)
        rw [(form A).ι_smul, map_smul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add]
      map_mul' := fun a b => by rw [map_mul, map_mul]
      map_star' := fun a => by rw [map_star, map_star] }
  commute d a := (h _ _).trans (h' _ _).symm

theorem evaluationPair_eval {C : Type u} [NonUnitalCStarAlgebra C] (j : Cy A →⋆ₙₐ[ℂ] C)
    (e : ℂ →⋆ₙₐ[ℂ] C) (h : ∀ c x, e c * j x = j (c • x)) (h' : ∀ c x, j x * e c = j (c • x))
    (t : ℝ × ℝ) (z : (unitPlane.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    (evaluationPair A j e h h' t).eval z = j (val A (planeLinear A z) t) := by
  induction z with
  | tmul d a => exact h (valHom d t) ((form A).ι a)
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    exact (map_add j _ _).symm

theorem norm_planeLinear_le (z : (unitPlane.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    ‖planeLinear A z‖ ≤ ‖RealTensor.tens (unitPlane.{u}).alg.carrier A.alg.carrier z‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => ?_
  let j : Cy A →⋆ₙₐ[ℂ] Unitization ℂ (Cy A) := Unitization.inrNonUnitalStarAlgHom ℂ (Cy A)
  let e : ℂ →⋆ₙₐ[ℂ] Unitization ℂ (Cy A) :=
    NonUnitalStarAlgHom.ofClass (StarAlgHom.ofId ℂ (Unitization ℂ (Cy A)))
  have h (c : ℂ) (x : Cy A) : e c * j x = j (c • x) := by
    change algebraMap ℂ (Unitization ℂ (Cy A)) c * (x : Unitization ℂ (Cy A)) =
      ((c • x : Cy A) : Unitization ℂ (Cy A))
    rw [Unitization.inr_smul, Algebra.smul_def]
  have h' (c : ℂ) (x : Cy A) : j x * e c = j (c • x) :=
    (Algebra.commutes c (j x)).symm.trans (h c x)
  have hn := RealTensor.norm_eval_le (evaluationPair A j e h h' t) z
  rw [evaluationPair_eval] at hn
  exact (Unitization.norm_inr (val A (planeLinear A z) t)).symm.trans_le hn

theorem norm_eval_le_planeLinear (p : RealTensor.Pair (unitPlane.{u}).alg.carrier A.alg.carrier)
    (z : (unitPlane.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    ‖p.eval z‖ ≤ ‖planeLinear A z‖ := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  let Λ : C₀(ℝ × ℝ, ℂ) →⋆ₙₐ[ℂ] p.C :=
    (extendReal (form unitPlane) p.left).comp
      (NonUnitalStarAlgHom.ofClass (kappaEquiv.{u}).symm)
  have hΛ (d : (unitPlane.{u}).alg.carrier) : Λ (valHom d) = p.left d := by
    have h : (kappaEquiv.{u}).symm (valHom d) = (form unitPlane).ι d := by
      rw [← kappa_form d]
      exact (kappaEquiv.{u}).symm_apply_apply _
    change extendReal (form unitPlane) p.left ((kappaEquiv.{u}).symm (valHom d)) = _
    rw [h, extendReal_apply, (form unitPlane).re_ι, (form unitPlane).im_ι, map_zero, smul_zero,
      add_zero]
  have he : p.eval (∑ i ∈ S, i.1 ⊗ₜ i.2) = ∑ i ∈ S, Λ (valHom i.1) * p.right i.2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΛ, RealTensor.Pair.eval_tmul]
  rw [he]
  refine norm_sum_le_of_pointwise S Λ (fun i => valHom i.1) (fun i => p.right i.2)
    (fun i h => extendReal_commute (form unitPlane) p.left (c := p.right i.2)
      (fun d => (p.commute d i.2).symm) _) (norm_nonneg _) fun t => ?_
  have hv : (∑ i ∈ S, valHom i.1 t • p.right i.2) =
      extendReal (form A) p.right (val A (planeLinear A (∑ i ∈ S, i.1 ⊗ₜ i.2)) t) := by
    have hs : val A (planeLinear A (∑ i ∈ S, i.1 ⊗ₜ i.2)) t =
        ∑ i ∈ S, valHom i.1 t • (form A).ι i.2 := by
      rw [map_sum]
      exact map_sum (⟨⟨fun f => val A f t, rfl⟩, fun _ _ => rfl⟩ :
        (planeObj A).alg.carrier →+ Cy A) _ _
    rw [hs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, extendReal_apply, (form A).re_ι, (form A).im_ι, map_zero, smul_zero, add_zero]
  rw [hv]
  exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (norm_val_le A _ t)

theorem norm_planeLinear (z : (unitPlane.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    ‖planeLinear A z‖ = ‖RealTensor.tens (unitPlane.{u}).alg.carrier A.alg.carrier z‖ := by
  refine le_antisymm (norm_planeLinear_le A z) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun i => ?_
  change ‖RealTensor.elementaryLinear (unitPlane.{u}).alg.carrier A.alg.carrier z i‖ ≤ _
  rw [RealTensor.elementaryLinear_apply]
  exact norm_eval_le_planeLinear A _ z

def planeCLM : RealTensor.Product unitPlane.{u} A →L[ℝ] (planeObj A).alg.carrier :=
  (planeLinear A).extendOfNorm (RealTensor.tens (unitPlane.{u}).alg.carrier A.alg.carrier)

theorem planeCLM_tens (z : (unitPlane.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    planeCLM A (RealTensor.tens _ _ z) = planeLinear A z :=
  LinearMap.extendOfNorm_eq RealTensor.denseRange_tens
    ⟨1, fun z => (norm_planeLinear A z).le.trans_eq (one_mul _).symm⟩ z

theorem planeCLM_tmul (d : (unitPlane.{u}).alg.carrier) (a : A.alg.carrier) :
    planeCLM A (RealTensor.tmul d a) = planeTmul A d a := planeCLM_tens A (d ⊗ₜ a)

theorem norm_planeCLM (x : RealTensor.Product unitPlane.{u} A) : ‖planeCLM A x‖ = ‖x‖ := by
  refine RealTensor.denseRange_tens.induction_on x
    (isClosed_eq (planeCLM A).continuous.norm continuous_norm) fun z => ?_
  rw [planeCLM_tens, norm_planeLinear]

def planeStarHom : RealTensor.Product unitPlane.{u} A →⋆ₙₐ[ℝ] (planeObj A).alg.carrier :=
  RealTensor.ofCLM (planeCLM A)
    (fun d e a b => by
      rw [planeCLM_tmul, planeCLM_tmul, planeCLM_tmul]
      refine val_ext A fun t => ?_
      change valHom (d * e) t • (form A).ι (a * b) =
        valHom d t • (form A).ι a * (valHom e t • (form A).ι b)
      rw [map_mul, map_mul, ZeroAtInftyContinuousMap.mul_apply, smul_mul_smul_comm])
    (fun d a => by
      rw [planeCLM_tmul, planeCLM_tmul]
      refine val_ext A fun t => ?_
      change valHom (star d) t • (form A).ι (star a) = star (valHom d t • (form A).ι a)
      rw [map_star, map_star, ZeroAtInftyContinuousMap.star_apply, star_smul])

theorem planeStarHom_injective : Function.Injective (planeStarHom.{u} A) :=
  (AddMonoidHomClass.isometry_of_norm (planeCLM A) (norm_planeCLM A)).injective

theorem planeStarHom_surjective : Function.Surjective (planeStarHom.{u} A) := by
  have hc : IsClosed (range (planeCLM.{u} A)) :=
    (AddMonoidHomClass.isometry_of_norm (planeCLM A)
      (norm_planeCLM A)).isClosedEmbedding.isClosed_range
  intro F
  change F ∈ range (planeCLM.{u} A)
  rw [← hc.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let F₀ : C₀(ℝ × ℝ, Cy A) := F.1
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.1
    (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := ℝ × ℝ) (V := Cy A) F₀) (ε / 2) (half_pos hε)
  have key : ∃ H : RealTensor.Product unitPlane.{u} A, ∀ t, val A (planeCLM A H) t =
      (1 / 2 : ℂ) • (c0CoefficientTensor (𝕜 := ℂ) z t +
        (form A).conj (c0CoefficientTensor (𝕜 := ℂ) z (reflectPlane t))) := by
    clear hz
    induction z with
    | tmul g w =>
      refine ⟨RealTensor.tmul (plusPart g) ((form A).re w) +
        RealTensor.tmul (plusPart (I • g)) ((form A).im w), fun t => ?_⟩
      rw [map_add, planeCLM_tmul, planeCLM_tmul]
      change valHom (plusPart g) t • (form A).ι ((form A).re w) +
          valHom (plusPart (I • g)) t • (form A).ι ((form A).im w) =
        (1 / 2 : ℂ) • (c0CoefficientTensor (𝕜 := ℂ) (g ⊗ₜ w) t +
          (form A).conj (c0CoefficientTensor (𝕜 := ℂ) (g ⊗ₜ w) (reflectPlane t)))
      have hg (s : ℝ × ℝ) : c0CoefficientTensor (𝕜 := ℂ) (g ⊗ₜ w) s =
          g s • (form A).ι ((form A).re w) + (I * g s) • (form A).ι ((form A).im w) := by
        rw [c0CoefficientTensor_tmul]
        change g s • w = _
        conv_lhs => rw [← (form A).decompose w, smul_add, smul_smul, mul_comm]
      rw [hg, hg, valHom_plusPart, valHom_plusPart, (form A).conj_add, (form A).conj_smul,
        (form A).conj_smul, (form A).conj_ι, (form A).conj_ι]
      change ((g t + conj (g (reflectPlane t))) / 2) • (form A).ι ((form A).re w) +
        ((I * g t + conj (I * g (reflectPlane t))) / 2) • (form A).ι ((form A).im w) = _
      module
    | add x y hx hy =>
      obtain ⟨Hx, hHx⟩ := hx
      obtain ⟨Hy, hHy⟩ := hy
      refine ⟨Hx + Hy, fun t => ?_⟩
      rw [map_add, map_add]
      change val A (planeCLM A Hx) t + val A (planeCLM A Hy) t = _
      rw [hHx, hHy]
      change _ = (1 / 2 : ℂ) • ((c0CoefficientTensor (𝕜 := ℂ) x t +
        c0CoefficientTensor (𝕜 := ℂ) y t) +
        (form A).conj (c0CoefficientTensor (𝕜 := ℂ) x (reflectPlane t) +
          c0CoefficientTensor (𝕜 := ℂ) y (reflectPlane t)))
      rw [(form A).conj_add, ← smul_add, add_add_add_comm]
  obtain ⟨H, hH⟩ := key
  refine ⟨planeCLM A H, ⟨H, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun t => ?_
  set W : C₀(ℝ × ℝ, Cy A) := c0CoefficientTensor (𝕜 := ℂ) z with hW
  have hb (s : ℝ × ℝ) : ‖val A F s - W s‖ ≤ ε / 2 := by
    rw [dist_eq_norm] at hz
    exact ((F₀ - W).toBCF.norm_coe_le_norm s).trans hz.le
  have hF : val A F t = (form A).conj (val A F (reflectPlane t)) := by
    obtain ⟨x, y⟩ := t
    have h := val_reflect A F x (-y)
    rwa [neg_neg] at h
  have hd : val A F t - val A (planeCLM A H) t = (1 / 2 : ℂ) • ((val A F t - W t) +
      (form A).conj (val A F (reflectPlane t) - W (reflectPlane t))) := by
    have hs : (form A).conj (val A F (reflectPlane t) - W (reflectPlane t)) =
        val A F t - (form A).conj (W (reflectPlane t)) := by
      rw [sub_eq_add_neg, (form A).conj_add, ← neg_one_smul ℂ (W (reflectPlane t)),
        (form A).conj_smul, map_neg, map_one, neg_one_smul, ← sub_eq_add_neg, ← hF]
    rw [hH, hs]
    module
  change ‖val A F t - val A (planeCLM A H) t‖ ≤ ε / 2
  rw [hd, norm_smul]
  have h := norm_add_le (val A F t - W t)
    ((form A).conj (val A F (reflectPlane t) - W (reflectPlane t)))
  rw [(form A).norm_conj'] at h
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith [hb t, hb (reflectPlane t)]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def planeTensorHom : EquivHom (RealTensor.object unitPlane.{u} A) (planeObj A) where
  toHom := planeStarHom A
  equivariant g x := by
    change planeCLM A (RealTensor.actionMap unitPlane A g x) =
      (planeObj A).alg.action g (planeCLM A x)
    have hr : Continuous (RealTensor.actionMap unitPlane.{u} A g) := RealTensor.continuous_map _ _
    have hs : Continuous ((planeObj A).alg.action g) := (planeObj A).alg.action.continuous g
    refine RealTensor.denseRange_tens.induction_on x
      (isClosed_eq ((planeCLM A).continuous.comp hr) (hs.comp (planeCLM A).continuous)) fun z => ?_
    induction z with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
    | tmul d a =>
      rw [RealTensor.tens_tmul, RealTensor.actionMap_tmul, planeCLM_tmul, planeCLM_tmul]
      refine val_ext A fun t => ?_
      change valHom d t • (form A).ι (A.alg.action g a) =
        (Complexify.obj A).alg.action g (valHom d t • (form A).ι a)
      exact (congrArg (fun y => valHom d t • y) (compat A g a).symm).trans
        ((Complexify.obj A).alg.action.smul_toMonoidHom g _ _).symm

def planeTensorIso : RealTensor.object unitPlane.{u} A ≅ planeObj A :=
  KKCone.isoOfBijective (planeTensorHom A) ⟨planeStarHom_injective A, planeStarHom_surjective A⟩

end Bost.KK.Bott11
