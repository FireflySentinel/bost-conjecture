module

public import Bost.KK.Bott11.PlaneTensor
public import Bost.KK.Suspension
public import Bost.KK.BottProductSections
public import Bost.KK.CliffordTower.Basic

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex
open scoped ZeroAtInfty Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

theorem re_complex_act (Z : Obj.{u} ℝ G) (g : G) (w : Cy Z) :
    (form Z).re ((Complexify.obj Z).alg.action g w) = Z.alg.action g ((form Z).re w) := by
  have h := (compat Z).apply_mk g ((form Z).re w) ((form Z).im w)
  change (Complexify.obj Z).alg.action g ((form Z).ι ((form Z).re w) +
      I • (form Z).ι ((form Z).im w)) =
    (form Z).ι (Z.alg.action g ((form Z).re w)) + I • (form Z).ι (Z.alg.action g ((form Z).im w)) at h
  rw [(form Z).decompose] at h
  rw [h, (form Z).re_mk]

theorem im_complex_act (Z : Obj.{u} ℝ G) (g : G) (w : Cy Z) :
    (form Z).im ((Complexify.obj Z).alg.action g w) = Z.alg.action g ((form Z).im w) := by
  have h := (compat Z).apply_mk g ((form Z).re w) ((form Z).im w)
  change (Complexify.obj Z).alg.action g ((form Z).ι ((form Z).re w) +
      I • (form Z).ι ((form Z).im w)) =
    (form Z).ι (Z.alg.action g ((form Z).re w)) + I • (form Z).ι (Z.alg.action g ((form Z).im w)) at h
  rw [(form Z).decompose] at h
  rw [h, (form Z).im_mk]

theorem val_rsmul (r : ℝ) (a : sub X) (t : ℝ × ℝ) : val X (r • a) t = (r : ℂ) • val X a t :=
  (algebraMap_smul ℂ r (val X a t)).symm

def reValue (w : (Complexify.obj (planeObj X)).alg.carrier) : sub X := (form (planeObj X)).re w

def imValue (w : (Complexify.obj (planeObj X)).alg.carrier) : sub X := (form (planeObj X)).im w

theorem reValue_add (v w : (Complexify.obj (planeObj X)).alg.carrier) :
    reValue X (v + w) = reValue X v + reValue X w := map_add (form (planeObj X)).re v w

theorem imValue_add (v w : (Complexify.obj (planeObj X)).alg.carrier) :
    imValue X (v + w) = imValue X v + imValue X w := map_add (form (planeObj X)).im v w

theorem reValue_smul (c : ℂ) (w : (Complexify.obj (planeObj X)).alg.carrier) :
    reValue X (c • w) = c.re • reValue X w - c.im • imValue X w :=
  (form (planeObj X)).re_smul c w

theorem imValue_smul (c : ℂ) (w : (Complexify.obj (planeObj X)).alg.carrier) :
    imValue X (c • w) = c.im • reValue X w + c.re • imValue X w :=
  (form (planeObj X)).im_smul c w

theorem reValue_mul (v w : (Complexify.obj (planeObj X)).alg.carrier) :
    reValue X (v * w) = reValue X v * reValue X w - imValue X v * imValue X w :=
  (form (planeObj X)).re_mul v w

theorem imValue_mul (v w : (Complexify.obj (planeObj X)).alg.carrier) :
    imValue X (v * w) = reValue X v * imValue X w + imValue X v * reValue X w :=
  (form (planeObj X)).im_mul v w

theorem reValue_star (w : (Complexify.obj (planeObj X)).alg.carrier) :
    reValue X (star w) = star (reValue X w) := (form (planeObj X)).re_star w

theorem imValue_star (w : (Complexify.obj (planeObj X)).alg.carrier) :
    imValue X (star w) = -star (imValue X w) := (form (planeObj X)).im_star w

def kappaPoint (t : ℝ × ℝ) (w : (Complexify.obj (planeObj X)).alg.carrier) : Cy X :=
  val X (reValue X w) t + I • val X (imValue X w) t

theorem kappaPoint_add (t : ℝ × ℝ) (v w : (Complexify.obj (planeObj X)).alg.carrier) :
    kappaPoint X t (v + w) = kappaPoint X t v + kappaPoint X t w := by
  change val X (reValue X (v + w)) t + I • val X (imValue X (v + w)) t = _
  rw [reValue_add, imValue_add]
  change val X (reValue X v) t + val X (reValue X w) t +
      I • (val X (imValue X v) t + val X (imValue X w) t) = _
  rw [smul_add, kappaPoint, kappaPoint]
  abel

theorem kappaPoint_smul (t : ℝ × ℝ) (c : ℂ) (w : (Complexify.obj (planeObj X)).alg.carrier) :
    kappaPoint X t (c • w) = c • kappaPoint X t w := by
  change val X (reValue X (c • w)) t + I • val X (imValue X (c • w)) t = _
  rw [reValue_smul, imValue_smul, val_sub]
  change val X (c.re • reValue X w) t - val X (c.im • imValue X w) t +
      I • (val X (c.im • reValue X w) t + val X (c.re • imValue X w) t) = _
  rw [val_rsmul, val_rsmul, val_rsmul, val_rsmul, kappaPoint]
  generalize val X (reValue X w) t = y
  generalize val X (imValue X w) t = z
  match_scalars <;> apply Complex.ext <;> simp

theorem kappaPoint_mul (t : ℝ × ℝ) (v w : (Complexify.obj (planeObj X)).alg.carrier) :
    kappaPoint X t (v * w) = kappaPoint X t v * kappaPoint X t w := by
  change val X (reValue X (v * w)) t + I • val X (imValue X (v * w)) t = _
  rw [reValue_mul, imValue_mul, val_sub]
  change val X (reValue X v) t * val X (reValue X w) t -
      val X (imValue X v) t * val X (imValue X w) t +
      I • (val X (reValue X v) t * val X (imValue X w) t +
        val X (imValue X v) t * val X (reValue X w) t) = _
  rw [kappaPoint, kappaPoint]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, I_mul_I,
    neg_one_smul]
  abel

theorem kappaPoint_star (t : ℝ × ℝ) (w : (Complexify.obj (planeObj X)).alg.carrier) :
    kappaPoint X t (star w) = star (kappaPoint X t w) := by
  change val X (reValue X (star w)) t + I • val X (imValue X (star w)) t = _
  rw [reValue_star, imValue_star, val_neg]
  change star (val X (reValue X w) t) + I • -star (val X (imValue X w) t) = _
  rw [kappaPoint, star_add, star_smul, Complex.star_def, conj_I, neg_smul, smul_neg]

theorem kappaPoint_zero (t : ℝ × ℝ) : kappaPoint X t 0 = 0 := by
  have h := kappaPoint_smul X t 0 0
  rwa [zero_smul, zero_smul] at h

def kappaValue (w : (Complexify.obj (planeObj X)).alg.carrier) : C₀(ℝ × ℝ, Cy X) where
  toFun t := kappaPoint X t w
  continuous_toFun := by
    exact (reValue X w).1.continuous.add ((imValue X w).1.continuous.const_smul I)
  zero_at_infty' := by
    have h := (show Tendsto (fun t => val X (reValue X w) t) (cocompact (ℝ × ℝ)) (𝓝 0) from
      (reValue X w).1.zero_at_infty').add
      ((show Tendsto (fun t => val X (imValue X w) t) (cocompact (ℝ × ℝ)) (𝓝 0) from
      (imValue X w).1.zero_at_infty').const_smul I)
    rwa [smul_zero, add_zero] at h

def planeKappa : (Complexify.obj (planeObj X)).alg.carrier →⋆ₙₐ[ℂ] C₀(ℝ × ℝ, Cy X) where
  toFun := kappaValue X
  map_smul' c w := ZeroAtInftyContinuousMap.ext fun t => kappaPoint_smul X t c w
  map_zero' := ZeroAtInftyContinuousMap.ext fun t => kappaPoint_zero X t
  map_add' v w := ZeroAtInftyContinuousMap.ext fun t => kappaPoint_add X t v w
  map_mul' v w := ZeroAtInftyContinuousMap.ext fun t => kappaPoint_mul X t v w
  map_star' w := ZeroAtInftyContinuousMap.ext fun t => kappaPoint_star X t w

theorem planeKappa_apply (w : (Complexify.obj (planeObj X)).alg.carrier) (t : ℝ × ℝ) :
    planeKappa X w t = val X (reValue X w) t + I • val X (imValue X w) t := rfl

theorem planeKappa_injective : Function.Injective (planeKappa X) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h (t : ℝ × ℝ) : val X (reValue X w) t +
      I • val X (imValue X w) t = 0 :=
    congrArg (fun f : C₀(ℝ × ℝ, Cy X) => f t) hw
  have h' (x y : ℝ) : val X (reValue X w) (x, y) -
      I • val X (imValue X w) (x, y) = 0 := by
    have hc := congrArg (form X).conj (h (x, -y))
    rw [val_reflect, val_reflect, (form X).conj_add, (form X).conj_smul, (form X).conj_conj,
      (form X).conj_conj, conj_I, neg_smul, ← sub_eq_add_neg] at hc
    refine hc.trans ?_
    have h0 := (form X).conj_ι 0
    rwa [map_zero] at h0
  have h₁ : reValue X w = 0 := val_ext X fun ⟨x, y⟩ => by
    have h2 : (2 : ℂ) • val X (reValue X w) (x, y) = 0 := by
      have := congrArg₂ (· + ·) (h (x, y)) (h' x y)
      rw [add_zero] at this
      rw [two_smul]
      refine Eq.trans ?_ this
      abel
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h₂ : imValue X w = 0 := val_ext X fun ⟨x, y⟩ => by
    have h2 : ((2 : ℂ) * I) • val X (imValue X w) (x, y) = 0 := by
      have := congrArg₂ (· - ·) (h (x, y)) (h' x y)
      rw [sub_zero] at this
      rw [mul_smul, two_smul]
      refine Eq.trans ?_ this
      abel
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  have h₁' : (form (planeObj X)).re w = 0 := h₁
  have h₂' : (form (planeObj X)).im w = 0 := h₂
  rw [← (form (planeObj X)).decompose w, h₁', h₂', map_zero, smul_zero, add_zero]

def reflectValue (g : C₀(ℝ × ℝ, Cy X)) (t : ℝ × ℝ) : Cy X := (form X).conj (g (t.1, -t.2))

theorem continuous_reflectValue (g : C₀(ℝ × ℝ, Cy X)) : Continuous (reflectValue X g) :=
  (form X).continuous_conj.comp (g.continuous.comp
    (continuous_fst.prodMk continuous_snd.neg))

theorem tendsto_reflectValue (g : C₀(ℝ × ℝ, Cy X)) :
    Tendsto (reflectValue X g) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  have h := (show Tendsto (fun t => g t) (cocompact (ℝ × ℝ)) (𝓝 0) from
    g.zero_at_infty').comp reflectPlane.toCocompactMap.cocompact_tendsto'
  have h0 : (form X).conj 0 = 0 := by
    have h0 := (form X).conj_ι 0
    rwa [map_zero] at h0
  have h' := ((form X).continuous_conj.tendsto 0).comp h
  rwa [h0] at h'

theorem reflectValue_reflect (g : C₀(ℝ × ℝ, Cy X)) (x y : ℝ) :
    reflectValue X g (x, -y) = (form X).conj (g (x, y)) := by
  unfold reflectValue
  rw [neg_neg]

def fixedPart (g : C₀(ℝ × ℝ, Cy X)) : sub X :=
  ⟨⟨⟨fun t => (2⁻¹ : ℂ) • (g t + reflectValue X g t),
      (g.continuous.add (continuous_reflectValue X g)).const_smul _⟩, by
    have h := ((show Tendsto (fun t => g t) (cocompact (ℝ × ℝ)) (𝓝 0) from
      g.zero_at_infty').add (tendsto_reflectValue X g)).const_smul (2⁻¹ : ℂ)
    rwa [add_zero, smul_zero] at h⟩, fun x y => by
    change (2⁻¹ : ℂ) • (g (x, -y) + reflectValue X g (x, -y)) =
      (form X).conj ((2⁻¹ : ℂ) • (g (x, y) + reflectValue X g (x, y)))
    rw [reflectValue_reflect, (form X).conj_smul, (form X).conj_add, reflectValue,
      (form X).conj_conj, map_inv₀, map_ofNat, add_comm]⟩

theorem val_fixedPart (g : C₀(ℝ × ℝ, Cy X)) (t : ℝ × ℝ) :
    val X (fixedPart X g) t = (2⁻¹ : ℂ) • (g t + reflectValue X g t) := rfl

theorem planeKappa_surjective : Function.Surjective (planeKappa X) := by
  intro g
  refine ⟨(form (planeObj X)).ι (fixedPart X g) +
    I • (form (planeObj X)).ι (fixedPart X (-I • g)), ?_⟩
  refine ZeroAtInftyContinuousMap.ext fun t => ?_
  have h₁ : reValue X ((form (planeObj X)).ι (fixedPart X g) +
      I • (form (planeObj X)).ι (fixedPart X (-I • g))) = fixedPart X g :=
    (form (planeObj X)).re_mk _ _
  have h₂ : imValue X ((form (planeObj X)).ι (fixedPart X g) +
      I • (form (planeObj X)).ι (fixedPart X (-I • g))) = fixedPart X (-I • g) :=
    (form (planeObj X)).im_mk _ _
  rw [planeKappa_apply, h₁, h₂, val_fixedPart, val_fixedPart]
  have h : reflectValue X (-I • g) t = I • reflectValue X g t := by
    change (form X).conj (-I • g (t.1, -t.2)) = I • (form X).conj (g (t.1, -t.2))
    rw [(form X).conj_smul, map_neg, conj_I, neg_neg]
  rw [h]
  change (2⁻¹ : ℂ) • (g t + reflectValue X g t) +
    I • (2⁻¹ : ℂ) • (-I • g t + I • reflectValue X g t) = g t
  rw [smul_comm I, smul_add I, smul_smul I (-I), smul_smul I I, mul_neg, I_mul_I, neg_neg,
    one_smul, neg_one_smul]
  module

def squareHomeo : openCube 1 × openCube 1 ≃ₜ ℝ × ℝ :=
  CliffordTower.line.prodCongr CliffordTower.line

def squareHom : C₀(ℝ × ℝ, Cy X) →⋆ₙₐ[ℂ] C₀(openCube 1, C₀(openCube 1, Cy X)) where
  toFun g := BottCube.curryC0 (g.comp squareHomeo.toCocompactMap)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem squareHom_apply (g : C₀(ℝ × ℝ, Cy X)) (x y : openCube 1) :
    squareHom X g x y = g (CliffordTower.line x, CliffordTower.line y) := rfl

theorem squareHom_bijective : Function.Bijective (squareHom X) := by
  refine ⟨fun g g' h => ZeroAtInftyContinuousMap.ext fun t => ?_, fun f => ?_⟩
  · have h' := congrArg (fun k : C₀(openCube 1, C₀(openCube 1, Cy X)) =>
      k (CliffordTower.line.symm t.1) (CliffordTower.line.symm t.2)) h
    simpa only [squareHom_apply, Homeomorph.apply_symm_apply, Prod.mk.eta] using h'
  · refine ⟨(BottCube.uncurryC0 f).comp squareHomeo.symm.toCocompactMap, ?_⟩
    refine ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y => ?_
    change f (CliffordTower.line.symm (CliffordTower.line x))
      (CliffordTower.line.symm (CliffordTower.line y)) = f x y
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

def planeSuspHom : EquivHom (Complexify.obj (planeObj X)) (Complexify.obj X).susp.susp where
  toHom := (squareHom X).comp (planeKappa X)
  equivariant g w := by
    refine ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y => ?_
    change planeKappa X ((Complexify.obj (planeObj X)).alg.action g w)
        (CliffordTower.line x, CliffordTower.line y) =
      (Complexify.obj X).alg.action g
        (planeKappa X w (CliffordTower.line x, CliffordTower.line y))
    have h₁ : reValue X ((Complexify.obj (planeObj X)).alg.action g w) =
        subAction X g (reValue X w) := re_complex_act (planeObj X) g w
    have h₂ : imValue X ((Complexify.obj (planeObj X)).alg.action g w) =
        subAction X g (imValue X w) := im_complex_act (planeObj X) g w
    rw [planeKappa_apply, planeKappa_apply, h₁, h₂, map_add]
    refine congrArg₂ (· + ·) rfl ?_
    exact ((Complexify.obj X).alg.action.smul_toMonoidHom g I _).symm

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def planeSuspIso : Complexify.obj (planeObj X) ≅ (Complexify.obj X).susp.susp :=
  KKCone.isoOfBijective (planeSuspHom X)
    ⟨(squareHom_bijective X).1.comp (planeKappa_injective X),
      (squareHom_bijective X).2.comp (planeKappa_surjective X)⟩

end Bost.KK.Bott11
