module

public import Bost.KK.Bott11.Algebra
public import Bost.KK.Bott11.Plane.Reflection

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

def toPlane : ℝ × ℝ ≃ₜ Plane.Euc :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm).toHomeomorph

theorem toPlane_zero (t : ℝ × ℝ) : toPlane t 0 = t.1 := rfl

theorem toPlane_one (t : ℝ × ℝ) : toPlane t 1 = t.2 := rfl

theorem mirror_toPlane (x y : ℝ) : Plane.mirror (toPlane (x, y)) = toPlane (x, -y) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change Plane.mirror (toPlane (x, y)) 0 = x
    rw [Plane.mirror_zero, toPlane_zero]
  · change Plane.mirror (toPlane (x, y)) 1 = -y
    rw [Plane.mirror_one, toPlane_one]

theorem toPlane_symm_mirror (s : Plane.Euc) :
    toPlane.symm (Plane.mirror s) = ((toPlane.symm s).1, -(toPlane.symm s).2) := by
  apply toPlane.injective
  rw [toPlane.apply_symm_apply, ← mirror_toPlane, Prod.mk.eta, toPlane.apply_symm_apply]

section Mirror

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def mirrorValue (h : C₀(Plane.Euc, V)) : C₀(Plane.Euc, V) where
  toFun s := h (Plane.mirror s)
  continuous_toFun := h.continuous.comp Plane.mirror.continuous
  zero_at_infty' :=
    h.zero_at_infty'.comp
      Plane.mirror.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.tendsto_cocompact

omit [NormedSpace ℝ V] in
theorem mirrorValue_apply (h : C₀(Plane.Euc, V)) (s : Plane.Euc) :
    mirrorValue h s = h (Plane.mirror s) := rfl

omit [NormedSpace ℝ V] in
theorem norm_mirrorValue_le (h : C₀(Plane.Euc, V)) : ‖mirrorValue h‖ ≤ ‖h‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg h)).2 fun s =>
    h.toBCF.norm_coe_le_norm (Plane.mirror s)

def mirrorCLM : C₀(Plane.Euc, V) →L[ℝ] C₀(Plane.Euc, V) :=
  LinearMap.mkContinuous
    { toFun := mirrorValue
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun h => by rw [one_mul]; exact norm_mirrorValue_le h)

theorem mirrorCLM_apply (h : C₀(Plane.Euc, V)) (s : Plane.Euc) :
    mirrorCLM h s = h (Plane.mirror s) := rfl

theorem mirrorCLM_mirrorCLM (h : C₀(Plane.Euc, V)) : mirrorCLM (mirrorCLM h) = h :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [mirrorCLM_apply, mirrorCLM_apply, Plane.mirror_mirror]

end Mirror

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

def planePart (L : Cx X →L[ℝ] X.alg.carrier) (f : sub X) : C₀(Plane.Euc, X.alg.carrier) where
  toFun s := L (f.1 (toPlane.symm s))
  continuous_toFun := L.continuous.comp (f.1.continuous.comp toPlane.symm.continuous)
  zero_at_infty' := by
    have h := L.continuous.tendsto 0
    rw [map_zero] at h
    exact h.comp (f.1.zero_at_infty'.comp toPlane.symm.isClosedEmbedding.tendsto_cocompact)

def realValue : Cx X →L[ℝ] X.alg.carrier where
  toFun b := (form X).re b
  map_add' a b := map_add (form X).re a b
  map_smul' r a := by
    have h : r • a = (algebraMap ℝ ℂ r • (show (Complexify.obj X).alg.carrier from a) : Cx X) :=
      (algebraMap_smul ℂ r a).symm
    rw [h]
    refine (congrArg _ rfl).trans ?_
    rw [(form X).re_smul, Complex.coe_algebraMap, Complex.ofReal_re,
      Complex.ofReal_im, zero_smul, sub_zero]
    rfl
  cont := (show Continuous fun b : (Complexify.obj X).alg.carrier => (form X).re b by fun_prop)

def imaginaryValue : Cx X →L[ℝ] X.alg.carrier where
  toFun b := (form X).im b
  map_add' a b := map_add (form X).im a b
  map_smul' r a := by
    have h : r • a = (algebraMap ℝ ℂ r • (show (Complexify.obj X).alg.carrier from a) : Cx X) :=
      (algebraMap_smul ℂ r a).symm
    rw [h]
    refine (congrArg _ rfl).trans ?_
    rw [(form X).im_smul, Complex.coe_algebraMap, Complex.ofReal_re,
      Complex.ofReal_im, zero_smul, zero_add]
    rfl
  cont := (show Continuous fun b : (Complexify.obj X).alg.carrier => (form X).im b by fun_prop)

def evenPart (f : sub X) : C₀(Plane.Euc, X.alg.carrier) := planePart X (realValue X) f

def oddPart (f : sub X) : C₀(Plane.Euc, X.alg.carrier) := planePart X (imaginaryValue X) f

theorem evenPart_apply (f : sub X) (s : Plane.Euc) :
    evenPart X f s = (form X).re (f.1 (toPlane.symm s)) := by rfl

theorem oddPart_apply (f : sub X) (s : Plane.Euc) :
    oddPart X f s = (form X).im (f.1 (toPlane.symm s)) := by rfl

theorem value_mirror (f : sub X) (s : Plane.Euc) :
    f.1 (toPlane.symm (Plane.mirror s)) = conjugation X (f.1 (toPlane.symm s)) := by
  rw [toPlane_symm_mirror]
  exact f.2 _ _

theorem mirror_evenPart (f : sub X) : mirrorCLM (evenPart X f) = evenPart X f :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [mirrorCLM_apply, evenPart_apply, evenPart_apply, value_mirror]
    exact (form X).re_conj _

theorem mirror_oddPart (f : sub X) : mirrorCLM (oddPart X f) = -oddPart X f :=
  ZeroAtInftyContinuousMap.ext fun s => by
    rw [mirrorCLM_apply]
    change oddPart X f (Plane.mirror s) = -oddPart X f s
    rw [oddPart_apply, oddPart_apply, value_mirror]
    exact (form X).im_conj _

theorem evenPart_add (f g : sub X) : evenPart X (f + g) = evenPart X f + evenPart X g :=
  ZeroAtInftyContinuousMap.ext fun _ => map_add (realValue X) _ _

theorem oddPart_add (f g : sub X) : oddPart X (f + g) = oddPart X f + oddPart X g :=
  ZeroAtInftyContinuousMap.ext fun _ => map_add (imaginaryValue X) _ _

theorem evenPart_smul (r : ℝ) (f : sub X) : evenPart X (r • f) = r • evenPart X f :=
  ZeroAtInftyContinuousMap.ext fun s => map_smul (realValue X) r (f.1 (toPlane.symm s))

theorem oddPart_smul (r : ℝ) (f : sub X) : oddPart X (r • f) = r • oddPart X f :=
  ZeroAtInftyContinuousMap.ext fun s => map_smul (imaginaryValue X) r (f.1 (toPlane.symm s))

theorem evenPart_mul (f g : sub X) :
    evenPart X (f * g) = evenPart X f * evenPart X g - oddPart X f * oddPart X g :=
  ZeroAtInftyContinuousMap.ext fun s => by
    change evenPart X (f * g) s = evenPart X f s * evenPart X g s - oddPart X f s * oddPart X g s
    rw [evenPart_apply, evenPart_apply, evenPart_apply, oddPart_apply, oddPart_apply]
    exact (form X).re_mul _ _

theorem oddPart_mul (f g : sub X) :
    oddPart X (f * g) = evenPart X f * oddPart X g + oddPart X f * evenPart X g :=
  ZeroAtInftyContinuousMap.ext fun s => by
    change oddPart X (f * g) s = evenPart X f s * oddPart X g s + oddPart X f s * evenPart X g s
    rw [oddPart_apply, evenPart_apply, evenPart_apply, oddPart_apply, oddPart_apply]
    exact (form X).im_mul _ _

theorem evenPart_star (f : sub X) : evenPart X (star f) = star (evenPart X f) :=
  ZeroAtInftyContinuousMap.ext fun s => by
    change evenPart X (star f) s = star (evenPart X f s)
    rw [evenPart_apply, evenPart_apply]
    exact (form X).re_star _

theorem oddPart_star (f : sub X) : oddPart X (star f) = -star (oddPart X f) :=
  ZeroAtInftyContinuousMap.ext fun s => by
    change oddPart X (star f) s = -star (oddPart X f s)
    rw [oddPart_apply, oddPart_apply]
    exact (form X).im_star _

theorem evenPart_act (g : G) (f : sub X) (s : Plane.Euc) :
    evenPart X (subAction X g f) s = X.alg.action g (evenPart X f s) := by
  rw [evenPart_apply, evenPart_apply]
  change (form X).re ((Complexify.obj X).alg.action g (f.1 (toPlane.symm s))) =
    X.alg.action g ((form X).re (f.1 (toPlane.symm s)))
  have h := (compat X).apply_mk g ((form X).re (f.1 (toPlane.symm s)))
    ((form X).im (f.1 (toPlane.symm s)))
  change (Complexify.obj X).alg.action g ((form X).ι ((form X).re (f.1 (toPlane.symm s))) +
      Complex.I • (form X).ι ((form X).im (f.1 (toPlane.symm s)))) =
    (form X).ι (X.alg.action g ((form X).re (f.1 (toPlane.symm s)))) +
      Complex.I • (form X).ι (X.alg.action g ((form X).im (f.1 (toPlane.symm s)))) at h
  rw [(form X).decompose] at h
  rw [h, (form X).re_mk]

theorem oddPart_act (g : G) (f : sub X) (s : Plane.Euc) :
    oddPart X (subAction X g f) s = X.alg.action g (oddPart X f s) := by
  rw [oddPart_apply, oddPart_apply]
  change (form X).im ((Complexify.obj X).alg.action g (f.1 (toPlane.symm s))) =
    X.alg.action g ((form X).im (f.1 (toPlane.symm s)))
  have h := (compat X).apply_mk g ((form X).re (f.1 (toPlane.symm s)))
    ((form X).im (f.1 (toPlane.symm s)))
  change (Complexify.obj X).alg.action g ((form X).ι ((form X).re (f.1 (toPlane.symm s))) +
      Complex.I • (form X).ι ((form X).im (f.1 (toPlane.symm s)))) =
    (form X).ι (X.alg.action g ((form X).re (f.1 (toPlane.symm s)))) +
      Complex.I • (form X).ι (X.alg.action g ((form X).im (f.1 (toPlane.symm s)))) at h
  rw [(form X).decompose] at h
  rw [h, (form X).im_mk]

end Bost.KK.Bott11
