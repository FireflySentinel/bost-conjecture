module

public import Bost.KK.Bott11.BottGenerators
public import Bost.KK.Bott11.ProductCreation
public import Bost.KK.Complexify.ClassPull
public import Bost.KK.Additivity
public import Bost.KK.Descent.SourceClass

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Factorization.Kernel Bost.KK.Group BottTensor

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G]

abbrev realUnit : Obj.{u} ℝ G := scalarObj ℝ G

abbrev CxUnit : Type u := (Complexify.obj (realUnit.{u} G)).alg.carrier

def scalarValue (y : CxUnit.{u} G) : ℂ :=
  (((form (realUnit G)).re y).down : ℂ) + (((form (realUnit G)).im y).down : ℂ) * I

theorem scalarValue_value (c : (cplxUnit.{u} G).alg.carrier) :
    scalarValue G (unitComplexValue G c) = c.down := by
  have h₁ : (form (realUnit G)).re (unitComplexValue G c) = scalarPart G c.down.re :=
    (form (realUnit G)).re_mk _ _
  have h₂ : (form (realUnit G)).im (unitComplexValue G c) = scalarPart G c.down.im :=
    (form (realUnit G)).im_mk _ _
  rw [scalarValue, h₁, h₂]
  exact re_add_im c.down

theorem value_scalarValue (y : CxUnit.{u} G) :
    unitComplexValue G (upValue G (scalarValue G y)) = y := by
  obtain ⟨c, hc⟩ := (unitComplexHom_bijective.{u} G).2 y
  change unitComplexValue G c = y at hc
  rw [← hc, scalarValue_value]
  rfl

def scalarValueHom : CxUnit.{u} G →⋆ₙₐ[ℂ] ℂ where
  toFun := scalarValue G
  map_smul' r y := by
    obtain ⟨c, hc⟩ := (unitComplexHom_bijective.{u} G).2 y
    have h : (unitComplexHom.{u} G).toHom (r • c) = r • y := by
      rw [map_smul, hc]
    rw [MonoidHom.id_apply, ← h, ← hc]
    change scalarValue G (unitComplexValue G (r • c)) =
      r • scalarValue G (unitComplexValue G c)
    rw [scalarValue_value, scalarValue_value]
    rfl
  map_zero' := by
    have h : (unitComplexHom.{u} G).toHom 0 = 0 := map_zero _
    rw [← h]
    exact scalarValue_value G 0
  map_add' y z := by
    obtain ⟨c, hc⟩ := (unitComplexHom_bijective.{u} G).2 y
    obtain ⟨d, hd⟩ := (unitComplexHom_bijective.{u} G).2 z
    have h : (unitComplexHom.{u} G).toHom (c + d) = y + z := by rw [map_add, hc, hd]
    rw [← h, ← hc, ← hd]
    change scalarValue G (unitComplexValue G (c + d)) =
      scalarValue G (unitComplexValue G c) + scalarValue G (unitComplexValue G d)
    rw [scalarValue_value, scalarValue_value, scalarValue_value]
    rfl
  map_mul' y z := by
    obtain ⟨c, hc⟩ := (unitComplexHom_bijective.{u} G).2 y
    obtain ⟨d, hd⟩ := (unitComplexHom_bijective.{u} G).2 z
    have h : (unitComplexHom.{u} G).toHom (c * d) = y * z := by rw [map_mul, hc, hd]
    rw [← h, ← hc, ← hd]
    change scalarValue G (unitComplexValue G (c * d)) =
      scalarValue G (unitComplexValue G c) * scalarValue G (unitComplexValue G d)
    rw [scalarValue_value, scalarValue_value, scalarValue_value]
    rfl
  map_star' y := by
    obtain ⟨c, hc⟩ := (unitComplexHom_bijective.{u} G).2 y
    have h : (unitComplexHom.{u} G).toHom (star c) = star y := by rw [map_star, hc]
    rw [← h, ← hc]
    change scalarValue G (unitComplexValue G (star c)) =
      star (scalarValue G (unitComplexValue G c))
    rw [scalarValue_value, scalarValue_value]
    rfl

theorem scalarValue_injective : Function.Injective (scalarValue.{u} G) := fun y z h => by
  rw [← value_scalarValue G y, ← value_scalarValue G z, h]

theorem continuous_scalarValue : Continuous (scalarValue.{u} G) :=
  (AddMonoidHomClass.isometry_of_norm (scalarValueHom G)
    (fun y => by
      have : Function.Injective (scalarValueHom.{u} G) := scalarValue_injective G
      exact NonUnitalStarAlgHom.norm_map (scalarValueHom G) this y)).continuous

theorem scalar_action (g : G) (y : CxUnit.{u} G) :
    (Complexify.obj (realUnit.{u} G)).alg.action g y = y := by
  obtain ⟨c, hc⟩ := (unitComplexHom_bijective.{u} G).2 y
  rw [← hc]
  exact ((unitComplexHom.{u} G).equivariant g c).symm

abbrev CxPlane : Type u := (Complexify.obj (planeObj (realUnit.{u} G))).alg.carrier

theorem planeKappa_action (g : G) (w : CxPlane.{u} G) (t : ℝ × ℝ) :
    planeKappa (realUnit G)
        ((Complexify.obj (planeObj (realUnit.{u} G))).alg.action g w) t =
      planeKappa (realUnit G) w t := by
  have h₁ : reValue (realUnit G)
        ((Complexify.obj (planeObj (realUnit.{u} G))).alg.action g w) =
      subAction (realUnit G) g (reValue (realUnit G) w) :=
    re_complex_act (planeObj (realUnit G)) g w
  have h₂ : imValue (realUnit G)
        ((Complexify.obj (planeObj (realUnit.{u} G))).alg.action g w) =
      subAction (realUnit G) g (imValue (realUnit G) w) :=
    im_complex_act (planeObj (realUnit G)) g w
  rw [planeKappa_apply, planeKappa_apply, h₁, h₂]
  have h (a : sub (realUnit.{u} G)) :
      val (realUnit G) (subAction (realUnit G) g a) t = val (realUnit G) a t :=
    scalar_action G g (val (realUnit G) a t)
  rw [h, h]

variable (Φ : Square ≃ₜ ℝ × ℝ)

def squareSection (w : CxPlane.{u} G) : C₀(Square, ℂ) :=
  ⟨⟨fun p => scalarValue G (planeKappa (realUnit G) w (Φ p)),
    (continuous_scalarValue G).comp ((planeKappa (realUnit G) w).continuous.comp Φ.continuous)⟩, by
    have h := (show Tendsto (planeKappa (realUnit G) w) (cocompact (ℝ × ℝ)) (𝓝 0) from
      (planeKappa (realUnit G) w).zero_at_infty').comp Φ.isClosedEmbedding.tendsto_cocompact
    have h' := ((continuous_scalarValue G).tendsto 0).comp h
    have e : scalarValue G 0 = 0 := map_zero (scalarValueHom G)
    rwa [e] at h'⟩

def kappaHom : CxPlane.{u} G →⋆ₙₐ[ℂ] PlaneB.{u} G where
  toFun w := ofSquare G (squareSection G Φ w)
  map_smul' r w := squareValue_ext G fun p => by
    change scalarValueHom G (planeKappa (realUnit G) (r • w) (Φ p)) =
      r * scalarValueHom G (planeKappa (realUnit G) w (Φ p))
    rw [map_smul]
    change scalarValueHom G (r • planeKappa (realUnit G) w (Φ p)) = _
    rw [map_smul, smul_eq_mul]
  map_zero' := squareValue_ext G fun p => by
    change scalarValueHom G (planeKappa (realUnit G) 0 (Φ p)) = 0
    rw [map_zero]
    exact map_zero (scalarValueHom G)
  map_add' v w := squareValue_ext G fun p => by
    change scalarValueHom G (planeKappa (realUnit G) (v + w) (Φ p)) =
      scalarValueHom G (planeKappa (realUnit G) v (Φ p)) +
        scalarValueHom G (planeKappa (realUnit G) w (Φ p))
    rw [map_add]
    exact map_add (scalarValueHom G) _ _
  map_mul' v w := squareValue_ext G fun p => by
    change scalarValueHom G (planeKappa (realUnit G) (v * w) (Φ p)) =
      scalarValueHom G (planeKappa (realUnit G) v (Φ p)) *
        scalarValueHom G (planeKappa (realUnit G) w (Φ p))
    rw [map_mul]
    exact map_mul (scalarValueHom G) _ _
  map_star' w := squareValue_ext G fun p => by
    change scalarValueHom G (planeKappa (realUnit G) (star w) (Φ p)) =
      star (scalarValueHom G (planeKappa (realUnit G) w (Φ p)))
    rw [map_star]
    exact map_star (scalarValueHom G) _

theorem squareValue_kappaHom (w : CxPlane.{u} G) (p : Square) :
    squareValue G (kappaHom G Φ w) p = scalarValue G (planeKappa (realUnit G) w (Φ p)) := rfl

def kappaMap : EquivHom (Complexify.obj (planeObj (realUnit.{u} G))) (plane2.{u} G) where
  toHom := kappaHom G Φ
  equivariant g w := by
    rw [plane2_action]
    refine squareValue_ext G fun p => ?_
    rw [squareValue_kappaHom, squareValue_kappaHom, planeKappa_action]

theorem kappaMap_bijective : Function.Bijective (kappaMap.{u} G Φ).toHom := by
  constructor
  · intro v w h
    apply planeKappa_injective (realUnit G)
    refine ZeroAtInftyContinuousMap.ext fun t => scalarValue_injective G ?_
    have h' := congrArg (fun b => squareValue G b (Φ.symm t)) h
    change squareValue G (kappaHom G Φ v) (Φ.symm t) =
      squareValue G (kappaHom G Φ w) (Φ.symm t) at h'
    rwa [squareValue_kappaHom, squareValue_kappaHom, Φ.apply_symm_apply] at h'
  · intro b
    have hc : Continuous fun t => unitComplexValue G (upValue G (squareValue G b (Φ.symm t))) :=
      (AddMonoidHomClass.isometry_of_norm (unitComplexHom.{u} G).toHom
        (fun y => NonUnitalStarAlgHom.norm_map (unitComplexHom.{u} G).toHom
          (unitComplexHom_bijective G).1 y)).continuous.comp
        ((isometry_upValue G).continuous.comp
          ((squareValue_continuous G b).comp Φ.symm.continuous))
    have hz : Tendsto (fun t => unitComplexValue G (upValue G (squareValue G b (Φ.symm t))))
        (cocompact (ℝ × ℝ)) (𝓝 0) := by
      have h := (squareValue_tendsto G b).comp Φ.symm.isClosedEmbedding.tendsto_cocompact
      have h' := (((AddMonoidHomClass.isometry_of_norm (unitComplexHom.{u} G).toHom
        (fun y => NonUnitalStarAlgHom.norm_map (unitComplexHom.{u} G).toHom
          (unitComplexHom_bijective G).1 y)).continuous.comp
            (isometry_upValue G).continuous).tendsto 0).comp h
      have e : (unitComplexHom.{u} G).toHom (upValue G 0) = 0 := map_zero _
      simp only [Function.comp_apply] at h'
      rw [e] at h'
      exact h'
    obtain ⟨w, hw⟩ := planeKappa_surjective (realUnit G) ⟨⟨_, hc⟩, hz⟩
    refine ⟨w, squareValue_ext G fun p => ?_⟩
    change squareValue G (kappaHom G Φ w) p = squareValue G b p
    rw [squareValue_kappaHom, hw]
    change scalarValue G (unitComplexValue G
      (upValue G (squareValue G b (Φ.symm (Φ p))))) = _
    rw [scalarValue_value, Φ.symm_apply_apply]
    rfl

local instance generatorFact : Fact (IsCStar ℝ (realUnit.{u} G).alg.carrier) :=
  ⟨(realUnit.{u} G).admissible.2.1⟩

def complexBott : (Complexify.obj (realUnit.{u} G)).Cycle
    (Complexify.obj (planeObj (realUnit.{u} G))) :=
  CKCycle.complexify (compat (realUnit G)) (compat (planeObj (realUnit G))) (bottCycle (realUnit G))

def bottSource : (cplxUnit.{u} G).Cycle (Complexify.obj (planeObj (realUnit.{u} G))) :=
  (complexBott G).homPullback (unitComplexHom G).toHom (unitComplexHom G).norm_le
    (unitComplexHom G).equivariant

def partRe (u : (bottSource.{u} G).E.hilbert.V) : (bottHilbert (realUnit.{u} G)).V := hre u

def partIm (u : (bottSource.{u} G).E.hilbert.V) : (bottHilbert (realUnit.{u} G)).V := him u

def coordW (i : Fin 2) (u : (bottSource.{u} G).E.hilbert.V) : CxPlane.{u} G :=
  (form (planeObj (realUnit G))).ι (bottCoord (realUnit G) i (partRe G u)) +
    I • (form (planeObj (realUnit G))).ι (bottCoord (realUnit G) i (partIm G u))

theorem coordW_add (i : Fin 2) (u u' : (bottSource.{u} G).E.hilbert.V) :
    coordW G i (u + u') = coordW G i u + coordW G i u' := by
  have h₁ : partRe G (u + u') = partRe G u + partRe G u' := rfl
  have h₂ : partIm G (u + u') = partIm G u + partIm G u' := rfl
  have h (x y : (bottHilbert (realUnit.{u} G)).V) :
      (form (planeObj (realUnit G))).ι (bottCoord (realUnit G) i (x + y)) =
        (form (planeObj (realUnit G))).ι (bottCoord (realUnit G) i x) +
          (form (planeObj (realUnit G))).ι (bottCoord (realUnit G) i y) := by
    rw [map_add (bottCoord (realUnit G) i)]
    exact map_add (form (planeObj (realUnit G))).ι _ _
  unfold coordW
  rw [h₁, h₂, h, h, smul_add]
  abel

theorem coordW_mk (i : Fin 2) (u : (bottSource.{u} G).E.hilbert.V) (a b : sub (realUnit.{u} G))
    (ha : bottCoord (realUnit G) i (partRe G u) = a)
    (hb : bottCoord (realUnit G) i (partIm G u) = b) :
    coordW G i u = (form (planeObj (realUnit G))).ι a + I • (form (planeObj (realUnit G))).ι b := by
  rw [coordW, ha, hb]

theorem coordW_smul (i : Fin 2) (c : ℂ) (u : (bottSource.{u} G).E.hilbert.V) :
    coordW G i (c • u) = c • coordW G i u := by
  have h₁ : partRe G (c • u) = c.re • partRe G u - c.im • partIm G u := rfl
  have h₂ : partIm G (c • u) = c.re • partIm G u + c.im • partRe G u := rfl
  have hs := (form (planeObj (realUnit G))).smul_mk c
    (bottCoord (realUnit G) i (partRe G u)) (bottCoord (realUnit G) i (partIm G u))
  refine Eq.trans ?_ hs.symm
  refine coordW_mk G i _ _ _ ?_ ?_
  · rw [h₁, map_sub, map_smul, map_smul]
  · rw [h₂, map_add, map_smul, map_smul, add_comm]

theorem norm_coordW_le (i : Fin 2) (u : (bottSource.{u} G).E.hilbert.V) :
    ‖coordW G i u‖ ≤ (2 * ‖bottCoord (realUnit.{u} G) i‖) * ‖u‖ := by
  have h (x : (bottHilbert (realUnit.{u} G)).V) (hx : ‖x‖ ≤ ‖u‖) :
      ‖(form (planeObj (realUnit G))).ι (bottCoord (realUnit G) i x)‖ ≤
        ‖bottCoord (realUnit.{u} G) i‖ * ‖u‖ := by
    rw [(form (planeObj (realUnit G))).norm_ι]
    exact ((bottCoord (realUnit G) i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, two_mul, add_mul]
  exact add_le_add (h (partRe G u) (Cx.norm_re_le _)) (h (partIm G u) (Cx.norm_im_le _))

def coordCLM (i : Fin 2) : (bottSource.{u} G).E.hilbert.V →L[ℂ] CxPlane.{u} G :=
  LinearMap.mkContinuous
    { toFun := coordW G i
      map_add' := coordW_add G i
      map_smul' := coordW_smul G i } (2 * ‖bottCoord (realUnit.{u} G) i‖) (norm_coordW_le G i)

def kappaCLM : CxPlane.{u} G →L[ℂ] PlaneB.{u} G :=
  LinearMap.mkContinuous
    { toFun := kappaHom G Φ
      map_add' := map_add (kappaHom G Φ)
      map_smul' := map_smul (kappaHom G Φ) } 1
    (fun w => by rw [one_mul]; exact (kappaMap G Φ).norm_le w)

variable [IsTopologicalGroup G]

def fredholmCycle : (cplxUnit.{u} G).Cycle (plane2.{u} G) :=
  (scalarCycle (unitModule G) (symbolOp G (wSymbol Φ))
    (symbolFredholm G _ (wSymbol_unimodular Φ))).pairCycle

def pushT : (bottSource.{u} G).E.hilbert.V →L[ℂ]
    (PlaneB.{u} G →L[ℂ] (fredholmCycle.{u} G Φ).E.hilbert.V) :=
  ((compL ℂ (PlaneB.{u} G) (unitModule.{u} G).module.hilbert.V
      (sumModule (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V
      (sumInl _ _)).comp
      ((ContinuousLinearMap.mul ℂ (PlaneB.{u} G)).comp ((kappaCLM G Φ).comp (coordCLM G 0))) :) +
    ((compL ℂ (PlaneB.{u} G) (unitModule.{u} G).module.hilbert.V
      (sumModule (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V
      (sumInr _ _)).comp
      ((ContinuousLinearMap.mul ℂ (PlaneB.{u} G)).comp ((kappaCLM G Φ).comp (coordCLM G 1))) :)

theorem pushT_apply (e : (bottSource.{u} G).E.hilbert.V) (c : PlaneB.{u} G) :
    pushT G Φ e c = sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert
      (kappaHom G Φ (coordW G 0 e) * c) (kappaHom G Φ (coordW G 1 e) * c) := by
  refine SumSpace.ext ?_ ?_
  · change kappaHom G Φ (coordW G 0 e) * c + 0 = _
    rw [add_zero]
    rfl
  · change 0 + kappaHom G Φ (coordW G 1 e) * c = _
    rw [zero_add]
    rfl

omit [IsTopologicalGroup G] in
theorem source_inner (e e' : (bottSource.{u} G).E.hilbert.V) :
    (bottSource.{u} G).E.hilbert.inner e e' =
      star (coordW G 0 e) * coordW G 0 e' + star (coordW G 1 e) * coordW G 1 e' := by
  have h : (bottSource.{u} G).E.hilbert.inner e e' =
      (form (planeObj (realUnit G))).ι
          ((bottHilbert (realUnit G)).inner (partRe G e) (partRe G e') +
            (bottHilbert (realUnit G)).inner (partIm G e) (partIm G e')) +
        I • (form (planeObj (realUnit G))).ι
          ((bottHilbert (realUnit G)).inner (partRe G e) (partIm G e') -
            (bottHilbert (realUnit G)).inner (partIm G e) (partRe G e')) := rfl
  have key (a b c d : sub (realUnit.{u} G)) :
      star ((form (planeObj (realUnit G))).ι a + I • (form (planeObj (realUnit G))).ι b) *
          ((form (planeObj (realUnit G))).ι c + I • (form (planeObj (realUnit G))).ι d) =
        (form (planeObj (realUnit G))).ι (star a * c + star b * d) +
          I • (form (planeObj (realUnit G))).ι (star a * d - star b * c) := by
    have h₁ := (form (planeObj (realUnit G))).star_mk a b
    have h₂ := (form (planeObj (realUnit G))).mul_mk (star a) (-star b) c d
    refine (congrArg (· * _) h₁).trans (h₂.trans ?_)
    refine congrArg₂ (fun x y => (form (planeObj (realUnit G))).ι x +
      I • (form (planeObj (realUnit G))).ι y) ?_ ?_
    · change star a * c - (-star b) * d = star a * c + star b * d
      exact (congrArg (star a * c - ·) (neg_mul (star b) d)).trans (sub_neg_eq_add _ _)
    · change star a * d + (-star b) * c = star a * d - star b * c
      exact (congrArg (star a * d + ·) (neg_mul (star b) c)).trans (sub_eq_add_neg _ _).symm
  rw [h]
  unfold coordW
  rw [key, key, bott_inner_coord, bott_inner_coord, bott_inner_coord, bott_inner_coord]
  simp only [Fin.sum_univ_two]
  have hadd (x y : sub (realUnit.{u} G)) :
      (form (planeObj (realUnit G))).ι (x + y) =
        (form (planeObj (realUnit G))).ι x + (form (planeObj (realUnit G))).ι y :=
    map_add (form (planeObj (realUnit G))).ι x y
  have hsub (x y : sub (realUnit.{u} G)) :
      (form (planeObj (realUnit G))).ι (x - y) =
        (form (planeObj (realUnit G))).ι x - (form (planeObj (realUnit G))).ι y :=
    map_sub (form (planeObj (realUnit G))).ι x y
  simp only [hadd, hsub, smul_add, smul_sub]
  abel

omit [IsTopologicalGroup G] in
theorem scalarValue_scalarPart (r : ℝ) :
    scalarValue.{u} G ((form (realUnit.{u} G)).ι (scalarPart.{u} G r)) = r := by
  have h : unitComplexValue.{u} G (upValue.{u} G r) =
      (form (realUnit.{u} G)).ι (scalarPart.{u} G r) := by
    change (form (realUnit.{u} G)).ι (scalarPart.{u} G r) +
      I • (form (realUnit.{u} G)).ι 0 = _
    rw [map_zero, smul_zero, add_zero]
  rw [← h, scalarValue_value]
  rfl

omit [IsTopologicalGroup G] in
theorem constHom_scalarPart (r : ℝ) :
    constHom (realUnit.{u} G) (scalarPart G r) = r • 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => val_ext (realUnit G) fun t => ?_)
  change (form (realUnit G)).ι (scalarPart G r) * val (realUnit G) f t =
    r • val (realUnit G) f t
  have h : (form (realUnit G)).ι (scalarPart G r) * val (realUnit G) f t =
      (r : ℂ) • val (realUnit G) f t := by
    refine scalarValue_injective G ?_
    change scalarValueHom G ((form (realUnit G)).ι (scalarPart G r) * val (realUnit G) f t) =
      scalarValueHom G ((r : ℂ) • val (realUnit G) f t)
    rw [map_mul, map_smul, smul_eq_mul]
    exact congrArg (· * scalarValueHom G (val (realUnit G) f t)) (scalarValue_scalarPart G r)
  rw [h, ← Complex.coe_algebraMap, algebraMap_smul]

omit [IsTopologicalGroup G] in
theorem bottRepresentation_scalarPart (r : ℝ) (x : (bottHilbert (realUnit.{u} G)).V) :
    bottRepresentation (realUnit G) (scalarPart G r) x = r • x := by
  change (lift (realUnit G) (constHom (realUnit G) (scalarPart G r))).val x = r • x
  rw [constHom_scalarPart, map_smul, map_one]
  rfl

omit [IsTopologicalGroup G] in
theorem cmap_scalarPart (r : ℝ) (e : (bottSource.{u} G).E.hilbert.V) :
    cmap (D := asData (form (planeObj (realUnit.{u} G))))
        (bottRepresentation (realUnit G) (scalarPart G r)) e = (r : ℂ) • e := by
  refine hext ?_ ?_
  · change bottRepresentation (realUnit G) (scalarPart G r) (partRe G e) =
      (r : ℂ).re • partRe G e - (r : ℂ).im • partIm G e
    rw [bottRepresentation_scalarPart, ofReal_re, ofReal_im, zero_smul, sub_zero]
  · change bottRepresentation (realUnit G) (scalarPart G r) (partIm G e) =
      (r : ℂ).re • partIm G e + (r : ℂ).im • partRe G e
    rw [bottRepresentation_scalarPart, ofReal_re, ofReal_im, zero_smul, add_zero]

omit [IsTopologicalGroup G] in
theorem source_representation (a : (cplxUnit.{u} G).alg.carrier)
    (e : (bottSource.{u} G).E.hilbert.V) :
    (bottSource.{u} G).representation a e = (downValue G a : ℂ) • e := by
  have h₁ : (form (realUnit G)).re (unitComplexValue G a) = scalarPart G (downValue G a).re :=
    (form (realUnit G)).re_mk _ _
  have h₂ : (form (realUnit G)).im (unitComplexValue G a) = scalarPart G (downValue G a).im :=
    (form (realUnit G)).im_mk _ _
  have h : (bottSource.{u} G).representation a e =
      cmap (D := asData (form (planeObj (realUnit.{u} G))))
          (bottRepresentation (realUnit G) ((form (realUnit G)).re (unitComplexValue G a))) e +
        I • cmap (D := asData (form (planeObj (realUnit.{u} G))))
          (bottRepresentation (realUnit G) ((form (realUnit G)).im (unitComplexValue G a))) e := rfl
  rw [h, h₁, h₂, cmap_scalarPart, cmap_scalarPart, smul_smul, ← add_smul, mul_comm I, re_add_im]

omit [IsTopologicalGroup G] in
theorem complexBott_selfAdjoint :
    star (complexBott.{u} G).operator = (complexBott.{u} G).operator :=
  complexify_selfAdjoint (bottCycle (realUnit G)) (star_bottOperator (realUnit G))

omit [IsTopologicalGroup G] in
theorem coordW_grading_zero (e : (bottSource.{u} G).E.hilbert.V) :
    coordW G 0 ((bottSource.{u} G).grading.val e) = coordW G 0 e := by
  have h (x : (bottHilbert (realUnit.{u} G)).V) :
      bottCoord (realUnit G) 0 ((amp (realUnit G) gradingMatrix).val x) =
        bottCoord (realUnit G) 0 x := by
    rw [bottCoord_amp]
    simp [gradingMatrix, Fin.sum_univ_two]
  exact coordW_mk G 0 ((bottSource.{u} G).grading.val e) _ _ (h (partRe G e)) (h (partIm G e))

omit [IsTopologicalGroup G] in
theorem coordW_grading_one (e : (bottSource.{u} G).E.hilbert.V) :
    coordW G 1 ((bottSource.{u} G).grading.val e) = -coordW G 1 e := by
  have h (x : (bottHilbert (realUnit.{u} G)).V) :
      bottCoord (realUnit G) 1 ((amp (realUnit G) gradingMatrix).val x) =
        -bottCoord (realUnit G) 1 x := by
    rw [bottCoord_amp]
    simp [gradingMatrix, Fin.sum_univ_two]
  have e₀ : coordW G 1 ((bottSource.{u} G).grading.val e) =
      coordW G 1 ((-1 : ℂ) • e) := by
    refine (coordW_mk G 1 ((bottSource.{u} G).grading.val e) _ _ (h (partRe G e))
      (h (partIm G e))).trans (Eq.symm (coordW_mk G 1 ((-1 : ℂ) • e) _ _ ?_ ?_))
    · have e₁ : partRe G ((-1 : ℂ) • e) = -partRe G e :=
        congrArg (partRe G) (neg_one_smul ℂ e)
      rw [e₁, map_neg]
    · have e₂ : partIm G ((-1 : ℂ) • e) = -partIm G e :=
        congrArg (partIm G) (neg_one_smul ℂ e)
      rw [e₂, map_neg]
  rw [e₀, coordW_smul, neg_one_smul]

omit [IsTopologicalGroup G] in
theorem coordW_act (g : G) (i : Fin 2) (e : (bottSource.{u} G).E.hilbert.V) :
    coordW G i ((bottSource.{u} G).E.act g e) =
      (Complexify.obj (planeObj (realUnit.{u} G))).alg.action g (coordW G i e) := by
  have h (x : (bottHilbert (realUnit.{u} G)).V) :
      bottCoord (realUnit G) i ((bottModule (realUnit G)).act g x) =
        (planeObj (realUnit G)).alg.action g (bottCoord (realUnit G) i x) :=
    bottCoord_act (realUnit G) g i x
  refine (coordW_mk G i ((bottSource.{u} G).E.act g e) _ _ (h (partRe G e))
    (h (partIm G e))).trans ?_
  exact ((compat (planeObj (realUnit G))).apply_mk g _ _).symm

omit [IsTopologicalGroup G] in
theorem planeKappa_coordW (i : Fin 2) (e : (bottSource.{u} G).E.hilbert.V) (t : ℝ × ℝ) :
    planeKappa (realUnit G) (coordW G i e) t =
      val (realUnit G) (bottCoord (realUnit G) i (partRe G e)) t +
        I • val (realUnit G) (bottCoord (realUnit G) i (partIm G e)) t := by
  have h₁ : reValue (realUnit G) (coordW G i e) =
      bottCoord (realUnit G) i (partRe G e) := (form (planeObj (realUnit G))).re_mk _ _
  have h₂ : imValue (realUnit G) (coordW G i e) =
      bottCoord (realUnit G) i (partIm G e) := (form (planeObj (realUnit G))).im_mk _ _
  rw [planeKappa_apply, h₁, h₂]

omit [IsTopologicalGroup G] in
theorem source_coord (e : (bottSource.{u} G).E.hilbert.V) :
    (∀ t, planeKappa (realUnit G) (coordW G 0 ((bottSource.{u} G).operator.val e)) t =
      bottFunction.toFun t • planeKappa (realUnit G) (coordW G 1 e) t) ∧
    (∀ t, planeKappa (realUnit G) (coordW G 1 ((bottSource.{u} G).operator.val e)) t =
      star (bottFunction.toFun t) • planeKappa (realUnit G) (coordW G 0 e) t) := by
  have h (x : (bottHilbert (realUnit.{u} G)).V) :
      bottCoord (realUnit G) 0 ((bottOperator (realUnit G)).val x) =
          (wOp (realUnit G)).val (bottCoord (realUnit G) 1 x) ∧
        bottCoord (realUnit G) 1 ((bottOperator (realUnit G)).val x) =
          (wBarOp (realUnit G)).val (bottCoord (realUnit G) 0 x) := by
    have e₀ : (bottOperator (realUnit.{u} G)).val x =
        (amp (realUnit G) upperMatrix).val ((lift (realUnit G) (wOp (realUnit G))).val x) +
          (amp (realUnit G) lowerMatrix).val
            ((lift (realUnit G) (wBarOp (realUnit G))).val x) := rfl
    constructor
    · rw [e₀, map_add, bottCoord_amp, bottCoord_amp]
      simp [upperMatrix, lowerMatrix, Fin.sum_univ_two]
      exact bottCoord_lift (realUnit G) (wOp (realUnit G)) 1 x
    · rw [e₀, map_add, bottCoord_amp, bottCoord_amp]
      simp [upperMatrix, lowerMatrix, Fin.sum_univ_two]
      exact bottCoord_lift (realUnit G) (wBarOp (realUnit G)) 0 x
  have key (i j : Fin 2) (m : Multiplier) (T : (planeModule (realUnit.{u} G)).adjointable)
      (hT : ∀ f t, val (realUnit G) (T.val f) t = m.toFun t • val (realUnit G) f t)
      (h₁ : bottCoord (realUnit G) i (partRe G ((bottSource.{u} G).operator.val e)) =
        T.val (bottCoord (realUnit G) j (partRe G e)))
      (h₂ : bottCoord (realUnit G) i (partIm G ((bottSource.{u} G).operator.val e)) =
        T.val (bottCoord (realUnit G) j (partIm G e))) (t : ℝ × ℝ) :
      planeKappa (realUnit G) (coordW G i ((bottSource.{u} G).operator.val e)) t =
        m.toFun t • planeKappa (realUnit G) (coordW G j e) t := by
    rw [planeKappa_coordW, planeKappa_coordW, h₁, h₂, hT, hT, smul_add, smul_comm]
  refine ⟨key 0 1 bottFunction (wOp (realUnit G)) (fun _ _ => rfl) (h (partRe G e)).1
    (h (partIm G e)).1, key 1 0 bottFunction.conjugate (wBarOp (realUnit G)) (fun _ _ => rfl)
    (h (partRe G e)).2 (h (partIm G e)).2⟩

omit [IsTopologicalGroup G] in
theorem coordW_surjective (a₀ a₁ : CxPlane.{u} G) :
    ∃ e : (bottSource.{u} G).E.hilbert.V, coordW G 0 e = a₀ ∧ coordW G 1 e = a₁ := by
  let q (f₀ f₁ : sub (realUnit.{u} G)) : (bottHilbert (realUnit.{u} G)).V :=
    tm (realUnit G) (planeBasis 0) f₀ + tm (realUnit G) (planeBasis 1) f₁
  have h (f₀ f₁ : sub (realUnit.{u} G)) :
      bottCoord (realUnit G) 0 (q f₀ f₁) = f₀ ∧ bottCoord (realUnit G) 1 (q f₀ f₁) = f₁ := by
    have htm (i j : Fin 2) (f : sub (realUnit.{u} G)) :
        bottCoord (realUnit G) i (tm (realUnit G) (planeBasis j) f) = (planeBasis j) i • f :=
      bottCoord_tm (realUnit G) i (planeBasis j) f
    constructor
    · change bottCoord (realUnit G) 0 (tm (realUnit G) (planeBasis 0) f₀ +
        tm (realUnit G) (planeBasis 1) f₁) = f₀
      rw [map_add, htm, htm]
      simp [planeBasis]
    · change bottCoord (realUnit G) 1 (tm (realUnit G) (planeBasis 0) f₀ +
        tm (realUnit G) (planeBasis 1) f₁) = f₁
      rw [map_add, htm, htm]
      simp [planeBasis]
  let e : (bottSource.{u} G).E.hilbert.V :=
    hmk (q (reValue (realUnit G) a₀) (reValue (realUnit G) a₁))
      (q (imValue (realUnit G) a₀) (imValue (realUnit G) a₁))
  refine ⟨e, ?_, ?_⟩
  · refine (coordW_mk G 0 e _ _ (h _ _).1 (h _ _).1).trans ?_
    exact (form (planeObj (realUnit G))).ext ((form (planeObj (realUnit G))).re_mk _ _)
      ((form (planeObj (realUnit G))).im_mk _ _)
  · refine (coordW_mk G 1 e _ _ (h _ _).2 (h _ _).2).trans ?_
    exact (form (planeObj (realUnit G))).ext ((form (planeObj (realUnit G))).re_mk _ _)
      ((form (planeObj (realUnit G))).im_mk _ _)

def pushWitness :
    KasparovCycle.PushWitness (bottSource.{u} G).toKasparovCycle (kappaMap G Φ).toHom
      (fredholmCycle G Φ).toKasparovCycle where
  T := pushT G Φ
  inner e e' c c' := by
    change (unitModule.{u} G).module.hilbert.inner _ _ +
        (unitModule.{u} G).module.hilbert.inner _ _ = _
    rw [pushT_apply, pushT_apply]
    change star (kappaHom G Φ (coordW G 0 e) * c) * (kappaHom G Φ (coordW G 0 e') * c') +
        star (kappaHom G Φ (coordW G 1 e) * c) * (kappaHom G Φ (coordW G 1 e') * c') =
      star c * (kappaHom G Φ ((bottSource.{u} G).E.hilbert.inner e e') * c')
    rw [source_inner, map_add, map_mul, map_mul, map_star, map_star]
    simp only [star_mul, add_mul, mul_add, mul_assoc]
  right e c c' := by
    have hr (x : PlaneB.{u} G) :
        (unitModule.{u} G).module.hilbert.right c' x = x * (show PlaneB.{u} G from c') := by
      change (ContinuousLinearMap.mul ℂ (PlaneB.{u} G) x) c' = _
      exact ContinuousLinearMap.mul_apply' _ _ _ _
    rw [pushT_apply, pushT_apply]
    refine SumSpace.ext ?_ ?_
    · change _ = (unitModule.{u} G).module.hilbert.right c' (kappaHom G Φ (coordW G 0 e) * c)
      rw [hr]
      exact (mul_assoc (kappaHom G Φ (coordW G 0 e)) c (show PlaneB.{u} G from c')).symm
    · change _ = (unitModule.{u} G).module.hilbert.right c' (kappaHom G Φ (coordW G 1 e) * c)
      rw [hr]
      exact (mul_assoc (kappaHom G Φ (coordW G 1 e)) c (show PlaneB.{u} G from c')).symm
  dense := by
    have : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) := plane2Fact G
    let M := (unitModule.{u} G).module.hilbert
    let S : Submodule ℂ (sumModule M M).V := Submodule.span ℂ
      (Set.range fun p : (bottSource.{u} G).E.hilbert.V × PlaneB.{u} G => pushT G Φ p.1 p.2)
    have hmem (b₀ b₁ c : PlaneB.{u} G) : sumMk M M (b₀ * c) (b₁ * c) ∈ S := by
      obtain ⟨a₀, h₀⟩ := (kappaMap_bijective G Φ).2 b₀
      obtain ⟨a₁, h₁⟩ := (kappaMap_bijective G Φ).2 b₁
      obtain ⟨e, he₀, he₁⟩ := coordW_surjective G a₀ a₁
      refine Submodule.subset_span ⟨(e, c), ?_⟩
      change pushT G Φ e c = _
      rw [pushT_apply, he₀, he₁, ← h₀, ← h₁]
      rfl
    have hcl (L : PlaneB.{u} G →L[ℂ] (sumModule M M).V)
        (hL : ∀ b c : PlaneB.{u} G, L (b * c) ∈ S) (b : PlaneB.{u} G) :
        L b ∈ S.topologicalClosure := by
      have hb : b ∈ closure (Submodule.span ℂ
          (Set.range fun p : PlaneB.{u} G × PlaneB.{u} G => p.1 * star p.2) :
            Set (PlaneB.{u} G)) :=
        RealCStar.mem_closure_span_mul_star_rclike (plane2.{u} G).admissible.2.1 b
      have hle : Submodule.span ℂ (Set.range fun p : PlaneB.{u} G × PlaneB.{u} G =>
          p.1 * star p.2) ≤ S.comap L.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact hL x (star y)
      exact closure_minimal (show _ ⊆ L ⁻¹' (S.topologicalClosure : Set (sumModule M M).V) from
        fun x hx => S.le_topologicalClosure (hle hx))
        (S.isClosed_topologicalClosure.preimage L.continuous) hb
    have h₀ (b : PlaneB.{u} G) : sumMk M M b 0 ∈ S.topologicalClosure := by
      refine hcl (sumInl M M) (fun x y => ?_) b
      have h := hmem x 0 y
      rw [zero_mul] at h
      exact h
    have h₁ (b : PlaneB.{u} G) : sumMk M M 0 b ∈ S.topologicalClosure := by
      refine hcl (sumInr M M) (fun x y => ?_) b
      have h := hmem 0 x y
      rw [zero_mul] at h
      exact h
    change Dense (S : Set (sumModule M M).V)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro z _
    have hz : z = sumMk M M z.1 0 + sumMk M M 0 z.2 :=
      SumSpace.ext (add_zero _).symm (zero_add _).symm
    rw [hz]
    exact add_mem (h₀ _) (h₁ _)
  rep a e c := by
    have h : (bottSource.{u} G).representation a e = (downValue G a : ℂ) • e :=
      source_representation G a e
    change _ = pushT G Φ ((bottSource.{u} G).representation a e) c
    rw [h, map_smul, smul_apply, pushT_apply]
    refine SumSpace.ext ?_ ?_
    · rfl
    · rfl
  grading e c := by
    change _ = pushT G Φ ((bottSource.{u} G).grading.val e) c
    rw [pushT_apply, pushT_apply, coordW_grading_zero, coordW_grading_one]
    have h (x y : PlaneB.{u} G) : (fredholmCycle.{u} G Φ).grading.val
        (sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert x y) =
          sumMk (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert x (-y) := by
      refine SumSpace.ext ?_ ?_
      · rfl
      · rfl
    refine (h _ _).trans ?_
    rw [map_neg, neg_mul]
  act g e c := by
    have h (i : Fin 2) : kappaHom G Φ (coordW G i ((bottSource.{u} G).E.act g e)) =
        kappaHom G Φ (coordW G i e) := by
      rw [coordW_act]
      exact ((kappaMap G Φ).equivariant g _).trans (plane2_action G g _)
    change _ = pushT G Φ ((bottSource.{u} G).E.act g e) ((plane2.{u} G).alg.action g c)
    rw [pushT_apply, pushT_apply, h, h, plane2_action]
    refine SumSpace.ext ?_ ?_
    · exact plane2_action G g _
    · exact plane2_action G g _
  operator e c := by
    have h₀ : kappaHom G Φ (coordW G 0 ((bottSource.{u} G).operator.val e)) =
        symbolMul G (wSymbol Φ).conjugate (kappaHom G Φ (coordW G 1 e)) := by
      refine squareValue_ext G fun p => ?_
      change scalarValueHom G (planeKappa (realUnit G)
          (coordW G 0 ((bottSource.{u} G).operator.val e)) (Φ p)) =
        star (star (bottFunction.toFun (Φ p))) *
          scalarValueHom G (planeKappa (realUnit G) (coordW G 1 e) (Φ p))
      rw [(source_coord G e).1, map_smul, star_star, smul_eq_mul]
    have h₁ : kappaHom G Φ (coordW G 1 ((bottSource.{u} G).operator.val e)) =
        symbolMul G (wSymbol Φ) (kappaHom G Φ (coordW G 0 e)) := by
      refine squareValue_ext G fun p => ?_
      change scalarValueHom G (planeKappa (realUnit G)
          (coordW G 1 ((bottSource.{u} G).operator.val e)) (Φ p)) =
        star (bottFunction.toFun (Φ p)) *
          scalarValueHom G (planeKappa (realUnit G) (coordW G 0 e) (Φ p))
      rw [(source_coord G e).2, map_smul, smul_eq_mul]
    change _ = pushT G Φ ((bottSource.{u} G).operator.val e) c
    rw [pushT_apply, pushT_apply, h₀, h₁]
    change (scalarCycle (unitModule G) (symbolOp G (wSymbol Φ))
      (symbolFredholm G _ (wSymbol_unimodular Φ))).pairOperator.val _ = _
    rw [EvenCycle.pairOperator_apply]
    refine SumSpace.ext ?_ ?_
    · change (star (symbolOp G (wSymbol Φ))).val (kappaHom G Φ (coordW G 1 e) * c) = _
      rw [symbolOp_star]
      refine squareValue_ext G fun p => ?_
      change star (star (bottFunction.toFun (Φ p))) *
          (squareValue G (kappaHom G Φ (coordW G 1 e)) p * squareValue G c p) =
        star (star (bottFunction.toFun (Φ p))) *
          squareValue G (kappaHom G Φ (coordW G 1 e)) p * squareValue G c p
      rw [mul_assoc]
    · change symbolMul G (wSymbol Φ) (kappaHom G Φ (coordW G 0 e) * c) =
        symbolMul G (wSymbol Φ) (kappaHom G Φ (coordW G 0 e)) * c
      refine squareValue_ext G fun p => ?_
      change star (bottFunction.toFun (Φ p)) *
          (squareValue G (kappaHom G Φ (coordW G 0 e)) p * squareValue G c p) =
        star (bottFunction.toFun (Φ p)) *
          squareValue G (kappaHom G Φ (coordW G 0 e)) p * squareValue G c p
      rw [mul_assoc]

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem unit_bottSource :
    ofHom (unitComplexHom.{u} G) ≫ cls (complexBott G) = cls (bottSource G) := by
  have h : Essential (complexBott.{u} G) := by
    have hr : Set.range (fun p : (Complexify.obj (realUnit.{u} G)).alg.carrier ×
        (complexBott.{u} G).E.hilbert.V => (complexBott.{u} G).representation p.1 p.2) =
          Set.univ := by
      refine Set.eq_univ_of_forall fun e =>
        ⟨(unitComplexValue G (upValue G 1), e), ?_⟩
      change (bottSource.{u} G).representation (upValue G 1) e = e
      rw [source_representation]
      exact one_smul ℂ e
    unfold Essential
    rw [hr, Submodule.span_univ]
    exact dense_univ
  exact ofHom_comp_cls_pullback (unitComplexHom G) (complexBott G) (complexBott_selfAdjoint G) h

theorem fredholm_class :
    (ofHom (unitComplexHom.{u} G) ≫ cls (complexBott G)) ≫ ofHom (kappaMap G Φ) =
      cls (fredholmCycle G Φ) := by
  have : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) := plane2Fact G
  have : SeparableSpace (PlaneB.{u} G) := (plane2.{u} G).admissible.2.2
  have h := Factorization.pushWitnessProduct (bottSource.{u} G).toKasparovCycle
    (kappaMap G Φ).toHom (kappaMap G Φ).norm_le (kappaMap G Φ).equivariant
    (RealCStar.mem_closure_span_mul_star_rclike (plane2.{u} G).admissible.2.1)
    (fredholmCycle G Φ).toKasparovCycle
    (complexBott_selfAdjoint G)
    (EvenCycle.pairOperator_star _) (pushWitness G Φ)
  rw [unit_bottSource, ofHom_eq_cls_selfHomCycle]
  exact comp_eq_of_isKasparovProduct (bottSource G) (selfHomCycle (kappaMap G Φ))
    (fredholmCycle G Φ) h

end Bost.KK.Bott11
