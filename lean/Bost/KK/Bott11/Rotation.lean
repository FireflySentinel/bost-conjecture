module

public import Bost.KK.Bott11.PlaneTensor
public import Bost.KK.Bott11.TensorSymmetry
public import Bost.KK.BottProductSections
public import Bost.KK.BottCube
public import Bost.KK.HomomorphismHomotopy

@[expose] public noncomputable section

open CategoryTheory Filter Topology Set Complex
open scoped ZeroAtInfty TensorProduct ComplexConjugate unitInterval

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence ScalarIndex MeyerNest RealTensor BottCube

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

abbrev Planes := (ℝ × ℝ) × (ℝ × ℝ)

def reflectPlanes : Planes ≃ₜ Planes := reflectPlane.prodCongr reflectPlane

theorem kappa_conj (w : (Complexify.obj unitPlane.{u}).alg.carrier) (t : ℝ × ℝ) :
    kappa ((form unitPlane).conj w) (reflectPlane t) = conj (kappa w t) := by
  have h (d : (unitPlane.{u}).alg.carrier) : valHom d (reflectPlane t) = conj (valHom d t) :=
    valHom_reflect d t.1 t.2
  have hw : kappa w = valHom ((form unitPlane).re w) + Complex.I • valHom ((form unitPlane).im w) := rfl
  have hc : kappa ((form unitPlane).conj w) =
      valHom ((form unitPlane).re w) + Complex.I • valHom (-(form unitPlane).im w) := by
    change valHom ((form unitPlane).re ((form unitPlane).conj w)) +
      Complex.I • valHom ((form unitPlane).im ((form unitPlane).conj w)) = _
    rw [(form unitPlane).re_conj, (form unitPlane).im_conj]
  rw [hw, hc, map_neg]
  change valHom ((form unitPlane).re w) (reflectPlane t) +
      Complex.I * -valHom ((form unitPlane).im w) (reflectPlane t) =
    conj (valHom ((form unitPlane).re w) t + Complex.I * valHom ((form unitPlane).im w) t)
  rw [h, h, map_add, map_mul, conj_I]
  ring

theorem isometry_kappa : Isometry (kappa.{u}) :=
  AddMonoidHomClass.isometry_of_norm kappa fun w =>
    StarAlgEquiv.norm_map (kappaEquiv.{u}) w

def kappaSection (F : (planeObj unitPlane.{u}).alg.carrier) : C₀(ℝ × ℝ, C₀(ℝ × ℝ, ℂ)) :=
  ⟨⟨fun s => kappa (val unitPlane F s), isometry_kappa.continuous.comp F.1.continuous⟩, by
    have h := (isometry_kappa.{u}.continuous.tendsto 0).comp F.1.zero_at_infty'
    rwa [map_zero] at h⟩

def jointValue (F : (planeObj unitPlane.{u}).alg.carrier) : C₀(Planes, ℂ) :=
  uncurryC0 (kappaSection F)

theorem jointValue_apply (F : (planeObj unitPlane.{u}).alg.carrier) (s t : ℝ × ℝ) :
    jointValue F (s, t) = kappa (val unitPlane F s) t := rfl

theorem jointValue_reflect (F : (planeObj unitPlane.{u}).alg.carrier) (z : Planes) :
    jointValue F (reflectPlanes z) = conj (jointValue F z) := by
  obtain ⟨⟨x, y⟩, t⟩ := z
  change kappa (val unitPlane F (x, -y)) (reflectPlane t) = conj (kappa (val unitPlane F (x, y)) t)
  exact (congrArg (fun w => kappa w (reflectPlane t)) (val_reflect unitPlane F x y)).trans
    (kappa_conj _ t)

theorem jointValue_sub (F F' : (planeObj unitPlane.{u}).alg.carrier) :
    jointValue (F - F') = jointValue F - jointValue F' :=
  ZeroAtInftyContinuousMap.ext fun z =>
    congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f z.2)
      (map_sub kappa (val unitPlane F z.1) (val unitPlane F' z.1))

theorem norm_jointValue (F : (planeObj unitPlane.{u}).alg.carrier) : ‖jointValue F‖ = ‖F‖ := by
  refine (norm_curryC0 (jointValue F)).symm.trans ?_
  have h (s : ℝ × ℝ) : ‖kappa (val unitPlane F s)‖ = ‖val unitPlane F s‖ :=
    StarAlgEquiv.norm_map (kappaEquiv.{u}) _
  refine le_antisymm ?_ ?_
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).2 fun s =>
      (h s).trans_le (norm_val_le unitPlane F s)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun s => ?_
    exact (h s).symm.trans_le ((curryC0 (jointValue F)).toBCF.norm_coe_le_norm s)

theorem jointValue_injective : Function.Injective (jointValue.{u}) := by
  intro F F' h
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_jointValue, jointValue_sub, h, sub_self, norm_zero]

theorem exists_jointValue (G : C₀(Planes, ℂ)) (hG : ∀ z, G (reflectPlanes z) = conj (G z)) :
    ∃ F : (planeObj unitPlane.{u}).alg.carrier, jointValue F = G := by
  have hc : Continuous (kappaEquiv.{u}).symm :=
    (AddMonoidHomClass.isometry_of_norm (kappaEquiv.{u}).symm
      (StarAlgEquiv.norm_map (kappaEquiv.{u}).symm)).continuous
  have hk (f : C₀(ℝ × ℝ, ℂ)) : kappa ((kappaEquiv.{u}).symm f) = f :=
    (kappaEquiv.{u}).apply_symm_apply f
  let w : C₀(ℝ × ℝ, Cy unitPlane.{u}) :=
    ⟨⟨fun s => (kappaEquiv.{u}).symm (curryC0 G s), hc.comp (curryC0 G).continuous⟩, by
      have h := (hc.tendsto 0).comp (curryC0 G).zero_at_infty'
      rwa [map_zero] at h⟩
  have hw : w ∈ sub unitPlane.{u} := fun x y => by
    change (kappaEquiv.{u}).symm (curryC0 G (x, -y)) =
      (form unitPlane).conj ((kappaEquiv.{u}).symm (curryC0 G (x, y)))
    refine kappa_injective (ZeroAtInftyContinuousMap.ext fun t => ?_)
    have h := kappa_conj ((kappaEquiv.{u}).symm (curryC0 G (x, y))) (reflectPlane t)
    have hr : reflectPlane (reflectPlane t) = t := Prod.ext rfl (neg_neg t.2)
    rw [hr, hk] at h
    rw [hk, h]
    change G ((x, -y), t) = conj (G ((x, y), reflectPlane t))
    rw [← hG]
    exact congrArg (fun p : ℝ × ℝ => G ((x, -y), p)) hr.symm
  refine ⟨⟨w, hw⟩, ZeroAtInftyContinuousMap.ext fun z => ?_⟩
  exact congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f z.2) (hk (curryC0 G z.1))

def rotate (θ : ℝ) (z : Planes) : Planes :=
  (Real.cos θ • z.1 - Real.sin θ • z.2, Real.sin θ • z.1 + Real.cos θ • z.2)

theorem rotate_rotate_neg (θ : ℝ) (z : Planes) : rotate (-θ) (rotate θ z) = z := by
  have h := Real.sin_sq_add_cos_sq θ
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  simp only [rotate, Real.cos_neg, Real.sin_neg, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk,
    smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · linear_combination a * h
  · linear_combination b * h
  · linear_combination c * h
  · linear_combination d * h

theorem rotate_reflect (θ : ℝ) (z : Planes) :
    rotate θ (reflectPlanes z) = reflectPlanes (rotate θ z) := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · change Real.cos θ * -z.1.2 - Real.sin θ * -z.2.2 = -(Real.cos θ * z.1.2 - Real.sin θ * z.2.2)
    ring
  · change Real.sin θ * -z.1.2 + Real.cos θ * -z.2.2 = -(Real.sin θ * z.1.2 + Real.cos θ * z.2.2)
    ring

def angle (t : I) : ℝ := Real.pi / 2 * t

theorem continuous_angle : Continuous angle := continuous_const.mul continuous_subtype_val

theorem continuous_rotate {Y : Type*} [TopologicalSpace Y] (θ : Y → ℝ) (hθ : Continuous θ) :
    Continuous fun p : Y × Planes => rotate (θ p.1) p.2 := by
  have h := hθ.comp (continuous_fst : Continuous (Prod.fst : Y × Planes → Y))
  have h₁ : Continuous fun p : Y × Planes => p.2.1 := continuous_fst.comp continuous_snd
  have h₂ : Continuous fun p : Y × Planes => p.2.2 := continuous_snd.comp continuous_snd
  exact (((Real.continuous_cos.comp h).smul h₁).sub ((Real.continuous_sin.comp h).smul h₂)).prodMk
    (((Real.continuous_sin.comp h).smul h₁).add ((Real.continuous_cos.comp h).smul h₂))

def rotationHomeo : I × Planes ≃ₜ I × Planes where
  toFun p := (p.1, rotate (angle p.1) p.2)
  invFun p := (p.1, rotate (-angle p.1) p.2)
  left_inv p := Prod.ext rfl (rotate_rotate_neg _ _)
  right_inv p := Prod.ext rfl (by
    have h := rotate_rotate_neg (-angle p.1) p.2
    rwa [neg_neg] at h)
  continuous_toFun := continuous_fst.prodMk (continuous_rotate angle continuous_angle)
  continuous_invFun := continuous_fst.prodMk
    (continuous_rotate (fun t => -angle t) continuous_angle.neg)

def rotationSection (G : C₀(Planes, ℂ)) : C₀(I × Planes, ℂ) :=
  G.comp ⟨⟨fun p => rotate (angle p.1) p.2, continuous_rotate angle continuous_angle⟩,
    (isProperMap_iff_tendsto_cocompact.1
      (isProperMap_snd_of_compactSpace.comp rotationHomeo.isProperMap)).2⟩

theorem exists_rotated (F : (planeObj unitPlane.{u}).alg.carrier) (t : I) :
    ∃ F' : (planeObj unitPlane.{u}).alg.carrier,
      jointValue F' = curryC0 (rotationSection (jointValue F)) t :=
  exists_jointValue _ fun z => by
    change jointValue F (rotate (angle t) (reflectPlanes z)) =
      conj (jointValue F (rotate (angle t) z))
    rw [rotate_reflect, jointValue_reflect]

def rotated (F : (planeObj unitPlane.{u}).alg.carrier) (t : I) :
    (planeObj unitPlane.{u}).alg.carrier := (exists_rotated F t).choose

theorem jointValue_rotated (F : (planeObj unitPlane.{u}).alg.carrier) (t : I) (z : Planes) :
    jointValue (rotated F t) z = jointValue F (rotate (angle t) z) :=
  congrArg (fun G : C₀(Planes, ℂ) => G z) (exists_rotated F t).choose_spec

theorem continuous_rotated (F : (planeObj unitPlane.{u}).alg.carrier) :
    Continuous (rotated F) := by
  have hi : Isometry (jointValue.{u}) := Isometry.of_dist_eq fun F F' => by
    rw [dist_eq_norm, dist_eq_norm, ← jointValue_sub, norm_jointValue]
  refine hi.isEmbedding.continuous_iff.2 ?_
  have h : jointValue ∘ rotated F = fun t => curryC0 (rotationSection (jointValue F)) t :=
    funext fun t => (exists_rotated F t).choose_spec
  rw [h]
  exact (curryC0 (rotationSection (jointValue F))).continuous

theorem jointValue_add (F F' : (planeObj unitPlane.{u}).alg.carrier) (z : Planes) :
    jointValue (F + F') z = jointValue F z + jointValue F' z :=
  congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f z.2)
    (map_add kappa (val unitPlane F z.1) (val unitPlane F' z.1))

theorem jointValue_mul (F F' : (planeObj unitPlane.{u}).alg.carrier) (z : Planes) :
    jointValue (F * F') z = jointValue F z * jointValue F' z :=
  congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f z.2)
    (map_mul kappa (val unitPlane F z.1) (val unitPlane F' z.1))

theorem jointValue_star (F : (planeObj unitPlane.{u}).alg.carrier) (z : Planes) :
    jointValue (star F) z = conj (jointValue F z) :=
  congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f z.2) (map_star kappa (val unitPlane F z.1))

theorem jointValue_smul (r : ℝ) (F : (planeObj unitPlane.{u}).alg.carrier) (z : Planes) :
    jointValue (r • F) z = r • jointValue F z := by
  have h (w : Cy unitPlane.{u}) : r • w = (r : ℂ) • w := (algebraMap_smul ℂ r w).symm
  change kappa (r • val unitPlane F z.1) z.2 = r • kappa (val unitPlane F z.1) z.2
  rw [h, map_smul, Complex.real_smul]
  rfl

theorem rotated_eq {F F' : (planeObj unitPlane.{u}).alg.carrier} {t : I}
    (h : ∀ z, jointValue F' z = jointValue F (rotate (angle t) z)) : rotated F t = F' :=
  jointValue_injective (ZeroAtInftyContinuousMap.ext fun z =>
    (jointValue_rotated F t z).trans (h z).symm)

def rotationHom : EquivHom (planeObj unitPlane.{u}) (planeObj unitPlane).path where
  toHom :=
    { toFun := fun F => ⟨rotated F, continuous_rotated F⟩
      map_smul' := fun r F => ContinuousMap.ext fun t => rotated_eq fun z => by
        change jointValue (r • rotated F t) z = _
        rw [jointValue_smul, jointValue_smul, jointValue_rotated]
      map_zero' := ContinuousMap.ext fun t => rotated_eq fun z => by
        have h (w : Planes) : jointValue (0 : (planeObj unitPlane.{u}).alg.carrier) w = 0 :=
          congrArg (fun f : C₀(ℝ × ℝ, ℂ) => f w.2) (map_zero kappa)
        change jointValue (0 : (planeObj unitPlane.{u}).alg.carrier) z = _
        rw [h, h]
      map_add' := fun F F' => ContinuousMap.ext fun t => rotated_eq fun z => by
        change jointValue (rotated F t + rotated F' t) z = _
        rw [jointValue_add, jointValue_add, jointValue_rotated, jointValue_rotated]
      map_mul' := fun F F' => ContinuousMap.ext fun t => rotated_eq fun z => by
        change jointValue (rotated F t * rotated F' t) z = _
        rw [jointValue_mul, jointValue_mul, jointValue_rotated, jointValue_rotated]
      map_star' := fun F => ContinuousMap.ext fun t => rotated_eq fun z => by
        change jointValue (star (rotated F t)) z = _
        rw [jointValue_star, jointValue_star, jointValue_rotated] }
  equivariant g F := by
    refine ContinuousMap.ext fun t => ?_
    change rotated ((planeObj unitPlane).alg.action g F) t =
      (planeObj unitPlane).alg.action g (rotated F t)
    rw [punit_action (planeObj unitPlane), punit_action (planeObj unitPlane)]

def negation : EquivHom unitPlane.{u} unitPlane where
  toHom :=
    { toFun := fun d => ⟨pull (Homeomorph.neg (ℝ × ℝ)) d.1, fun x y => by
        change val unitObj d (-x, - -y) = (form unitObj).conj (val unitObj d (-x, -y))
        exact val_reflect unitObj d (-x) (-y)⟩
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  equivariant g d := by
    rw [punit_action unitPlane, punit_action unitPlane]

theorem valHom_negation (d : (unitPlane.{u}).alg.carrier) (t : ℝ × ℝ) :
    valHom (negation.toHom d) t = valHom d (-t) := rfl

theorem negation_negation : negation.{u}.comp negation = EquivHom.id unitPlane :=
  EquivHom.ext fun d => val_ext unitObj fun t => congrArg (val unitObj d) (neg_neg t)

def rightHom (D : Obj.{u} ℝ PUnit.{1}) {G : Type v} [Group G] [TopologicalSpace G]
    {A A' : Obj.{u} ℝ G} (h : EquivHom A A') : EquivHom (object D A) (object D A') where
  toHom := map (NonUnitalStarAlgHom.id ℝ D.alg.carrier) h.toHom
  equivariant g x :=
    DFunLike.congr_fun (hom_ext (D := D.alg.carrier) (A := A.alg.carrier)
      (f := (map (NonUnitalStarAlgHom.id ℝ D.alg.carrier) h.toHom).comp (actionMap D A g))
      (g := (actionMap D A' g).comp (map (NonUnitalStarAlgHom.id ℝ D.alg.carrier) h.toHom))
      ((continuous_map _ _).comp (continuous_map _ _))
      ((continuous_map _ _).comp (continuous_map _ _)) fun d a => by
        rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.comp_apply, actionMap_tmul,
          map_tmul, map_tmul, actionMap_tmul, h.equivariant]) x

theorem rightHom_tmul (D : Obj.{u} ℝ PUnit.{1}) {G : Type v} [Group G] [TopologicalSpace G]
    {A A' : Obj.{u} ℝ G} (h : EquivHom A A') (d : D.alg.carrier) (a : A.alg.carrier) :
    (rightHom D h).toHom (tmul d a) = tmul d (h.toHom a) := map_tmul _ _ d a

theorem jointValue_planeStarHom_tmul (d e : (unitPlane.{u}).alg.carrier) (s t : ℝ × ℝ) :
    jointValue (planeStarHom unitPlane (tmul d e)) (s, t) = valHom d s * valHom e t := by
  have h : planeStarHom unitPlane (tmul d e) = planeTmul unitPlane d e := planeCLM_tmul _ d e
  rw [h, jointValue_apply, val_planeTmul, map_smul, kappa_form]
  rfl

theorem ofHom_commEquivHom :
    ofHom (commEquivHom unitPlane.{u} unitPlane) = ofHom (rightHom unitPlane negation) := by
  let Φ := planeTensorHom (G := PUnit.{1}) unitPlane.{u}
  let K : EquivHom (object unitPlane.{u} unitPlane) (object unitPlane unitPlane) :=
    (commEquivHom unitPlane unitPlane).comp (rightHom unitPlane negation)
  let H₁ := rotationHom.{u}.comp ((planeObj unitPlane).ev 1)
  have hH : ofHom H₁ = 𝟙 (planeObj unitPlane.{u}) := by
    rw [← ofHom_id]
    symm
    refine ofHom_eq_of_homotopic rotationHom (fun F => ?_) fun _ => rfl
    refine rotated_eq fun z => ?_
    have h0 : rotate (angle 0) z = z := by
      have ha : angle 0 = 0 := mul_zero _
      rw [ha]
      simp [rotate]
    rw [h0]
    rfl
  have h1 (z : Planes) : rotate (angle 1) z = (-z.2, z.1) := by
    have ha : angle 1 = Real.pi / 2 := mul_one _
    rw [ha]
    simp [rotate]
  have hc (f : (object unitPlane.{u} unitPlane).alg.carrier →⋆ₙₐ[ℝ]
      (planeObj unitPlane.{u}).alg.carrier) : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun x => by
      rw [one_mul]
      exact RealCStar.norm_map_le (𝕜 := ℝ) (planeObj unitPlane).admissible.2.1 f x
  have hK : Φ.comp H₁ = K.comp Φ := by
    refine EquivHom.ext fun x => DFunLike.congr_fun
      (hom_ext (D := (unitPlane.{u}).alg.carrier) (A := (unitPlane.{u}).alg.carrier)
        (f := (Φ.comp H₁).toHom) (g := (K.comp Φ).toHom) (hc _) (hc _) fun d e => ?_) x
    have hKt : K.toHom (tmul d e) = tmul e (negation.toHom d) := by
      change (rightHom unitPlane negation).toHom
        (commHom (unitPlane.{u}).alg.carrier (unitPlane.{u}).alg.carrier (tmul d e)) = _
      rw [commHom_tmul]
      exact rightHom_tmul _ _ _ _
    change rotated (planeStarHom unitPlane (tmul d e)) 1 =
      planeStarHom unitPlane (K.toHom (tmul d e))
    rw [hKt]
    refine rotated_eq fun ⟨s, t⟩ => ?_
    rw [h1, jointValue_planeStarHom_tmul, jointValue_planeStarHom_tmul, valHom_negation,
      mul_comm]
  have hKK : ofHom K = 𝟙 (object unitPlane.{u} unitPlane) := by
    have hΦ : ofHom Φ = (planeTensorIso (G := PUnit.{1}) unitPlane.{u}).hom := rfl
    have h := congrArg ofHom hK
    rw [ofHom_comp Φ H₁, ofHom_comp K Φ, hH, Category.comp_id, hΦ] at h
    exact (cancel_mono (planeTensorIso (G := PUnit.{1}) unitPlane.{u}).hom).1
      (h.symm.trans (Category.id_comp _).symm)
  have hn : (rightHom unitPlane.{u} negation).comp (rightHom unitPlane negation) =
      EquivHom.id (object unitPlane.{u} unitPlane) := by
    refine EquivHom.ext fun x => ?_
    change map (NonUnitalStarAlgHom.id ℝ (unitPlane.{u}).alg.carrier) negation.toHom
      (map (NonUnitalStarAlgHom.id ℝ (unitPlane.{u}).alg.carrier) negation.toHom x) = x
    refine DFunLike.congr_fun (hom_ext (D := (unitPlane.{u}).alg.carrier)
      (A := (unitPlane.{u}).alg.carrier)
      (f := (map (NonUnitalStarAlgHom.id ℝ (unitPlane.{u}).alg.carrier) negation.toHom).comp
        (map (NonUnitalStarAlgHom.id ℝ (unitPlane.{u}).alg.carrier) negation.toHom))
      (g := NonUnitalStarAlgHom.id ℝ _) ((continuous_map _ _).comp (continuous_map _ _))
      continuous_id fun d e => ?_) x
    have h2 : negation.toHom (negation.toHom e) = e :=
      congrArg (fun φ : EquivHom unitPlane.{u} unitPlane => φ.toHom e) negation_negation
    rw [NonUnitalStarAlgHom.comp_apply, map_tmul, map_tmul]
    exact congrArg (tmul d) h2
  have h := congrArg (fun f => f ≫ ofHom (rightHom unitPlane.{u} negation)) hKK
  rwa [ofHom_comp, Category.assoc, ← ofHom_comp, hn, ofHom_id, Category.comp_id,
    Category.id_comp] at h

end Bost.KK.Bott11
