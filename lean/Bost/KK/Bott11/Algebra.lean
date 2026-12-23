module

public import Bost.KK.Realify.Cycle
public import Bost.KK.Complexify.ClassMap
public import Bost.KK.SuspensionCycle
public import Bost.KK.SuspensionAlgebra
public import Bost.MeyerNest.Cone

@[expose] public noncomputable section

open scoped ZeroAtInfty
open TopologicalSpace Filter Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] (X : Obj.{u} ℝ G)

local instance complexCStar : Fact (IsCStar ℝ (Realify.obj (Complexify.obj X)).alg.carrier) :=
  ⟨(Realify.obj (Complexify.obj X)).admissible.2.1⟩

abbrev Cx := (Realify.obj (Complexify.obj X)).alg.carrier

abbrev Amb := C₀(ℝ × ℝ, Cx X)

def conjugation : Cx X →⋆ₙₐ[ℝ] Cx X where
  toFun := (form X).conj
  map_smul' r x := by
    change (form X).conj (r • x) = r • (form X).conj x
    rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r ((form X).conj x), (form X).conj_smul,
      Complex.coe_algebraMap, Complex.conj_ofReal]
  map_zero' := map_zero (form X).conjHom
  map_add' := (form X).conj_add
  map_mul' := (form X).conj_mul
  map_star' := (form X).conj_star

theorem continuous_conjugation : Continuous (conjugation X) := (form X).continuous_conj

theorem conjugation_action (g : G) (b : Cx X) :
    conjugation X ((Realify.obj (Complexify.obj X)).alg.action g b) =
      (Realify.obj (Complexify.obj X)).alg.action g (conjugation X b) := by
  change (form X).conj ((Complexify.obj X).alg.action g b) =
    (Complexify.obj X).alg.action g ((form X).conj b)
  have h := (compat X).apply_mk g ((form X).re b) ((form X).im b)
  have h' := (compat X).apply_mk g ((form X).re b) (-(form X).im b)
  change (Complexify.obj X).alg.action g ((form X).ι ((form X).re b) + Complex.I • (form X).ι ((form X).im b)) =
    (form X).ι (X.alg.action g ((form X).re b)) + Complex.I • (form X).ι (X.alg.action g ((form X).im b)) at h
  change (Complexify.obj X).alg.action g ((form X).ι ((form X).re b) + Complex.I • (form X).ι (-(form X).im b)) =
    (form X).ι (X.alg.action g ((form X).re b)) + Complex.I • (form X).ι (X.alg.action g (-(form X).im b)) at h'
  rw [(form X).decompose] at h
  rw [show (form X).conj b = (form X).ι ((form X).re b) + Complex.I • (form X).ι (-(form X).im b) from rfl,
    h', h, RealForm.conj, (form X).re_mk, (form X).im_mk]
  simp only [map_neg]

def sub : NonUnitalStarSubalgebra ℝ (Amb X) where
  carrier := {f | ∀ x y : ℝ, f (x, -y) = conjugation X (f (x, y))}
  add_mem' {a b} ha hb x y := by
    change a (x, -y) + b (x, -y) = conjugation X (a (x, y) + b (x, y))
    rw [ha x y, hb x y, map_add]
  zero_mem' x y := (map_zero (conjugation X)).symm
  mul_mem' {a b} ha hb x y := by
    change a (x, -y) * b (x, -y) = conjugation X (a (x, y) * b (x, y))
    rw [ha x y, hb x y, map_mul]
  smul_mem' r a ha x y := by
    change r • a (x, -y) = conjugation X (r • a (x, y))
    rw [ha x y, map_smul]
  star_mem' {a} ha x y := by
    change star (a (x, -y)) = conjugation X (star (a (x, y)))
    rw [ha x y, map_star]

theorem isClosed_sub : IsClosed (sub X : Set (Amb X)) := by
  have he (p : ℝ × ℝ) : Continuous fun f : Amb X => f p :=
    (continuous_eval_const (F := BoundedContinuousFunction (ℝ × ℝ) (Cx X)) p).comp
      (ZeroAtInftyContinuousMap.isometry_toBCF (α := ℝ × ℝ) (β := Cx X)).continuous
  have h : (sub X : Set (Amb X)) =
      ⋂ x : ℝ, ⋂ y : ℝ, {f : Amb X | f (x, -y) = conjugation X (f (x, y))} := by
    ext f
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (he (x, -y)) ((continuous_conjugation X).comp (he (x, y)))

instance : CompleteSpace (sub X) := (isClosed_sub X).completeSpace_coe

instance : CStarRing (sub X) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x : Amb X)

def valueMap (g : G) (f : Amb X) : Amb X where
  toFun t := (Realify.obj (Complexify.obj X)).alg.action g (f t)
  continuous_toFun := ((Realify.obj (Complexify.obj X)).alg.action.continuous g).comp f.continuous
  zero_at_infty' := by
    have h := ((Realify.obj (Complexify.obj X)).alg.action.continuous g).tendsto 0
    rw [map_zero] at h
    exact h.comp f.zero_at_infty'

theorem norm_valueMap_le (g : G) (f : Amb X) : ‖valueMap X g f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun t =>
    ((Realify.obj (Complexify.obj X)).alg.action.norm_apply g (f t)).trans_le
      (f.toBCF.norm_coe_le_norm t)

theorem valueMap_one (f : Amb X) : valueMap X 1 f = f :=
  ZeroAtInftyContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_one (Realify.obj (Complexify.obj X)).alg.action.toMonoidHom) (f t)

theorem valueMap_mul (g h : G) (f : Amb X) : valueMap X (g * h) f = valueMap X g (valueMap X h f) :=
  ZeroAtInftyContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_mul (Realify.obj (Complexify.obj X)).alg.action.toMonoidHom g h) (f t)

theorem valueMap_inv (g : G) (f : Amb X) : valueMap X g⁻¹ (valueMap X g f) = f := by
  rw [← valueMap_mul, inv_mul_cancel, valueMap_one]

theorem valueMap_inv' (g : G) (f : Amb X) : valueMap X g (valueMap X g⁻¹ f) = f := by
  rw [← valueMap_mul, mul_inv_cancel, valueMap_one]

def ambEquiv (g : G) : Amb X ≃+* Amb X where
  toFun := valueMap X g
  invFun := valueMap X g⁻¹
  left_inv := valueMap_inv X g
  right_inv := valueMap_inv' X g
  map_mul' f f' := ZeroAtInftyContinuousMap.ext fun t =>
    map_mul ((Realify.obj (Complexify.obj X)).alg.action g) (f t) (f' t)
  map_add' f f' := ZeroAtInftyContinuousMap.ext fun t =>
    map_add ((Realify.obj (Complexify.obj X)).alg.action g) (f t) (f' t)

def ambAction : IsometricAction ℝ G (Amb X) where
  toMonoidHom :=
    { toFun := ambEquiv X
      map_one' := RingEquiv.ext fun f => valueMap_one X f
      map_mul' g h := RingEquiv.ext fun f => valueMap_mul X g h f }
  norm_toMonoidHom g f := by
    apply le_antisymm (norm_valueMap_le X g f)
    have h := norm_valueMap_le X g⁻¹ (valueMap X g f)
    rwa [valueMap_inv] at h
  smul_toMonoidHom g r f := ZeroAtInftyContinuousMap.ext fun t =>
    (Realify.obj (Complexify.obj X)).alg.action.smul_toMonoidHom g r (f t)

theorem ambAction_apply (g : G) (f : Amb X) (t : ℝ × ℝ) :
    ambAction X g f t = (Realify.obj (Complexify.obj X)).alg.action g (f t) := rfl

theorem ambAction_mem (g : G) (f : sub X) : ambAction X g f.1 ∈ sub X := fun x y => by
  rw [ambAction_apply, ambAction_apply, f.2 x y, conjugation_action]

def subEquiv (g : G) : sub X ≃+* sub X where
  toFun f := ⟨ambAction X g f.1, ambAction_mem X g f⟩
  invFun f := ⟨ambAction X g⁻¹ f.1, ambAction_mem X g⁻¹ f⟩
  left_inv f := Subtype.ext (valueMap_inv X g f.1)
  right_inv f := Subtype.ext (valueMap_inv' X g f.1)
  map_mul' f f' := Subtype.ext (map_mul (ambEquiv X g) f.1 f'.1)
  map_add' f f' := Subtype.ext (map_add (ambEquiv X g) f.1 f'.1)

def subAction : IsometricAction ℝ G (sub X) where
  toMonoidHom :=
    { toFun := subEquiv X
      map_one' := RingEquiv.ext fun f => Subtype.ext (valueMap_one X f.1)
      map_mul' g h := RingEquiv.ext fun f => Subtype.ext (valueMap_mul X g h f.1) }
  norm_toMonoidHom g f := (ambAction X).norm_toMonoidHom g f.1
  smul_toMonoidHom g r f := Subtype.ext ((ambAction X).smul_toMonoidHom g r f.1)

theorem subAction_val (g : G) (f : sub X) : (subAction X g f).1 = ambAction X g f.1 := rfl

instance : (subAction X).PreservesStar :=
  ⟨fun g f => Subtype.ext <| ZeroAtInftyContinuousMap.ext fun t =>
    (Realify.obj (Complexify.obj X)).admissible.1.map_star g (f.1 t)⟩

theorem stronglyContinuous_subAction : (subAction X).StronglyContinuous := by
  have := (Realify.obj (Complexify.obj X)).continuous
  have h : (ambAction X).StronglyContinuous :=
    Suspension.stronglyContinuous_of_pointwise (α := (Realify.obj (Complexify.obj X)).alg.action)
      (ambAction X) (ambAction_apply X)
  exact ⟨fun f => (h.continuous_orbit f.1).subtype_mk _⟩

theorem isCStar_sub : IsCStar ℝ (sub X) := by
  refine MeyerNest.Cone.isCStar_iff.2 fun a => ?_
  have hC : IsCStar ℝ (Amb X) :=
    Suspension.isCStar_c0 (Realify.obj (Complexify.obj X)).admissible.2.1
  obtain ⟨d, h₁, h₂⟩ := MeyerNest.Cone.isCStar_iff.1 hC a.1
  have hc (x y : ℝ) : (star a.1 * a.1) (x, -y) = conjugation X ((star a.1 * a.1) (x, y)) :=
    (star a * a).2 x y
  have hd : d ∈ sub X := fun x y => by
    have e₁ := congrArg (fun f : Amb X => f (x, -y)) h₁
    have e₂ := congrArg (fun f : Amb X => conjugation X (f (x, y))) h₂
    change (star a.1 * a.1) (x, -y) + d (x, -y) + (star a.1 * a.1) (x, -y) * d (x, -y) = 0 at e₁
    change conjugation X (d (x, y) + (star a.1 * a.1) (x, y) + d (x, y) * (star a.1 * a.1) (x, y)) =
      conjugation X 0 at e₂
    rw [map_add, map_add, map_mul, map_zero, ← hc] at e₂
    exact MeyerNest.Cone.quasi_unique e₁ e₂
  exact ⟨⟨d, hd⟩, Subtype.ext h₁, Subtype.ext h₂⟩

instance : SeparableSpace (sub X) := by
  have : SeparableSpace (Cx X) := (Realify.obj (Complexify.obj X)).admissible.2.2
  have : SecondCountableTopology (Cx X) := UniformSpace.secondCountable_of_separable _
  infer_instance

def planeObj : Obj.{u} ℝ G where
  alg := { carrier := sub X, action := subAction X }
  admissible := ⟨inferInstanceAs (subAction X).PreservesStar, isCStar_sub X,
    inferInstanceAs (SeparableSpace (sub X))⟩
  continuous := stronglyContinuous_subAction X

variable {X} {X' : Obj.{u} ℝ G} [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] (f : EquivHom X X')

def complexValueHom : Cx X →⋆ₙₐ[ℝ] Cx X' := (Realify.hom (complexHom f)).toHom

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem complexValueHom_conjugation (b : Cx X) :
    complexValueHom f (conjugation X b) = conjugation X' (complexValueHom f b) := by
  have h (x y : X.alg.carrier) :
      (complexHom f).toHom ((form X).ι x + Complex.I • (form X).ι y) =
        (form X').ι (f.toHom x) + Complex.I • (form X').ι (f.toHom y) := by
    rw [map_add, map_smul, complexHom_ι, complexHom_ι]
  change (complexHom f).toHom ((form X).conj b) = (form X').conj ((complexHom f).toHom b)
  have hb := h ((form X).re b) ((form X).im b)
  rw [(form X).decompose] at hb
  rw [show (form X).conj b = (form X).ι ((form X).re b) + Complex.I • (form X).ι (-(form X).im b) from rfl,
    h, hb, RealForm.conj, (form X').re_mk, (form X').im_mk]
  simp only [map_neg]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem norm_complexValueHom_le (b : Cx X) : ‖complexValueHom f b‖ ≤ ‖b‖ :=
  (complexHom f).norm_le b

def valueHom : Amb X →⋆ₙₐ[ℝ] Amb X' where
  toFun a :=
    { toFun := fun t => complexValueHom f (a t)
      continuous_toFun := (AddMonoidHomClass.continuous_of_bound (complexValueHom f) 1
        fun b => by simpa using norm_complexValueHom_le f b).comp a.continuous
      zero_at_infty' := by
        have h := (AddMonoidHomClass.continuous_of_bound (complexValueHom f) 1
          fun b => by simpa using norm_complexValueHom_le f b).tendsto 0
        rw [map_zero] at h
        exact h.comp a.zero_at_infty' }
  map_smul' r a := ZeroAtInftyContinuousMap.ext fun t => map_smul (complexValueHom f) r (a t)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero (complexValueHom f)
  map_add' a b := ZeroAtInftyContinuousMap.ext fun t => map_add (complexValueHom f) (a t) (b t)
  map_mul' a b := ZeroAtInftyContinuousMap.ext fun t => map_mul (complexValueHom f) (a t) (b t)
  map_star' a := ZeroAtInftyContinuousMap.ext fun t => map_star (complexValueHom f) (a t)

def planeHom : EquivHom (planeObj X) (planeObj X') where
  toHom :=
    { toFun := fun a => ⟨valueHom f a.1, fun x y => by
        change complexValueHom f (a.1 (x, -y)) = conjugation X' (complexValueHom f (a.1 (x, y)))
        rw [a.2 x y, complexValueHom_conjugation]⟩
      map_smul' := fun r a => Subtype.ext (map_smul (valueHom f) r a.1)
      map_zero' := Subtype.ext (map_zero (valueHom f))
      map_add' := fun a b => Subtype.ext (map_add (valueHom f) a.1 b.1)
      map_mul' := fun a b => Subtype.ext (map_mul (valueHom f) a.1 b.1)
      map_star' := fun a => Subtype.ext (map_star (valueHom f) a.1) }
  equivariant g a := Subtype.ext <| ZeroAtInftyContinuousMap.ext fun t =>
    (Realify.hom (complexHom f)).equivariant g (a.1 t)

end Bost.KK.Bott11
