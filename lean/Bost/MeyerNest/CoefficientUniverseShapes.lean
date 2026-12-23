module

public import Bost.MeyerNest.CoefficientUniverse
public import Bost.MeyerNest.CoproductTails
public import Bost.KK.Coproduct.Object

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace
open scoped ZeroAtInfty ENNReal BoundedContinuousFunction

namespace Bost.KK.CoefficientUniverse

open Analytic Statement External LocallyCompact MeyerNest

universe u w v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B : Obj.{u} ℂ G}

local instance (X : Obj.{u} ℂ G) : Small.{w} X.alg.carrier := smallOfSeparable _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem norm_up (X : Obj.{u} ℂ G) (a : X.alg.carrier) : ‖shrinkUp.{w} a‖ = ‖a‖ :=
  (coefficientIso.{u,w,v} X).toLinearIsometryEquiv.norm_map a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem norm_down (X : Obj.{u} ℂ G) (a : carrier.{u,w,v} X) : ‖shrinkDown a‖ = ‖a‖ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem down_up (X : Obj.{u} ℂ G) (a : X.alg.carrier) : shrinkDown.{w} (shrinkUp a) = a :=
  Equiv.apply_symm_apply _ _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem up_down (X : Obj.{u} ℂ G) (a : carrier.{u,w,v} X) : shrinkUp (shrinkDown a) = a :=
  Equiv.symm_apply_apply _ _

def unsusp (X : Obj.{u} ℂ G) (a : carrier.{u,w,v} X.susp) : Susp 1 X.alg.carrier :=
  shrinkDown.{w} (X := X.susp.alg.carrier) a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unsusp_add (X : Obj.{u} ℂ G) (a b : carrier.{u,w,v} X.susp) : unsusp X (a+b) = unsusp X a + unsusp X b :=
  map_add (shrinkDown.{w} (X := X.susp.alg.carrier)) a b

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unsusp_zero (X : Obj.{u} ℂ G) : unsusp.{u,w,v} X 0 = 0 :=
  map_zero (shrinkDown.{w} (X := X.susp.alg.carrier))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unsusp_mul (X : Obj.{u} ℂ G) (a b : carrier.{u,w,v} X.susp) : unsusp X (a*b) = unsusp X a * unsusp X b :=
  map_mul (shrinkDown.{w} (X := X.susp.alg.carrier)) a b

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unsusp_smul (X : Obj.{u} ℂ G) (r : ℂ) (a : carrier.{u,w,v} X.susp) : unsusp X (r • a) = r • unsusp X a :=
  map_smul (shrinkDown.{w} (X := X.susp.alg.carrier)) r a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unsusp_star (X : Obj.{u} ℂ G) (a : carrier.{u,w,v} X.susp) : unsusp X (star a) = star (unsusp X a) :=
  map_star (shrinkDown.{w} (X := X.susp.alg.carrier)) a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem unsusp_action (X : Obj.{u} ℂ G) (g : G) (a : carrier.{u,w,v} X.susp) (t : openCube 1) :
    unsusp X (action X.susp g a) t = X.alg.action g (unsusp X a t) :=
  congrArg (fun f : Susp 1 X.alg.carrier => f t) (down_action X.susp g a)

def suspHom (X : Obj.{u} ℂ G) : EquivHom (obj.{u,w,v} X.susp) (obj X).susp where
  toHom :=
    { toFun := fun a =>
        (⟨⟨fun t => shrinkUp.{w} (unsusp X a t),
            (coefficientIso.{u,w,v} X).toLinearIsometryEquiv.continuous.comp (unsusp X a).continuous⟩,
          by
            refine (Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun t => rfl)) ?_)
            have h := (coefficientIso.{u,w,v} X).toLinearIsometryEquiv.continuous.tendsto (0 : X.alg.carrier)
            have h' : Filter.Tendsto (coefficientIso.{u,w,v} X).toLinearIsometryEquiv (nhds 0) (nhds 0) := by
              simpa only [map_zero] using h
            exact h'.comp (unsusp X a).zero_at_infty'⟩ :
          C₀(openCube 1, carrier.{u,w,v} X))
      map_zero' := by
        refine ZeroAtInftyContinuousMap.ext fun t => ?_
        change shrinkUp.{w} (unsusp X 0 t) = 0
        rw [unsusp_zero]
        exact map_zero shrinkUp
      map_add' a b := by
        refine ZeroAtInftyContinuousMap.ext fun t => ?_
        change shrinkUp.{w} (unsusp X (a+b) t) = shrinkUp (unsusp X a t) + shrinkUp (unsusp X b t)
        rw [unsusp_add]
        exact map_add shrinkUp _ _
      map_mul' a b := by
        refine ZeroAtInftyContinuousMap.ext fun t => ?_
        change shrinkUp.{w} (unsusp X (a*b) t) = shrinkUp (unsusp X a t) * shrinkUp (unsusp X b t)
        rw [unsusp_mul]
        exact map_mul shrinkUp _ _
      map_smul' r a := by
        refine ZeroAtInftyContinuousMap.ext fun t => ?_
        change shrinkUp.{w} (unsusp X (r • a) t) = r • shrinkUp (unsusp X a t)
        rw [unsusp_smul]
        exact map_smul shrinkUp _ _
      map_star' a := by
        refine ZeroAtInftyContinuousMap.ext fun t => ?_
        change shrinkUp.{w} (unsusp X (star a) t) = star (shrinkUp (unsusp X a t))
        rw [unsusp_star]
        exact map_star shrinkUp _ }
  equivariant g a := by
    refine ZeroAtInftyContinuousMap.ext fun t => ?_
    change shrinkUp.{w} (unsusp X (action X.susp g a) t) = action X g (shrinkUp (unsusp X a t))
    rw [unsusp_action]
    exact up_action X g (unsusp X a t)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem suspHom_bijective (X : Obj.{u} ℂ G) : Function.Bijective (suspHom.{u,w,v} X).toHom := by
  constructor
  · intro a b h
    apply (shrinkEquiv (X:=X.susp.alg.carrier)).injective
    change unsusp X a = unsusp X b
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact (shrinkEquiv (X:=X.alg.carrier)).symm.injective
      (congrArg (fun f : (obj.{u,w,v} X).susp.alg.carrier => (show Susp 1 (carrier.{u,w,v} X) from f) t) h)
  · intro f
    let k : Susp 1 (carrier.{u,w,v} X) := f
    let a : C₀(openCube 1, X.alg.carrier) :=
      ⟨⟨fun t => shrinkDown (k t),shrinkIsometry.continuous.comp k.continuous⟩,
        ((shrinkIsometry (X:=X.alg.carrier)).continuous.tendsto' (0 : carrier.{u,w,v} X) (0 : X.alg.carrier)
          (map_zero (shrinkRingEquiv (X := X.alg.carrier)))).comp k.zero_at_infty'⟩
    let b : carrier.{u,w,v} X.susp := shrinkUp.{w} (X := X.susp.alg.carrier) a
    have hb : unsusp X b = a := down_up X.susp a
    refine ⟨b,?_⟩
    change (show Susp 1 (carrier.{u,w,v} X) from (suspHom X).toHom b) = k
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change shrinkUp.{w} (unsusp X b t) = k t
    rw [hb]
    exact up_down X (k t)

def suspIso (X : Obj.{u} ℂ G) : obj.{u,w,v} X.susp ≅ (obj X).susp :=
  KKCone.isoOfBijective (suspHom X) (suspHom_bijective X)

def coneMap (f : EquivHom A B) (x : carrier.{u,w,v} (KKCone.obj f)) :
    (KKCone.obj (hom.{u,w,v} f)).alg.carrier :=
  ⟨(shrinkUp (shrinkDown x).val.1,
    ⟨fun t => shrinkUp ((shrinkDown x).val.2 t),
      (coefficientIso.{u,w,v} B).toLinearIsometryEquiv.continuous.comp (shrinkDown x).val.2.continuous⟩),by
      constructor
      · change shrinkUp ((shrinkDown x).val.2 0) = 0
        rw [(shrinkDown x).property.1,map_zero]
      · change shrinkUp ((shrinkDown x).val.2 1) = shrinkUp (f.toHom (shrinkDown (shrinkUp (shrinkDown x).val.1)))
        rw [(shrinkDown x).property.2,down_up A]
        rfl⟩

def coneHom (f : EquivHom A B) : EquivHom (obj.{u,w,v} (KKCone.obj f)) (KKCone.obj (hom f)) where
  toHom :=
    { toFun := coneMap f
      map_zero' := by
        refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
        · change shrinkUp.{w} (shrinkDown (0 : carrier.{u,w,v} (KKCone.obj f))).val.1 = 0
          rw [map_zero]
          exact map_zero shrinkUp
        · change shrinkUp.{w} ((shrinkDown (0 : carrier.{u,w,v} (KKCone.obj f))).val.2 t) = 0
          rw [map_zero]
          exact map_zero shrinkUp
      map_add' a b := by
        refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
        · change shrinkUp.{w} (shrinkDown (a+b)).val.1 = shrinkUp (shrinkDown a).val.1 + shrinkUp (shrinkDown b).val.1
          rw [map_add]
          exact map_add shrinkUp _ _
        · change shrinkUp.{w} ((shrinkDown (a+b)).val.2 t) =
            shrinkUp ((shrinkDown a).val.2 t) + shrinkUp ((shrinkDown b).val.2 t)
          rw [map_add]
          exact map_add shrinkUp _ _
      map_mul' a b := by
        refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
        · change shrinkUp.{w} (shrinkDown (a*b)).val.1 = shrinkUp (shrinkDown a).val.1 * shrinkUp (shrinkDown b).val.1
          rw [map_mul]
          exact map_mul shrinkUp _ _
        · change shrinkUp.{w} ((shrinkDown (a*b)).val.2 t) =
            shrinkUp ((shrinkDown a).val.2 t) * shrinkUp ((shrinkDown b).val.2 t)
          rw [map_mul]
          exact map_mul shrinkUp _ _
      map_smul' r a := by
        refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
        · change shrinkUp.{w} (shrinkDown (r • a)).val.1 = r • shrinkUp (shrinkDown a).val.1
          rw [map_smul]
          exact map_smul shrinkUp _ _
        · change shrinkUp.{w} ((shrinkDown (r • a)).val.2 t) = r • shrinkUp ((shrinkDown a).val.2 t)
          rw [map_smul]
          exact map_smul shrinkUp _ _
      map_star' a := by
        refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
        · change shrinkUp.{w} (shrinkDown (star a)).val.1 = star (shrinkUp (shrinkDown a).val.1)
          rw [map_star]
          exact map_star shrinkUp _
        · change shrinkUp.{w} ((shrinkDown (star a)).val.2 t) = star (shrinkUp ((shrinkDown a).val.2 t))
          rw [map_star]
          exact map_star shrinkUp _ }
  equivariant g a := Subtype.ext (Prod.ext
    (by
      change shrinkUp (shrinkDown (action (KKCone.obj f) g a)).val.1 =
        action A g (shrinkUp (shrinkDown a).val.1)
      rw [down_action]
      exact up_action A g (shrinkDown a).val.1)
    (ContinuousMap.ext fun t => by
      change shrinkUp ((shrinkDown (action (KKCone.obj f) g a)).val.2 t) =
        action B g (shrinkUp ((shrinkDown a).val.2 t))
      rw [down_action]
      exact up_action B g ((shrinkDown a).val.2 t)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem coneHom_bijective (f : EquivHom A B) : Function.Bijective (coneHom.{u,w,v} f).toHom := by
  constructor
  · intro a b h
    apply (shrinkEquiv (X := (KKCone.obj f).alg.carrier)).injective
    apply Subtype.ext
    refine Prod.ext ((shrinkEquiv (X:=A.alg.carrier)).symm.injective ?_) (ContinuousMap.ext fun t =>
      (shrinkEquiv (X:=B.alg.carrier)).symm.injective ?_)
    · exact congrArg (fun x : (KKCone.obj (hom.{u,w,v} f)).alg.carrier => x.val.1) h
    · exact congrArg (fun x : (KKCone.obj (hom.{u,w,v} f)).alg.carrier => x.val.2 t) h
  · intro a
    let b : (KKCone.obj f).alg.carrier :=
      ⟨(shrinkDown a.val.1,⟨fun t => shrinkDown (a.val.2 t),shrinkIsometry.continuous.comp a.val.2.continuous⟩),by
        constructor
        · change shrinkDown (a.val.2 0) = 0
          rw [a.property.1,map_zero]
        · change shrinkDown (a.val.2 1) = f.toHom (shrinkDown a.val.1)
          rw [a.property.2]
          exact down_up B _⟩
    refine ⟨shrinkUp b,Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))⟩
    · change shrinkUp (shrinkDown (shrinkUp b)).val.1 = _
      rw [down_up (KKCone.obj f)]
      exact up_down A _
    · change shrinkUp ((shrinkDown (shrinkUp b)).val.2 t) = _
      rw [down_up (KKCone.obj f)]
      exact up_down B _

def coneIso (f : EquivHom A B) : obj.{u,w,v} (KKCone.obj f) ≅ KKCone.obj (hom f) :=
  KKCone.isoOfBijective (coneHom f) (coneHom_bijective f)

section Sum

variable {J : Type} [Countable J]

def coordinateIsometry {X : J → Obj.{u} ℂ G} {Y : J → Obj.{w} ℂ G}
    (e : ∀ i, IsometricStarAlgebraEquiv ℂ (X i).alg.carrier (Y i).alg.carrier)
    (a : (Coproduct.obj X).alg.carrier) : (Coproduct.obj Y).alg.carrier := by
  let y : lp (fun i => (Y i).alg.carrier) ∞ :=
    ⟨fun i => (e i).toLinearIsometryEquiv (a.val i), memℓp_infty_iff.mpr ⟨‖a‖,by
      rintro _ ⟨i,rfl⟩
      dsimp only
      rw [(e i).toLinearIsometryEquiv.norm_map]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero a.val i⟩⟩
  refine ⟨y,ClosedInduction.mem_c0_of_finite_tails y (fun ε hε => ?_)⟩
  obtain ⟨s,hs⟩ := ClosedInduction.exists_finite_tail a hε
  refine ⟨s,fun i hi => ?_⟩
  change ‖(e i).toLinearIsometryEquiv (a.val i)‖ < ε
  rw [(e i).toLinearIsometryEquiv.norm_map]
  exact hs i hi

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp] theorem coordinateIsometry_apply {X : J → Obj.{u} ℂ G} {Y : J → Obj.{w} ℂ G}
    (e : ∀ i, IsometricStarAlgebraEquiv ℂ (X i).alg.carrier (Y i).alg.carrier)
    (a : (Coproduct.obj X).alg.carrier) (i : J) :
    (coordinateIsometry e a).val i = (e i).toLinearIsometryEquiv (a.val i) := rfl

variable (X : J → Obj.{u} ℂ G)

def sumHom : EquivHom (obj.{u,w,v} (Coproduct.obj X)) (Coproduct.obj fun i => obj (X i)) where
  toHom :=
    { toFun := fun a => coordinateIsometry (fun i => coefficientIso.{u,w,v} (X i)) (shrinkDown a)
      map_zero' := Subtype.ext (lp.ext (funext fun i => by
        change shrinkUp ((shrinkDown 0 : (Coproduct.obj X).alg.carrier).val i) = 0
        rw [map_zero]
        exact map_zero shrinkUp))
      map_add' a b := Subtype.ext (lp.ext (funext fun i => by
        change shrinkUp ((shrinkDown (a+b)).val i) = shrinkUp ((shrinkDown a).val i) + shrinkUp ((shrinkDown b).val i)
        rw [map_add]
        exact map_add shrinkUp _ _))
      map_mul' a b := Subtype.ext (lp.ext (funext fun i => by
        change shrinkUp ((shrinkDown (a*b)).val i) = shrinkUp ((shrinkDown a).val i) * shrinkUp ((shrinkDown b).val i)
        rw [map_mul]
        exact map_mul shrinkUp _ _))
      map_smul' r a := Subtype.ext (lp.ext (funext fun i => by
        change shrinkUp ((shrinkDown (r • a)).val i) = r • shrinkUp ((shrinkDown a).val i)
        rw [map_smul]
        exact map_smul shrinkUp _ _))
      map_star' a := Subtype.ext (lp.ext (funext fun i => by
        change shrinkUp ((shrinkDown (star a)).val i) = star (shrinkUp ((shrinkDown a).val i))
        rw [map_star]
        exact map_star shrinkUp _)) }
  equivariant g a := Subtype.ext (lp.ext (funext fun i => by
    change shrinkUp ((shrinkDown (action (Coproduct.obj X) g a)).val i) =
      action (X i) g (shrinkUp ((shrinkDown a).val i))
    rw [down_action]
    exact up_action (X i) g ((shrinkDown a).val i)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem sumHom_bijective : Function.Bijective (sumHom.{u,w,v} X).toHom := by
  constructor
  · intro a b h
    apply (shrinkEquiv (X := (Coproduct.obj X).alg.carrier)).injective
    apply Subtype.ext
    apply lp.ext
    funext i
    exact (shrinkEquiv (X := (X i).alg.carrier)).symm.injective
      (congrArg (fun x : (Coproduct.obj fun i => obj.{u,w,v} (X i)).alg.carrier => x.val i) h)
  · intro a
    let b := coordinateIsometry (fun i => isometricStarEquivOfInverse (shrinkDown.{w} (X := (X i).alg.carrier)) shrinkUp
      (fun x => (shrinkEquiv (X := (X i).alg.carrier)).symm_apply_apply x)
      (fun x => (shrinkEquiv (X := (X i).alg.carrier)).apply_symm_apply x)) a
    refine ⟨shrinkUp b,Subtype.ext (lp.ext (funext fun i => ?_))⟩
    change shrinkUp ((shrinkDown (shrinkUp b)).val i) = a.val i
    rw [down_up (Coproduct.obj X)]
    exact up_down (X i) (a.val i)

def sumIso : obj.{u,w,v} (Coproduct.obj X) ≅ Coproduct.obj (fun i => obj (X i)) :=
  KKCone.isoOfBijective (sumHom X) (sumHom_bijective X)

end Sum

end Bost.KK.CoefficientUniverse
