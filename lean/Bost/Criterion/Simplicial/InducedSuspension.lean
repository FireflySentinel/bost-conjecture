module

public import Bost.MeyerNest.ClosedInductionCone
public import Bost.MeyerNest.ClosedInductionCoproduct
public import Bost.KK.Suspension

@[expose] public noncomputable section

open CategoryTheory Set Topology MeasureTheory MeasureTheory.Measure unitInterval
open scoped BoundedContinuousFunction ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement Lafforgue.Dirac MeyerNest MeyerNest.ClosedInduction

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance inducedSuspensionLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

variable (X Y : Obj.{max u v} ℂ H)

theorem interior_point {K : Type v} [Group K] [TopologicalSpace K]
    (Z : GAlgebra.{max u v} ℂ K) (b : Susp 1 Z.carrier) (t : openCube 1) :
    Cone.interior (Y := Z) b (t.val 0) = b t := by
  have hd : (fun _ : Fin 1 => t.val 0) = t.val := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [Cone.interior_apply',dite_eq_left (by exact hd ▸ t.prop)]
  exact congrArg b (Subtype.ext hd)

theorem indHom_incl_zero_bijective :
    Function.Bijective (indHom H (KKCone.incl (KKCone.zeroHom X))).toHom := by
  let f := KKCone.incl (KKCone.zeroHom X)
  let g := KKCone.symmOfBijective f (KKCone.incl_bijective_zero X)
  have h₁ : f.comp g = EquivHom.id _ := EquivHom.ext fun a =>
    (StarAlgEquiv.ofBijective f.toHom (KKCone.incl_bijective_zero X)).symm_apply_apply a
  have h₂ : g.comp f = EquivHom.id _ := EquivHom.ext fun a =>
    (StarAlgEquiv.ofBijective f.toHom (KKCone.incl_bijective_zero X)).apply_symm_apply a
  have k₁ := (indHom_comp H f g).symm.trans ((congrArg (indHom H) h₁).trans (indHom_id H _))
  have k₂ := (indHom_comp H g f).symm.trans ((congrArg (indHom H) h₂).trans (indHom_id H _))
  refine Function.bijective_iff_has_inverse.mpr ⟨(indHom H g).toHom,fun a => ?_,fun b => ?_⟩
  · exact congrArg (fun m : EquivHom _ _ => m.toHom a) k₁
  · exact congrArg (fun m : EquivHom _ _ => m.toHom b) k₂

theorem incl_ind_zero_bijective :
    Function.Bijective (KKCone.incl (indHom H (KKCone.zeroHom X))).toHom := by
  have : Subsingleton (((Obj.zero : Obj.{max u v} ℂ H).ind H).alg.carrier) :=
    ⟨fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => Subsingleton.elim _ _)⟩
  exact ⟨Cone.incl_injective (KKCone.hom (indHom H (KKCone.zeroHom X))),fun p =>
    Cone.exists_incl (KKCone.hom (indHom H (KKCone.zeroHom X))) p (Subsingleton.elim _ _)⟩

def indSuspHom : EquivHom ((X.susp).ind H) ((X.ind H).susp) :=
  (indHom H (KKCone.incl (KKCone.zeroHom X))).comp
    ((indConeHom H (KKCone.zeroHom X)).comp
      (KKCone.symmOfBijective (KKCone.incl (indHom H (KKCone.zeroHom X)))
        (incl_ind_zero_bijective H X)))

theorem indSuspHom_bijective : Function.Bijective (indSuspHom H X).toHom :=
  (StarAlgEquiv.ofBijective (KKCone.incl (indHom H (KKCone.zeroHom X))).toHom
      (incl_ind_zero_bijective H X)).symm.bijective.comp
    ((indConeCurry_bijective H (KKCone.zeroHom X)).comp (indHom_incl_zero_bijective H X))

theorem incl_indSuspHom (a : ((X.susp).ind H).alg.carrier) :
    (KKCone.incl (indHom H (KKCone.zeroHom X))).toHom ((indSuspHom H X).toHom a) =
      (indConeHom H (KKCone.zeroHom X)).toHom
        ((indHom H (KKCone.incl (KKCone.zeroHom X))).toHom a) :=
  (StarAlgEquiv.ofBijective (KKCone.incl (indHom H (KKCone.zeroHom X))).toHom
    (incl_ind_zero_bijective H X)).apply_symm_apply _

theorem indSuspHom_apply (a : ((X.susp).ind H).alg.carrier) (t : openCube 1) (g : G) :
    ((show C₀(openCube 1,(X.ind H).alg.carrier) from (indSuspHom H X).toHom a) t).val g =
      (show C₀(openCube 1,X.alg.carrier) from a.val g) t := by
  have k := congrArg (fun z : (KKCone.obj (indHom H (KKCone.zeroHom X))).alg.carrier =>
    (z.val.2 (t.val 0)).val g) (incl_indSuspHom H X a)
  change (Cone.interior (show C₀(openCube 1,(X.ind H).alg.carrier) from
      (indSuspHom H X).toHom a) (t.val 0)).val g =
    Cone.interior (show C₀(openCube 1,X.alg.carrier) from a.val g) (t.val 0) at k
  rwa [interior_point,interior_point] at k

theorem indSuspHom_natural {X Y : Obj.{max u v} ℂ H} (f : EquivHom X Y) :
    (indHom H f.susp).comp (indSuspHom H Y) = (indSuspHom H X).comp (indHom H f).susp := by
  refine EquivHom.ext fun a => ?_
  refine ZeroAtInftyContinuousMap.ext (β := (Y.ind H).alg.carrier) fun t => ?_
  refine Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)
  refine (indSuspHom_apply H Y _ t g).trans (Eq.symm ?_)
  change f.toHom (((show C₀(openCube 1,(X.ind H).alg.carrier) from
      (indSuspHom H X).toHom a) t).val g) =
    f.toHom ((show C₀(openCube 1,X.alg.carrier) from a.val g) t)
  rw [indSuspHom_apply]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

def indSuspApp (X : Obj.{max u v} ℂ H) :
    (KK.suspension ⋙ ClosedInduction.indFunctor.{u,v} H μ).obj X ≅
      (ClosedInduction.indFunctor.{u,v} H μ ⋙ KK.suspension).obj X :=
  KKCone.isoOfBijective (indSuspHom H X) (indSuspHom_bijective H X)

theorem indSuspApp_natural_ofHom {X Y : Obj.{max u v} ℂ H} (f : EquivHom X Y) :
    (KK.suspension ⋙ ClosedInduction.indFunctor.{u,v} H μ).map (ofHom f) ≫
        (indSuspApp H μ Y).hom =
      (indSuspApp H μ X).hom ≫
        (ClosedInduction.indFunctor.{u,v} H μ ⋙ KK.suspension).map (ofHom f) := by
  change (ClosedInduction.indFunctor H μ).map (suspClassesN 1 (ofHom f)) ≫
      ofHom (indSuspHom H Y) =
    ofHom (indSuspHom H X) ≫ suspClassesN 1 ((ClosedInduction.indFunctor H μ).map (ofHom f))
  refine (congrArg (fun m => (ClosedInduction.indFunctor H μ).map m ≫ ofHom (indSuspHom H Y))
    (suspClassesN_ofHom 1 f)).trans ?_
  refine (congrArg (· ≫ ofHom (indSuspHom H Y))
    (ClosedInduction.indFunctor_ofHom H μ (f.suspN 1))).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => ofHom (indSuspHom H X) ≫ suspClassesN 1 m)
    (ClosedInduction.indFunctor_ofHom H μ f)).symm
  refine Eq.trans ?_ (congrArg (ofHom (indSuspHom H X) ≫ ·)
    (suspClassesN_ofHom 1 (indHom H f))).symm
  exact ((ofHom_comp _ _).symm.trans
    (congrArg ofHom (indSuspHom_natural H f))).trans (ofHom_comp _ _)

def indSuspNatIso :
    KK.suspension ⋙ ClosedInduction.indFunctor.{u,v} H μ ≅
      ClosedInduction.indFunctor.{u,v} H μ ⋙ KK.suspension :=
  NatIso.ofComponents (indSuspApp H μ) (by
    intro X Y x
    let U := KK.suspension ⋙ ClosedInduction.indFunctor.{u,v} H μ
    let W := ClosedInduction.indFunctor.{u,v} H μ ⋙ KK.suspension
    change U.map x ≫ (indSuspApp H μ Y).hom = (indSuspApp H μ X).hom ≫ W.map x
    obtain ⟨s⟩ := nonempty_skandalisFactorization x
    have hh : U.map s.inv ≫ U.map (ofHom s.θ) = 𝟙 (U.obj X) := by
      rw [← U.map_comp,s.inv_hom,U.map_id]
    have hn {A B : Obj.{max u v} ℂ H} (f : EquivHom A B) :
        U.map (ofHom f) ≫ (indSuspApp H μ B).hom =
          (indSuspApp H μ A).hom ≫ W.map (ofHom f) := indSuspApp_natural_ofHom H μ f
    calc
      U.map x ≫ (indSuspApp H μ Y).hom =
          U.map s.inv ≫ U.map (ofHom s.θ) ≫ U.map x ≫ (indSuspApp H μ Y).hom := by
        rw [← Category.assoc (U.map s.inv),hh,Category.id_comp]
      _ = U.map s.inv ≫ U.map (ofHom s.η) ≫ (indSuspApp H μ Y).hom := by
        rw [← Category.assoc (U.map (ofHom s.θ)),← U.map_comp,s.fac]
      _ = U.map s.inv ≫ (indSuspApp H μ s.src).hom ≫ W.map (ofHom s.η) := by rw [hn]
      _ = U.map s.inv ≫ (indSuspApp H μ s.src).hom ≫ W.map (ofHom s.θ) ≫ W.map x := by
        rw [← W.map_comp,s.fac]
      _ = (indSuspApp H μ X).hom ≫ W.map x := by
        rw [← Category.assoc (indSuspApp H μ s.src).hom,← hn s.θ,
          Category.assoc (U.map (ofHom s.θ)),← Category.assoc (U.map s.inv),hh,
          Category.id_comp])

end Bost.Simplicial
