module

public import Bost.KK.Orbit.ClosedMackey
public import Bost.MeyerNest.ClosedInductionFunctor

@[expose] public noncomputable section

open Set Topology Filter CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal BoundedContinuousFunction

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Lafforgue.Dirac MeyerNest

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] (C : OpenSubgroup G)

local instance closedMackeyNaturalityLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance openMackeyNaturalityLocallyCompact : LocallyCompactSpace C.toSubgroup :=
  C.isOpen.locallyCompactSpace

local instance doubleCosetStabilizerNaturality_locallyCompact (i : DoubleCosetIndex H C) :
    LocallyCompactSpace (doubleCosetStabilizer H C i) :=
  (doubleCosetStabilizer_isClosed H C i).locallyCompactSpace

variable (B : Obj.{max u v} ℂ H)

local notation "BL" => doubleCosetBlock H C B

def doubleCosetInduction (i : DoubleCosetIndex H C) :
    Obj.{max u v} ℂ H ⥤ Obj.{max u v} ℂ C.toSubgroup :=
  letI : MeasurableSpace (doubleCosetStabilizer H C i) := borel _
  letI : BorelSpace (doubleCosetStabilizer H C i) := ⟨rfl⟩
  KK.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i) ⋙
    ClosedInduction.indFunctor (doubleCosetStabilizer H C i) Measure.haar

theorem doubleCosetInduction_obj (i : DoubleCosetIndex H C) :
    (doubleCosetInduction.{u,v} H C i).obj B = doubleCosetBlock H C B i := rfl

def doubleCosetInclusion (i : DoubleCosetIndex H C) :
    (doubleCosetInduction.{u,v} H C i).obj B ⟶ (B.ind H).res C.toSubgroup :=
  ofHom (Coproduct.ιHom BL i) ≫ (doubleCosetIso H C B).inv

theorem doubleCosetInduction_ofHom (i : DoubleCosetIndex H C) {X Y : Obj.{max u v} ℂ H}
    (f : EquivHom X Y) :
    (doubleCosetInduction.{u,v} H C i).map (ofHom f) =
      ofHom (ClosedInduction.indHom (doubleCosetStabilizer H C i)
        (f.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i))) := by
  let : MeasurableSpace (doubleCosetStabilizer H C i) := borel _
  have : BorelSpace (doubleCosetStabilizer H C i) := ⟨rfl⟩
  exact (congrArg (ClosedInduction.indFunctor (doubleCosetStabilizer H C i) Measure.haar).map
    (pullback_map_ofHom _ _ f)).trans (ClosedInduction.indFunctor_ofHom _ _ _)

theorem doubleCosetComponent_natural (j : DoubleCosetIndex H C) {X Y : Obj.{max u v} ℂ H}
    (f : EquivHom X Y) (b : Induced H X.alg.action) :
    doubleCosetComponent H C Y j ((ClosedInduction.indHom H f).toHom b) =
      (ClosedInduction.indHom (doubleCosetStabilizer H C j)
        (f.pullback (doubleCosetConjugation H C j) (continuous_doubleCosetConjugation H C j))).toHom
          (doubleCosetComponent H C X j b) :=
  Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

theorem symmOfBijective_cancel {𝕜 : Type} [RCLike 𝕜] {M : Type*} [Group M] [TopologicalSpace M]
    {X Y : Obj 𝕜 M} (f : EquivHom X Y) (hf : Function.Bijective f.toHom) (z : Y.alg.carrier) :
    f.toHom ((KKCone.symmOfBijective f hf).toHom z) = z :=
  (StarAlgEquiv.ofBijective f.toHom hf).apply_symm_apply z

theorem doubleCosetHom_symm_apply (X : Obj.{max u v} ℂ H)
    (z : (Coproduct.obj (doubleCosetBlock H C X)).alg.carrier) :
    (doubleCosetHom H C X).toHom ((KKCone.symmOfBijective (doubleCosetHom H C X)
      (doubleCosetHom_bijective H C X)).toHom z) = z :=
  symmOfBijective_cancel (doubleCosetHom H C X) (doubleCosetHom_bijective H C X) z

theorem doubleCosetInclusion_natural_hom (i : DoubleCosetIndex H C) {X Y : Obj.{max u v} ℂ H}
    (f : EquivHom X Y) :
    (Coproduct.ιHom (doubleCosetBlock H C X) i).comp
        ((KKCone.symmOfBijective (doubleCosetHom H C X) (doubleCosetHom_bijective H C X)).comp
          ((ClosedInduction.indHom H f).pullback C.toSubgroup.subtype continuous_subtype_val)) =
      (ClosedInduction.indHom (doubleCosetStabilizer H C i)
        (f.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i))).comp
        ((Coproduct.ιHom (doubleCosetBlock H C Y) i).comp
          (KKCone.symmOfBijective (doubleCosetHom H C Y) (doubleCosetHom_bijective H C Y))) := by
  refine EquivHom.ext fun a => (doubleCosetHom_bijective H C Y).1 ?_
  refine Eq.trans ?_ (doubleCosetHom_symm_apply H C Y _).symm
  refine Subtype.ext (lp.ext (funext fun j => ?_))
  refine (doubleCosetComponent_natural H C j f _).trans ?_
  have hj := congrArg (fun y : (Coproduct.obj (doubleCosetBlock H C X)).alg.carrier => y.val j)
    (doubleCosetHom_symm_apply H C X ((Coproduct.ιHom (doubleCosetBlock H C X) i).toHom a))
  refine (congrArg _ hj).trans ?_
  by_cases hji : j = i
  · subst j
    have e₁ := c0CoefficientEval_insert (𝕜 := ℂ)
      (A := fun k => (doubleCosetBlock H C X k).alg.carrier) i a
    have e₂ := c0CoefficientEval_insert (𝕜 := ℂ)
      (A := fun k => (doubleCosetBlock H C Y k).alg.carrier) i
      ((ClosedInduction.indHom (doubleCosetStabilizer H C i)
        (f.pullback (doubleCosetConjugation H C i)
          (continuous_doubleCosetConjugation H C i))).toHom a)
    exact (congrArg _ e₁).trans e₂.symm
  · have e₁ := c0CoefficientEval_insert_of_ne (𝕜 := ℂ)
      (A := fun k => (doubleCosetBlock H C X k).alg.carrier) hji a
    have e₂ := c0CoefficientEval_insert_of_ne (𝕜 := ℂ)
      (A := fun k => (doubleCosetBlock H C Y k).alg.carrier) hji
      ((ClosedInduction.indHom (doubleCosetStabilizer H C i)
        (f.pullback (doubleCosetConjugation H C i)
          (continuous_doubleCosetConjugation H C i))).toHom a)
    exact (congrArg _ e₁).trans ((map_zero _).trans e₂.symm)

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

theorem doubleCosetInclusion_natural_ofHom (i : DoubleCosetIndex H C) {X Y : Obj.{max u v} ℂ H}
    (f : EquivHom X Y) :
    doubleCosetInclusion H C X i ≫
        (KK.res C.toSubgroup).map ((ClosedInduction.indFunctor H μ).map (ofHom f)) =
      (doubleCosetInduction.{u,v} H C i).map (ofHom f) ≫ doubleCosetInclusion H C Y i := by
  let eX := KKCone.symmOfBijective (doubleCosetHom H C X) (doubleCosetHom_bijective H C X)
  let eY := KKCone.symmOfBijective (doubleCosetHom H C Y) (doubleCosetHom_bijective H C Y)
  let ιX := Coproduct.ιHom (doubleCosetBlock H C X) i
  let ιY := Coproduct.ιHom (doubleCosetBlock H C Y) i
  let q := (ClosedInduction.indHom H f).pullback C.toSubgroup.subtype continuous_subtype_val
  let p := ClosedInduction.indHom (doubleCosetStabilizer H C i)
    (f.pullback (doubleCosetConjugation H C i) (continuous_doubleCosetConjugation H C i))
  have hq : (KK.res C.toSubgroup).map ((ClosedInduction.indFunctor H μ).map (ofHom f)) =
      ofHom q :=
    (congrArg (KK.res C.toSubgroup).map (ClosedInduction.indFunctor_ofHom H μ f)).trans
      (pullback_map_ofHom _ _ _)
  have hp : (doubleCosetInduction.{u,v} H C i).map (ofHom f) = ofHom p :=
    doubleCosetInduction_ofHom H C i f
  have h : ιX.comp (eX.comp q) = p.comp (ιY.comp eY) := doubleCosetInclusion_natural_hom H C i f
  have hX : doubleCosetInclusion H C X i = ofHom ιX ≫ ofHom eX := rfl
  have hY : doubleCosetInclusion H C Y i = ofHom ιY ≫ ofHom eY := rfl
  have l : (ofHom ιX ≫ ofHom eX) ≫ ofHom q = ofHom (ιX.comp (eX.comp q)) :=
    (Category.assoc _ _ _).trans ((congrArg (ofHom ιX ≫ ·) (ofHom_comp _ _).symm).trans
      (ofHom_comp _ _).symm)
  have r : ofHom p ≫ ofHom ιY ≫ ofHom eY = ofHom (p.comp (ιY.comp eY)) :=
    (congrArg (ofHom p ≫ ·) (ofHom_comp _ _).symm).trans (ofHom_comp _ _).symm
  exact (congrArg (fun m => doubleCosetInclusion H C X i ≫ m) hq).trans
    ((congrArg (fun m => m ≫ ofHom q) hX).trans (l.trans ((congrArg ofHom h).trans
      (r.symm.trans ((congrArg (fun m => m ≫ ofHom ιY ≫ ofHom eY) hp.symm).trans
        (congrArg (fun m => (doubleCosetInduction.{u,v} H C i).map (ofHom f) ≫ m) hY.symm))))))

theorem doubleCosetInclusion_natural (i : DoubleCosetIndex H C) {X Y : Obj.{max u v} ℂ H}
    (x : X ⟶ Y) :
    doubleCosetInclusion H C X i ≫
        (KK.res C.toSubgroup).map ((ClosedInduction.indFunctor H μ).map x) =
      (doubleCosetInduction.{u,v} H C i).map x ≫ doubleCosetInclusion H C Y i := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization x
  have : IsIso (ofHom r.θ) := ⟨⟨r.inv,r.hom_inv,r.inv_hom⟩⟩
  apply (cancel_epi ((doubleCosetInduction.{u,v} H C i).map (ofHom r.θ))).1
  let R := fun {A B : Obj.{max u v} ℂ H} (m : A ⟶ B) =>
    (KK.res C.toSubgroup).map ((ClosedInduction.indFunctor H μ).map m)
  let D := fun {A B : Obj.{max u v} ℂ H} (m : A ⟶ B) => (doubleCosetInduction.{u,v} H C i).map m
  have hR : R (ofHom r.θ) ≫ R x = R (ofHom r.η) := by
    refine ((KK.res C.toSubgroup).map_comp _ _).symm.trans
      (congrArg (KK.res C.toSubgroup).map ?_)
    exact ((ClosedInduction.indFunctor H μ).map_comp _ _).symm.trans
      (congrArg (ClosedInduction.indFunctor H μ).map r.fac)
  have hD : D (ofHom r.θ) ≫ D x = D (ofHom r.η) :=
    ((doubleCosetInduction.{u,v} H C i).map_comp _ _).symm.trans
      (congrArg (doubleCosetInduction.{u,v} H C i).map r.fac)
  have n₁ : doubleCosetInclusion H C r.src i ≫ R (ofHom r.θ) =
      D (ofHom r.θ) ≫ doubleCosetInclusion H C X i :=
    doubleCosetInclusion_natural_ofHom H C μ i r.θ
  have n₂ : doubleCosetInclusion H C r.src i ≫ R (ofHom r.η) =
      D (ofHom r.η) ≫ doubleCosetInclusion H C Y i :=
    doubleCosetInclusion_natural_ofHom H C μ i r.η
  change D (ofHom r.θ) ≫ doubleCosetInclusion H C X i ≫ R x =
    D (ofHom r.θ) ≫ D x ≫ doubleCosetInclusion H C Y i
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ R x) n₁.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun m => doubleCosetInclusion H C r.src i ≫ m) hR).trans (n₂.trans ?_)
  exact (congrArg (fun m => m ≫ doubleCosetInclusion H C Y i) hD.symm).trans
    (Category.assoc _ _ _)

end Bost.KK.Orbit
