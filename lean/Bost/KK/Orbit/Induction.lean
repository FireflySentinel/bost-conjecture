module

public import Bost.KK.Orbit.InductionData
public import Bost.LocallyCompact.InducedKasparovHomotopy

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

variable {X Y : Obj.{u} 𝕜 U}

abbrev indCycle (c : X.Cycle Y) : (indObj U X).Cycle (indObj U Y) :=
  (c.pullbackGroup (stabilizerOriginEquiv U).toMonoidHom (continuous_stabilizerOriginEquiv U)).induceOnDiscreteCosets
    (origin U) (representatives U) (representatives_smul U)

def indHomotopy {c d : X.Cycle Y} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (indCycle U c) (indCycle U d) :=
  (h.pullbackGroup (stabilizerOriginEquiv U).toMonoidHom (continuous_stabilizerOriginEquiv U)).induceOnDiscreteCosets
    (origin U) (representatives U) (representatives_smul U)

def indClasses (x : X ⟶ Y) : indObj U X ⟶ indObj U Y :=
  Quotient.map (sa := continuousKasparovHomotopySetoid X.alg.action Y.alg.action)
    (sb := continuousKasparovHomotopySetoid (indObj U X).alg.action (indObj U Y).alg.action)
    (indCycle U) (fun c d h => by
      change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) c d at h
      change Relation.EqvGen (fun a b => Nonempty (ContinuousKasparovHomotopy a b)) (indCycle U c) (indCycle U d)
      induction h with
      | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨indHomotopy U h.some⟩
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂) x

@[simp] theorem indClasses_cls (c : X.Cycle Y) :
    indClasses U (cls c)=cls (indCycle U c) := rfl

variable {X' : Obj.{u} 𝕜 U}

omit [LocallyCompactSpace G] [T2Space G] in
theorem indCycle_homPullback (f : EquivHom X' X) (c : X.Cycle Y) :
    indCycle U (c.homPullback f.toHom f.norm_le f.equivariant)=
      (indCycle U c).homPullback (indHom U f).toHom (indHom U f).norm_le (indHom U f).equivariant := rfl

theorem indClasses_precompose (f : EquivHom X' X) (x : X ⟶ Y) :
    indClasses U (ofHom f ≫ x)=ofHom (indHom U f) ≫ indClasses U x := by
  obtain ⟨c,rfl⟩ := Quotient.exists_rep x
  change indClasses U (ofHom f ≫ cls (X := X) (Y := Y) c) =
    ofHom (indHom U f) ≫ indClasses U (cls (X := X) (Y := Y) c)
  calc
    _ = indClasses U (cls (c.homPullback f.toHom f.norm_le f.equivariant)) :=
      congrArg (indClasses U) (Criterion.Haar.pullback_class f c)
    _ = cls (indCycle U (c.homPullback f.toHom f.norm_le f.equivariant)) := indClasses_cls U _
    _ = cls ((indCycle U c).homPullback (indHom U f).toHom (indHom U f).norm_le (indHom U f).equivariant) :=
      congrArg cls (indCycle_homPullback U f c)
    _ = _ := (Criterion.Haar.pullback_class (indHom U f) (indCycle U c)).symm

variable (X) (Y : Obj.{u} 𝕜 G)

local instance inductionCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

abbrev counitPullback : (indObj U (Y.res U.toSubgroup)).Cycle Y :=
  (cycle (Cosets U) Y).homPullback (twistHom U Y).toHom (twistHom U Y).norm_le (twistHom U Y).equivariant

def induction (x : X ⟶ Y.res U.toSubgroup) : indObj U X ⟶ Y :=
  indClasses U x ≫ cls (counitPullback U Y)

@[simp] theorem induction_cls (c : X.Cycle (Y.res U.toSubgroup)) :
    induction U X Y (cls c)=cls (indCycle U c) ≫ cls (counitPullback U Y) := by
  rw [induction,indClasses_cls]

theorem induction_eq_counit (x : X ⟶ Y.res U.toSubgroup) :
    induction U X Y x=indClasses U x ≫ ofHom (twistHom U Y) ≫ counit (Cosets U) Y := by
  rw [induction]
  congr 1
  exact (Criterion.Haar.pullback_class (twistHom U Y) (cycle (Cosets U) Y)).symm

theorem induction_precompose {X' : Obj.{u} 𝕜 U} (f : EquivHom X' X) (x : X ⟶ Y.res U.toSubgroup) :
    induction U X' Y (ofHom f ≫ x)=ofHom (indHom U f) ≫ induction U X Y x := by
  rw [induction,indClasses_precompose,Category.assoc,induction]

end Bost.KK.Orbit
