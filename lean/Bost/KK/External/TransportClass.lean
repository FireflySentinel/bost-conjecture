module

public import Bost.KK.External.PathTransport
public import Bost.KK.Induction
public import Bost.KK.Descent.SourceClass
public import Bost.KK.Descent.Factorization.PushProduct

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Statement TopologicalSpace ContinuousLinearMap CategoryTheory

namespace Bost.KK.External

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G]
  {X X' Y Y' : Obj.{u} ℂ G} (f : EquivHom X' X) (g : EquivHom Y Y')
  (e : IsometricStarAlgebraEquiv ℂ Y.alg.carrier Y'.alg.carrier)
  (he : ∀ y, e.toLinearIsometryEquiv y = g.toHom y)

abbrev transportObjCycle (c : X.Cycle Y) : X'.Cycle Y' :=
  transportCycle c e (fun q y => (he _).trans ((g.equivariant q y).trans (congrArg (Y'.alg.action q) (he y).symm)))
    f.toHom f.equivariant

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def transportObjClasses : (X ⟶ Y) → (X' ⟶ Y') :=
  Quotient.map (transportObjCycle f g e he) fun _ _ h => by
    induction h with
    | rel c d h =>
      exact Relation.EqvGen.rel _ _ ⟨transportHomotopy e
        (fun q y => (he _).trans ((g.equivariant q y).trans (congrArg (Y'.alg.action q) (he y).symm))) f.toHom f.equivariant h.some⟩
    | refl c => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

@[simp] theorem transportObjClasses_cls (c : X.Cycle Y) :
    transportObjClasses f g e he (cls c) = cls (transportObjCycle f g e he c) := rfl

variable (c : X.Cycle Y)

local notation "P" => c.homPullback f.toHom f.norm_le f.equivariant
local notation "Z" => transportObjCycle f g e he c

def transportCoefficientPush : KasparovCycle.PushWitness (P).toKasparovCycle g.toHom (Z).toKasparovCycle where
  T := (Z).E.hilbert.right.flip
  inner x y b b' := by
    change (Z).E.hilbert.inner ((Z).E.hilbert.right b x) ((Z).E.hilbert.right b' y) =
      star b * (g.toHom (c.E.hilbert.inner x y) * b')
    exact ((Z).E.hilbert.inner_right_left x ((Z).E.hilbert.right b' y) b).trans
      ((congrArg (fun t => star b * t) ((Z).E.hilbert.inner_right x y b')).trans
        (congrArg (fun k => star b * (k * b')) (he _)))
  right x b b' := (Z).E.hilbert.right_mul b b' x
  dense := by
    obtain ⟨x,hx⟩ := (Z).countablyGenerated
    apply hx.mono (Submodule.span_mono _)
    rintro _ ⟨n,b,rfl⟩
    exact ⟨(x n,b),rfl⟩
  rep a x b := ((Z).representation_star a).rightLinear x b
  grading x b := ((Z).E.hilbert.isAdjoint_star (Z).grading).rightLinear x b
  act q x b := (Z).E.act_right q x b
  operator x b := ((Z).E.hilbert.isAdjoint_star (Z).operator).rightLinear x b

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem transportObjCycle_sa (h : star c.operator = c.operator) : star (Z).operator = (Z).operator := by
  apply Subtype.ext
  exact (HilbertModule.changeCoefficientsAdjointable_star_val c.E.hilbert e c.operator).trans
    (congrArg (fun T : c.E.hilbert.adjointable => T.val) h)

theorem cls_comp_homPullback (hc : star c.operator = c.operator) :
    ofHom f ≫ cls c = cls (c.homPullback f.toHom f.norm_le f.equivariant) := by
  obtain ⟨d,hd,hcl⟩ := exists_isKasparovProduct_homCycle X.admissible.2.1 X'.admissible.2.1 Y.admissible.2.1
    f.toHom f.norm_le f.equivariant c hc
  rw [ofHom_eq_of_isHomomorphismCycle f _ (isHomomorphismCycle_homCycle X.admissible.2.1 f.toHom f.norm_le f.equivariant),comp_eq_of_isKasparovProduct _ _ _ hd]
  exact hcl

theorem transportObjClasses_formula (a : X ⟶ Y) :
    transportObjClasses f g e he a = ofHom f ≫ a ≫ ofHom g := by
  obtain ⟨c,rfl,hc⟩ := exists_sa_cls a
  have hf := cls_comp_homPullback f c hc
  rw [transportObjClasses_cls,← Category.assoc,hf,ofHom_eq_cls_selfHomCycle]
  exact (comp_eq_of_isKasparovProduct _ _ _ (Factorization.pushWitnessProduct (c.homPullback f.toHom f.norm_le f.equivariant).toKasparovCycle
    g.toHom g.norm_le g.equivariant (RealCStar.mem_closure_span_mul_star_rclike Y'.admissible.2.1)
    (transportObjCycle f g e he c).toKasparovCycle hc (transportObjCycle_sa f g e he c hc)
    (transportCoefficientPush f g e he c))).symm

end Bost.KK.External
