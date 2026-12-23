module

public import Bost.KK.Complexify.PushMap

public noncomputable section
open CategoryTheory Complex ContinuousLinearMap

namespace Bost.KK.Complexify

open Analytic Existence Statement

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} ℝ G} (p : X.Cycle Y) (q : X.Cycle Z) (f : EquivHom Y Z)
  (h : KasparovCycle.PushWitness p.toKasparovCycle f.toHom q.toKasparovCycle)

local notation "P" => CKCycle.complexify (compat X) (compat Y) p
local notation "Q" => CKCycle.complexify (compat X) (compat Z) q
local notation "DY" => asData (form Y)
local notation "DZ" => asData (form Z)
local notation "M" => p.E.hilbert
local notation "N" => q.E.hilbert
local notation "Tp" => pushLinear p q f h

private theorem inner_real {B : Obj.{u} ℝ G} (E : HilbertModule ℝ B.alg.carrier) (r s : E.V) :
    (hilbert (asData (form B)) E).inner (realVector (asData (form B)) E r) (realVector (asData (form B)) E s) =
      (form B).ι (E.inner r s) := by
  rw [realVector_apply,realVector_apply,hinner_def]
  simp only [hre_hmk,him_hmk,E.inner_zero_right,E.inner_zero_left,add_zero,sub_zero,map_zero,smul_zero]
  rfl

private theorem right_real {B : Obj.{u} ℝ G} (E : HilbertModule ℝ B.alg.carrier) (r : E.V) (b : B.alg.carrier) :
    (hilbert (asData (form B)) E).right ((form B).ι b) (realVector (asData (form B)) E r) =
      realVector (asData (form B)) E (E.right b r) := by
  have hr : (asData (form B)).re ((form B).ι b)=b := (form B).re_ι b
  have hi : (asData (form B)).im ((form B).ι b)=0 := (form B).im_ι b
  apply hext <;> simp only [realVector_apply,hre_right,him_right,hre_hmk,him_hmk,hr,hi,
    map_zero,zero_apply,sub_zero,add_zero]

private theorem representation_real {A B : Obj.{u} ℝ G} (c : A.Cycle B) (a : A.alg.carrier) (r : c.E.hilbert.V) :
    (CKCycle.complexify (compat A) (compat B) c).representation ((form A).ι a)
      (realVector (asData (form B)) c.E.hilbert r) =
      realVector (asData (form B)) c.E.hilbert (c.representation a r) := by
  have hr : (asData (form A)).re ((form A).ι a)=a := (form A).re_ι a
  have hi : (asData (form A)).im ((form A).ι a)=0 := (form A).im_ι a
  change crep (D:=asData (form B)) (asData (form A)) c.representation ((form A).ι a) _=_
  rw [crep_apply,hr,hi,map_zero,cmap_zero,smul_zero,add_zero,realVector_apply,cmap_hmk,map_zero]
  rw [realVector_apply]

private theorem grading_real {A B : Obj.{u} ℝ G} (c : A.Cycle B) (r : c.E.hilbert.V) :
    (CKCycle.complexify (compat A) (compat B) c).grading.val (realVector (asData (form B)) c.E.hilbert r) =
      realVector (asData (form B)) c.E.hilbert (c.grading.val r) := by
  change cmap (D:=asData (form B)) c.grading.val _=_
  rw [realVector_apply,cmap_hmk,map_zero]
  rw [realVector_apply]

private theorem operator_real {A B : Obj.{u} ℝ G} (c : A.Cycle B) (r : c.E.hilbert.V) :
    (CKCycle.complexify (compat A) (compat B) c).operator.val (realVector (asData (form B)) c.E.hilbert r) =
      realVector (asData (form B)) c.E.hilbert (c.operator.val r) := by
  change cmap (D:=asData (form B)) c.operator.val _=_
  rw [realVector_apply,cmap_hmk,map_zero]
  rw [realVector_apply]

private theorem act_real {A B : Obj.{u} ℝ G} (c : A.Cycle B) (g : G) (r : c.E.hilbert.V) :
    (CKCycle.complexify (compat A) (compat B) c).E.act g (realVector (asData (form B)) c.E.hilbert r) =
      realVector (asData (form B)) c.E.hilbert (c.E.act g r) := by
  change cmap (D:=asData (form B)) (EquivModule.actL c.E g) _=_
  rw [realVector_apply,cmap_hmk,map_zero,realVector_apply,EquivModule.actL_apply]

private theorem push_inner_real (e e' : (M).V) (b b' : Z.alg.carrier) :
    (Q).E.hilbert.inner (Tp (realVector DY M e) ((form Z).ι b)) (Tp (realVector DY M e') ((form Z).ι b')) =
      star ((form Z).ι b) * ((complexHom f).toHom ((P).E.hilbert.inner (realVector DY M e) (realVector DY M e')) * (form Z).ι b') := by
  rw [pushLinear_real,pushLinear_real]
  change (hilbert DZ N).inner (realVector DZ N (h.T e b)) (realVector DZ N (h.T e' b')) =
    star ((form Z).ι b) * ((complexHom f).toHom
      ((hilbert DY M).inner (realVector DY M e) (realVector DY M e')) * (form Z).ι b')
  rw [inner_real,inner_real,h.inner,complexHom_ι,map_mul,map_mul,map_star]

private theorem push_right_real (e : (M).V) (b b' : Z.alg.carrier) :
    Tp (realVector DY M e) ((form Z).ι b * (form Z).ι b') =
      (Q).E.hilbert.right ((form Z).ι b') (Tp (realVector DY M e) ((form Z).ι b)) := by
  rw [←map_mul,pushLinear_real,pushLinear_real]
  change realVector DZ N (h.T e (b*b'))=(hilbert DZ N).right ((form Z).ι b') (realVector DZ N (h.T e b))
  rw [right_real,h.right]

private theorem push_rep_real (a : X.alg.carrier) (e : (M).V) (b : Z.alg.carrier) :
    (Q).representation ((form X).ι a) (Tp (realVector DY M e) ((form Z).ι b)) =
      Tp ((P).representation ((form X).ι a) (realVector DY M e)) ((form Z).ι b) := by
  rw [pushLinear_real,representation_real,representation_real,pushLinear_real,h.rep]

private theorem push_grading_real (e : (M).V) (b : Z.alg.carrier) :
    (Q).grading.val (Tp (realVector DY M e) ((form Z).ι b)) =
      Tp ((P).grading.val (realVector DY M e)) ((form Z).ι b) := by
  rw [pushLinear_real,grading_real,grading_real,pushLinear_real,h.grading]

private theorem push_operator_real (e : (M).V) (b : Z.alg.carrier) :
    (Q).operator.val (Tp (realVector DY M e) ((form Z).ι b)) =
      Tp ((P).operator.val (realVector DY M e)) ((form Z).ι b) := by
  rw [pushLinear_real,operator_real,operator_real,pushLinear_real,h.operator]

private theorem push_act_real (g : G) (e : (M).V) (b : Z.alg.carrier) :
    (Q).E.act g (Tp (realVector DY M e) ((form Z).ι b)) =
      Tp ((P).E.act g (realVector DY M e)) ((obj Z).alg.action g ((form Z).ι b)) := by
  rw [pushLinear_real,act_real,act_real,show (obj Z).alg.action g ((form Z).ι b) =
    (form Z).ι (Z.alg.action g b) from compat Z g b,pushLinear_real,h.act]

def pushWitness : KasparovCycle.PushWitness (P).toKasparovCycle (complexHom f).toHom (Q).toKasparovCycle where
  T := Tp
  inner e e' b b' := by
    change (Q).E.hilbert.inner (Tp e b) (Tp e' b') =
      star b * ((complexHom f).toHom ((P).E.hilbert.inner e e') * b')
    rw [←vector_decompose DY M e,←vector_decompose DY M e',←(form Z).decompose b,←(form Z).decompose b']
    simp only [map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul,(Q).E.hilbert.inner_add,
      (P).E.hilbert.inner_add,(Q).E.hilbert.inner_add_left,(P).E.hilbert.inner_add_left,(Q).E.hilbert.inner_smul,
      (P).E.hilbert.inner_smul,(Q).E.hilbert.inner_smul_left,(P).E.hilbert.inner_smul_left,star_add,star_smul,
      star_mul,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,push_inner_real]
    simp only [Complex.star_def,conj_I,neg_mul,mul_neg,neg_neg,I_mul_I,mul_one,one_mul,neg_smul,one_smul]
    abel
  right e b b' := by
    change Tp e (b*b')=(Q).E.hilbert.right b' (Tp e b)
    rw [←vector_decompose DY M e,←(form Z).decompose b,←(form Z).decompose b']
    simp only [map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,push_right_real]
    abel
  dense := pushLinear_dense p q f h
  rep a e b := by
    change (Q).representation a (Tp e b)=Tp ((P).representation a e) b
    rw [←(form X).decompose a,←vector_decompose DY M e,←(form Z).decompose b]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul,mul_assoc,push_rep_real]
  grading e b := by
    change (Q).grading.val (Tp e b)=Tp ((P).grading.val e) b
    rw [←vector_decompose DY M e,←(form Z).decompose b]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul,push_grading_real]
  act g e b := by
    change (Q).E.act g (Tp e b)=Tp ((P).E.act g e) ((obj Z).alg.action g b)
    rw [←vector_decompose DY M e,←(form Z).decompose b]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul,IsometricAction.map_smul,push_act_real]
  operator e b := by
    change (Q).operator.val (Tp e b)=Tp ((P).operator.val e) b
    rw [←vector_decompose DY M e,←(form Z).decompose b]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul,push_operator_real]

end Bost.KK.Complexify
