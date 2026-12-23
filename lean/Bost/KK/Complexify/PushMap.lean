module

public import Bost.KK.Complexify.ClassMap
public import Bost.KK.Complexify.LinearExtension
public import Bost.KK.Descent.PushWitness

public noncomputable section
open CategoryTheory Set Complex ContinuousLinearMap

namespace Bost.KK.Complexify

open Analytic Existence Statement

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

section Vector
variable {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [NonUnitalCStarAlgebra B] (D : CplxData A B) (M : HilbertModule ℝ A)

def realVector : M.V →L[ℝ] (hilbert D M).V :=
  (htoProdL (D:=D) (M:=M)).symm.toContinuousLinearMap.comp (inl ℝ M.V M.V)

@[simp] theorem realVector_apply (e : M.V) : realVector D M e=hmk (D:=D) e 0 := by rfl

theorem vector_decompose (e : (hilbert D M).V) :
    realVector D M (hre e) + I • realVector D M (him e)=e := by
  rw [realVector_apply,realVector_apply,←hmk_eq,hmk_hre_him]

private def vectorRe : (hilbert D M).V →L[ℝ] M.V :=
  (fst ℝ M.V M.V).comp (htoProdL (D:=D) (M:=M)).toContinuousLinearMap

private def vectorIm : (hilbert D M).V →L[ℝ] M.V :=
  (snd ℝ M.V M.V).comp (htoProdL (D:=D) (M:=M)).toContinuousLinearMap

private theorem vectorIm_smul (c : ℂ) (x : (hilbert D M).V) :
    vectorIm D M (c • x)=c.im • vectorRe D M x + c.re • vectorIm D M x :=
  (him_smul c x).trans (add_comm _ _)

private theorem complex_span_le_of_real {S : Set M.V} (hS : Dense (Submodule.span ℝ S : Set M.V))
    {T : Set (hilbert D M).V} (h : ∀ x ∈ S,realVector D M x ∈ T) :
    Dense (Submodule.span ℂ T : Set (hilbert D M).V) := by
  let L := Submodule.span ℂ T
  have hh : ∀ x ∈ Submodule.span ℝ S, realVector D M x ∈ L := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (h x hx)
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul,←Complex.coe_smul]
      exact L.smul_mem _ hx
  have hd : Dense ((htoProdL (D:=D) (M:=M)).symm ''
      ((Submodule.span ℝ S : Set M.V) ×ˢ (Submodule.span ℝ S : Set M.V))) :=
    (htoProdL (D:=D) (M:=M)).symm.surjective.denseRange.dense_image
      (htoProdL (D:=D) (M:=M)).symm.continuous (hS.prod hS)
  apply hd.mono
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  change hmk (D:=D) x y ∈ L
  rw [hmk_eq,←realVector_apply,←realVector_apply]
  exact L.add_mem (hh x hx) (L.smul_mem I (hh y hy))

end Vector

section Push
variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} ℝ G} (p : X.Cycle Y) (q : X.Cycle Z) (f : EquivHom Y Z)
  (h : KasparovCycle.PushWitness p.toKasparovCycle f.toHom q.toKasparovCycle)

local notation "P" => CKCycle.complexify (compat X) (compat Y) p
local notation "Q" => CKCycle.complexify (compat X) (compat Z) q
local notation "DY" => asData (form Y)
local notation "DZ" => asData (form Z)
local notation "M" => p.E.hilbert
local notation "N" => q.E.hilbert

private def extendRight : (Z.alg.carrier →L[ℝ] (N).V) →L[ℝ] ((obj Z).alg.carrier →L[ℂ] (hilbert DZ N).V) := by
  letI : NormedSpace ℝ (obj Z).alg.carrier := NormedSpace.complexToReal
  exact (extendLinearCLM (form Z).re (form Z).im (form Z).re_smul (form Z).im_smul).comp
    (compL ℝ Z.alg.carrier (N).V (hilbert DZ N).V (realVector DZ N))

def pushLinear : (P).E.hilbert.V →L[ℂ] ((obj Z).alg.carrier →L[ℂ] (Q).E.hilbert.V) :=
  extendLinear (vectorRe DY M) (vectorIm DY M) (fun c x => hre_smul (D:=DY) c x) (vectorIm_smul DY M)
    ((extendRight q).comp h.T)

theorem pushLinear_real (e : (M).V) (c : Z.alg.carrier) :
    pushLinear p q f h (realVector DY M e) ((form Z).ι c) = realVector DZ N (h.T e c) := by
  unfold pushLinear
  rw [extendLinear_apply,realVector_apply]
  change ((extendRight q).comp h.T) e ((form Z).ι c) + I • ((extendRight q).comp h.T) 0 ((form Z).ι c) = _
  rw [map_zero,zero_apply,smul_zero,add_zero]
  let : NormedSpace ℝ (obj Z).alg.carrier := NormedSpace.complexToReal
  unfold extendRight
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,compL_apply,extendLinearCLM_apply,(form Z).re_ι,(form Z).im_ι]
  rw [ContinuousLinearMap.comp_apply,map_zero,smul_zero,add_zero]

theorem pushLinear_dense : Dense (Submodule.span ℂ
    (range fun p' : (P).E.hilbert.V × (obj Z).alg.carrier => pushLinear p q f h p'.1 p'.2) : Set (Q).E.hilbert.V) := by
  apply complex_span_le_of_real DZ N h.dense
  rintro _ ⟨⟨e,c⟩,rfl⟩
  exact ⟨(realVector DY M e,(form Z).ι c),pushLinear_real p q f h e c⟩

end Push
end Bost.KK.Complexify
