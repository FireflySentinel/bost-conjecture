module

public import Bost.Amenable.HigsonKasparovProperModule
public import Bost.Amenable.HigsonKasparovHomotopyOperator
public import Bost.Amenable.HigsonKasparovAverage
public import Bost.Amenable.Asymptotic.Class

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (H1 : HilbertModule.{0, u, u} ℂ D.alg.carrier)
  (e : H1.V ≃ₗᵢ[ℂ] essential F hD)

local notation "A" => P.obj.alg.carrier
local notation "M" => stinespring F hD

local instance entriesOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance entriesStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def baseColumn : A →L[ℂ] (H.module.hilbert.V →L[ℂ] (M).V) :=
  LinearMap.mkContinuous
    { toFun := fun a => (rep F hD a).val.comp (baseIsometry F hD)
      map_add' := fun a b => by
        rw [map_add]
        exact ContinuousLinearMap.add_comp _ _ _
      map_smul' := fun c a => by
        rw [map_smul]
        exact ContinuousLinearMap.smul_comp _ _ _ }
    1 fun a => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
      exact ((rep F hD a).val.le_opNorm _).trans
        (mul_le_mul (norm_rep_le F hD a) (norm_state_inclusion F hD x).le (norm_nonneg _)
          (norm_nonneg _))

omit [IsTopologicalGroup G] in
theorem baseColumn_apply (a : A) (x : H.module.hilbert.V) :
    baseColumn F hD a x = (rep F hD a).val (baseIsometry F hD x) := rfl

omit [IsTopologicalGroup G] in
theorem baseColumn_mem (a : A) (x : H.module.hilbert.V) : baseColumn F hD a x ∈ essential F hD :=
  rep_mem F hD a _

def sourceValue (a : A) : H.module.hilbert.V →L[ℂ] essential F hD :=
  (baseColumn F hD a).codRestrict (essential F hD) (baseColumn_mem F hD a)

def sourceMap : A →L[ℂ] (H.module.hilbert.V →L[ℂ] H1.V) :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        e.symm.toLinearIsometry.toContinuousLinearMap.comp (sourceValue F hD a)
      map_add' := fun a b => by
        refine ContinuousLinearMap.ext fun x => ?_
        have h : sourceValue F hD (a + b) x = sourceValue F hD a x + sourceValue F hD b x :=
          Subtype.ext (congrArg (fun T : H.module.hilbert.V →L[ℂ] (M).V => T x)
            (map_add (baseColumn F hD) a b))
        exact (congrArg e.symm h).trans (map_add e.symm _ _)
      map_smul' := fun c a => by
        refine ContinuousLinearMap.ext fun x => ?_
        have h : sourceValue F hD (c • a) x = c • sourceValue F hD a x :=
          Subtype.ext (congrArg (fun T : H.module.hilbert.V →L[ℂ] (M).V => T x)
            (map_smul (baseColumn F hD) c a))
        exact (congrArg e.symm h).trans (map_smul e.symm _ _) }
    1 fun a => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
      refine (e.symm.norm_map _).trans_le ?_
      exact ((rep F hD a).val.le_opNorm _).trans
        (mul_le_mul (norm_rep_le F hD a) (norm_state_inclusion F hD x).le (norm_nonneg _)
          (norm_nonneg _))

def modelInclusion : H1.V →L[ℂ] (stinespring F hD).V :=
  (essential F hD).subtypeL.comp e.toLinearIsometry.toContinuousLinearMap

omit [IsTopologicalGroup G] in
theorem modelInclusion_apply (y : H1.V) :
    modelInclusion F hD H1 e y = ((e y : essential F hD) : (M).V) := rfl

omit [IsTopologicalGroup G] in
theorem modelInclusion_sourceMap (a : A) (x : H.module.hilbert.V) :
    modelInclusion F hD H1 e (sourceMap F hD H1 e a x) =
      (rep F hD a).val (baseIsometry F hD x) :=
  (congrArg (essential F hD).subtypeL (e.apply_symm_apply (sourceValue F hD a x))).trans rfl

def targetMap (a : A) : H1.V →L[ℂ] H.module.hilbert.V :=
  (baseProjection F hD).comp ((rep F hD a).val.comp (modelInclusion F hD H1 e))

omit [IsTopologicalGroup G] in
theorem targetMap_apply (a : A) (y : H1.V) :
    targetMap F hD H1 e a y =
      baseProjection F hD ((rep F hD a).val (modelInclusion F hD H1 e y)) := rfl

end Bost.Amenable.HigsonKasparov.ProperExtension
