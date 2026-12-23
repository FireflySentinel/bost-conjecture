module

public import Bost.KK.Complexify.ClassMap
public import Bost.KK.Suspension

public noncomputable section
open scoped ZeroAtInfty unitInterval
open Complex Topology Filter

namespace Bost.KK.Complexify

open Existence Analytic ZeroAtInftyContinuousMap

universe u v

set_option backward.isDefEq.respectTransparency false

section C0
variable {S A B : Type*} [TopologicalSpace S]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [NonUnitalCStarAlgebra B] (R : RealForm A B)

@[expose] def c0Along {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (hf : Continuous f) (h0 : f 0=0) (p : C₀(S,E)) : C₀(S,F) :=
  ⟨⟨fun s => f (p s),hf.comp p.continuous⟩,h0 ▸ (hf.tendsto 0).comp (zero_at_infty p)⟩

theorem c0Norm_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : C₀(S,E)} {q : C₀(S,F)} (h : ∀ s, ‖p s‖=‖q s‖) : ‖p‖=‖q‖ := by
  rw [←norm_toBCF_eq_norm (f:=p),←norm_toBCF_eq_norm (f:=q)]
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      (fun s => (h s).trans_le (q.toBCF.norm_coe_le_norm s))
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      (fun s => (h s).symm.trans_le (p.toBCF.norm_coe_le_norm s))

@[expose] def c0Incl : C₀(S,A) →⋆ₙₐ[ℝ] C₀(S,B) where
  toFun := c0Along R.ι (AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι).continuous (map_zero R.ι)
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero R.ι
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_add R.ι _ _
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_smul R.ι _ _
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_mul R.ι _ _
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => map_star R.ι _

@[expose] def c0Part (F : B →L[ℝ] A) : C₀(S,B) →L[ℝ] C₀(S,A) :=
  let g := c0Along (S:=S) F F.continuous (map_zero F)
  LinearMap.mkContinuous
    { toFun := g
      map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_add F _ _
      map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => map_smul F _ _ }
    ‖F‖ (fun p => by
      change ‖g p‖ ≤ ‖F‖ * ‖p‖
      rw [←norm_toBCF_eq_norm (f:=g p)]
      apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      intro s
      change ‖F (p s)‖ ≤ ‖F‖*‖p‖
      have hp : ‖p s‖ ≤ ‖p‖ := by
        rw [←norm_toBCF_eq_norm]
        exact p.toBCF.norm_coe_le_norm s
      exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))

@[expose] def c0RealForm : RealForm C₀(S,A) C₀(S,B) where
  ι := c0Incl R
  norm_ι _ := c0Norm_eq fun _ => R.norm_ι _
  re := c0Part R.re
  im := c0Part R.im
  re_ι _ := ZeroAtInftyContinuousMap.ext fun _ => R.re_ι _
  im_ι _ := ZeroAtInftyContinuousMap.ext fun _ => R.im_ι _
  re_I _ := ZeroAtInftyContinuousMap.ext fun _ => R.re_I _
  im_I _ := ZeroAtInftyContinuousMap.ext fun _ => R.im_I _
  decompose _ := ZeroAtInftyContinuousMap.ext fun _ => R.decompose _
  norm_conj _ := c0Norm_eq fun _ => R.norm_conj _

end C0

section Susp
open Statement
attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Obj.{u} ℝ G} {Y : Obj.{u} ℂ G}
  (R : RealForm X.alg.carrier Y.alg.carrier) (h : IsCompat (asData R) X.alg.action Y.alg.action)

def suspRealForm (m : ℕ) : RealForm (X.suspN m).alg.carrier (Y.suspN m).alg.carrier := c0RealForm R

include h in
theorem suspRealForm_compat (m : ℕ) :
    IsCompat (asData (suspRealForm R m)) (X.suspN m).alg.action (Y.suspN m).alg.action :=
  fun g f => ZeroAtInftyContinuousMap.ext fun s =>
    h g ((show C₀(openCube m,X.alg.carrier) from f) s)
end Susp

end Bost.KK.Complexify
