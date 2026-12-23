module

public import Bost.Criterion.GammaLift.SectionInverse
public import Bost.Criterion.Gamma.TensorCentral

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Haar Criterion.Gamma
  Bost.Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {Z : CocompactSubspace G S} (P : ProperSupportedObject.{max u v,v} G)

local notation "Dz" => spaceObj (G := G) ℂ Z

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def rightConst (g : C₀(P.space, ℂ)) (v : C₀(Z, P.obj.alg.carrier)) :
    C₀(Z, P.obj.alg.carrier) where
  toFun y := v y * P.centerHom g
  continuous_toFun := v.continuous.mul continuous_const
  zero_at_infty' := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty v).mul_const (P.centerHom g)
    rwa [zero_mul] at h

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem tensor_center_sectionTensor (g : C₀(P.space, ℂ))
    (x : ((Dz).tensor P.obj).alg.carrier) :
    sectionTensor Z P.obj (((tensorCentralAction P Dz).hom g).fst x) =
      rightConst P g (sectionTensor Z P.obj x) := by
  have hcont (f : ((Dz).tensor P.obj).alg.carrier →⋆ₙₐ[ℂ] C₀(Z, P.obj.alg.carrier)) :
      Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun w =>
      (NonUnitalStarAlgHom.norm_apply_le f w).trans_eq (one_mul _).symm
  have hr : Continuous fun v : C₀(Z, P.obj.alg.carrier) => rightConst P g v := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖P.centerHom g‖₊) fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, coe_nnnorm,
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun y => ?_
    change ‖a y * P.centerHom g - b y * P.centerHom g‖ ≤ ‖P.centerHom g‖ * ‖a - b‖
    rw [← sub_mul, mul_comm ‖P.centerHom g‖]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (a - b).toBCF y
  let A : ((Dz).tensor P.obj).alg.carrier →L[ℂ] ((Dz).tensor P.obj).alg.carrier :=
    ((tensorCentralAction P Dz).hom g).fst
  let F : ((Dz).tensor P.obj).alg.carrier →L[ℂ] C₀(Z, P.obj.alg.carrier) :=
    ⟨{ toFun := sectionTensor Z P.obj
       map_add' := map_add _
       map_smul' := fun r a => map_smul _ r a }, hcont _⟩
  have h : (fun x => F (A x)) = fun x => rightConst P g (F x) := by
    have h0 : Continuous fun x => F (A x) := F.continuous.comp A.continuous
    have h1 : Continuous fun x => rightConst P g (F x) := hr.comp F.continuous
    have he (b : C₀(Z, ℂ)) (d : P.obj.alg.carrier) :
        F (A (shrinkUp (minimalElementary b d))) =
          rightConst P g (F (shrinkUp (minimalElementary b d))) := by
      have ha : A (shrinkUp (minimalElementary b d)) =
          shrinkUp (minimalElementary b (P.centerHom g * d)) := by
        change tensorCenter P Dz g (tensorUp P Dz (minimalElementary b d)) = _
        exact (tensorCenter_up P Dz g _).trans
          (congrArg (tensorUp P Dz) (centerOp_elementary P Dz g b d))
      rw [ha]
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change sectionTensor Z P.obj (shrinkUp (minimalElementary b (P.centerHom g * d))) y =
        sectionTensor Z P.obj (shrinkUp (minimalElementary b d)) y * P.centerHom g
      rw [sectionTensor_elementary, sectionTensor_elementary, smul_mul_assoc,
        (P.central g d).eq]
    funext x
    have key : (F.comp A : _ →L[ℂ] C₀(Z, P.obj.alg.carrier)) x = rightConst P g (F x) := by
      let R : C₀(Z, P.obj.alg.carrier) →L[ℂ] C₀(Z, P.obj.alg.carrier) :=
        ⟨{ toFun := rightConst P g
           map_add' := fun a b => ZeroAtInftyContinuousMap.ext fun y => add_mul _ _ _
           map_smul' := fun r a => ZeroAtInftyContinuousMap.ext fun y => smul_mul_assoc _ _ _ },
          hr⟩
      exact DFunLike.congr_fun (tensor_clm_ext (F.comp A) (R.comp F) fun b d => he b d) x
    exact key
  exact congrFun h x

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem tensor_center_sectionInverse (g : C₀(P.space, ℂ))
    (v : C₀(Z, P.obj.alg.carrier)) :
    ((tensorCentralAction P Dz).hom g).fst ((sectionInverse Z P.obj).toHom v) =
      (sectionInverse Z P.obj).toHom (rightConst P g v) := by
  refine (sectionTensor_bijective Z P.obj).1 ?_
  have h (w : C₀(Z, P.obj.alg.carrier)) :
      sectionTensor Z P.obj ((sectionInverse Z P.obj).toHom w) = w :=
    DFunLike.congr_fun (congrArg EquivHom.toHom (sectionHom_inverse Z P.obj)) w
  exact (tensor_center_sectionTensor P g _).trans
    ((congrArg (rightConst P g) (h v)).trans (h _).symm)

end Bost.Criterion.GammaLift
