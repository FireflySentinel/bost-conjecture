module

public import Bost.KK.SuspensionModule
public import Bost.KK.Object
public import Definitions.LocallyCompact.C0Action

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] (A : Obj.{u} ℂ G)

def coeffPost (g : G) : C₀(Y, A.alg.carrier) →L[ℂ] C₀(Y, A.alg.carrier) :=
  Suspension.constField
    (LinearMap.mkContinuous
      { toFun := A.alg.action g
        map_add' := map_add (A.alg.action g)
        map_smul' := A.alg.action.smul_toMonoidHom g } 1 fun a => by
        rw [one_mul]
        exact (A.alg.action.norm_toMonoidHom g a).le)

def sectionEquiv (g : G) : C₀(Y, A.alg.carrier) ≃+* C₀(Y, A.alg.carrier) where
  toFun f := coeffPost A g (translateZeroAtInfty g f)
  invFun f := coeffPost A g⁻¹ (translateZeroAtInfty g⁻¹ f)
  left_inv f := ZeroAtInftyContinuousMap.ext fun y => by
    change A.alg.action g⁻¹ (A.alg.action g (f (g⁻¹ • (g⁻¹)⁻¹ • y))) = f y
    rw [inv_inv, inv_smul_smul, ← IsometricAction.mul_apply, inv_mul_cancel,
      IsometricAction.one_apply]
  right_inv f := ZeroAtInftyContinuousMap.ext fun y => by
    change A.alg.action g (A.alg.action g⁻¹ (f ((g⁻¹)⁻¹ • g⁻¹ • y))) = f y
    rw [inv_inv, smul_inv_smul, ← IsometricAction.mul_apply, mul_inv_cancel,
      IsometricAction.one_apply]
  map_mul' f f' := ZeroAtInftyContinuousMap.ext fun y => map_mul (A.alg.action g) _ _
  map_add' f f' := ZeroAtInftyContinuousMap.ext fun y => map_add (A.alg.action g) _ _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] in
theorem sectionEquiv_apply (g : G) (f : C₀(Y, A.alg.carrier)) (y : Y) :
    sectionEquiv A g f y = A.alg.action g (f (g⁻¹ • y)) := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem norm_sectionEquiv_le (g : G) (f : C₀(Y, A.alg.carrier)) : ‖sectionEquiv A g f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun y => ?_
  change ‖sectionEquiv A g f y‖ ≤ ‖f‖
  rw [sectionEquiv_apply, IsometricAction.norm_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _

def sectionAction : IsometricAction ℂ G C₀(Y, A.alg.carrier) where
  toMonoidHom :=
    { toFun := sectionEquiv A
      map_one' := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun y => by
        rw [sectionEquiv_apply, inv_one, one_smul, IsometricAction.one_apply]
        rfl
      map_mul' := fun g h => RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun y => by
        change sectionEquiv A (g * h) f y = sectionEquiv A g (sectionEquiv A h f) y
        rw [sectionEquiv_apply, sectionEquiv_apply, sectionEquiv_apply, mul_inv_rev, mul_smul,
          IsometricAction.mul_apply] }
  norm_toMonoidHom g f := by
    change ‖sectionEquiv A g f‖ = ‖f‖
    refine le_antisymm (norm_sectionEquiv_le A g f) ?_
    have h1 := norm_sectionEquiv_le A g⁻¹ (sectionEquiv A g f)
    have h2 : sectionEquiv A g⁻¹ (sectionEquiv A g f) = f := (sectionEquiv A g).left_inv f
    rwa [h2] at h1
  smul_toMonoidHom g r f := ZeroAtInftyContinuousMap.ext fun y =>
    A.alg.action.smul_toMonoidHom g r _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] in
theorem sectionAction_apply (g : G) (f : C₀(Y, A.alg.carrier)) (y : Y) :
    sectionAction A g f y = A.alg.action g (f (g⁻¹ • y)) := sectionEquiv_apply A g f y

instance sectionAction_continuous : (sectionAction (Y := Y) A).StronglyContinuous where
  continuous_orbit f := by
    have := A.continuous
    have h1 : Continuous fun g : G => translateZeroAtInfty g f :=
      IsometricAction.StronglyContinuous.continuous_orbit
        (α := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := A.alg.carrier)) f
    have hn (g : G) (v : C₀(Y, A.alg.carrier)) : ‖coeffPost A g v‖ ≤ ‖v‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun y => ?_
      change ‖A.alg.action g (v y)‖ ≤ ‖v‖
      rw [IsometricAction.norm_apply]
      exact BoundedContinuousFunction.norm_coe_le_norm v.toBCF _
    have h2 : Continuous fun p : G × C₀(Y, A.alg.carrier) => coeffPost A p.1 p.2 := by
      refine continuous_prod_of_continuous_lipschitzWith' (fun p => coeffPost A p.1 p.2) 1
        (fun g => LipschitzWith.of_dist_le_mul fun v w => ?_) fun v => ?_
      · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
        exact hn g (v - w)
      · exact Suspension.continuous_of_lipschitz_family (fun g a => A.alg.action g a) 1
          zero_le_one (fun g x y => by
            rw [one_mul, ← map_sub, IsometricAction.norm_apply])
          (fun a => IsometricAction.StronglyContinuous.continuous_orbit a) v _ fun _ _ => rfl
    exact (h2.comp (continuous_id.prodMk h1) :)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] in
theorem sectionAction_star (g : G) (f : C₀(Y, A.alg.carrier)) :
    sectionAction A g (star f) = star (sectionAction A g f) := by
  have := A.admissible.1
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  rw [ZeroAtInftyContinuousMap.star_apply, sectionAction_apply, sectionAction_apply,
    ZeroAtInftyContinuousMap.star_apply]
  exact IsometricAction.PreservesStar.map_star g _

def sectionAlgebra : GAlgebra.{u} ℂ G where
  carrier := C₀(Y, A.alg.carrier)
  action := sectionAction A

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem sectionAlgebra_admissible : (sectionAlgebra (Y := Y) A).Admissible := by
  have := A.admissible.1
  have := A.admissible.2.2
  have := UniformSpace.secondCountable_of_separable A.alg.carrier
  refine ⟨⟨fun g f => sectionAction_star A g f⟩, Suspension.isCStar_c0 A.admissible.2.1,
    inferInstanceAs (TopologicalSpace.SeparableSpace C₀(Y, A.alg.carrier))⟩

def sectionObj : Obj.{u} ℂ G where
  alg := sectionAlgebra (Y := Y) A
  admissible := sectionAlgebra_admissible A
  continuous := sectionAction_continuous A

end Bost.Criterion.GammaLift
