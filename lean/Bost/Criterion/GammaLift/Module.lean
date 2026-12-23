module

public import Bost.Criterion.GammaLift.Sections

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] {A : Obj.{u} ℂ G}
  (E : EquivariantHilbertModule A.alg.action)

def valuePost (g : G) : C₀(Y, E.hilbert.V) →L[ℂ] C₀(Y, E.hilbert.V) :=
  Suspension.constField (E.act g).toLinearIsometry.toContinuousLinearMap

def translateSection {V : Type*} [NormedAddCommGroup V] (g : G) (v : C₀(Y, V)) : C₀(Y, V) :=
  v.comp (Homeomorph.smul g⁻¹).toCocompactMap

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem norm_translateSection_le {V : Type*} [NormedAddCommGroup V] (g : G) (v : C₀(Y, V)) :
    ‖translateSection g v‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun y =>
    BoundedContinuousFunction.norm_coe_le_norm v.toBCF (g⁻¹ • y)

omit [SecondCountableTopology Y] in
theorem continuous_translateSection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : C₀(Y, V)) : Continuous fun g : G => translateSection g v := by
  let S : Submodule ℂ C₀(Y, V) :=
    { carrier := {w | Continuous fun g : G => translateSection g w}
      zero_mem' := by
        change Continuous fun g : G => translateSection g (0 : C₀(Y, V))
        exact continuous_const (y := (0 : C₀(Y, V)))
      add_mem' := fun ha hb => ha.add hb
      smul_mem' := fun r _ ha => ha.const_smul r }
  have hS : IsClosed (S : Set C₀(Y, V)) := by
    refine isClosed_of_closure_subset fun w hw => ?_
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨e, he, hsub⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hw e he
    refine ⟨fun g => translateSection g z, hz, fun g => hsub ?_⟩
    rw [dist_eq_norm] at hd ⊢
    have h : translateSection g w - translateSection g z = translateSection g (w - z) := rfl
    rw [h]
    exact (norm_translateSection_le g _).trans_lt hd
  have hgen : Submodule.span ℂ {p : C₀(Y, V) | ∃ x ∈ (univ : Set V), ∃ f h : C₀(Y, ℂ),
      Suspension.weighted (f * star h) x = p} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, -, f, h, rfl⟩
    change Continuous fun g : G => translateSection g (Suspension.weighted (f * star h) x)
    let L : C₀(Y, ℂ) →L[ℂ] C₀(Y, V) :=
      Suspension.constField (ContinuousLinearMap.toSpanSingleton ℂ x)
    have h1 : Continuous fun g : G => zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ) g
        (f * star h) := IsometricAction.StronglyContinuous.continuous_orbit _
    exact (L.continuous.comp h1 :)
  have hd := (Suspension.dense_weighted (𝕜 := ℂ) (Y := Y) (V := V) dense_univ).mono
    (SetLike.coe_subset_coe.mpr hgen)
  have h : v ∈ (S : Set C₀(Y, V)) := hS.closure_eq ▸ hd v
  exact h

def sectionModuleMap (g : G) (v : C₀(Y, E.hilbert.V)) : C₀(Y, E.hilbert.V) :=
  valuePost E g (translateSection g v)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem sectionModuleMap_apply (g : G) (v : C₀(Y, E.hilbert.V)) (y : Y) :
    sectionModuleMap E g v y = E.act g (v (g⁻¹ • y)) := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem norm_sectionModuleMap_le (g : G) (v : C₀(Y, E.hilbert.V)) :
    ‖sectionModuleMap E g v‖ ≤ ‖v‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun y => ?_
  change ‖sectionModuleMap E g v y‖ ≤ ‖v‖
  rw [sectionModuleMap_apply, LinearIsometryEquiv.norm_map]
  exact BoundedContinuousFunction.norm_coe_le_norm v.toBCF _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem sectionModuleMap_one (v : C₀(Y, E.hilbert.V)) : sectionModuleMap E 1 v = v :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [sectionModuleMap_apply, inv_one, one_smul, E.act_one]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem sectionModuleMap_mul (g h : G) (v : C₀(Y, E.hilbert.V)) :
    sectionModuleMap E (g * h) v = sectionModuleMap E g (sectionModuleMap E h v) :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [sectionModuleMap_apply, sectionModuleMap_apply, sectionModuleMap_apply, mul_inv_rev,
      mul_smul, E.act_mul]

def sectionModuleEquiv (g : G) : C₀(Y, E.hilbert.V) ≃ₗᵢ[ℂ] C₀(Y, E.hilbert.V) where
  toFun := sectionModuleMap E g
  invFun := sectionModuleMap E g⁻¹
  left_inv v := by rw [← sectionModuleMap_mul, inv_mul_cancel, sectionModuleMap_one]
  right_inv v := by rw [← sectionModuleMap_mul, mul_inv_cancel, sectionModuleMap_one]
  map_add' v w := ZeroAtInftyContinuousMap.ext fun y => map_add (E.act g) _ _
  map_smul' r v := ZeroAtInftyContinuousMap.ext fun y => map_smul (E.act g) r _
  norm_map' v := by
    change ‖sectionModuleMap E g v‖ = ‖v‖
    refine le_antisymm (norm_sectionModuleMap_le E g v) ?_
    have h := norm_sectionModuleMap_le E g⁻¹ (sectionModuleMap E g v)
    rwa [← sectionModuleMap_mul, inv_mul_cancel, sectionModuleMap_one] at h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem sectionModuleEquiv_apply (g : G) (v : C₀(Y, E.hilbert.V)) (y : Y) :
    sectionModuleEquiv E g v y = E.act g (v (g⁻¹ • y)) := rfl

def sectionModule : EquivariantHilbertModule (sectionAlgebra (Y := Y) A).action where
  hilbert := Suspension.c0Module A.admissible.2.1 E.hilbert Y
  act := sectionModuleEquiv E
  act_one := sectionModuleMap_one E
  act_mul := sectionModuleMap_mul E
  act_right g v b := ZeroAtInftyContinuousMap.ext fun y => by
    change E.act g (E.hilbert.right ((show C₀(Y, A.alg.carrier) from b) (g⁻¹ • y))
        (v (g⁻¹ • y))) =
      E.hilbert.right (sectionAction A g (show C₀(Y, A.alg.carrier) from b) y)
        (E.act g (v (g⁻¹ • y)))
    rw [sectionAction_apply, E.act_right]
  act_inner g v w := ZeroAtInftyContinuousMap.ext fun y => by
    change E.hilbert.inner (E.act g (v (g⁻¹ • y))) (E.act g (w (g⁻¹ • y))) =
      sectionAction A g (Suspension.inner0 E.hilbert Y v w) y
    rw [sectionAction_apply, E.act_inner]
    rfl

omit [SecondCountableTopology Y] in
theorem sectionModule_continuous [E.StronglyContinuous] :
    (sectionModule (Y := Y) E).StronglyContinuous where
  continuous_orbit v := by
    have h1 : Continuous fun g : G => translateSection g (show C₀(Y, E.hilbert.V) from v) :=
      continuous_translateSection _
    have h2 : Continuous fun p : G × C₀(Y, E.hilbert.V) => valuePost E p.1 p.2 := by
      refine continuous_prod_of_continuous_lipschitzWith' (fun p => valuePost E p.1 p.2) 1
        (fun g => LipschitzWith.of_dist_le_mul fun v w => ?_) fun v => ?_
      · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
        change ‖E.act g ((v - w) y)‖ ≤ ‖v - w‖
        rw [LinearIsometryEquiv.norm_map]
        exact BoundedContinuousFunction.norm_coe_le_norm (v - w).toBCF _
      · exact Suspension.continuous_of_lipschitz_family (fun g x => E.act g x) 1 zero_le_one
          (fun g x y => by rw [one_mul, ← map_sub, (E.act g).norm_map])
          (fun x => EquivariantHilbertModule.StronglyContinuous.continuous_orbit x) v _
          fun _ _ => rfl
    exact (h2.comp (continuous_id.prodMk h1) :)

end Bost.Criterion.GammaLift
