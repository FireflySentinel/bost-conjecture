module

public import Bost.Criterion.GammaLift.Represent
public import Bost.Criterion.GammaLift.Compress
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty CStarAlgebra ComplexOrder

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1) (W : CocompactSubspace G (Z × P.space))
  (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
    (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0)
  {C : Type u} [NonUnitalCStarAlgebra C] [TopologicalSpace.SeparableSpace C]
  (N : CoeffSubmodule (Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z) C)
  (β : IsometricAction ℂ G C)
  (hβ : ∀ (g : G) (x : C), N.coeff (β g x) = sectionAction P.obj g (N.coeff x))
  (hN : N.vectors = supportedVectors P W c.E)

local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)

include hN in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem restrictedMap_mem (g : G) (v : H₁) (hv : v ∈ N.vectors) :
    sectionModuleMap c.E g v ∈ N.vectors := by
  rw [hN] at hv ⊢
  exact supportedVectors_act P W c.E g v hv

def restrictedAct (g : G) : N.module.V ≃ₗᵢ[ℂ] N.module.V where
  toFun v := ⟨sectionModuleMap c.E g v.1, restrictedMap_mem P c W N hN g v.1 v.2⟩
  invFun v := ⟨sectionModuleMap c.E g⁻¹ v.1, restrictedMap_mem P c W N hN g⁻¹ v.1 v.2⟩
  left_inv v := Subtype.ext ((sectionModuleEquiv (Y := Z) c.E g).left_inv v.1)
  right_inv v := Subtype.ext ((sectionModuleEquiv (Y := Z) c.E g).right_inv v.1)
  map_add' v w := Subtype.ext ((sectionModuleEquiv (Y := Z) c.E g).map_add v.1 w.1)
  map_smul' r v := Subtype.ext ((sectionModuleEquiv (Y := Z) c.E g).map_smul r v.1)
  norm_map' v := (sectionModuleEquiv (Y := Z) c.E g).norm_map v.1

def restrictedModule : EquivariantHilbertModule β where
  hilbert := N.module
  act := restrictedAct P c W N hN
  act_one v := Subtype.ext (sectionModuleMap_one c.E v.1)
  act_mul g h v := Subtype.ext (sectionModuleMap_mul c.E g h v.1)
  act_right g v b := Subtype.ext (by
    change sectionModuleMap c.E g
        ((Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z).right (N.coeff b) v.1) =
      (Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z).right (N.coeff (β g b))
        (sectionModuleMap c.E g v.1)
    rw [hβ]
    exact (sectionModule (Y := Z) c.E).act_right g v.1 (N.coeff b))
  act_inner g v w := N.coeff_injective
    ((N.coeff_pair ⟨_, restrictedMap_mem P c W N hN g v.1 v.2⟩
        ⟨_, restrictedMap_mem P c W N hN g w.1 w.2⟩).trans
      (((sectionModule (Y := Z) c.E).act_inner g v.1 w.1).trans
        ((congrArg (sectionAction P.obj g) (N.coeff_pair v w)).symm.trans (hβ g _).symm)))

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem restrictedModule_continuous :
    (restrictedModule P c W N β hβ hN).StronglyContinuous where
  continuous_orbit v := by
    have : c.E.StronglyContinuous := c.continuous_module
    refine Continuous.subtype_mk ?_ _
    exact (sectionModule_continuous (Y := Z) c.E).continuous_orbit v.1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem separableSpace_restricted : TopologicalSpace.SeparableSpace N.module.V := by
  have := P.obj.admissible.2.2
  have : TopologicalSpace.SeparableSpace H₀ :=
    c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
  have := UniformSpace.secondCountable_of_separable H₀
  change TopologicalSpace.SeparableSpace N.vectors
  infer_instance

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem countablyGenerated_restricted : N.module.CountablyGenerated := by
  let : PartialOrder C := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C := CStarAlgebra.spectralOrderedRing _
  have := separableSpace_restricted P c N
  exact N.module.countablyGenerated_of_separableSpace

include hN in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem adjointable_mem (T : c.E.hilbert.adjointable) (v : H₁) (hv : v ∈ N.vectors)
    (w : H₁) (hw : ∀ y, ∃ y' : Z, y' = y ∧ w y = T.val (v y)) : w ∈ N.vectors := by
  rw [hN] at hv ⊢
  intro y h hh
  obtain ⟨_, -, he⟩ := hw y
  rw [he]
  have h1 := congrArg (fun a : c.E.hilbert.adjointable => a.val (v y))
    (central_commute P c.E.hilbert h T)
  change c.E.hilbert.right (P.centerHom h) (T.val (v y)) =
    T.val (c.E.hilbert.right (P.centerHom h) (v y)) at h1
  rw [h1, hv y h hh, map_zero]

include hN in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem grading_mem (v : H₁) (hv : v ∈ N.vectors) :
    (liftGrading (Z := Z) c).val v ∈ N.vectors :=
  adjointable_mem P c W N hN c.grading v hv _ fun y => ⟨y, rfl, rfl⟩

include hn hN in
omit [T2Space G] [TopologicalSpace.SeparableSpace C] in
theorem operator_mem (v : H₁) (hv : v ∈ N.vectors) :
    (sharpClass μ c κ hess hsa hn).operator.val v ∈ N.vectors := by
  rw [hN] at hv ⊢
  intro y h hh
  have h0 := sharpClass_operator_apply μ c κ hess hsa hn v y
  change c.E.hilbert.right (P.centerHom h)
    ((show H₁ from (sharpClass μ c κ hess hsa hn).operator.val v) y) = 0
  rw [h0]
  have h1 := congrArg (fun a : c.E.hilbert.adjointable => a.val (v y))
    (central_commute P c.E.hilbert h (sharp μ c κ hess hsa y))
  change c.E.hilbert.right (P.centerHom h) ((sharp μ c κ hess hsa y).val (v y)) =
    (sharp μ c κ hess hsa y).val (c.E.hilbert.right (P.centerHom h) (v y)) at h1
  rw [h1, hv y h hh, map_zero]

def restrictedGrading : N.module.adjointable :=
  ⟨N.restrictCLM (liftGrading (Z := Z) c).val (grading_mem P c W N hN),
    N.restrictCLM (liftGrading (Z := Z) c).val (grading_mem P c W N hN),
    N.isAdjoint_restrictCLM (Suspension.isAdjoint_field P.obj.admissible.2.1
      (T := BoundedContinuousFunction.const Z c.grading.val)
      (S := BoundedContinuousFunction.const Z c.grading.val) fun _ => by
        have h := c.E.hilbert.isAdjoint_star c.grading
        rwa [c.grading_star] at h) _ _⟩

def restrictedOperator : N.module.adjointable :=
  ⟨N.restrictCLM (sharpClass μ c κ hess hsa hn).operator.val
      (operator_mem μ P c κ hess hsa hn W N hN),
    N.restrictCLM (sharpClass μ c κ hess hsa hn).operator.val
      (operator_mem μ P c κ hess hsa hn W N hN),
    N.isAdjoint_restrictCLM (by
      intro x z
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change c.E.hilbert.inner
          ((show H₁ from (sharpClass μ c κ hess hsa hn).operator.val x) y)
          ((show H₁ from z) y) =
        c.E.hilbert.inner ((show H₁ from x) y)
          ((show H₁ from (sharpClass μ c κ hess hsa hn).operator.val z) y)
      rw [sharpClass_operator_apply, sharpClass_operator_apply]
      have h := c.E.hilbert.isAdjoint_star (sharp μ c κ hess hsa y)
      rw [(isSelfAdjoint_sharp μ c κ hess hsa y).star_eq] at h
      exact h _ _) _ _⟩

include hN in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem multiplier_vectors (K : C₀(Z × P.space, ℂ)) (v : H₁) (hv : v ∈ N.vectors) :
    (multiplier P c.E.hilbert K).val v ∈ N.vectors := by
  rw [hN] at hv ⊢
  exact multiplier_mem P W c.E K v hv

def action (k : C₀(W, ℂ)) : N.module.V →L[ℂ] N.module.V :=
  N.restrictCLM (multiplier P c.E.hilbert (extension P W k)).val
    (multiplier_vectors P c W N hN _)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem action_eq (k : C₀(W, ℂ)) (K : C₀(Z × P.space, ℂ))
    (hK : ∀ x : W, K (x : Z × P.space) = k x) (v : N.module.V) :
    (action P c W N hN k v).1 = (multiplier P c.E.hilbert K).val v.1 := by
  refine multiplier_eq_of_eqOn P W c.E (extension P W k) K (fun x hx => ?_) v.1 (hN ▸ v.2)
  rw [extension_apply P W k ⟨x, hx⟩, hK ⟨x, hx⟩]

def representation : C₀(W, ℂ) →ₙₐ[ℂ] (N.module.V →L[ℂ] N.module.V) where
  toFun := action P c W N hN
  map_smul' r k := ContinuousLinearMap.ext fun v => Subtype.ext (by
    have h := action_eq P c W N hN (r • k) (r • extension P W k) (fun x => by
      change r * extension P W k x = r * k x
      rw [extension_apply]) v
    refine h.trans (ZeroAtInftyContinuousMap.ext fun y => ?_)
    change c.E.hilbert.right (P.centerHom (slice y (r • extension P W k))) (v.1 y) =
      r • c.E.hilbert.right (P.centerHom (slice y (extension P W k))) (v.1 y)
    rw [map_smul, map_smul, map_smul]
    rfl)
  map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext (by
    refine (action_eq P c W N hN 0 0 (fun _ => rfl) v).trans
      (ZeroAtInftyContinuousMap.ext fun y => ?_)
    change c.E.hilbert.right (P.centerHom (slice y (0 : C₀(Z × P.space, ℂ)))) (v.1 y) = 0
    rw [map_zero, map_zero, map_zero]
    rfl)
  map_add' k l := ContinuousLinearMap.ext fun v => Subtype.ext (by
    refine (action_eq P c W N hN (k + l) (extension P W k + extension P W l) (fun x => by
      change extension P W k x + extension P W l x = k x + l x
      rw [extension_apply, extension_apply]) v).trans (ZeroAtInftyContinuousMap.ext fun y => ?_)
    change c.E.hilbert.right (P.centerHom (slice y (extension P W k + extension P W l)))
        (v.1 y) =
      c.E.hilbert.right (P.centerHom (slice y (extension P W k))) (v.1 y) +
        c.E.hilbert.right (P.centerHom (slice y (extension P W l))) (v.1 y)
    rw [map_add, map_add, map_add]
    rfl)
  map_mul' k l := ContinuousLinearMap.ext fun v => Subtype.ext (by
    refine (action_eq P c W N hN (k * l) (extension P W k * extension P W l) (fun x => by
      change extension P W k x * extension P W l x = k x * l x
      rw [extension_apply, extension_apply]) v).trans (ZeroAtInftyContinuousMap.ext fun y => ?_)
    change c.E.hilbert.right (P.centerHom (slice y (extension P W k * extension P W l)))
        (v.1 y) =
      c.E.hilbert.right (P.centerHom (slice y (extension P W k)))
        (c.E.hilbert.right (P.centerHom (slice y (extension P W l))) (v.1 y))
    have h : slice y (extension P W k * extension P W l) =
        slice y (extension P W l) * slice y (extension P W k) := by
      rw [map_mul, mul_comm]
    rw [h, map_mul, c.E.hilbert.right_mul])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem representation_apply (k : C₀(W, ℂ)) (v : N.module.V) (y : Z) :
    (show H₁ from (representation P c W N hN k v).1) y =
      c.E.hilbert.right (P.centerHom (slice y (extension P W k))) (v.1 y) := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem representation_isAdjoint (k : C₀(W, ℂ)) :
    N.module.IsAdjoint (representation P c W N hN k) (representation P c W N hN (star k)) := by
  intro x z
  refine N.coeff_injective ((N.coeff_pair (representation P c W N hN k x) z).trans
    (Eq.trans ?_ (N.coeff_pair x (representation P c W N hN (star k) z)).symm))
  have h1 : (representation P c W N hN (star k) z).1 =
      (multiplier P c.E.hilbert (star (extension P W k))).val z.1 :=
    action_eq P c W N hN (star k) (star (extension P W k)) (fun y => by
      change star (extension P W k y) = star (k y)
      rw [extension_apply]) z
  change (Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z).inner
      ((multiplier P c.E.hilbert (extension P W k)).val x.1) z.1 =
    (Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z).inner x.1
      (representation P c W N hN (star k) z).1
  rw [h1]
  have h := Suspension.isAdjoint_field P.obj.admissible.2.1
    (T := centralFamily P c.E.hilbert (extension P W k))
    (S := centralFamily P c.E.hilbert (star (extension P W k))) fun y => by
      change c.E.hilbert.IsAdjoint (central P c.E.hilbert (slice y (extension P W k))).val
        (central P c.E.hilbert (slice y (star (extension P W k)))).val
      rw [slice_star]
      exact isAdjoint_central P c.E.hilbert (slice y (extension P W k))
  exact h x.1 z.1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace.SeparableSpace C] in
theorem norm_representation_le (k : C₀(W, ℂ)) : ‖representation P c W N hN k‖ ≤ ‖k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) fun v => ?_
  change ‖(multiplier P c.E.hilbert (extension P W k)).val v.1‖ ≤ ‖k‖ * ‖v.1‖
  exact norm_multiplier_extension_le P W c.E k v.1 (hN ▸ v.2)

end Bost.Criterion.GammaLift
