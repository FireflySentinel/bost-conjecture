module

public import Bost.Criterion.GammaLift.RestrictedCycle
public import Bost.KK.Excision.Essential

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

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

local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)
local notation "NI" => idealSubmodule P W c.E
local notation "ND" => sectionSubmodule P W c.E

instance supportedObj_separable : TopologicalSpace.SeparableSpace (supportedObj (Y := Z) P W).alg.carrier :=
  (supportedObj (Y := Z) P W).admissible.2.2

instance sectionCarrier_separable : TopologicalSpace.SeparableSpace C₀(Z, P.obj.alg.carrier) :=
  (sectionObj (Y := Z) P.obj).admissible.2.2

def idealCycle : (spaceObj ℂ W).Cycle (supportedObj P W) where
  toKasparovCycle := restrictedCycle μ P c κ hess hsa hn W hW NI
    (supportedObj P W).alg.action (fun _ _ => rfl) rfl
  continuous_domain := (spaceObj ℂ W).continuous
  continuous_codomain := (supportedObj (Y := Z) P W).continuous
  continuous_module := restrictedModule_continuous P c W NI
    (supportedObj P W).alg.action (fun _ _ => rfl) rfl
  continuous_equivariance_defect k := by
    have h (g : G) : (restrictedModule P c W NI (supportedObj P W).alg.action
        (fun _ _ => rfl) rfl).translateMap g
          (restrictedOperator μ P c κ hess hsa hn W NI rfl).val =
        (restrictedOperator μ P c κ hess hsa hn W NI rfl).val := by
      refine ContinuousLinearMap.ext fun v => Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
      change c.E.act g (sharpField μ P c κ hess hsa hn
          (sectionModuleMap c.E g⁻¹ v.1) (g⁻¹ • y)) = sharpField μ P c κ hess hsa hn v.1 y
      rw [sharpField_apply, sharpField_apply, ← translate_sharp μ c κ hess hsa g y]
      change c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ (v.1 (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val (c.E.act g⁻¹ (v.1 y)))
      rw [inv_inv, smul_inv_smul]
    let τ (g : G) : (NI).module.V →L[ℂ] (NI).module.V :=
      (restrictedModule P c W NI (supportedObj P W).alg.action (fun _ _ => rfl) rfl).translateMap g
        (restrictedOperator μ P c κ hess hsa hn W NI rfl).val
    have h0 : (fun g => (τ g - (restrictedOperator μ P c κ hess hsa hn W NI rfl).val) *
        representation P c W NI rfl k) = fun _ => 0 := funext fun g =>
      (congrArg (fun T : (NI).module.V →L[ℂ] (NI).module.V =>
        (T - (restrictedOperator μ P c κ hess hsa hn W NI rfl).val) *
          representation P c W NI rfl k) (h g)).trans
        ((congrArg (· * representation P c W NI rfl k) (sub_self _)).trans (zero_mul _))
    change Continuous fun g => (τ g - (restrictedOperator μ P c κ hess hsa hn W NI rfl).val) *
      representation P c W NI rfl k
    rw [h0]
    exact continuous_const

def coefficientCycle : (spaceObj ℂ W).Cycle (sectionObj (Y := Z) P.obj) where
  toKasparovCycle := restrictedCycle μ P c κ hess hsa hn W hW ND
    (sectionAction P.obj) (fun _ _ => rfl) rfl
  continuous_domain := (spaceObj ℂ W).continuous
  continuous_codomain := (sectionObj (Y := Z) P.obj).continuous
  continuous_module := restrictedModule_continuous P c W ND (sectionAction P.obj)
    (fun _ _ => rfl) rfl
  continuous_equivariance_defect k := by
    have h (g : G) : (restrictedModule P c W ND (sectionAction P.obj)
        (fun _ _ => rfl) rfl).translateMap g
          (restrictedOperator μ P c κ hess hsa hn W ND rfl).val =
        (restrictedOperator μ P c κ hess hsa hn W ND rfl).val := by
      refine ContinuousLinearMap.ext fun v => Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
      change c.E.act g (sharpField μ P c κ hess hsa hn
          (sectionModuleMap c.E g⁻¹ v.1) (g⁻¹ • y)) = sharpField μ P c κ hess hsa hn v.1 y
      rw [sharpField_apply, sharpField_apply, ← translate_sharp μ c κ hess hsa g y]
      change c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ (v.1 (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val (c.E.act g⁻¹ (v.1 y)))
      rw [inv_inv, smul_inv_smul]
    let τ (g : G) : (ND).module.V →L[ℂ] (ND).module.V :=
      (restrictedModule P c W ND (sectionAction P.obj) (fun _ _ => rfl) rfl).translateMap g
        (restrictedOperator μ P c κ hess hsa hn W ND rfl).val
    have h0 : (fun g => (τ g - (restrictedOperator μ P c κ hess hsa hn W ND rfl).val) *
        representation P c W ND rfl k) = fun _ => 0 := funext fun g =>
      (congrArg (fun T : (ND).module.V →L[ℂ] (ND).module.V =>
        (T - (restrictedOperator μ P c κ hess hsa hn W ND rfl).val) *
          representation P c W ND rfl k) (h g)).trans
        ((congrArg (· * representation P c W ND rfl k) (sub_self _)).trans (zero_mul _))
    change Continuous fun g => (τ g - (restrictedOperator μ P c κ hess hsa hn W ND rfl).val) *
      representation P c W ND rfl k
    rw [h0]
    exact continuous_const

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem dense_representation {C : Type u} [NonUnitalCStarAlgebra C]
    (N : CoeffSubmodule (Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z) C)
    (hN : N.vectors = supportedVectors P W c.E) :
    Dense (Submodule.span ℂ (range fun p : C₀(W, ℂ) × N.module.V =>
      representation P c W N hN p.1 p.2) : Set N.module.V) := by
  intro v
  refine Metric.mem_closure_iff.mpr fun e he => ?_
  obtain ⟨K, hK⟩ := exists_multiplier_near P c.E.hilbert v.1 (half_pos he)
  let k : C₀(W, ℂ) := restrictClosedC0Hom (𝕜 := ℂ)
    (e := (Subtype.val : W → Z × P.space)) W.isClosed.isClosedEmbedding_subtypeVal K
  have h : (representation P c W N hN k v).1 = (multiplier P c.E.hilbert K).val v.1 :=
    action_eq P c W N hN k K (fun _ => rfl) v
  refine ⟨_, Submodule.subset_span ⟨(k, v), rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  change ‖(representation P c W N hN k v).1 - v.1‖ < e
  rw [h]
  exact lt_of_le_of_lt hK (half_lt_self he)

omit [T2Space G] in
theorem essential_idealCycle : Essential (idealCycle μ P c κ hess hsa hn W hW) :=
  dense_representation P c W NI rfl

omit [T2Space G] in
theorem essential_coefficientCycle : Essential (coefficientCycle μ P c κ hess hsa hn W hW) :=
  dense_representation P c W ND rfl

omit [T2Space G] in
theorem star_idealOperator :
    star (idealCycle μ P c κ hess hsa hn W hW).operator =
      (idealCycle μ P c κ hess hsa hn W hW).operator :=
  Subtype.ext (((NI).module.isAdjoint_star _).unique
    ((NI).isAdjoint_restrictCLM (isAdjoint_sharpOperator μ P c κ hess hsa hn)
      (operator_mem μ P c κ hess hsa hn W NI rfl) (operator_mem μ P c κ hess hsa hn W NI rfl)))

omit [T2Space G] in
theorem star_coefficientOperator :
    star (coefficientCycle μ P c κ hess hsa hn W hW).operator =
      (coefficientCycle μ P c κ hess hsa hn W hW).operator :=
  Subtype.ext (((ND).module.isAdjoint_star _).unique
    ((ND).isAdjoint_restrictCLM (isAdjoint_sharpOperator μ P c κ hess hsa hn)
      (operator_mem μ P c κ hess hsa hn W ND rfl) (operator_mem μ P c κ hess hsa hn W ND rfl)))

def pushComparison : PushComparison (idealCycle μ P c κ hess hsa hn W hW)
    (coefficientCycle μ P c κ hess hsa hn W hW) (supportedInclusion P W) where
  T :=
    let f : (NI).module.V →ₗ[ℂ] C₀(Z, P.obj.alg.carrier) →ₗ[ℂ] (ND).module.V :=
      LinearMap.mk₂ ℂ (fun x b => (ND).module.right b x)
        (fun x y b => map_add ((ND).module.right b) x y)
        (fun r x b => map_smul ((ND).module.right b) r x)
        (fun x a b => by
          rw [map_add]
          rfl)
        (fun r x b => by
          rw [map_smul]
          rfl)
    f.mkContinuous₂ 1 fun x b => by
      rw [one_mul, mul_comm]
      exact (ND).module.right_bound b x
  inner x y d d' := by
    let b : C₀(Z, P.obj.alg.carrier) := d
    let b' : C₀(Z, P.obj.alg.carrier) := d'
    change (ND).pair ((ND).module.right b x) ((ND).module.right b' y) =
      star b * ((show C₀(Z, P.obj.alg.carrier) from
        (supportedInclusion P W).toHom ((NI).module.inner x y)) * b')
    have h1 : (ND).pair x y = (show C₀(Z, P.obj.alg.carrier) from
        (supportedInclusion P W).toHom ((NI).module.inner x y)) := by
      refine ((ND).coeff_pair x y).trans ?_
      exact ((NI).coeff_pair x y).symm
    have h2 := (ND).module.inner_right ((ND).module.right b x) y b'
    have h3 := (ND).module.inner_star y ((ND).module.right b x)
    have h4 := (ND).module.inner_right y x b
    have h5 := (ND).module.inner_star y x
    change (ND).pair ((ND).module.right b x) ((ND).module.right b' y) =
      (ND).pair ((ND).module.right b x) y * b' at h2
    change star ((ND).pair y ((ND).module.right b x)) = (ND).pair ((ND).module.right b x) y at h3
    change (ND).pair y ((ND).module.right b x) = (ND).pair y x * b at h4
    change star ((ND).pair y x) = (ND).pair x y at h5
    rw [h2, ← h3, h4, star_mul, h5, h1, mul_assoc]
  rep k x b := by
    refine Subtype.ext ?_
    change (representation P c W ND rfl k ((ND).module.right b x)).1 =
      ((ND).module.right b (representation P c W NI rfl k x)).1
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    let b' : C₀(Z, P.obj.alg.carrier) := b
    change c.E.hilbert.right (P.centerHom (slice y (extension P W k)))
        (c.E.hilbert.right (b' y) (x.1 y)) =
      c.E.hilbert.right (b' y)
        (c.E.hilbert.right (P.centerHom (slice y (extension P W k))) (x.1 y))
    rw [← c.E.hilbert.right_mul, ← c.E.hilbert.right_mul,
      (P.central (slice y (extension P W k)) (b' y)).eq]
  grading x b := by
    refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
    let b' : C₀(Z, P.obj.alg.carrier) := b
    change c.grading.val (c.E.hilbert.right (b' y) (x.1 y)) =
      c.E.hilbert.right (b' y) (c.grading.val (x.1 y))
    exact (c.E.hilbert.isAdjoint_star c.grading).rightLinear (x.1 y) (b' y)
  act g x b := by
    refine Subtype.ext ?_
    exact (sectionModule (Y := Z) c.E).act_right g x.1 b
  operator x b := by
    refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
    let b' : C₀(Z, P.obj.alg.carrier) := b
    change sharpField μ P c κ hess hsa hn ((ND).module.right b x).1 y =
      c.E.hilbert.right (b' y) (sharpField μ P c κ hess hsa hn x.1 y)
    rw [sharpField_apply, sharpField_apply]
    change (sharp μ c κ hess hsa y).val (c.E.hilbert.right (b' y) (x.1 y)) = _
    exact (c.E.hilbert.isAdjoint_star (sharp μ c κ hess hsa y)).rightLinear (x.1 y) (b' y)
  rep_mem k v := by
    have h := (ND).module.mem_closure_adjointableRankOne (0 : (ND).module.adjointable)
    have h1 : representation P c W ND rfl k v ∈ closure
        (range fun b : C₀(Z, P.obj.alg.carrier) =>
          (ND).module.right b (representation P c W ND rfl k v)) := by
      let : PartialOrder C₀(Z, P.obj.alg.carrier) := CStarAlgebra.spectralOrder _
      let : StarOrderedRing C₀(Z, P.obj.alg.carrier) := CStarAlgebra.spectralOrderedRing _
      exact (ND).module.mem_closure_right_range _
    refine closure_mono ?_ h1
    rintro _ ⟨b, rfl⟩
    refine Submodule.subset_span ⟨(representation P c W NI rfl k v, b), rfl⟩

theorem cls_coefficientCycle :
    cls (coefficientCycle μ P c κ hess hsa hn W hW) =
      CategoryTheory.CategoryStruct.comp (cls (idealCycle μ P c κ hess hsa hn W hW))
        (ofHom (supportedInclusion P W)) := by
  obtain ⟨d, hd, ⟨w⟩⟩ := exists_push (idealCycle μ P c κ hess hsa hn W hW)
    (star_idealOperator μ P c κ hess hsa hn W hW) (supportedInclusion P W)
  rw [(pushComparison μ P c κ hess hsa hn W hW).class_eq w
    (essential_idealCycle μ P c κ hess hsa hn W hW)
    (star_idealOperator μ P c κ hess hsa hn W hW)
    (star_coefficientOperator μ P c κ hess hsa hn W hW) (fun k => ?_), hd]
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  exact sharpField_multiplierField μ P c κ hess hsa hn (extension P W k) v.1

end Bost.Criterion.GammaLift
