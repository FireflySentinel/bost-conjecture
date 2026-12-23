module

public import Bost.Amenable.Asymptotic.Mollification
public import Bost.Amenable.Asymptotic.CfcVanishing
public import Bost.Amenable.Asymptotic.EtaClass
public import Bost.Amenable.Asymptotic.EtaUnit
public import Bost.Amenable.Asymptotic.ExtendZero
public import Bost.Amenable.Asymptotic.Extension
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder ZeroAtInfty Pointwise

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Bost.Statement OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B : Bost.KK.Obj.{u} ℂ G} (c : OddCycle A B)
  (P' : c.target.module.hilbert.adjointable)
  (hs : star c.operator = c.operator) (hs' : star P' = P')
  (hK : ∀ a, (c.representation a * (P' - c.operator)).val ∈
    c.target.module.hilbert.compactOperators)
  (hP' : Continuous fun g : G => multiplierAction c.target.module g P')

local instance continuousOrder : PartialOrder B.alg.carrier := CStarAlgebra.spectralOrder _
local instance continuousStarOrder : StarOrderedRing B.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include hs hs' hK in
theorem perturbation_right_compact (a : A.alg.carrier) :
    ((P' - c.operator) * c.representation a).val ∈ c.target.module.hilbert.compactOperators := by
  have h := Bost.KK.Uniqueness.star_val_mem_compact c.target.module.hilbert (hK (star a))
  have h1 : star (c.representation (star a) * (P' - c.operator)) =
      (P' - c.operator) * c.representation a := by
    rw [star_mul, star_sub, hs, hs', ← map_star, star_star]
  rwa [h1] at h

def perturbCycle : OddCycle A B where
  target := c.target
  representation := c.representation
  representation_equivariant := c.representation_equivariant
  operator := P'
  compact_adjoint a := by
    rw [hs', sub_self, mul_zero]
    exact c.target.module.hilbert.compactOperators.zero_mem
  compact_square a := by
    set K := P' - c.operator with hKd
    have hP : P' = c.operator + K := by rw [hKd, add_sub_cancel]
    let J := c.target.module.hilbert.compactClosedStarIdeal
    have hm (T : c.target.module.hilbert.adjointable)
        (hT : T.val ∈ c.target.module.hilbert.compactOperators) : T ∈ J.ideal :=
      (c.target.module.hilbert.mem_compactIdeal _).mpr hT
    have h1 : c.representation a * K ∈ J.ideal := hm _ (hK a)
    have h2 : c.representation a * (c.operator * c.operator - c.operator) ∈ J.ideal :=
      hm _ (c.compact_square a)
    have h3 : c.representation a * c.operator - c.operator * c.representation a ∈ J.ideal :=
      hm _ (c.compact_commutator a)
    have h4 : c.representation a * (P' * P' - P') =
        c.representation a * (c.operator * c.operator - c.operator) +
          (c.representation a * c.operator - c.operator * c.representation a) * K +
          c.operator * (c.representation a * K) +
          c.representation a * K * c.operator + c.representation a * K * K -
          c.representation a * K := by
      rw [hP]
      noncomm_ring
    rw [h4]
    refine (c.target.module.hilbert.mem_compactIdeal _).mp ?_
    refine J.ideal.sub_mem (J.ideal.add_mem (J.ideal.add_mem (J.ideal.add_mem
      (J.ideal.add_mem h2 (J.ideal.mul_mem_right _ _ h3)) (J.ideal.mul_mem_left _ _ h1))
      (J.ideal.mul_mem_right _ _ h1)) (J.ideal.mul_mem_right _ _ h1)) h1
  compact_translate g a := by
    have : A.alg.action.PreservesStar := A.admissible.1
    set K := P' - c.operator with hKd
    have h1 : (c.representation a * (c.target.module.translate g K)).val ∈
        c.target.module.hilbert.compactOperators := by
      have h : (multiplierAction c.target.module g
            (c.representation (A.alg.action g⁻¹ a) * K)).val ∈
          c.target.module.hilbert.compactOperators :=
        c.target.module.translate_mem_compact g (hK _)
      have h2 : multiplierAction c.target.module g
            (c.representation (A.alg.action g⁻¹ a) * K) =
          c.representation a * c.target.module.translate g K := by
        rw [map_mul]
        change c.target.module.translate g (c.representation (A.alg.action g⁻¹ a)) *
          c.target.module.translate g K = _
        rw [c.representation_equivariant, ← A.alg.action.mul_apply, mul_inv_cancel,
          A.alg.action.one_apply]
      rwa [h2] at h
    have h3 : c.representation a * (c.target.module.translate g P' - P') =
        c.representation a * (c.target.module.translate g c.operator - c.operator) +
          c.representation a * c.target.module.translate g K - c.representation a * K := by
      have h4 : c.target.module.translate g K =
          c.target.module.translate g P' - c.target.module.translate g c.operator := by
        rw [hKd]
        exact map_sub (multiplierAction c.target.module g) P' c.operator
      rw [h4, hKd]
      noncomm_ring
    rw [h3]
    exact sub_mem (add_mem (c.compact_translate g a) h1) (hK a)
  compact_commutator a := by
    have h : c.representation a * P' - P' * c.representation a =
        (c.representation a * c.operator - c.operator * c.representation a) +
          c.representation a * (P' - c.operator) - (P' - c.operator) * c.representation a := by
      noncomm_ring
    rw [h]
    exact sub_mem (add_mem (c.compact_commutator a) (hK a))
      (perturbation_right_compact c P' hs hs' hK a)
  continuous_translate a := continuous_const.mul (hP'.sub continuous_const)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem perturbCycle_product (a : A.alg.carrier) :
    (perturbCycle c P' hs hs' hK hP').product a = c.representation a * P' := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem tendsto_cfc_unit_compact (E : HilbertObj B) {S : Set E.module.hilbert.adjointable}
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)
    (f : C₀(openCube 1, ℂ)) (k : E.module.hilbert.adjointable)
    (hk : k.val ∈ E.module.hilbert.compactOperators) :
    Tendsto (fun t => cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * k)
      atTop (𝓝 0) := by
  let := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg
  obtain ⟨k0, hk0⟩ : k ∈ range E.compactsInclusion :=
    (E.mem_range_compactsInclusion _).mpr hk
  have hsa (t : Set.Ici (1 : ℝ)) : IsSelfAdjoint (E.compactsInclusion (w.unit t)) := by
    obtain ⟨b, hb⟩ := w.positive t
    rw [hb, map_mul, map_star]
    exact IsSelfAdjoint.star_mul_self _
  have hι : Continuous E.compactsInclusion :=
    AddMonoidHomClass.continuous_of_bound E.compactsInclusion 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le _ x
  refine tendsto_cfc_mul_of_approximate
    (fun t => E.compactsInclusion (w.unit t)) (hι.comp w.continuous_unit) hsa
    (fun t => (NonUnitalStarAlgHom.norm_apply_le _ _).trans (w.norm_le_one t)) k ?_
    (extendZero cubeCoordinate f) (continuous_extendZero _ isOpenEmbedding_cubeCoordinate f)
    (by
      rw [extendZero]
      exact Function.extend_apply' _ _ _ one_notMem_range_cubeCoordinate)
  have h := (hι.tendsto 0).comp (w.approximate k0)
  rw [map_zero] at h
  refine h.congr fun t => ?_
  change E.compactsInclusion (w.unit t * k0 - k0) = _
  rw [map_sub, map_mul, hk0]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem perturbation_difference (a : A.alg.carrier) :
    c.representation a * P' - c.product a = c.representation a * (P' - c.operator) := by
  rw [OddCycle.product]
  noncomm_ring

theorem oddEta_perturbCycle :
    oddEta A B (Quotient.mk (oddHomotopySetoid A B) (perturbCycle c P' hs hs' hK hP')) =
      oddEta A B (Quotient.mk (oddHomotopySetoid A B) c) := by
  have : A.alg.action.PreservesStar := A.admissible.1
  have : SeparableSpace A.alg.carrier := A.admissible.2.2
  have : c.target.compacts.alg.action.StronglyContinuous := c.target.compacts.continuous
  have hsep : IsSeparable (c.centralSet ∪ (perturbCycle c P' hs hs' hK hP').centralSet) :=
    c.isSeparable_centralSet.union (perturbCycle c P' hs hs' hK hP').isSeparable_centralSet
  obtain ⟨w⟩ := c.target.exists_quasicentralUnit
    (c.centralSet ∪ (perturbCycle c P' hs hs' hK hP').centralSet) hsep (by
      rintro x (hx | hx)
      · exact c.continuous_orbit_of_mem_centralSet x hx
      · exact (perturbCycle c P' hs hs' hK hP').continuous_orbit_of_mem_centralSet x hx)
  obtain ⟨φ, hφ⟩ := c.target.exists_centralAsymptoticMorphism c.product
    c.continuous_orbit_product c.product_mul_sub_mem
    (fun a b => by
      have h : c.product (a + b) - (c.product a + c.product b) = 0 := by
        simp only [OddCycle.product, map_add, add_mul, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    (fun r a => by
      have h : c.product (r • a) - r • c.product a = 0 := by
        simp only [OddCycle.product, map_smul, smul_mul_assoc, sub_self]
      rw [h]
      exact ⟨0, map_zero _⟩)
    c.product_star_sub_mem A.alg.action c.translate_product_sub_mem
    (w.restrict (fun x hx => Or.inl (Or.inr hx)))
  have h1 : c.IsEta φ := ⟨w.restrict subset_union_left, hφ⟩
  have h2 : (perturbCycle c P' hs hs' hK hP').IsEta φ := by
    refine ⟨w.restrict subset_union_right, fun f a => ?_⟩
    have h3 := tendsto_cfc_unit_compact c.target (w.restrict subset_union_left) f _
      (show (c.representation a * P' - c.product a).val ∈
        c.target.module.hilbert.compactOperators by
        rw [perturbation_difference]
        exact hK a)
    have h4 := (hφ f a).sub h3
    rw [sub_zero] at h4
    refine h4.congr fun t => ?_
    have h5 (x y z : c.target.module.hilbert.adjointable) :
        x - y * c.product a - y * (z - c.product a) = x - y * z := by
      noncomm_ring
    exact h5 _ _ (c.representation a * P')
  exact (oddEta_mk (perturbCycle c P' hs hs' hK hP') φ h2).trans (oddEta_mk c φ h1).symm

end Bost.Amenable.HigsonKasparov.ProperExtension
