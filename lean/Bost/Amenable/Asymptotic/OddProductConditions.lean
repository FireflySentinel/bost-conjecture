module

public import Bost.Amenable.Asymptotic.OddProductConnection
public import Bost.Amenable.Asymptotic.OddProductExists

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

set_option quotPrecheck false

local instance oddConditionsCoefficient {H : Type v} [Group H] [TopologicalSpace H]
    (B : Obj.{u} ℂ H) : Fact (IsCStar ℂ B.alg.carrier) :=
  ⟨B.admissible.2.1⟩

theorem one_sub_mul_mem_compact {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G}
    (E : HilbertObj B) {α β p : (squareModule E).adjointable} (hβ : ∃ b, β = star b * b)
    (square : α * α + β * β = 1) (hα : (α * p).val ∈ (squareModule E).compactOperators) :
    (β * p - p).val ∈ (squareModule E).compactOperators := by
  let := CStarAlgebra.spectralOrder (squareModule E).adjointable
  let := CStarAlgebra.spectralOrderedRing (squareModule E).adjointable
  have h0 : 0 ≤ β := by
    obtain ⟨b, hb⟩ := hβ
    rw [hb]
    exact star_mul_self_nonneg b
  have hu : IsUnit (1 + β) :=
    CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right h0) isStrictlyPositive_one
  have h1 : (1 + β) * (1 - β) = α * α := by
    rw [eq_sub_of_add_eq square]
    noncomm_ring
  have h2 : β * p - p = -(↑hu.unit⁻¹ * α * (α * p)) := by
    have h3 : (1 - β) = ↑hu.unit⁻¹ * (α * α) := by
      rw [← h1, ← mul_assoc, hu.val_inv_mul, one_mul]
    rw [mul_assoc, ← mul_assoc α, ← mul_assoc, ← h3, sub_mul, one_mul, neg_sub]
  rw [h2]
  exact (squareModule E).compactOperators.neg_mem
    ((squareModule E).adjointable_mul_mem_compact _ hα)

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] {A B : Obj.{u} ℂ G} (x : OddCycle (Obj.unit (G := G)) A)
  (y : OddCycle A B) (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local notation "x'" => (OddCycle.suspensionCycle x)
local notation "y'" => (Bost.KK.Suspension.suspCycle B.susp.admissible.2.1 1
  (OddCycle.suspensionCycle y))

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem exists_oddProductMap (F : y.target.module.hilbert.adjointable)
    (hF : ScalarFredholm y.target F) (hx : SelfIdentification x κ)
    {P0 M N : y.target.module.hilbert.adjointable}
    (hP : Lifts y.target y.representation x κ x.operator P0)
    (h : OddProductInput y.target y.representation (P0 + star P0 - 1) y.symmetry M N)
    {α β : (squareModule y.target).adjointable}
    (hw : SelectedWeights y.target.suspension.suspension.module
      (squareRepresentation y.target y.representation)
      (annihilatedSet y.target (P0 + star P0 - 1) y.symmetry)
      (commutingSet y.target (P0 + star P0 - 1) y.symmetry M N) α β) :
    let z' := (weightCycle y.target F hF).suspensionCycle
    ∃ T : (x').E.hilbert.V →L[ℂ] ((y').E.hilbert.V →L[ℂ] z'.E.hilbert.V),
      (∀ e e' η η', z'.E.hilbert.inner (T e η) (T e' η') =
        (y').E.hilbert.inner η ((y').representation ((x').E.hilbert.inner e e') η')) ∧
      Dense (Submodule.span ℂ (Set.range fun p : (x').E.hilbert.V × (y').E.hilbert.V =>
        T p.1 p.2) : Set z'.E.hilbert.V) ∧
      (∀ a e η, z'.representation a (T e η) = T ((x').representation a e) η) ∧
      (∀ e η, z'.grading.val (T e η) = T ((x').grading.val e) ((y').grading.val η)) ∧
      (∀ g e η, z'.E.act g (T e η) = T ((x').E.act g e) ((y').E.act g η)) ∧
      (∀ e, (T e).comp (y').operator.val -
          (show z'.E.hilbert.adjointable from oddOperator y (P0 + star P0 - 1) α β).val.comp
            (T ((x').grading.val e)) ∈ (y').E.hilbert.mixedCompactOperators z'.E.hilbert) ∧
      ∀ e η, (show z'.E.hilbert.adjointable from oddLift y (P0 + star P0 - 1)).val (T e η) =
        T ((x').operator.val e) η := by
  intro z'
  have hR : Lifts y.target y.representation x κ x.symmetry (P0 + star P0 - 1) :=
    (hP.add (hP.star hx h.essential)).sub lifts_one
  have hα (f : C₀(openCube 1, A.alg.carrier)) :
      (α * oddPhi y f).val ∈ (squareModule y.target).compactOperators :=
    hw.kills f
  have hβ (f : C₀(openCube 1, A.alg.carrier)) :
      (β * oddPhi y f - oddPhi y f).val ∈ (squareModule y.target).compactOperators :=
    one_sub_mul_mem_compact y.target hw.positive_right hw.square (hα f)
  exact ⟨oddProductMap x y κ, oddProduct_inner x y κ hx, oddProduct_dense x y κ h.essential,
    oddProduct_rep x y κ F hF hx, oddProduct_grading x y κ F hF,
    oddProduct_act x y κ F hF hx h.essential, oddProduct_connection x y κ hR α β hα hβ,
    oddProduct_lift x y κ hR⟩

end Bost.Asymptotic
