module

public import Bost.KK.Orbit.Splitting
public import Bost.Analytic.CompactOpenOvergroup
public import Mathlib.Algebra.Group.Action.TransferInstance

@[expose] public noncomputable section

open scoped Classical

namespace Bost.KK.Orbit

open CategoryTheory Analytic Statement TopologicalSpace

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] (U : OpenSubgroup G)

theorem countable_cosets : Countable (G ⧸ U.toSubgroup) := by
  let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  exact separableSpace_iff_countable.mp inferInstance

local instance smallCosets : Small.{0} (G ⧸ U.toSubgroup) := by
  have := countable_cosets U
  infer_instance

def Cosets : Type := Shrink.{0} (G ⧸ U.toSubgroup)

def coordinates : Cosets U ≃ (G ⧸ U.toSubgroup) := (equivShrink.{0} _).symm

instance : Countable (Cosets U) := by
  have := countable_cosets U
  exact Countable.of_equiv _ (coordinates U).symm

instance : TopologicalSpace (Cosets U) := ⊥
instance : DiscreteTopology (Cosets U) := ⟨rfl⟩
instance : MulAction G (Cosets U) := (coordinates U).mulAction G

theorem coordinates_smul (g : G) (i : Cosets U) : coordinates U (g • i) = g • coordinates U i :=
  (coordinates U).apply_symm_apply _

instance : ContinuousSMul G (Cosets U) := by
  let : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  constructor
  rw [continuous_prod_of_discrete_right]
  intro i
  have h : Continuous (fun g : G => g • coordinates U i) := continuous_id.smul continuous_const
  exact (show Continuous (coordinates U).symm from continuous_of_discreteTopology).comp h

def origin : Cosets U := (coordinates U).symm (QuotientGroup.mk 1)

theorem fixes_origin (g : G) (hg : g ∈ U) : g • origin U = origin U := by
  apply (coordinates U).injective
  rw [coordinates_smul, origin, Equiv.apply_symm_apply]
  change (QuotientGroup.mk (g * 1) : G ⧸ U.toSubgroup) = QuotientGroup.mk 1
  rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  exact hg

variable {𝕜 : Type} [RCLike 𝕜] [LocallyCompactSpace G] [T2Space G]
  (X : Obj.{u} 𝕜 G)

local instance coefficient : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

theorem split_subgroup {K : Subgroup G} [LocallyCompactSpace K] (hK : K ≤ U.toSubgroup) :
    IsSplitEpi ((res K).map (counit (Cosets U) X)) :=
  split (Cosets U) X K (origin U) fun k => fixes_origin U _ (hK k.property)

end Bost.KK.Orbit
