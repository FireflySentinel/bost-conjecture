module

public import Bost.Almost.InducedOperators
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open scoped Pointwise
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]
  (hK : IsClosed (K : Set G))

def inducedScalarMass (ψ : C(G,ℝ)) (g : G) : ℝ := ∫ k : K, ψ (g*k) ∂μ

include hK in
theorem inducedScalarMass_continuous (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ) :
    Continuous (inducedScalarMass K μ ψ) :=
  continuous_closedInducedAverage (Bost.IsometricAction.trivial : Bost.IsometricAction ℝ K ℝ) μ hK ψ hψ

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem inducedScalarMass_smul (ψ : C(G,ℝ)) (g : G) (k : K) :
    inducedScalarMass K μ ψ (g*k) = inducedScalarMass K μ ψ g := by
  unfold inducedScalarMass
  simp_rw [mul_assoc,← Subgroup.coe_mul]
  exact integral_mul_left_eq_self (fun j : K => ψ (g*j)) k

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace ↥K] [BorelSpace ↥K] in
include hK in
theorem inducedCutoff_support (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ) (g : G) :
    HasCompactSupport fun k : K => ψ (g*k) := by
  let D : Set K := Subtype.val ⁻¹' ({g⁻¹} * tsupport ψ)
  have hD : IsCompact D := (IsClosedEmbedding.subtypeVal (p := fun x : G => x ∈ K) hK).isCompact_preimage
    (isCompact_singleton.mul hψ)
  apply hD.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hD.isClosed
  intro k hk
  have h : g*(k:G) ∈ tsupport ψ := subset_tsupport ψ hk
  exact ⟨g⁻¹, mem_singleton _,g*k,h,inv_mul_cancel_left _ _⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [BorelSpace ↥K] [μ.IsHaarMeasure] in
theorem inducedScalarMass_nonneg (ψ : C(G,ℝ)) (hψ : ∀ x, 0 ≤ ψ x) (g : G) :
    0 ≤ inducedScalarMass K μ ψ g := integral_nonneg fun k => hψ (g*k)

include hK in
def inducedQuotientMass (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ) : C(G ⧸ K,ℝ) where
  toFun := Quotient.lift (inducedScalarMass K μ ψ) fun g h he => by
    obtain ⟨k,rfl⟩ : ∃ k : K, h = g*k := ⟨⟨g⁻¹*h,QuotientGroup.eq.1 (Quotient.sound he)⟩,by simp⟩
    exact (inducedScalarMass_smul K μ ψ g k).symm
  continuous_toFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr (inducedScalarMass_continuous K μ hK ψ hψ)

@[simp] theorem inducedQuotientMass_apply (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ) (g : G) :
    inducedQuotientMass K μ hK ψ hψ (QuotientGroup.mk g) = inducedScalarMass K μ ψ g := rfl

include hK in
theorem exists_inducedPositiveMass (q : G ⧸ K) : ∃ ψ : C(G,ℝ), ∃ hψ : HasCompactSupport ψ,
    (∀ x, 0 ≤ ψ x) ∧ 0 < inducedQuotientMass K μ hK ψ hψ q := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨ψ,h1,-,hc,hI⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := g)) isClosed_empty (disjoint_empty _)
  refine ⟨ψ,hc,fun x => (hI x).1,?_⟩
  rw [inducedQuotientMass_apply]
  exact (ψ.continuous.comp (continuous_const.mul continuous_subtype_val)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (inducedCutoff_support K hK ψ hc g) (fun k => (hI _).1) (x := (1:K)) (by

      rw [Subgroup.coe_one,mul_one,h1 (mem_singleton g)]
      exact one_ne_zero)

structure InducedCutoffPartition where
  bump : (G ⧸ K) → C(G,ℝ)
  compact i : HasCompactSupport (bump i)
  nonneg i g : 0 ≤ bump i g
  partition : PartitionOfUnity (G ⧸ K) (G ⧸ K) univ
  subordinate : partition.IsSubordinate fun i => {q | 0 < inducedQuotientMass K μ hK (bump i) (compact i) q}

def inducedCutoffPartition : InducedCutoffPartition K μ hK := by
  classical
  letI : IsClosed (K : Set G) := hK
  choose ψ hc hψ hpos using exists_inducedPositiveMass K μ hK
  let U (i : G ⧸ K) : Set (G ⧸ K) := {q | 0 < inducedQuotientMass K μ hK (ψ i) (hc i) q}
  have hU (i : G ⧸ K) : IsOpen (U i) := isOpen_lt continuous_const (inducedQuotientMass K μ hK (ψ i) (hc i)).continuous
  have hcover : (univ : Set (G ⧸ K)) ⊆ ⋃ i, U i := fun q _ => mem_iUnion.2 ⟨q,hpos q⟩
  let hφ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcover
  exact ⟨ψ,hc,hψ,hφ.choose,hφ.choose_spec⟩

namespace InducedCutoffPartition

variable {K μ hK} (P : InducedCutoffPartition K μ hK)

def mass (i q : G ⧸ K) : ℝ := inducedQuotientMass K μ hK (P.bump i) (P.compact i) q

def kernel (g : G) (k : K) : ℝ :=
  ∑ᶠ i : G ⧸ K, P.partition i (QuotientGroup.mk g) * (P.bump i (g*k)/P.mass i (QuotientGroup.mk g))

theorem kernel_finite_sum (g : G) (k : K) :
    P.kernel g k = ∑ i ∈ P.partition.finsupport (QuotientGroup.mk g),
      P.partition i (QuotientGroup.mk g) * (P.bump i (g*k)/P.mass i (QuotientGroup.mk g)) :=
  finsum_eq_sum_of_support_subset _ fun i hi => (P.partition.mem_finsupport _).mpr
    (fun h => hi (by change P.partition i (QuotientGroup.mk g) * _ = 0; exact mul_eq_zero_of_left h _))

theorem kernel_nonneg (g : G) (k : K) : 0 ≤ P.kernel g k := by
  rw [P.kernel_finite_sum]
  apply Finset.sum_nonneg
  intro i hi
  have hq : QuotientGroup.mk g ∈ tsupport (P.partition i) := subset_tsupport _ ((P.partition.mem_finsupport _).mp hi)
  have hpos : 0 < P.mass i (QuotientGroup.mk g) := P.subordinate i hq
  exact mul_nonneg (P.partition.nonneg i _) (div_nonneg (P.nonneg i _) hpos.le)

theorem kernel_covariance (g : G) (k l : K) : P.kernel (g*k) l = P.kernel g (k*l) := by
  simp only [kernel,QuotientGroup.mk_mul_of_mem g k.property,Subgroup.coe_mul,mul_assoc]

theorem integrable_kernel (g : G) : Integrable (P.kernel g) μ := by
  rw [show P.kernel g = (fun k : K => ∑ i ∈ P.partition.finsupport (QuotientGroup.mk g), P.partition i (QuotientGroup.mk g) * (P.bump i (g*k)/P.mass i (QuotientGroup.mk g))) from funext (P.kernel_finite_sum g)]
  apply integrable_finsetSum
  intro i hi
  exact (((P.bump i).continuous.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
    (inducedCutoff_support K hK (P.bump i) (P.compact i) g)).div_const _ |>.const_mul _

theorem integral_kernel (g : G) : (∫ k : K, P.kernel g k ∂μ) = 1 := by
  simp_rw [P.kernel_finite_sum]
  rw [integral_finsetSum]
  · rw [← P.partition.sum_finsupport (mem_univ (QuotientGroup.mk g))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,integral_div]
    have hq := subset_tsupport (P.partition i) ((P.partition.mem_finsupport _).mp hi)
    have hpos : 0 < P.mass i (QuotientGroup.mk g) := P.subordinate i hq
    change P.partition i (QuotientGroup.mk g) * (P.mass i (QuotientGroup.mk g) / P.mass i (QuotientGroup.mk g)) = _
    rw [div_self hpos.ne',mul_one]
  · intro i hi
    exact (((P.bump i).continuous.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
      (inducedCutoff_support K hK (P.bump i) (P.compact i) g)).div_const _ |>.const_mul _

end InducedCutoffPartition

end Bost.Lafforgue.Dirac
