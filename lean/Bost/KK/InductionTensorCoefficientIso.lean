module

public import Bost.KK.InductionTensorCoefficientFiber
public import Bost.KK.InductionTensorCoefficientRange
public import Bost.Criterion.Haar.CompactInducedData
public import Bost.LocallyCompact.CompactInducedAveraging
public import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac Bost.Criterion.Haar
open OAI.WeakPureInfiniteness Set Filter Topology TopologicalSpace
open MeasureTheory
open scoped BoundedContinuousFunction

namespace Bost.KK.External

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (K : Subgroup G) [IsClosed (K : Set G)]
  {P Q : Type (max u v)} [NonUnitalCStarAlgebra P] [NonUnitalCStarAlgebra Q]
  (α : IsometricAction ℂ G P) (β : IsometricAction ℂ K Q)
  [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous]

attribute [local instance] inducedCoefficientCStar inducedTensorRestrictPreservesStar
attribute [local irreducible] spatialAmbientCStar

local notation "D" => Induced (C := Q) K β

local notation "S" => MinimalTensor P D
local notation "M" => MinimalTensor P Q

variable {R : Type w} [NonUnitalCStarAlgebra R] (j : MinimalTensor P Q →⋆ₙₐ[ℂ] R)
  (γ : IsometricAction ℂ K R) [γ.PreservesStar]
  (hj : ∀ k z, j (minimalAction (α.restrict K.subtype) β k z) = γ k (j z))

local notation "J" => Induced K γ
local notation "T" => inducedTensorRawHom K α β j γ hj

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [IsClosed (K : Set G)] in
private theorem norm_difference_coset (F H : J) {g h : G} (he : (g:G ⧸ K) = h) :
    ‖F.val g-H.val g‖ = ‖F.val h-H.val h‖ := by
  let k : K := ⟨g⁻¹*h,QuotientGroup.eq.mp he⟩
  have hk : h=g*k := by change h=g*(g⁻¹*h); rw [mul_inv_cancel_left]
  rw [hk,F.apply_mul,H.apply_mul,← map_sub,γ.norm_apply]

omit [T2Space G] in
theorem surjective_of_scale {S0 : Type*} [NonUnitalCStarAlgebra S0] (T0 : S0 →⋆ₙₐ[ℂ] J)
    (h1 : ∀ (g : G) (b : R), ∃ z : S0, (T0 z).val g = b)
    (h2 : ∀ (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) (z : S0),
      sectionScale K γ φ hφ (T0 z) ∈ Set.range T0) :
    Function.Surjective T0 := by
  classical
  intro y
  apply (nonUnitalStarHom_isClosed_range T0).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨C,hC,hsmall⟩ := y.vanishes (ε/2) (half_pos hε)
  choose g hg using (fun z : G ⧸ K => QuotientGroup.mk_surjective z)
  choose a ha using (fun z : G ⧸ K => h1 (g z) (y.val (g z)))
  let V := fun z : G ⧸ K => (QuotientGroup.mk : G → G ⧸ K) '' {h : G | ‖y.val h-(T0 (a z)).val h‖ < ε/2}
  have hV (z : G ⧸ K) : IsOpen (V z) := QuotientGroup.isOpenMap_coe (N := K) _
    (isOpen_lt (y.val.continuous.sub (T0 (a z)).val.continuous).norm continuous_const)
  have hz (z : G ⧸ K) : z ∈ V z := by
    refine ⟨g z,?_,hg z⟩
    change ‖y.val (g z)-(T0 (a z)).val (g z)‖ < ε/2
    rw [ha z,sub_self,norm_zero]
    exact half_pos hε
  have hclose (z : G ⧸ K) (h : G) (hh : QuotientGroup.mk h ∈ V z) :
      ‖y.val h-(T0 (a z)).val h‖ < ε/2 := by
    obtain ⟨k,hk,he⟩ := hh
    rw [norm_difference_coset K γ y (T0 (a z)) he.symm]
    exact hk
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover V hV (fun z _ => mem_iUnion.2 ⟨z,hz z⟩)
  let W : Option s → Set (G ⧸ K) := fun i => i.elim Cᶜ (fun z => V z.val)
  let u : Option s → S0 := fun i => i.elim 0 (fun z => a z.val)
  have hW (i : Option s) : IsOpen (W i) := by cases i with | none => exact hC.isClosed.isOpen_compl | some i => exact hV i.val
  have hcov : (univ : Set (G ⧸ K)) ⊆ ⋃ i, W i := by
    intro z _
    by_cases hzC : z ∈ C
    · obtain ⟨w,hw,hwz⟩ := mem_iUnion₂.1 (hs hzC)
      exact mem_iUnion.2 ⟨some ⟨w,hw⟩,hwz⟩
    · exact mem_iUnion.2 ⟨none,hzC⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ W hW (locallyFinite_of_finite W) hcov
  choose b hb using (fun i : Option s => h2 (φ i)
    (fun z => ⟨φ.nonneg i z,φ.le_one i z⟩) (u i))
  let X := ∑ i, b i
  refine ⟨T0 X,⟨X,rfl⟩,?_⟩
  rw [dist_eq_norm]
  change ‖y.val - (T0 X).val‖ < ε
  refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr (fun g => ?_)).trans_lt (half_lt_self hε)
  have he (i : Option s) (g : G) (hg : QuotientGroup.mk g ∈ W i) :
      ‖y.val g-(T0 (u i)).val g‖ < ε/2 := by
    cases i with
    | none =>
      change ‖y.val g-(T0 0).val g‖ < ε/2
      rw [map_zero]
      change ‖y.val g-0‖ < ε/2
      rw [sub_zero]
      exact hsmall g hg
    | some i => exact hclose i.val g hg
  have h1 : ∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) = 1 := by
    rw [← Complex.ofReal_sum,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ _),Complex.ofReal_one]
  have hXval : (T0 X).val g = ∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) • (T0 (u i)).val g := by
    change inducedEvaluation K γ g (T0 (∑ i,b i)) = _
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hb i]
      exact sectionScale_apply K γ (φ i) (fun z => ⟨φ.nonneg i z,φ.le_one i z⟩) (T0 (u i)) g
  change ‖y.val g-(T0 X).val g‖ ≤ ε/2
  rw [hXval]
  have hh : y.val g-∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) • (T0 (u i)).val g =
      ∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) • (y.val g-(T0 (u i)).val g) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [hh]
  calc
    _ ≤ ∑ i : Option s, ‖(φ i (QuotientGroup.mk g):ℂ) • (y.val g-(T0 (u i)).val g)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Option s, φ i (QuotientGroup.mk g)*(ε/2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg i _)]
      by_cases h0 : φ i (QuotientGroup.mk g) = 0
      · rw [h0,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (he i g (hφ i (subset_tsupport (φ i) (Function.mem_support.2 h0)))).le (φ.nonneg i _)
    _ = ε/2 := by rw [← Finset.sum_mul,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ _),one_mul]

variable [MeasurableSpace K] [BorelSpace K] (hK : IsCompact (K : Set G))

include hK in
theorem inducedTensorRawHom_surjective (hj_surj : Function.Surjective j) :
    Function.Surjective fun z : S => T z :=
  surjective_of_scale K γ (T)
    (fun g b => inducedTensorEval_surjective K α β j hK hj_surj g b)
    (fun φ hφ z => scale_mem_range_of_elementary K γ φ hφ (T) (sectionScale K β φ hφ)
      (fun a f => scale_elementary K α β j γ hj φ hφ a f) z)

end Bost.KK.External
