module

public import Bost.Almost.InducedNormAverage
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)


theorem compact_mul_adjoint {D R : M.adjointable} (hD : star D = D)
    (hR : D.val*(star R).val ∈ M.compactOperators) : R.val*D.val ∈ M.compactOperators := by
  have hk : D*star R ∈ M.compactIdeal := (M.mem_compactIdeal _).mpr hR
  have hs := (M.mem_compactIdeal _).mp (M.star_mem_compactIdeal hk)
  rw [star_mul,star_star,hD] at hs
  exact hs

theorem compact_perturb_commutator (S F R : M.adjointable)
    (hF : F.val*R.val-R.val*F.val ∈ M.compactOperators)
    (hR : (S.val-F.val)*R.val ∈ M.compactOperators)
    (hL : R.val*(S.val-F.val) ∈ M.compactOperators) :
    S.val*R.val-R.val*S.val ∈ M.compactOperators := by
  have he : S.val*R.val-R.val*S.val = (F.val*R.val-R.val*F.val)+((S.val-F.val)*R.val-R.val*(S.val-F.val)) := by noncomm_ring
  rw [he]
  exact M.compactOperators.add_mem hF (M.compactOperators.sub_mem hR hL)

theorem compact_perturb_square (S F R : M.adjointable)
    (hC : F.val*R.val-R.val*F.val ∈ M.compactOperators)
    (hF : (F.val*F.val-1)*R.val ∈ M.compactOperators)
    (hR : (S.val-F.val)*R.val ∈ M.compactOperators) :
    (S.val*S.val-1)*R.val ∈ M.compactOperators := by
  let D := S-F
  have he : (S.val*S.val-1)*R.val =
      (F.val*F.val-1)*R.val+S.val*((S.val-F.val)*R.val)+((S.val-F.val)*(F.val*R.val-R.val*F.val)+((S.val-F.val)*R.val)*F.val) := by noncomm_ring
  rw [he]
  exact M.compactOperators.add_mem
    (M.compactOperators.add_mem hF (M.adjointable_mul_mem_compact S hR))
    (M.compactOperators.add_mem (M.adjointable_mul_mem_compact D hC) (M.mul_adjointable_mem_compact F hR))

end Bost.Analytic.HilbertModule

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
    [MeasurableSpace K] [BorelSpace K] {B : Type*} [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ K B} [β.PreservesStar] (E : EquivariantHilbertModule β)
    [E.StronglyContinuous] (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))
    (P : InducedCutoffPartition K μ hK)

set_option backward.isDefEq.respectTransparency false

def inducedAverageAt (T : E.hilbert.adjointable) (g : G) : E.hilbert.adjointable :=
  ⟨(inducedAverageField K E μ hK P T.val).operator g,
    (inducedAverageField K E μ hK P (star T).val).operator g,
    inducedAverage_isAdjoint K E μ hK P T.val (star T).val (E.hilbert.isAdjoint_star T) g⟩

omit [β.PreservesStar] in
theorem inducedAverageAt_star (T : E.hilbert.adjointable) (h : star T = T) (g : G) :
    star (inducedAverageAt K E μ hK P T g) = inducedAverageAt K E μ hK P T g := by
  let S := inducedAverageAt K E μ hK P T g
  have hS : E.hilbert.IsAdjoint S.val S.val := by
    change E.hilbert.IsAdjoint ((inducedAverageField K E μ hK P T.val).operator g) ((inducedAverageField K E μ hK P T.val).operator g)
    have h' : E.hilbert.IsAdjoint T.val T.val := by simpa only [h] using E.hilbert.isAdjoint_star T
    exact inducedAverage_isAdjoint K E μ hK P T.val T.val h' g
  exact Subtype.ext ((E.hilbert.isAdjoint_star S).unique hS)

end Bost.Lafforgue.Dirac
