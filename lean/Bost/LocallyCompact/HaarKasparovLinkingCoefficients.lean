module

public import Bost.LocallyCompact.HaarLinkingDescentOperator

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.KasparovCycle

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c : KasparovCycle α β) [c.E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "E" => c.E
local notation "D" => c.E.linkingModule
local notation "Y" => c.E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))


def leftAdjointableCoefficient (a : A) : (E).hilbert.adjointable :=
  ⟨c.representation a, c.representation (star a), c.representation_star a⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B]
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    [c.E.StronglyContinuous] in
private theorem leftAdjointableCoefficient_equivariant (g : G) (a : A) :
    (E).translate g (c.leftAdjointableCoefficient a) = c.leftAdjointableCoefficient (α g a) :=
  Subtype.ext (c.representation_equivariant g a)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [PartialOrder B] [StarOrderedRing B] [α.PreservesStar] [β.PreservesStar] [β.StronglyContinuous] [c.E.StronglyContinuous] in
theorem leftAdjointableCoefficient_continuous (a : A) :
    Continuous fun g : G => (E).translate g (c.leftAdjointableCoefficient a) := by
  let π : A →L[ℂ] ((E).hilbert.V →L[ℂ] (E).hilbert.V) :=
    ({ toFun := c.representation
       map_add' := map_add c.representation
       map_smul' := map_smul c.representation } : A →ₗ[ℂ] ((E).hilbert.V →L[ℂ] (E).hilbert.V)).mkContinuous
      1 (fun a => (c.representation_bound a).trans_eq (one_mul _).symm)
  have h : Continuous (fun g : G => (c.leftAdjointableCoefficient (α g a)).val) :=
    π.continuous.comp (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)
  have h' := h.subtype_mk (fun g => (c.leftAdjointableCoefficient (α g a)).property)
  exact h'.congr (fun g => (c.leftAdjointableCoefficient_equivariant g a).symm)

def haarLeftLinkingCoefficient : A →⋆ₙₐ[ℂ] Y where
  toFun a := (E).firstLinkingMultiplier (c.leftAdjointableCoefficient a) (c.leftAdjointableCoefficient_continuous a)
  map_zero' := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    change (E).hilbert.firstCornerOperator Q (c.representation 0) = 0
    rw [map_zero, ← (E).hilbert.firstCornerOperatorCLM_apply Q]
    exact map_zero _
  map_add' a b := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    change (E).hilbert.firstCornerOperatorCLM Q (c.representation (a+b)) =
      (E).hilbert.firstCornerOperatorCLM Q (c.representation a) + (E).hilbert.firstCornerOperatorCLM Q (c.representation b)
    rw [map_add,map_add]
  map_smul' r a := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    change (E).hilbert.firstCornerOperatorCLM Q (c.representation (r • a)) =
      r • (E).hilbert.firstCornerOperatorCLM Q (c.representation a)
    rw [map_smul,map_smul]
  map_mul' a b := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    let C := (E).hilbert.directSumCoordinates Q
    apply C.injective
    exact Prod.ext (DFunLike.congr_fun (map_mul c.representation a b) (C z).1) rfl
  map_star' a := by
    apply (D).normContinuousEndomorphism_injective
    apply Subtype.ext
    apply ((E).hilbert.firstCornerOperator_isAdjoint Q (c.representation_star a)).unique
    exact (D).hilbert.isAdjoint_star ((E).firstLinkingOperator (c.leftAdjointableCoefficient a))

theorem haarLeftLinkingCoefficient_equivariant (g : G) (a : A) :
    c.haarLeftLinkingCoefficient (α g a) = (D).normContinuousEndomorphismAction g (c.haarLeftLinkingCoefficient a) := by
  apply (D).normContinuousEndomorphism_injective
  have h := HilbertModule.translate_firstCornerAdjointable (E) (HilbertModule.standardEquivariant (β := β)) g
    (c.leftAdjointableCoefficient a)
  exact (congrArg (E).firstLinkingOperator (c.leftAdjointableCoefficient_equivariant g a).symm).trans h.symm

theorem haarLeftLinkingCoefficient_first (a : A) :
    (E).linkingFirstMultiplier * c.haarLeftLinkingCoefficient a = c.haarLeftLinkingCoefficient a :=
  (E).firstLinkingMultiplier_left (c.leftAdjointableCoefficient a) (c.leftAdjointableCoefficient_continuous a)

end Bost.Analytic.KasparovCycle
