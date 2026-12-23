module

public import Bost.Analytic.CountableInvariantHull
public import Bost.Analytic.HilbertModuleRestriction
public import Bost.LocallyCompact.SeparableCoefficients
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section
open Set TopologicalSpace Topology

namespace Bost.LocallyCompact

open Bost.Analytic

variable {𝕜 : Type} {G B : Type*} [RCLike 𝕜] [SeparableSpace 𝕜] [Group G]
  [TopologicalSpace G] [SecondCountableTopology G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [ContinuousStar B]
  (β : IsometricAction 𝕜 G B) [β.StronglyContinuous] (M : HilbertModule 𝕜 B)

variable {J : Type*} [Countable J] (T : J → (M.V → M.V))

omit [StarModule 𝕜 B] in
theorem exists_separable_hilbert_stage {W₀ : Set M.V} (hW₀ : W₀.Countable) :
    ∃ (W : Set M.V) (D : NonUnitalStarSubalgebra 𝕜 B),
      W.Countable ∧ W₀ ⊆ W ∧ (∀ j, MapsTo (T j) W W) ∧
      IsClosed (D : Set B) ∧ IsSeparable (D : Set B) ∧
      (∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) ∧
      let V := M.closedVectorSpan (M.coefficientVectors D W)
      W ⊆ V ∧ (∀ d : D, MapsTo (M.right d.val) (V : Set M.V) (V : Set M.V)) ∧
        ∀ (x y : V), M.inner x.val y.val ∈ D := by
  obtain ⟨W,hW,hWW,hTW⟩ := exists_countable_invariant_hull T hW₀
  let I := (fun z : M.V × M.V => M.inner z.1 z.2) '' (W ×ˢ W)
  have hI : I.Countable := (hW.prod hW).image _
  obtain ⟨D,hID,hDc,hDs,hDb⟩ := exists_separable_invariant_coefficients β
    (show IsSeparable I from ⟨I,hI,subset_closure⟩)
  have hin (x : M.V) (hx : x ∈ W) (y : M.V) (hy : y ∈ W) : M.inner x y ∈ D :=
    hID ⟨(x,y),⟨hx,hy⟩,rfl⟩
  refine ⟨W,D,hW,hWW,hTW,hDc,hDs,hDb,(M.subset_coefficientVectors D W).trans
    (M.subset_closedVectorSpan _),M.right_closedCoefficientSpan D W,?_⟩
  exact fun x y => M.inner_closedCoefficientSpan D W hDc hin x.property y.property

section PositiveInner

open scoped CStarAlgebra

variable [PartialOrder B] [StarOrderedRing B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [StarModule ℝ B]
    [NonnegSpectrumClass ℝ B] [NonUnitalContinuousFunctionalCalculus ℝ B IsSelfAdjoint]

omit [SeparableSpace 𝕜] [StarModule 𝕜 B] in
theorem exists_positiveInner_in_closedStage (D : NonUnitalStarSubalgebra 𝕜 B)
    (hD : IsClosed (D : Set B)) (x : M.V) (hx : M.inner x x ∈ D) :
    ∃ d : D, M.inner x x = star d.val * d.val := by
  let a := M.inner x x
  obtain ⟨v,hv⟩ := M.inner_positive x
  have ha : 0 ≤ a := by
    change 0 ≤ M.inner x x
    rw [hv]
    exact star_mul_self_nonneg v
  let : IsClosed (D : Set B) := hD
  have hb : CFC.sqrt a ∈ D := by
    rw [CFC.sqrt_eq_real_sqrt a ha]
    exact cfcₙ_mem Real.sqrt hx
  refine ⟨⟨CFC.sqrt a,hb⟩,?_⟩
  change a = star (CFC.sqrt a) * CFC.sqrt a
  rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self a ha]

end PositiveInner

end Bost.LocallyCompact
