module

public import Bost.Criterion.Simplicial.InducedThird

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

attribute [local instance] inducedThirdLocallyCompact inducedThirdSecondCountable

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

attribute [local instance] inducedThirdVertices inducedThirdSpace

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

omit hc in
private theorem stage_boundary_stab {A A' : Obj.{max u v} ℂ H} {P P' : Obj.{max u v} ℂ G}
    (p : EquivHom P (A.ind H)) (p' : EquivHom P' (A'.ind H))
    (tH : (stab.{max u v,v} (G := H)).obj A ⟶ (stab.obj A')⟦(1 : ℤ)⟧)
    (tG : (stab.{max u v,v} (G := G)).obj P ⟶ (stab.obj P')⟦(1 : ℤ)⟧)
    (k : stab.map (ofHom p) ≫ (indStab.{u,v} H μ).map tH = tG ≫ (stab.map (ofHom p'))⟦(1 : ℤ)⟧')
    {B : Obj.{max u v} ℂ H} (j : ℤ) (y : stab.obj A' ⟶ coefficient B j) :
    (stab.map (ofHom p) ≫ (indStab.{u,v} H μ).map ((tH ≫ y⟦(1 : ℤ)⟧') ≫ (coefficientShift B j).inv)) ≫
        (indCoefficient H μ B (j+1)).hom =
      (tG ≫ ((stab.map (ofHom p') ≫ (indStab.{u,v} H μ).map y) ≫ (indCoefficient H μ B j).hom)⟦(1 : ℤ)⟧') ≫
        (coefficientShift (B.ind H) j).inv :=
  stage_boundary.{u,v} H μ (stab.map (ofHom p)) (stab.map (ofHom p')) tH tG k j y

section Boundary

variable (WH : Stratum H V) (WG : Stratum G V) (hb : ∀ s, s ∈ WH.big.set ↔ s ∈ WG.big.set)
  (hm : ∀ s, s ∈ WH.small.set ↔ s ∈ WG.small.set) (ht : ∀ s, s ∈ WH.top.set ↔ s ∈ WG.top.set)
  (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

include hb hm ht in
theorem satHom_boundary (j : ℤ) (X : Total (G := H) (E.restrict H) (S := S))
    (y : (system (E.restrict H) (S := S) WH.top).obj X ⟶ coefficient B j) :
    satHom H E μ hm (coefficient B (j+1)) X
          ((thirdMap (E.restrict H) WH hexH X ≫ y⟦(1 : ℤ)⟧') ≫ (coefficientShift B j).inv) ≫
        (indCoefficient H μ B (j+1)).hom =
      (thirdMap E WG hexG (saturation H E X) ≫
          (satHom H E μ ht (coefficient B j) X y ≫ (indCoefficient H μ B j).hom)⟦(1 : ℤ)⟧') ≫
        (coefficientShift (B.ind H) j).inv := by
  rw [satHom_apply H E μ hm,satHom_apply H E μ ht]
  exact stage_boundary_stab.{u,v} H μ _ _ (thirdMap (E.restrict H) WH hexH X) (thirdMap E WG hexG (saturation H E X))
    (piecePull_third H E μ WH WG hb hm ht hexH hexG X (saturation H E X) (saturation_spec H E X)) j y

end Boundary

end Bost.Simplicial
