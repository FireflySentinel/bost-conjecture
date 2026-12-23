module

public import Bost.Criterion.Simplicial.InducedExtension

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

local instance inducedThirdLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedThirdSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedThirdVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedThirdSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

section Boundary

variable (WH : Stratum H V) (WG : Stratum G V) (hb : ∀ s, s ∈ WH.big.set ↔ s ∈ WG.big.set)
  (hm : ∀ s, s ∈ WH.small.set ↔ s ∈ WG.small.set) (ht : ∀ s, s ∈ WH.top.set ↔ s ∈ WG.top.set)
  (B : Obj.{max u v} ℂ H) (hexH : PairExcision.{max u v,v} H)
  (hexG : PairExcision.{max u v,v} G)

include hb hm ht in
theorem piecePull_third (X : Total (G := H) (E.restrict H) (S := S))
    (Z : Total (G := G) E (S := S)) (h : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z) :
    stab.map (ofHom (piecePull E H WH.small WG.small hm X Z h)) ≫
        (indStab.{u,v} H μ).map (thirdMap (E.restrict H) WH hexH X) =
      thirdMap E WG hexG Z ≫
        (stab.map (ofHom (piecePull E H WH.top WG.top ht X Z h)))⟦(1 : ℤ)⟧' := by
  let qH := skeletonRestriction (E.restrict H) WH X
  let qG := skeletonRestriction E WG Z
  let a := piecePull E H WH.big WG.big hb X Z h
  let b := piecePull E H WH.small WG.small hm X Z h
  let c := piecePull E H WH.top WG.top ht X Z h
  have sq : ∀ x, b.toHom (qG.toHom x) = (indHom H qH).toHom (a.toHom x) := fun x =>
    congrArg (fun m : EquivHom _ _ => m.toHom x)
      (piecePull_closed E H WH.big WG.big hb X Z h hm WH.small_sub WG.small_sub
        (quotient_closed (E.restrict H) WH X) (quotient_closed E WG Z))
  let γ := coneMap (indHom H qH) qG a b sq
  have io : (cellsInclusion E WG Z).comp a =
      c.comp (indHom H (cellsInclusion (E.restrict H) WH X)) :=
    piecePull_open E H WH.big WG.big hb X Z h ht WH.top_sub WG.top_sub
      (cells_open (E.restrict H) WH X) (cells_open E WG Z)
  have hi : (coneEquivalence E WG Z).comp γ =
      (c.comp (indHom H (coneEquivalence (E.restrict H) WH X))).comp (indConeHom H qH) := by
    refine EquivHom.ext fun x => Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · exact congrArg (fun m : EquivHom _ _ => m.toHom x) io
    · refine (map_zero b.toHom).trans ?_
      exact Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
  let e := KKCone.isoOfBijective (indConeHom H qH) (indConeCurry_bijective H qH)
  let cH := coneIso (E.restrict H) WH hexH X
  let cG := coneIso E WG hexG Z
  let J := (indStab.{u,v} H μ).mapIso cH
  have hJ : J.hom = stab.map (ofHom (indHom H (coneEquivalence (E.restrict H) WH X))) :=
    indStab_ofHom H μ _
  have key : stab.map (ofHom γ) ≫ stab.map e.inv ≫ J.inv = cG.inv ≫ stab.map (ofHom c) := by
    refine (Iso.eq_inv_comp cG).mpr ?_
    have w : cG.hom ≫ stab.map (ofHom γ) ≫ stab.map e.inv = stab.map (ofHom c) ≫ J.hom := by
      rw [hJ]
      have k : ofHom (coneEquivalence E WG Z) ≫ ofHom γ ≫ e.inv =
          ofHom c ≫ ofHom (indHom H (coneEquivalence (E.restrict H) WH X)) := by
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (Iso.comp_inv_eq e).mpr ?_
        refine (ofHom_comp _ _).symm.trans ((congrArg ofHom hi).trans ?_)
        exact (ofHom_comp _ _).trans (congrArg (· ≫ e.hom) (ofHom_comp _ _))
      change stab.map (ofHom (coneEquivalence E WG Z)) ≫ stab.map (ofHom γ) ≫ stab.map e.inv =
        stab.map (ofHom c) ≫ stab.map (ofHom (indHom H (coneEquivalence (E.restrict H) WH X)))
      exact (congrArg (stab.map (ofHom (coneEquivalence E WG Z)) ≫ ·)
        (stab.map_comp _ _).symm).trans ((stab.map_comp _ _).symm.trans
          ((congrArg stab.map k).trans (stab.map_comp _ _)))
    refine Eq.trans ?_ ((Iso.comp_inv_eq J).mpr w)
    exact (congrArg (cG.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  have third : (indStab.{u,v} H μ).map (thirdMap (E.restrict H) WH hexH X) =
      coneBoundary (indHom H qH) ≫ (stab.map e.inv ≫ J.inv)⟦(1 : ℤ)⟧' := by
    refine ((indStab.{u,v} H μ).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (indStab_coneBoundary H μ qH)
      (Stable.map_shift (ClosedInduction.indFunctor H μ) (indSuspNatIso H μ) cH.inv 1)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (coneBoundary (indHom H qH) ≫ ·)
      ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _).symm)
  refine (congrArg (stab.map (ofHom b) ≫ ·) third).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (stab.map e.inv ≫ J.inv)⟦(1 : ℤ)⟧')
    (coneBoundary_natural (indHom H qH) qG a b sq)).trans ?_
  change (coneBoundary qG ≫ (stab.map (ofHom γ))⟦(1 : ℤ)⟧') ≫
      (stab.map e.inv ≫ J.inv)⟦(1 : ℤ)⟧' =
    (coneBoundary qG ≫ cG.inv⟦(1 : ℤ)⟧') ≫ (stab.map (ofHom c))⟦(1 : ℤ)⟧'
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (coneBoundary qG ≫ ·) ?_
  exact ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _).symm.trans
    ((congrArg (shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map key).trans
      ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _))

end Boundary

end Bost.Simplicial
