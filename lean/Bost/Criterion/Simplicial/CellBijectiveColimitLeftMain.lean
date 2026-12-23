module

public import Bost.Criterion.Simplicial.CellBijectiveColimitLeft

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise DirectSum

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction
  Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance cellBijectiveColimitLeftMainVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitLeftMainSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitLeftMainLocallyCompact : LocallyCompactSpace H :=
  hH.locallyCompactSpace

local instance cellBijectiveColimitLeftMainSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveColimitLeftMainProper : ProperSMul H S := properSMul_of_map_closed H hH

theorem orbit_square_left_of [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ] (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (j : ℤ) (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (w : (cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj L ⟶ coefficient.{max u v,v} B j)
    (X : Total (G := H) (E.restrict H) (S := S))
    (hX : totalIndexOf.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L = X)
    (hXw : ∀ w : CellSpace (E.restrict H) L, w.val ∈ X)
    (hk : ∀ w : CellSpace (E.restrict H) L, support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set) :
    cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j (orbitInclusion.{max u v,v} H E s hs B i j ((cellColimIso.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs) (coefficient.{max u v,v} B j)).symm (AddCommGroup.DirectLimit.of (fun l => ((cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj l ⟶ coefficient.{max u v,v} B j)) ((cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).precompose (coefficient.{max u v,v} B j)) L w))) =
      AddCommGroup.DirectLimit.of (fun l => ((system.{max u v,v} E (S := S) (coreType (G := G) (faceOrbit G s))).obj l ⟶ coefficient.{max u v,v} (B.ind.{u,v} H) j)) ((system.{max u v,v} E (S := S) (coreType (G := G) (faceOrbit G s))).precompose _) (saturation.{u,v} H E X)
        (satHom.{u,v} H E μ (coreType_subgroup H (invariant_faceOrbit s)) (coefficient.{max u v,v} B j) X
          (stab.map (ofHom (pieceRestriction.{max u v,v} H E s hs i X)) ≫
            stab.map (ofHom (toPieceMap.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L X hXw hk)) ≫ w) ≫
          (indCoefficient.{u,v} H μ B j).hom) := by
  subst hX
  exact apply_apply_eq_of_eq
    (cellColimIso_symm_of.{u,v} H E B j hs i L w hXw hk)
    (orbitInclusion_of.{u,v} H E B j hs i _ _)
    (cellInduction_of.{u,v} H E μ B j (invariant_faceOrbit s) _ _)

theorem orbit_square_left [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ] (B : Obj.{max u v} ℂ H) {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s) (j : ℤ) (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (w : (cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj L ⟶ coefficient.{max u v,v} B j) :
    cellInduction.{u,v} H E (S := S) μ B (faceOrbit G s) j (orbitInclusion.{max u v,v} H E s hs B i j ((cellColimIso.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs) (coefficient.{max u v,v} B j)).symm (AddCommGroup.DirectLimit.of (fun l => ((cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj l ⟶ coefficient.{max u v,v} B j)) ((cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).precompose (coefficient.{max u v,v} B j)) L w))) =
      (AddCommGroup.DirectLimit.of (fun l => ((system.{max u v,v} E (S := S) (coreType (G := G) (faceOrbit G s))).obj l ⟶ coefficient.{max u v,v} (B.ind.{u,v} H) j)) ((system.{max u v,v} E (S := S) (coreType (G := G) (faceOrbit G s))).precompose _) (colimitSaturation.{u,v} H E hs i L) (colimitElement.{u,v} H E μ B hs i j L w)) :=
  orbit_square_left_of.{u,v} H E μ B hs i j L w (colimitTotal.{u,v} H E hs i L) rfl
    (colimitTotal_mem.{u,v} H E hs i L) (colimitTotal_support.{u,v} H E hs i L)

end Bost.Simplicial
