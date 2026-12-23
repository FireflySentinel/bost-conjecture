module

public import Bost.Criterion.Simplicial.CellBijectiveColimitDefs

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise DirectSum

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction
  Criterion.Haar

universe u v

attribute [local instance] Top.group

theorem apply_apply_eq_of_eq {α β γ : Sort*} {F : β → γ} {K : α → β} {a a' : α} {b : β} {c : γ}
    (h₁ : a=a') (h₂ : K a'=b) (h₃ : F b=c) : F (K a)=c := by
  rw [h₁,h₂,h₃]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance cellBijectiveColimitLeftVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitLeftSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance cellBijectiveColimitLeftLocallyCompact : LocallyCompactSpace H :=
  hH.locallyCompactSpace

local instance cellBijectiveColimitLeftSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance cellBijectiveColimitLeftProper : ProperSMul H S := properSMul_of_map_closed H hH

section Left

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  (B : Obj.{max u v} ℂ H) (j : ℤ)

theorem cellInduction_of {P : Set (Finset V)} (hP : InvariantCells G P)
    (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system.{max u v,v} (E.restrict H) (S := S) (coreType (G := H) P)).obj X ⟶
      coefficient.{max u v,v} B j) :
    cellInduction.{u,v} H E (S := S) μ B P j
        (AddCommGroup.DirectLimit.of
          (fun l => ((system.{max u v,v} (E.restrict H) (S := S) (coreType (G := H) P)).obj l ⟶
            coefficient.{max u v,v} B j))
          ((system.{max u v,v} (E.restrict H) (S := S) (coreType (G := H) P)).precompose
            (coefficient.{max u v,v} B j)) X x) =
      AddCommGroup.DirectLimit.of
        (fun l => ((system.{max u v,v} E (S := S) (coreType (G := G) P)).obj l ⟶
          coefficient.{max u v,v} (B.ind.{u,v} H) j))
        ((system.{max u v,v} E (S := S) (coreType (G := G) P)).precompose _)
        (saturation.{u,v} H E X)
        (satHom.{u,v} H E μ (coreType_subgroup H hP) (coefficient.{max u v,v} B j) X x ≫
          (indCoefficient.{u,v} H μ B j).hom) := by
  rw [cellInduction_eq H E μ B hP,AddMonoidHom.comp_apply]
  refine (congrArg _ (levelMap_of.{u,v} H E μ (coreType_subgroup H hP)
    (coefficient.{max u v,v} B j) X x)).trans ?_
  rw [InverseSystem.post_of]

variable {s : Finset V} (hs : s ∈ E.faces) (i : orbitIndex H s)

omit [MeasurableSpace H] [BorelSpace H] [ProperSMul G S] hc in
theorem orbitInclusion_of (X : Total (G := H) (E.restrict H) (S := S))
    (x : (system.{max u v,v} (E.restrict H) (S := S) (orbitType H s i)).obj X ⟶
      coefficient.{max u v,v} B j) :
    orbitInclusion.{max u v,v} H E s hs B i j
        (AddCommGroup.DirectLimit.of
          (fun l => ((system.{max u v,v} (E.restrict H) (S := S) (orbitType H s i)).obj l ⟶
            coefficient.{max u v,v} B j))
          ((system.{max u v,v} (E.restrict H) (S := S) (orbitType H s i)).precompose
            (coefficient.{max u v,v} B j)) X x) =
      AddCommGroup.DirectLimit.of
        (fun l => ((system.{max u v,v} (E.restrict H) (S := S) (coreType (G := H) (faceOrbit G s))).obj l ⟶
          coefficient.{max u v,v} B j))
        ((system.{max u v,v} (E.restrict H) (S := S) (coreType (G := H) (faceOrbit G s))).precompose
          (coefficient.{max u v,v} B j)) X
        (show (system.{max u v,v} (E.restrict H) (S := S) (coreType (G := H) (faceOrbit G s))).obj X ⟶
            coefficient.{max u v,v} B j from
          stab.map (ofHom (pieceRestriction.{max u v,v} H E s hs i X)) ≫ x) :=
  InverseSystem.Hom.colim_of _ _ _ _

omit [MeasurableSpace H] [BorelSpace H] hc in
theorem cellColimIso_symm_of (L : CellIndexSet (G := H) S (s := orbitFace H s i))
    (w : (cellSystem.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)).obj L ⟶
      coefficient.{max u v,v} B j)
    (hXw : ∀ w : CellSpace (E.restrict H) L,
      w.val ∈ totalIndexOf.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L)
    (hk : ∀ w : CellSpace (E.restrict H) L, support (E.restrict H) w.val.2 ∈
      (coreType (G := H) (faceOrbit H (orbitFace H s i))).set) :
    (cellColimIso.{max u v,v} (E.restrict H) (S := S) (orbitFace_mem H E s i hs)
          (coefficient.{max u v,v} B j)).symm
        (AddCommGroup.DirectLimit.of
          (fun l => ((cellSystem.{max u v,v} (E.restrict H) (S := S)
            (orbitFace_mem H E s i hs)).obj l ⟶ coefficient.{max u v,v} B j))
          ((cellSystem.{max u v,v} (E.restrict H) (S := S)
            (orbitFace_mem H E s i hs)).precompose (coefficient.{max u v,v} B j)) L w) =
      AddCommGroup.DirectLimit.of
        (fun l => ((system.{max u v,v} (E.restrict H) (S := S) (orbitType H s i)).obj l ⟶
          coefficient.{max u v,v} B j))
        ((system.{max u v,v} (E.restrict H) (S := S) (orbitType H s i)).precompose
          (coefficient.{max u v,v} B j))
        (totalIndexOf.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs) L)
        (stab.map (ofHom (toPieceMap.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs)
          L _ hXw hk)) ≫ w) :=
  fromCellColim_of.{max u v,v} (E.restrict H) (orbitFace_mem H E s i hs)
    (coefficient.{max u v,v} B j) L w

end Left

end Bost.Simplicial
