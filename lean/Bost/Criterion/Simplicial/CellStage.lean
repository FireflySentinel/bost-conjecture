module

public import Bost.Criterion.Simplicial.CellColimit
public import Bost.Criterion.Simplicial.Functions

@[expose] public noncomputable section

open CategoryTheory Set Topology
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest.KKCone

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  {s : Finset V} (hs : s ∈ E.faces) (L : CellIndexSet (G := G) S (s := s))

local notation "U" => faceStabilizer G s

local instance cellStageContinuousSMul : ContinuousSMul (faceStabilizer G s) S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

def cellStageHom :
    EquivHom (cellObj E S L) (c0Obj ℂ (H := G) (Induce U (CubeProduct (s.card - 1) L))) where
  toHom :=
    { toFun := fun f => (value f).comp
        ⟨⟨E.cellHomeo hs L,(E.cellHomeo hs L).continuous⟩,
          (E.cellHomeo hs L).isClosedEmbedding.tendsto_cocompact⟩
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  equivariant g f := by
    refine ZeroAtInftyContinuousMap.ext fun p => ?_
    obtain ⟨i,t,l⟩ := p
    exact congrArg (value f) (E.cellHomeo_smul hs L g⁻¹ (i,(t,l)) i t l rfl).symm

omit [T2Space G] in
theorem cellStageHom_bijective : Function.Bijective (cellStageHom E hs L).toHom := by
  refine ⟨fun a b h => value_injective (ZeroAtInftyContinuousMap.ext fun w => ?_),fun b => ?_⟩
  · have k := DFunLike.congr_fun
      (F := C₀(Induce U (CubeProduct (s.card - 1) L),ℂ)) h ((E.cellHomeo hs L).symm w)
    change value a (E.cellHomeo hs L ((E.cellHomeo hs L).symm w)) =
      value b (E.cellHomeo hs L ((E.cellHomeo hs L).symm w)) at k
    rwa [Homeomorph.apply_symm_apply] at k
  · let c : C₀(Induce U (CubeProduct (s.card - 1) L),ℂ) := b
    let e : C(CellSpace E L,Induce U (CubeProduct (s.card - 1) L)) :=
      ⟨(E.cellHomeo hs L).symm,(E.cellHomeo hs L).symm.continuous⟩
    refine ⟨ofValue (c.comp ⟨e,(E.cellHomeo hs L).symm.isClosedEmbedding.tendsto_cocompact⟩),
      ZeroAtInftyContinuousMap.ext fun p => ?_⟩
    exact congrArg c ((E.cellHomeo hs L).symm_apply_apply p)

def cellStageIso :
    cellObj E S L ≅ c0Obj ℂ (H := G) (Induce U (CubeProduct (s.card - 1) L)) :=
  isoOfBijective (cellStageHom E hs L) (cellStageHom_bijective E hs L)

theorem cellStageIso_natural {L' : CellIndexSet (G := G) S (s := s)} (h : L ≤ L') :
    ofHom (cellRestriction E hs h) ≫ (cellStageIso E hs L).hom =
      (cellStageIso E hs L').hom ≫
        ofHom (c0Pull ℂ (induceMap U (s.card - 1) (CocompactSubspace.restrict h))
          (isClosedEmbedding_induceMap U _ (CocompactSubspace.isClosedEmbedding_restrict h))
          (induceMap_smul U _ (CocompactSubspace.restrict_smul h))) := by
  change ofHom (cellRestriction E hs h) ≫ ofHom (cellStageHom E hs L) =
    ofHom (cellStageHom E hs L') ≫ ofHom (c0Pull ℂ _ _ _)
  rw [← ofHom_comp,← ofHom_comp]
  exact congrArg ofHom (EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)

end Bost.Simplicial
