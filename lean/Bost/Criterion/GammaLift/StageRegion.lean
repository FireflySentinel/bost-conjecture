module

public import Bost.Criterion.Gamma.ProperDescentAction
public import Bost.Criterion.Simplicial.Complex
public import Bost.Criterion.Haar.Objects
public import Bost.KK.ProperSupportedObject

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {Z : CocompactSubspace G S} (P : ProperSupportedObject.{max u v,v} G)

local notation "Dz" => spaceObj (G := G) ℂ Z

local instance regionProperSMul : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable (W : CocompactSubspace G (Z × P.space))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S]
  [ProperSMul G S] in
theorem exists_compacts_region :
    ∃ C : Compacts P.space, ∀ x ∈ (W : Set (Z × P.space)), x.2 ∈ pieceOpen (G := G) C := by
  obtain ⟨K, hK, hc⟩ := W.exists_isCompact_cover
  have hK2 : IsCompact ((fun w : W => (w : Z × P.space).2) '' K) :=
    hK.image (continuous_snd.comp continuous_subtype_val)
  obtain ⟨C, hC, hsub⟩ := exists_compact_superset hK2
  refine ⟨⟨C, hC⟩, fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := hc ⟨x, hx⟩
  refine ⟨g, mem_univ _, (g⁻¹ • x).2, hsub ⟨g⁻¹ • (⟨x, hx⟩ : W), hg, rfl⟩, ?_⟩
  change g • g⁻¹ • x.2 = x.2
  rw [smul_inv_smul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] in
theorem isCompact_region_fibres (Y : Set Z) (hY : IsCompact Y) :
    IsCompact (Prod.snd '' ((W : Set (Z × P.space)) ∩ Prod.fst ⁻¹' Y)) := by
  obtain ⟨K, hK, hc⟩ := W.exists_isCompact_cover
  have h1 : IsCompact ((fun w : W => (w : Z × P.space).1) '' K) :=
    hK.image (continuous_fst.comp continuous_subtype_val)
  have h2 : IsCompact ((fun w : W => (w : Z × P.space).2) '' K) :=
    hK.image (continuous_snd.comp continuous_subtype_val)
  let E : Set G := {g | (g • ((fun w : W => (w : Z × P.space).1) '' K) ∩ Y).Nonempty}
  have hE : IsCompact E := ProperSMul.isCompact_setOfPred_inter_nonempty h1 hY
  have h3 : IsCompact (E • ((fun w : W => (w : Z × P.space).2) '' K)) := hE.smul_set h2
  have h4 : IsClosed ((W : Set (Z × P.space)) ∩ Prod.fst ⁻¹' Y) :=
    W.isClosed.inter (hY.isClosed.preimage continuous_fst)
  have h5 : IsCompact ((W : Set (Z × P.space)) ∩ Prod.fst ⁻¹' Y) := by
    refine (hY.prod h3).of_isClosed_subset h4 fun x hx => ⟨hx.2, ?_⟩
    obtain ⟨g, hg⟩ := hc ⟨x, hx.1⟩
    have hgE : g ∈ E := by
      refine ⟨x.1, ⟨g⁻¹ • x.1, ⟨g⁻¹ • (⟨x, hx.1⟩ : W), hg, rfl⟩, ?_⟩, hx.2⟩
      change g • g⁻¹ • x.1 = x.1
      rw [smul_inv_smul]
    have h6 : g • (g⁻¹ • x.2) ∈ E • ((fun w : W => (w : Z × P.space).2) '' K) :=
      smul_mem_smul hgE ⟨g⁻¹ • (⟨x, hx.1⟩ : W), hg, rfl⟩
    rwa [smul_inv_smul] at h6
  exact h5.image continuous_snd

end Bost.Criterion.GammaLift
