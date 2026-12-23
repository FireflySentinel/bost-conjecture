module

public import Bost.MeyerNest.CompactComponents
public import Bost.KK.Orbit.ProperSourceOrthogonal

@[expose] public noncomputable section

open CategoryTheory Limits

namespace Bost.MeyerNest

open KK Analytic Orbit Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable {𝕜 : Type} [RCLike 𝕜] (S : Type u) [TopologicalSpace S]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {A B : Obj.{u} 𝕜 G} {d : A ⟶ B}

theorem top_map_bijective_of_compactComponent
    (hG : IsCompact (identityComponent G : Set G)) (hd : WeakMap d) :
    Function.Bijective (Top.map S d) := by
  apply top_map_bijective_of_local_orthogonal S hd
  intro Z U R _ N hN f
  letI : CompactSpace (acting U) := isCompact_iff_compactSpace.mp (compact_liftOpenSubgroup hG U)
  exact hN.isZero_of_compactSpace.eq_of_tgt f 0

end Bost.MeyerNest
