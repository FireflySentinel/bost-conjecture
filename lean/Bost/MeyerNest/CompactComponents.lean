module

public import Bost.Analytic.CompactOpenOvergroup
public import Bost.Analytic.CompactCosetProjection

@[expose] public section

namespace Bost.MeyerNest

open Analytic

theorem compact_liftOpenSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsCompact (identityComponent G : Set G))
    (U : CompactOpenStage G) : IsCompact (liftOpenSubgroup G U.1 : Set G) :=
  isCompact_preimage_compactCosetProjection (identityComponent G) hG U.2

end Bost.MeyerNest
