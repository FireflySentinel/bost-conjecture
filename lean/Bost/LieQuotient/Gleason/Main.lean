module

public import Bost.LieQuotient.Defs
public import Bost.LieQuotient.Gleason.Weak
public import Bost.LieQuotient.Gleason.Commutator
public import Bost.LieQuotient.Gleason.ChartOf
public import Bost.LieQuotient.Gleason.Lie

@[expose] public section

open Set Filter Topology

namespace Bost.LieQuotient

universe u

theorem nonempty_lieData (L : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L] (h : NoSmallSubgroups L) :
    Nonempty (LieData L) := by
  obtain ⟨N₀⟩ := Gleason.exists_weakGleasonNorm L h
  obtain ⟨N⟩ := N₀.exists_gleasonNorm
  obtain ⟨d, ⟨Φ⟩⟩ := Gleason.exists_chart N
  exact Φ.nonempty_lieData

end Bost.LieQuotient
