module

public import Bost.Analytic.ConnectedSolvableRadical
public import Bost.LocallyCompact.CompactQuotientPullback
public import Bost.LocallyCompact.SolvableInvariantMean

@[expose] public section

open Set MeasureTheory

namespace Bost.Analytic

variable {G L : Type*} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [IsTopologicalGroup L] [T2Space G] [T2Space L]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

noncomputable def invariantMean_compact_solvable_comm_pullback
    (q : G →* L) (hq : Continuous q) (hqo : IsOpenMap q) (hqs : Function.Surjective q)
    (hqK : IsCompact (q.ker : Set G))
    {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    (r : L →* S) (hr : Continuous r) (hro : IsOpenMap r) (hrs : Function.Surjective r)
    [Group.IsSolvable r.ker]
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (s : S →* Q) (hs : Continuous s) (hso : IsOpenMap s) (hss : Function.Surjective s)
    [IsMulCommutative s.ker] (K : Subgroup Q) (hK : IsCompact (K : Set Q)) :
    InvariantRUCMean (K.comap (s.comp (r.comp q))) := by
  letI : CompactSpace q.ker := isCompact_iff_compactSpace.mp hqK
  let mq : InvariantRUCMean q.ker := InvariantRUCMean.ofCompactGroup
  let mr : InvariantRUCMean r.ker := Classical.choice (InvariantRUCMean.nonempty_of_solvable _)
  let ms : InvariantRUCMean s.ker := Classical.choice (InvariantRUCMean.nonempty_of_solvable _)
  let mqr := invariantMean_ker_comp q r hq hqo hqs mq mr
  let mqrs := invariantMean_ker_comp (r.comp q) s (hr.comp hq) (hro.comp hqo) (hrs.comp hqs) mqr ms
  exact invariantMean_comap_of_compact (s.comp (r.comp q)) K (hs.comp (hr.comp hq))
    (hso.comp (hro.comp hqo)) (hss.comp (hrs.comp hqs)) hK mqrs

end Bost.Analytic
