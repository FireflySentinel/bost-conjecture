module

public import Bost.KK.Pullback

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Limits

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def WeaklyContractible (N : KK.Obj.{u} 𝕜 G) : Prop :=
  ∀ (K : Subgroup G) (hK : IsCompact (K : Set G)),
    letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    IsZero ((KK.res K).obj N)

theorem WeaklyContractible.isZero {N : KK.Obj.{u} 𝕜 G} (h : WeaklyContractible N)
    (K : Subgroup G) [LocallyCompactSpace K] (hK : IsCompact (K : Set G)) :
    IsZero ((KK.res K).obj N) :=
  h K hK

theorem weaklyContractible_iff {N : KK.Obj.{u} 𝕜 G} :
    WeaklyContractible N ↔ ∀ (K : Subgroup G) [LocallyCompactSpace K],
      IsCompact (K : Set G) → IsZero ((KK.res K).obj N) :=
  ⟨fun h K _ hK => h.isZero K hK, fun h K hK => by
    let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
    exact h K hK⟩

theorem WeaklyContractible.isZero_of_compactSpace [CompactSpace G]
    {N : KK.Obj.{u} 𝕜 G} (h : WeaklyContractible N) : IsZero N := by
  let K : Subgroup G := ⊤
  have hK : IsCompact (K : Set G) := isCompact_univ
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  let p : G →* K := {
    toFun := fun g => ⟨g,Subgroup.mem_top g⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hp : Continuous p := continuous_id.subtype_mk _
  have hz := (KK.pullback p hp).map_isZero (h.isZero K hK)
  exact hz

end Bost.MeyerNest
