module

public import Bost.KK.Orbit.Replacement
public import Bost.KK.Coproduct.Pullback
public import Bost.Analytic.RelativeResolution
public import Bost.MeyerNest.KKCone.Cofiber
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

namespace Bost.KK.Orbit

open CategoryTheory CategoryTheory.Limits Analytic Analytic.Resolution MeyerNest

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {X Y : Obj.{u} 𝕜 G}

abbrev acting (U : CompactOpenStage G) : Subgroup G := (liftOpenSubgroup G U.val).toSubgroup

instance locallyCompact (U : CompactOpenStage G) : LocallyCompactSpace (acting U) :=
  (liftOpenSubgroup G U.val).isOpen.locallyCompactSpace

def StageEquivalence (f : X ⟶ Y) : Prop :=
  ∀ U : CompactOpenStage G, IsIso ((res (acting U)).map f)

theorem StageEquivalence.weak {f : X ⟶ Y} (h : StageEquivalence f) : WeakMap f := by
  intro K hK
  let : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
  obtain ⟨U,hU⟩ := exists_compactOpenStage_containing K hK
  have := h U
  let p : K →* acting U := inclusionIntoCompactOpenStage U hU
  have hp : Continuous p := continuous_inclusionIntoCompactOpenStage U hU
  let F := pullback.{u} (𝕜 := 𝕜) p hp
  have he : res.{u} (𝕜 := 𝕜) (acting U) ⋙ F = res K :=
    pullback_comp p hp (acting U).subtype continuous_subtype_val
  rw [← he]
  exact Functor.map_isIso F _

inductive Generated : Obj.{u} 𝕜 G → Prop
  | stages (A : Obj.{u} 𝕜 G) : Generated (replacement A)
  | iso {A B : Obj.{u} 𝕜 G} (e : A ≅ B) (h : Generated A) : Generated B
  | cofiber {A B Q : Obj.{u} 𝕜 G} (f : EquivHom A B) (e : Q.susp ≅ KKCone.obj f)
      (hA : Generated A) (hB : Generated B) : Generated Q
  | sum (A : ℕ → Obj.{u} 𝕜 G) (h : ∀ n, Generated (A n)) : Generated (∐ A)

abbrev restrictions (U : CompactOpenStage G) : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 (acting U) :=
  res (acting U)

def initial (A : Obj.{u} 𝕜 G) :
    RelativeProjectiveReplacement restrictions Generated A where
  obj := replacement A
  toTarget := toTarget A
  generated := Generated.stages A
  sec U := by
    have := split_stage A U (K := acting U) le_rfl
    exact section_ ((res (acting U)).map (toTarget A))
  split U := by
    have := split_stage A U (K := acting U) le_rfl
    exact IsSplitEpi.id ((res (acting U)).map (toTarget A))


def presentation : Presentation (restrictions.{u} (G := G) (𝕜 := 𝕜)) Generated where
  replace := initial
  kernel f := by
    obtain ⟨K,u,hu,hk⟩ := KKCone.relative_kernel f
    exact ⟨K,u,hu,fun i a ha => hk (acting i) a ha⟩
  cofiber := by
    intro E X q hE hX
    obtain ⟨r⟩ := nonempty_skandalisFactorization q
    let B := suspension.objPreimage (KKCone.obj r.η)
    let e : B.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
    have ht := Generated.iso (A := E) ⟨r.inv,ofHom r.θ,r.inv_hom,r.hom_inv⟩ hE
    obtain ⟨v,hv,hl,he⟩ := KKCone.relative_cofiber q r B e
    refine ⟨B,v,Generated.cofiber r.η e ht hX,hv,hl,?_⟩
    intro i hm
    exact he (acting i) hm

theorem exists_resolution (A : Obj.{u} 𝕜 G) :
    ∃ (P : Obj.{u} 𝕜 G) (D : P ⟶ A), Generated P ∧ StageEquivalence D :=
  exists_equivalence restrictions presentation
    (fun i => Coproduct.restriction_preserves (acting i)) Generated.sum A

end Bost.KK.Orbit
