module

public import Bost.KK.Orbit.Resolution
public import Bost.KK.Orbit.InductionWeakMap
public import Bost.MeyerNest.StableLocalizing
public import Bost.MeyerNest.DiracTriangle

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated

namespace Bost.MeyerNest

open KK Analytic Resolution Orbit

universe u v

variable {𝕜 : Type} [RCLike 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

abbrev compactSubgroups (G : Type v) [Group G] [TopologicalSpace G] :=
  {K : Subgroup G // IsCompact (K : Set G)}

instance compactSubgroups_locallyCompact (K : compactSubgroups G) : LocallyCompactSpace K.1 :=
  K.2.isClosed.locallyCompactSpace

abbrev compactRestriction (K : compactSubgroups G) : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 K.1 :=
  res K.1

set_option hygiene false in
local notation "S" => (KK.suspension : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G)

attribute [local instance] instPretriangulatedStabObjSuspension

variable (Q : ObjectProperty (Stable.Stab (KK.suspension : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 G))) (hQ : IsLocalizing Q)

include hQ in
theorem atZero_susp (X : Obj.{u} 𝕜 G) :
    Q (Stable.mk S X.susp 0) ↔ Q (Stable.mk S X 0) := by
  let e := Stable.suspIso S X 1 0 rfl
  constructor
  · intro h
    have h' := hQ.prop_shift (hQ.prop_of_iso e.symm h) 1
    change Q (Stable.mk S X (1-1)) at h'
    simpa only [sub_self] using h'
  · intro h
    have h' := hQ.prop_shift h (-1)
    change Q (Stable.mk S X (0-(-1))) at h'
    rw [zero_sub, neg_neg] at h'
    exact hQ.prop_of_iso e h'

include hQ in
private theorem atZero_cofiber {X Y B : Obj.{u} 𝕜 G} (f : EquivHom X Y)
    (e : B.susp ≅ KKCone.obj f) (hx : Q (Stable.mk S X 0))
    (hy : Q (Stable.mk S Y 0)) : Q (Stable.mk S B 0) := by
  let d := KKCone.tri f
  let T := Stable.basicTri S d 0
  have hd : d ∈ (KKCone.coneClass (𝕜 := 𝕜) (G := G)).mem :=
    ⟨d, ⟨X,Y,f,rfl⟩, ⟨Stable.CTri.Iso.refl d⟩⟩
  have hT : T ∈ distTriang (Stable.Stab S) :=
    (KKCone.coneClass (𝕜 := 𝕜) (G := G)).mem_distTriang d hd 0
  have h1 : Q T.obj₁ := (atZero_susp Q hQ Y).mpr hy
  have h3 : Q T.obj₃ := hx
  have h2 : Q T.obj₂ := hQ.ext₂ T hT h1 h3
  exact (atZero_susp Q hQ B).mp (hQ.prop_of_iso ((Stable.incl S 0).mapIso e.symm) h2)

include hQ in
theorem atZero_coproduct {I : Type*} [Countable I] (X : I → Obj.{u} 𝕜 G)
    (hx : ∀ i, Q (Stable.mk S (X i) 0)) : Q (Stable.mk S (∐ X) 0) := by
  have hs := hQ.sigma (fun i => Stable.mk S (X i) 0) hx
  exact hQ.prop_of_iso (PreservesCoproduct.iso (Stable.incl S 0) X).symm hs

include hQ in
theorem exists_weakMap_of_splittingReplacements
    (replace : ∀ A : Obj.{u} 𝕜 G,
      RelativeProjectiveReplacement
        (compactRestriction (𝕜 := 𝕜) (G := G))
        (fun X => Q (Stable.mk S X 0)) A)
    (A : Obj.{u} 𝕜 G) :
    ∃ P : Obj.{u} 𝕜 G, ∃ d : P ⟶ A, Q (Stable.mk S P 0) ∧ WeakMap d := by
  let R := compactRestriction.{u,v} (𝕜 := 𝕜) (G := G)
  let P₀ : ObjectProperty (Obj.{u} 𝕜 G) := fun X => Q (Stable.mk S X 0)
  let H : Presentation R P₀ := {
    replace := replace
    kernel := by
      intro X A e
      obtain ⟨K,k,hk,h⟩ := KKCone.relative_kernel e
      exact ⟨K,k,hk,fun i a ha => by
        let : LocallyCompactSpace i.1 := i.2.isClosed.locallyCompactSpace
        exact h i.1 a ha⟩
    cofiber := by
      intro X Y q hX hY
      obtain ⟨r⟩ := nonempty_skandalisFactorization q
      let B := suspension.objPreimage (KKCone.obj r.η)
      let e : B.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
      let eX : X ≅ r.src := ⟨r.inv,ofHom r.θ,r.inv_hom,r.hom_inv⟩
      have hX' : P₀ r.src := hQ.prop_of_iso ((Stable.incl S 0).mapIso eX) hX
      have hB : P₀ B := atZero_cofiber Q hQ r.η e hX' hY
      obtain ⟨v,hv,hl,he⟩ := KKCone.relative_cofiber q r B e
      exact ⟨B,v,hB,hv,hl,fun i hm => by
        let : LocallyCompactSpace i.1 := i.2.isClosed.locallyCompactSpace
        exact he i.1 hm⟩ }
  obtain ⟨P,d,hP,hd⟩ := exists_equivalence R H
    (fun i => by
      let : LocallyCompactSpace i.1 := i.2.isClosed.locallyCompactSpace
      exact Coproduct.restriction_preserves i.1)
    (fun X hX => atZero_coproduct Q hQ X hX) A
  exact ⟨P,d,hP,fun K hK => hd ⟨K,hK⟩⟩

include hQ in
theorem exists_weakMap_of_openStageReplacements
    (H : ∀ (U : CompactOpenStage G) (A : Obj.{u} 𝕜 G),
      ∃ P : Obj.{u} 𝕜 (acting U), ∃ d : P ⟶ A.res (acting U),
        Q (Stable.mk S (indObj (liftOpenSubgroup G U.1) P) 0) ∧ WeakMap d)
    (A : Obj.{u} 𝕜 G) :
    ∃ P : Obj.{u} 𝕜 G, ∃ d : P ⟶ A, Q (Stable.mk S P 0) ∧ WeakMap d := by
  apply exists_weakMap_of_splittingReplacements Q hQ _ A
  intro X
  choose P d hd hw using fun U => H U X
  let L (U : CompactOpenStage G) := liftOpenSubgroup G U.1
  let Y (U : CompactOpenStage G) := indObj (L U) (P U)
  let f (U : CompactOpenStage G) : Y U ⟶ stage X U :=
    (indFunctor (L U)).map (d U) ≫ (stageInducedIso X U).hom
  have hf (U : CompactOpenStage G) : WeakMap (f U) :=
    (indFunctor_weakMap (L U) (d U) (hw U)).comp
      (WeakMap.of_iso (stageInducedIso X U).hom)
  let g (U : CompactOpenStage G) : Y U ⟶ X := f U ≫ stageMap X U
  let e : (∐ Y) ⟶ X := Sigma.desc g
  have sp (K : compactSubgroups G) : IsSplitEpi ((compactRestriction (𝕜 := 𝕜) K).map e) := by
    let : LocallyCompactSpace K.1 := K.2.isClosed.locallyCompactSpace
    let F := res (𝕜 := 𝕜) K.1
    obtain ⟨U,hU⟩ := exists_compactOpenStage_containing K.1 K.2
    have := (hf U).restrict K.1 K.2
    have : IsSplitEpi (F.map (stageMap X U)) := split_subgroup (L U) X hU
    let s := section_ (F.map (stageMap X U)) ≫ inv (F.map (f U)) ≫ F.map (Sigma.ι Y U)
    refine ⟨⟨⟨s,?_⟩⟩⟩
    change s ≫ F.map e = 𝟙 _
    dsimp only [s]
    rw [Category.assoc, Category.assoc, ← F.map_comp,
      show Sigma.ι Y U ≫ e = g U from Sigma.ι_comp_desc g U,
      show F.map (g U) = F.map (f U) ≫ F.map (stageMap X U) from F.map_comp _ _]
    simp
  exact {
    obj := ∐ Y
    toTarget := e
    generated := atZero_coproduct Q hQ Y hd
    sec := fun K => by
      let := sp K
      exact section_ ((compactRestriction (𝕜 := 𝕜) K).map e)
    split := fun K => by
      let := sp K
      exact IsSplitEpi.id _ }

end Bost.MeyerNest
