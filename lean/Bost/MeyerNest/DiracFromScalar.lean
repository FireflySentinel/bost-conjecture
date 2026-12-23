module

public import Bost.MeyerNest.CompactStageResolution
public import Bost.MeyerNest.TensorCompactLocalizing
public import Bost.MeyerNest.DiracTriangle
public import Bost.Criterion.Naturality

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated Set

namespace Bost.MeyerNest

open KK Criterion.Haar Analytic.Resolution

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "K₀" => Obj.{max u v} ℂ G
set_option hygiene false in
local notation "S" => (KK.suspension : K₀ ⥤ K₀)

attribute [local instance] instPretriangulatedStabObjSuspension

section Restriction
attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable (K : Subgroup G) [LocallyCompactSpace K]

def tensorRestrictionHom (D X : K₀) : EquivHom ((X.tensor D).res K) ((X.res K).tensor (D.res K)) where
  toHom := NonUnitalStarAlgHom.id ℂ _
  equivariant _ _ := rfl

def tensorRestrictionIsoObj (D X : K₀) : (X.tensor D).res K ≅ (X.res K).tensor (D.res K) :=
  KKCone.isoOfBijective (tensorRestrictionHom K D X) Function.bijective_id

def tensorRestrictionIso (D : K₀) : tensorRight D ⋙ res K ≅ res K ⋙ tensorRight (D.res K) :=
  NatIso.ofComponents (tensorRestrictionIsoObj K D) fun {X Y} f => by
    apply Criterion.naturality (U := tensorRight D ⋙ res K) (V := res K ⋙ tensorRight (D.res K))
      (fun A => (tensorRestrictionIsoObj K D A).hom) _ f
    intro X' Y' g
    change (res K).map (tensorClassMap D (ofHom g)) ≫ ofHom (tensorRestrictionHom K D Y') =
      ofHom (tensorRestrictionHom K D X') ≫ tensorClassMap (D.res K) ((res K).map (ofHom g))
    rw [tensorClassMap_ofHom,KKCone.res_ofHom,KKCone.res_ofHom]
    erw [tensorClassMap_ofHom]
    refine (ofHom_comp _ _).symm.trans (Eq.trans ?_ (ofHom_comp _ _))
    apply congrArg ofHom
    apply EquivHom.ext
    intro a
    rfl

end Restriction

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exists_complexDiracMap_of_scalarSplitting {P : K₀} (d : P ⟶ Obj.unit)
    (hP : localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0))
    (hd : ∀ K : compactSubgroups G, IsSplitEpi ((compactRestriction (𝕜:=ℂ) K).map d))
    (A : K₀) :
    ∃ Q : K₀, ∃ q : Q ⟶ A,
      localizingClosure compactInducedComplex.{u,v} (Stable.mk S Q 0) ∧ WeakMap q := by
  apply exists_weakMap_of_splittingReplacements _ (isLocalizing_localizingClosure compactInducedComplex.{u,v}) _ A
  intro X
  let j := tensorRightUnitIso X
  let f := (tensorRight X).map d ≫ j.hom
  refine { obj := P.tensor X
           toTarget := f
           generated := compactInducedLocalizing_tensor X P hP
           sec := ?_
           split := ?_ }
  · intro K
    let : LocallyCompactSpace K.1 := K.2.isClosed.locallyCompactSpace
    let R := res (𝕜:=ℂ) K.1
    let : IsSplitEpi (R.map d) := hd K
    let e := tensorRestrictionIso K.1 X
    exact R.map j.inv ≫ e.hom.app Obj.unit ≫ (tensorRight (X.res K.1)).map (section_ (R.map d)) ≫ e.inv.app P
  · intro K
    let : LocallyCompactSpace K.1 := K.2.isClosed.locallyCompactSpace
    let R := res (𝕜:=ℂ) K.1
    let : IsSplitEpi (R.map d) := hd K
    let e := tensorRestrictionIso K.1 X
    change (R.map j.inv ≫ e.hom.app Obj.unit ≫ (tensorRight (X.res K.1)).map (section_ (R.map d)) ≫
      e.inv.app P) ≫ R.map ((tensorRight X).map d ≫ j.hom) = 𝟙 (R.obj X)
    simp only [Category.assoc]
    have h := e.inv.naturality d
    change (tensorRight (X.res K.1)).map (R.map d) ≫ e.inv.app Obj.unit =
      e.inv.app P ≫ R.map ((tensorRight X).map d) at h
    rw [R.map_comp,← Category.assoc (e.inv.app P),← h,Category.assoc,← (tensorRight (X.res K.1)).map_comp_assoc,
      IsSplitEpi.id,CategoryTheory.Functor.map_id,Category.id_comp]
    rw [e.hom_inv_id_app_assoc,← R.map_comp,j.inv_hom_id,R.map_id]

theorem exists_complexDiracTriangle_of_scalarSplitting {P : K₀} (d : P ⟶ Obj.unit)
    (hP : localizingClosure compactInducedComplex.{u,v} (Stable.mk S P 0))
    (hd : ∀ K : compactSubgroups G, IsSplitEpi ((compactRestriction (𝕜:=ℂ) K).map d)) (A : K₀) :
    ∃ (Q N : K₀) (q : Q ⟶ A)
      (b : Stable.mk S A 0 ⟶ Stable.mk S N 0)
      (w : Stable.mk S N 0 ⟶ (Stable.mk S Q 0)⟦(1 : ℤ)⟧),
      Triangle.mk ((Stable.incl S 0).map q) b w ∈ distTriang (Stable.Stab S) ∧
        localizingClosure compactInducedComplex.{u,v} (Stable.mk S Q 0) ∧ WeaklyContractible N := by
  obtain ⟨Q,q,hQ,hq⟩ := exists_complexDiracMap_of_scalarSplitting d hP hd A
  obtain ⟨N,b,w,hT,hN⟩ := weakMap_distinguished_cocone q hq
  exact ⟨Q,N,q,b,w,hT,hQ,hN⟩

end Bost.MeyerNest
