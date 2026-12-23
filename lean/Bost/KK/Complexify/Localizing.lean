module

public import Bost.KK.Complexify.ClassFunctor
public import Bost.KK.Complexify.ConeForm
public import Bost.KK.Complexify.FunctionForms
public import Bost.KK.Complexify.CoproductForm
public import Bost.KK.Complexify.InducedComparison
public import Bost.Criterion.Haar.CompactInducedObjects
public import Bost.MeyerNest.StableLocalizing
public import Bost.KK.Coproduct.Universal
public import Bost.KK.SuspensionFullyFaithful

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set ZeroObject

namespace Bost.KK.Complexify

open Analytic Existence Statement MeyerNest Criterion.Haar

universe u v


attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option hygiene false in
local notation "R" => Obj.{max u v} ℝ G
set_option hygiene false in
local notation "C" => Obj.{max u v} ℂ G
set_option hygiene false in
local notation "SR" => KK.suspension.{max u v,v} (𝕜:=ℝ) (G:=G)
set_option hygiene false in
local notation "SC" => KK.suspension.{max u v,v} (𝕜:=ℂ) (G:=G)
local notation "KR" => Stable.Stab (SR : R ⥤ R)
local notation "KC" => Stable.Stab (SC : C ⥤ C)
set_option hygiene false in
local notation "coneR" => KKCone.coneClass.{max u v,v} (𝕜:=ℝ) (G:=G)
set_option hygiene false in
local notation "coneC" => KKCone.coneClass.{max u v,v} (𝕜:=ℂ) (G:=G)
local instance complexTriangulated : Pretriangulated KC := (coneC).pretriangulated

@[expose] def compactInducedReal : ObjectProperty KR := fun T =>
  ∃ (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℝ L),
    let := hL.isClosed
    Nonempty (Stable.mk SR (B.realInd L) 0 ≅ T)

@[expose] def compactInducedRealLocalizing : ObjectProperty KR :=
  letI := (coneR).pretriangulated
  localizingClosure compactInducedReal.{u,v}

private abbrev locus (Q : ObjectProperty KC) : ObjectProperty R := fun X => Q (Stable.mk SC (obj X) 0)

private def atZeroIso {X Y : C} (e : X ≅ Y) : Stable.mk SC X 0 ≅ Stable.mk SC Y 0 :=
  (Stable.incl SC 0).mapIso e

private theorem locus_of_iso {Q : ObjectProperty KC} (hQ : IsLocalizing Q) {X Y : R}
    (e : X ≅ Y) (h : Q (Stable.mk SC (obj X) 0)) : Q (Stable.mk SC (obj Y) 0) := by
  let i : obj X ≅ obj Y := Complexify.mapIso e
  let j : Stable.mk SC (obj X) 0 ≅ Stable.mk SC (obj Y) 0 := atZeroIso.{u,v} i
  exact hQ.prop_of_iso j h

private theorem locus_isClosedUnderIsomorphisms {Q : ObjectProperty KC} (hQ : IsLocalizing Q) :
    (locus.{u,v} Q).IsClosedUnderIsomorphisms := by
  refine ⟨?_⟩
  intro X Y e h
  exact locus_of_iso.{u,v} (Q := Q) hQ (X := X) (Y := Y) e h

private def suspFormIso (X : R) : obj X.susp ≅ (obj X).susp :=
  formIso (form X.susp) (suspRealForm (form X) 1) (compat X.susp) (suspRealForm_compat (form X) (compat X) 1)

private theorem locus_susp {Q : ObjectProperty KC} (hQ : IsLocalizing Q) (X : R) :
    Q (Stable.mk SC (obj X.susp) 0) ↔ Q (Stable.mk SC (obj X) 0) := by
  let e : Stable.mk SC (obj X.susp) 0 ≅ Stable.mk SC (obj X) 1 :=
    atZeroIso.{u,v} (suspFormIso.{u,v} X) ≪≫ (Stable.suspIso SC (obj X) 1 0 rfl).symm
  constructor
  · intro h
    have hh := hQ.prop_of_iso e h
    have hs := hQ.prop_shift hh 1
    change Q (Stable.mk SC (obj X) (1-1)) at hs
    rwa [sub_self] at hs
  · intro h
    have hh := hQ.prop_shift h (-1)
    change Q (Stable.mk SC (obj X) (0-(-1))) at hh
    rw [zero_sub,neg_neg] at hh
    exact hQ.prop_of_iso e.symm hh

private def coproductObjIso {𝕜 : Type} [RCLike 𝕜] {J : Type} [Countable J]
    (X : J → Obj.{max u v} 𝕜 G) : Coproduct.obj X ≅ ∐ X :=
  (Coproduct.isColimit X).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor X))

private theorem locus_sum {Q : ObjectProperty KC} (hQ : IsLocalizing Q) (J : Type) [Countable J]
    (X : J → R) (hX : ∀ i, Q (Stable.mk SC (obj (X i)) 0)) : Q (Stable.mk SC (obj (∐ X)) 0) := by
  let eR := coproductObjIso.{u,v} X
  let Y : J → C := obj ∘ X
  let eC := coproductObjIso.{u,v} Y
  let e : obj (Coproduct.obj X) ≅ Coproduct.obj Y :=
    formIso (form (Coproduct.obj X)) (coproductRealForm X) (compat (Coproduct.obj X)) (coproductRealForm_compat X)
  let s : Stable.mk SC (obj (Coproduct.obj X)) 0 ≅ ∐ (fun i => Stable.mk SC (Y i) 0) :=
    atZeroIso.{u,v} (e ≪≫ eC) ≪≫ PreservesCoproduct.iso (Stable.incl SC 0) Y
  have hh := hQ.sigma (fun i => Stable.mk SC (Y i) 0) hX
  have hc : Q (Stable.mk SC (obj (Coproduct.obj X)) 0) := hQ.prop_of_iso s.symm hh
  exact locus_of_iso.{u,v} hQ eR hc

private theorem locus_cone_hom {Q : ObjectProperty KC} (hQ : IsLocalizing Q)
    {A B : R} (f : EquivHom A B) (hs : locus.{u,v} Q B.susp) (hc : locus.{u,v} Q (KKCone.obj f)) : locus.{u,v} Q A := by
  let g : EquivHom (obj A) (obj B) := complexHom f
  let d : Stable.CTri SC := KKCone.tri g
  have hd : d ∈ KKCone.gen := ⟨obj A,obj B,g,rfl⟩
  have hm : d ∈ (coneC).mem := ⟨d,hd,⟨Stable.CTri.Iso.refl d⟩⟩
  let T : Triangle KC := Stable.basicTri SC d 0
  have hT : T ∈ distTriang KC := (coneC).mem_distTriang d hm 0
  let e₁ : Stable.mk SC (obj B.susp) 0 ≅ T.obj₁ := atZeroIso.{u,v} (suspFormIso.{u,v} B)
  let e₂ : Stable.mk SC (obj (KKCone.obj f)) 0 ≅ T.obj₂ :=
    atZeroIso.{u,v} (formIso (form (KKCone.obj f)) (coneRealForm f)
      (compat (KKCone.obj f)) (coneRealForm_compat f))
  have h₁ : Q T.obj₁ := hQ.prop_of_iso e₁ hs
  have h₂ : Q T.obj₂ := hQ.prop_of_iso e₂ hc
  exact hQ.ext₃ T hT h₁ h₂

private theorem locus_cone {Q : ObjectProperty KC} (hQ : IsLocalizing Q)
    (d : Stable.CTri SR) (hd : d ∈ (coneR).mem)
    (hB : locus.{u,v} Q ((SR).obj (Stable.CTri.B (S:=SR) d)))
    (hC : locus.{u,v} Q (Stable.CTri.C (S:=SR) d)) : locus.{u,v} Q (Stable.CTri.A (S:=SR) d) := by
  obtain ⟨t,⟨A,B,f,rfl⟩,⟨e⟩⟩ := hd
  have hs : locus.{u,v} Q B.susp := locus_of_iso.{u,v} hQ ((SR).mapIso e.β) hB
  have hc : locus.{u,v} Q (KKCone.obj f) := locus_of_iso.{u,v} hQ e.γ hC
  exact locus_of_iso.{u,v} hQ e.α.symm (locus_cone_hom.{u,v} hQ f hs hc)

section

local instance : Pretriangulated KR := (coneR).pretriangulated

private theorem locus_zero {Q : ObjectProperty KC} (hQ : IsLocalizing Q) : locus.{u,v} Q (0 : R) := by
  let X : R := 0
  have hX : IsZero X := isZero_zero R
  have hz : IsZero (obj X) := Complexify.isZero (compat X) hX
  exact hQ.prop_zero (Stable.isZero_mk SC hz 0)

private theorem locus_isLocalizing {Q : ObjectProperty KC} (hQ : IsLocalizing Q) :
    IsLocalizing (Stable.liftProperty SR (locus.{u,v} Q)) := by
  let := locus_isClosedUnderIsomorphisms.{u,v} hQ
  apply Stable.isLocalizing_liftProperty SR (locus.{u,v} Q) (locus_susp.{u,v} hQ) (coneR)
  · exact locus_zero.{u,v} hQ
  · exact locus_sum.{u,v} hQ
  · exact locus_cone.{u,v} hQ

theorem map_localizing_realCompactInduced (X : R) (n : ℤ)
    (hX : compactInducedRealLocalizing.{u,v} (Stable.mk SR X n)) :
    localizingClosure (compactInducedComplex.{u,v} (G:=G)) (Stable.mk SC (obj X) n) := by
  let Q : ObjectProperty KC := localizingClosure compactInducedComplex.{u,v}
  have hQ : IsLocalizing Q := isLocalizing_localizingClosure compactInducedComplex.{u,v}
  let := locus_isClosedUnderIsomorphisms.{u,v} hQ
  have hGen : (compactInducedReal.{u,v} : ObjectProperty KR) ≤ Stable.liftProperty SR (locus.{u,v} Q) := by
    rintro T ⟨L,hL,B,⟨e⟩⟩
    let : IsClosed (L : Set G) := hL.isClosed
    have hC : (compactInducedComplex.{u,v} : ObjectProperty KC) (Stable.mk SC (obj (B.realInd L)) 0) :=
      ⟨L,hL,obj B,⟨atZeroIso.{u,v} (inducedFormIso L B).symm⟩⟩
    exact ⟨B.realInd L,0,⟨e⟩,le_localizingClosure compactInducedComplex.{u,v} _ hC⟩
  change localizingClosure compactInducedReal.{u,v} (Stable.mk SR X n) at hX
  have hh := localizingClosure_le (locus_isLocalizing.{u,v} hQ) hGen _ hX
  have hx : Q (Stable.mk SC (obj X) 0) := (Stable.liftProperty_mk SR (locus.{u,v} Q) (locus_susp.{u,v} hQ) X n).mp hh
  have hs := hQ.prop_shift hx (-n)
  change Q (Stable.mk SC (obj X) (0-(-n))) at hs
  rwa [zero_sub,neg_neg] at hs

end

end Bost.KK.Complexify
