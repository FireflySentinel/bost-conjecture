module

public import Bost.KK.Orbit.OpenSubgroupCategoricalAdjunction
public import Bost.KK.Orbit.OpenSubgroupCone
public import Bost.MeyerNest.StableLocalizing
public import Bost.KK.SuspensionFullyFaithful
public import Bost.KK.Coproduct.Universal
public import Bost.MeyerNest.KKCone

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set ZeroObject

namespace Bost.KK.Orbit

open MeyerNest

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)


set_option hygiene false in
local notation "SG" => KK.suspension.{u,v} (𝕜 := 𝕜) (G := G)
set_option hygiene false in
local notation "SU" => KK.suspension.{u,v} (𝕜 := 𝕜) (G := U)
local notation "KG" => Stable.Stab SG
local notation "KU" => Stable.Stab SU

local instance openGroupPretriangulated : Pretriangulated KG := (KKCone.coneClass (𝕜 := 𝕜) (G := G)).pretriangulated
local instance openSubgroupPretriangulated : Pretriangulated KU := (KKCone.coneClass (𝕜 := 𝕜) (G := U)).pretriangulated

variable (Q : ObjectProperty (Stable.Stab (KK.suspension.{u,v} (𝕜 := 𝕜) (G := G)))) (hQ : IsLocalizing Q)

def inductionLocus : ObjectProperty (Obj.{u} 𝕜 U) := fun X => Q (Stable.mk SG (indObj U X) 0)

include hQ

theorem inductionLocus_iso {X Y : Obj.{u} 𝕜 U} (e : X ≅ Y)
    (h : inductionLocus U Q X) : inductionLocus U Q Y :=
  hQ.prop_of_iso ((Stable.incl SG 0).mapIso ((indFunctor U).mapIso e)) h

abbrev inductionLocus_closedUnderIso : (inductionLocus U Q).IsClosedUnderIsomorphisms :=
  ⟨fun e h => inductionLocus_iso U Q hQ e h⟩

theorem inductionLocus_susp (X : Obj.{u} 𝕜 U) :
    inductionLocus U Q X.susp ↔ inductionLocus U Q X := by
  let e : Stable.mk SG (indObj U X.susp) 0 ≅ Stable.mk SG (indObj U X) 1 :=
    (Stable.incl SG 0).mapIso (indSuspensionIso U X 1) ≪≫
      (Stable.suspIso SG (indObj U X) 1 0 rfl).symm
  constructor
  · intro h
    have hh := hQ.prop_of_iso e h
    have hs := hQ.prop_shift hh 1
    change Q (Stable.mk SG (indObj U X) (1-1)) at hs
    rwa [sub_self] at hs
  · intro h
    have hh := hQ.prop_shift h (-1)
    change Q (Stable.mk SG (indObj U X) (0-(-1))) at hh
    rw [zero_sub,neg_neg] at hh
    exact hQ.prop_of_iso e.symm hh

theorem inductionLocus_sum (J : Type) [Countable J] (X : J → Obj.{u} 𝕜 U)
    (hX : ∀ i, inductionLocus U Q (X i)) : inductionLocus U Q (∐ X) := by
  let Y := fun i => indObj U (X i)
  let e : Stable.mk SG (indObj U (∐ X)) 0 ≅ ∐ (fun i => Stable.mk SG (Y i) 0) :=
    (Stable.incl SG 0).mapIso (PreservesCoproduct.iso (indFunctor U) X) ≪≫
      PreservesCoproduct.iso (Stable.incl SG 0) Y
  exact hQ.prop_of_iso e.symm (hQ.sigma (fun i => Stable.mk SG (Y i) 0) hX)

theorem inductionLocus_cone_hom {A B : Obj.{u} 𝕜 U} (f : EquivHom A B)
    (hs : inductionLocus U Q B.susp) (hc : inductionLocus U Q (KKCone.obj f)) :
    inductionLocus U Q A := by
  let g := indHom U f
  let d : Stable.CTri SG := KKCone.tri g
  have hd : d ∈ KKCone.gen := ⟨indObj U A,indObj U B,g,rfl⟩
  have hm : d ∈ (KKCone.coneClass (𝕜 := 𝕜) (G := G)).mem := ⟨d,hd,⟨Stable.CTri.Iso.refl d⟩⟩
  let T : Triangle KG := Stable.basicTri SG d 0
  have hT : T ∈ distTriang KG := (KKCone.coneClass (𝕜 := 𝕜) (G := G)).mem_distTriang d hm 0
  let e₁ : Stable.mk SG (indObj U B.susp) 0 ≅ T.obj₁ := (Stable.incl SG 0).mapIso (indSuspensionIso U B 1)
  let e₂ : Stable.mk SG (indObj U (KKCone.obj f)) 0 ≅ T.obj₂ := (Stable.incl SG 0).mapIso (indConeIso U f)
  have h₁ : Q T.obj₁ := hQ.prop_of_iso e₁ hs
  have h₂ : Q T.obj₂ := hQ.prop_of_iso e₂ hc
  exact hQ.ext₃ T hT h₁ h₂

theorem inductionLocus_cone (d : Stable.CTri SU)
    (hd : d ∈ (KKCone.coneClass (𝕜 := 𝕜) (G := U)).mem)
    (hB : inductionLocus U Q ((SU).obj (Stable.CTri.B (S := SU) d)))
    (hC : inductionLocus U Q (Stable.CTri.C (S := SU) d)) :
    inductionLocus U Q (Stable.CTri.A (S := SU) d) := by
  obtain ⟨t,⟨A,B,f,rfl⟩,⟨e⟩⟩ := hd
  have hs : inductionLocus U Q B.susp := inductionLocus_iso U Q hQ ((SU).mapIso e.β) hB
  have hc : inductionLocus U Q (KKCone.obj f) := inductionLocus_iso U Q hQ e.γ hC
  exact inductionLocus_iso U Q hQ e.α.symm (inductionLocus_cone_hom U Q hQ f hs hc)

theorem inductionLocus_zero : inductionLocus U Q (0 : Obj.{u} 𝕜 U) := by
  have hz := (indFunctor U (𝕜 := 𝕜)).map_isZero (isZero_zero (Obj.{u} 𝕜 U))
  exact hQ.prop_zero (Stable.isZero_mk SG hz 0)

theorem inductionLocus_isLocalizing :
    IsLocalizing (Stable.liftProperty SU (inductionLocus U Q)) := by
  let := inductionLocus_closedUnderIso U Q hQ
  exact Stable.isLocalizing_liftProperty SU (inductionLocus U Q) (inductionLocus_susp U Q hQ)
    (KKCone.coneClass (𝕜 := 𝕜) (G := U)) (inductionLocus_zero U Q hQ)
      (inductionLocus_sum U Q hQ) (inductionLocus_cone U Q hQ)

end Bost.KK.Orbit
