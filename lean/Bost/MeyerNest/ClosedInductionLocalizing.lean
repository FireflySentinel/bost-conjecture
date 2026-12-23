module

public import Bost.MeyerNest.ClosedInductionCoproduct
public import Bost.MeyerNest.StableLocalizing
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Pretriangulated MeasureTheory MeasureTheory.Measure
open scoped BoundedContinuousFunction

namespace Bost.MeyerNest.ClosedInduction

open KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [hK : IsClosed (K : Set G)]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

set_option hygiene false in
local notation "SG" => (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)
set_option hygiene false in
local notation "SK" => (KK.suspension : Obj.{max u v} ℂ K ⥤ Obj.{max u v} ℂ K)
local notation "KG" => Stable.Stab SG
local notation "KK₁" => Stable.Stab SK

local instance : Pretriangulated KG := (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated
local instance : Pretriangulated KK₁ := (KKCone.coneClass (𝕜 := ℂ) (G := K)).pretriangulated

def indSuspIso (X : Obj.{max u v} ℂ K) : X.susp.ind K ≅ (X.ind K).susp := by
  let f := KKCone.zeroHom X
  let Z := (Obj.zero : Obj.{max u v} ℂ K).ind K
  let e := KKCone.isoOfBijective (KKCone.incl f) (KKCone.incl_bijective_zero X)
  have : Subsingleton Z.alg.carrier :=
    ⟨fun a b => Subtype.ext (BoundedContinuousFunction.ext (fun _ => Subsingleton.elim _ _))⟩
  have hb : Function.Bijective (KKCone.incl (indHom K f)).toHom :=
    ⟨Cone.incl_injective (KKCone.hom (indHom K f)),fun p =>
      Cone.exists_incl (KKCone.hom (indHom K f)) p (Subsingleton.elim _ _)⟩
  exact ((indFunctor K μ).mapIso e) ≪≫ indConeIso K f ≪≫
    (KKCone.isoOfBijective (KKCone.incl (indHom K f)) hb).symm

variable (Q : ObjectProperty (Stable.Stab (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G))) (hQ : IsLocalizing Q)

def inductionLocus : ObjectProperty (Obj.{max u v} ℂ K) :=
  fun X => Q (Stable.mk SG (X.ind K) 0)

include μ hQ in
theorem inductionLocus_iso {X Y : Obj.{max u v} ℂ K} (e : X ≅ Y)
    (h : inductionLocus K Q X) : inductionLocus K Q Y :=
  hQ.prop_of_iso ((Stable.incl SG 0).mapIso ((indFunctor K μ).mapIso e)) h

include μ hQ in
theorem inductionLocus_susp (X : Obj.{max u v} ℂ K) :
    inductionLocus K Q X.susp ↔ inductionLocus K Q X := by
  let e : Stable.mk SG (X.susp.ind K) 0 ≅ Stable.mk SG (X.ind K) 1 :=
    (Stable.incl SG 0).mapIso (indSuspIso K μ X) ≪≫ (Stable.suspIso SG (X.ind K) 1 0 rfl).symm
  constructor
  · intro h
    change Q (Stable.mk SG (X.ind K) 0)
    have hh := hQ.prop_shift (hQ.prop_of_iso e h) 1
    change Q (Stable.mk SG (X.ind K) (1-1)) at hh
    simpa only [sub_self] using hh
  · intro h
    have hh := hQ.prop_shift h (-1)
    change Q (Stable.mk SG (X.ind K) (0-(-1))) at hh
    rw [zero_sub,neg_neg] at hh
    exact hQ.prop_of_iso e.symm hh

include μ hQ in
theorem inductionLocus_sum (J : Type) [Countable J] (X : J → Obj.{max u v} ℂ K)
    (hX : ∀ i, inductionLocus K Q (X i)) : inductionLocus K Q (∐ X) := by
  let := ind_preserves_coproducts K μ J
  let Y := fun i => (X i).ind K
  let e : Stable.mk SG ((∐ X).ind K) 0 ≅ ∐ (fun i => Stable.mk SG (Y i) 0) :=
    (Stable.incl SG 0).mapIso (PreservesCoproduct.iso (indFunctor K μ) X) ≪≫
    PreservesCoproduct.iso (Stable.incl SG 0) Y
  exact hQ.prop_of_iso e.symm (hQ.sigma _ hX)

include μ hQ in
theorem inductionLocus_cone_hom {A B : Obj.{max u v} ℂ K} (f : EquivHom A B)
    (hB : inductionLocus K Q B.susp) (hC : inductionLocus K Q (KKCone.obj f)) :
    inductionLocus K Q A := by
  let d := KKCone.tri (indHom K f)
  have hd : d ∈ KKCone.gen := ⟨A.ind K,B.ind K,indHom K f,rfl⟩
  have hm : d ∈ (KKCone.coneClass (𝕜 := ℂ) (G := G)).mem := ⟨d,hd,⟨Stable.CTri.Iso.refl d⟩⟩
  let T : Triangle KG := Stable.basicTri SG d 0
  have hT : T ∈ distTriang KG := (KKCone.coneClass (𝕜 := ℂ) (G := G)).mem_distTriang d hm 0
  let e₁ : Stable.mk SG (B.susp.ind K) 0 ≅ T.obj₁ :=
    (Stable.incl SG 0).mapIso (indSuspIso K μ B)
  let e₂ : Stable.mk SG ((KKCone.obj f).ind K) 0 ≅ T.obj₂ :=
    (Stable.incl SG 0).mapIso (indConeIso K f)
  exact hQ.ext₃ T hT (hQ.prop_of_iso e₁ hB) (hQ.prop_of_iso e₂ hC)

include μ hQ in
theorem inductionLocus_cone (d : Stable.CTri SK)
    (hd : d ∈ (KKCone.coneClass (𝕜 := ℂ) (G := K)).mem)
    (hB : inductionLocus K Q ((SK).obj d.B)) (hC : inductionLocus K Q d.C) :
    inductionLocus K Q d.A := by
  obtain ⟨t,⟨A,B,f,rfl⟩,⟨e⟩⟩ := hd
  have hs := inductionLocus_iso K μ Q hQ ((SK).mapIso e.β) hB
  have hc := inductionLocus_iso K μ Q hQ e.γ hC
  exact inductionLocus_iso K μ Q hQ e.α.symm
    (inductionLocus_cone_hom K μ Q hQ f hs hc)

include μ hQ in
theorem inductionLocus_isLocalizing :
    IsLocalizing (Stable.liftProperty SK (inductionLocus K Q)) := by
  let : (inductionLocus K Q).IsClosedUnderIsomorphisms :=
    ⟨fun e h => inductionLocus_iso K μ Q hQ e h⟩
  apply Stable.isLocalizing_liftProperty SK (inductionLocus K Q) (inductionLocus_susp K μ Q hQ)
    (KKCone.coneClass (𝕜 := ℂ) (G := K))
  · exact hQ.prop_zero (Stable.isZero_mk SG
      ((indFunctor K μ).map_isZero (isZero_zero (Obj.{max u v} ℂ K))) 0)
  · exact inductionLocus_sum K μ Q hQ
  · exact inductionLocus_cone K μ Q hQ

end Bost.MeyerNest.ClosedInduction
