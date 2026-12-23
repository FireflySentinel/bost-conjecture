module

public import Bost.MeyerNest.CoefficientUniverseShapes
public import Bost.MeyerNest.StableLocalizing
public import Bost.MeyerNest.KKCone
public import Bost.KK.PullbackSuspension
public import Bost.KK.SuspensionFullyFaithful
public import Bost.KK.Coproduct.Universal

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace Bost.MeyerNest

open KK KK.CoefficientUniverse

universe u w v v'

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Type v'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  (q : G →* H) (hq : Continuous q)

set_option hygiene false in
local notation "SH" => (KK.suspension : Obj.{u} ℂ H ⥤ Obj.{u} ℂ H)
set_option hygiene false in
local notation "SG" => (KK.suspension : Obj.{w} ℂ G ⥤ Obj.{w} ℂ G)

local instance : Pretriangulated (Stable.Stab SH) := (KKCone.coneClass (𝕜:=ℂ) (G:=H)).pretriangulated
local instance : Pretriangulated (Stable.Stab SG) := (KKCone.coneClass (𝕜:=ℂ) (G:=G)).pretriangulated

abbrev reindex : Obj.{u} ℂ H ⥤ Obj.{w} ℂ G :=
  KK.pullback q hq ⋙ CoefficientUniverse.functor

private def reindexS (X : Obj.{u} ℂ H) : (reindex.{u,w,v,v'} q hq).obj X.susp ≅
    ((reindex.{u,w,v,v'} q hq).obj X).susp :=
  eqToIso (congrArg (CoefficientUniverse.obj.{u,w,v}) (Obj.pullback_susp q hq X)) ≪≫
    CoefficientUniverse.suspIso (X.pullback q hq)

private def pullbackConeIso {X Y : Obj.{u} ℂ H} (f : EquivHom X Y) :
    (KKCone.obj f).pullback q hq ≅ KKCone.obj (f.pullback q hq) := by
  let g : EquivHom ((KKCone.obj f).pullback q hq) (KKCone.obj (f.pullback q hq)) :=
    ⟨NonUnitalStarAlgHom.id ℂ _, fun _ _ => rfl⟩
  exact KKCone.isoOfBijective g Function.bijective_id

private def reindexCone {X Y : Obj.{u} ℂ H} (f : EquivHom X Y) :
    (reindex.{u,w,v,v'} q hq).obj (KKCone.obj f) ≅
      KKCone.obj (CoefficientUniverse.hom.{u,w,v} (f.pullback q hq)) :=
  CoefficientUniverse.functor.mapIso (pullbackConeIso q hq f) ≪≫
    CoefficientUniverse.coneIso (f.pullback q hq)

private def pullbackSumIso {J : Type} [Countable J] (X : J → Obj.{u} ℂ H) :
    (Coproduct.obj X).pullback q hq ≅ Coproduct.obj (fun i => (X i).pullback q hq) := by
  let g : EquivHom ((Coproduct.obj X).pullback q hq) (Coproduct.obj (fun i => (X i).pullback q hq)) :=
    ⟨NonUnitalStarAlgHom.id ℂ _, fun _ _ => rfl⟩
  exact KKCone.isoOfBijective g Function.bijective_id

private def reindexSum {J : Type} [Countable J] (X : J → Obj.{u} ℂ H) :
    (reindex.{u,w,v,v'} q hq).obj (∐ X) ≅ ∐ (fun i => (reindex.{u,w,v,v'} q hq).obj (X i)) := by
  let Y := fun i => (reindex.{u,w,v,v'} q hq).obj (X i)
  let eX := (Coproduct.isColimit X).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor X))
  let eY := (Coproduct.isColimit Y).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor Y))
  exact (reindex q hq).mapIso eX.symm ≪≫
    CoefficientUniverse.functor.mapIso (pullbackSumIso q hq X) ≪≫
    CoefficientUniverse.sumIso (fun i => (X i).pullback q hq) ≪≫ eY

private theorem reindexZero :
    IsZero ((reindex.{u,w,v,v'} q hq).obj (0 : Obj.{u} ℂ H)) := by
  let X := (reindex.{u,w,v,v'} q hq).obj (Obj.zero : Obj.{u} ℂ H)
  have : Subsingleton X.alg.carrier := (KK.External.shrinkEquiv.{w} (X := (Obj.zero : Obj.{u} ℂ H).alg.carrier)).injective.subsingleton
  let f := Obj.toZero X
  have hf : Function.Bijective f.toHom :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
  let e := (reindex.{u,w,v,v'} q hq).mapIso ((isZero_zero (Obj.{u} ℂ H)).iso Obj.isZero_zero)
  exact Obj.isZero_zero.of_iso (e ≪≫ KKCone.isoOfBijective f hf)

variable (Q : ObjectProperty (Stable.Stab (KK.suspension : Obj.{w} ℂ G ⥤ Obj.{w} ℂ G))) (hQ : IsLocalizing Q)

abbrev reindexLocus : ObjectProperty (Obj.{u} ℂ H) :=
  fun X => Q (Stable.mk SG ((reindex.{u,w,v,v'} q hq).obj X) 0)

include hQ in
private theorem reindexLocus_susp (X : Obj.{u} ℂ H) :
    reindexLocus q hq Q X.susp ↔ reindexLocus q hq Q X := by
  let Y := (reindex.{u,w,v,v'} q hq).obj X
  let e : Stable.mk SG ((reindex.{u,w,v,v'} q hq).obj X.susp) 0 ≅ Stable.mk SG Y 1 :=
    (Stable.incl SG 0).mapIso (reindexS q hq X) ≪≫ (Stable.suspIso SG Y 1 0 rfl).symm
  constructor
  · intro h
    have h' := hQ.prop_shift (hQ.prop_of_iso e h) 1
    change Q (Stable.mk SG Y (1-1)) at h'
    simpa only [sub_self] using h'
  · intro h
    have h' := hQ.prop_shift h (-1)
    change Q (Stable.mk SG Y (0-(-1))) at h'
    rw [zero_sub,neg_neg] at h'
    exact hQ.prop_of_iso e.symm h'

include hQ in
private theorem reindexLocus_coneHom {X Y : Obj.{u} ℂ H} (f : EquivHom X Y)
    (hY : reindexLocus q hq Q Y.susp) (hC : reindexLocus q hq Q (KKCone.obj f)) :
    reindexLocus q hq Q X := by
  let d := KKCone.tri (CoefficientUniverse.hom.{u,w,v} (f.pullback q hq))
  have hd : d ∈ KKCone.gen := ⟨_,_,_,rfl⟩
  have hm : d ∈ (KKCone.coneClass (𝕜:=ℂ) (G:=G)).mem := ⟨d,hd,⟨Stable.CTri.Iso.refl d⟩⟩
  let T := Stable.basicTri SG d 0
  have hT : T ∈ distTriang (Stable.Stab SG) :=
    (KKCone.coneClass (𝕜:=ℂ) (G:=G)).mem_distTriang d hm 0
  exact hQ.ext₃ T hT (hQ.prop_of_iso ((Stable.incl SG 0).mapIso (reindexS q hq Y)) hY)
    (hQ.prop_of_iso ((Stable.incl SG 0).mapIso (reindexCone q hq f)) hC)

include hQ in
theorem reindex_localizingClosure {P : ObjectProperty (Stable.Stab SH)}
    (hP : P ≤ Stable.liftProperty SH (reindexLocus q hq Q))
    {X : Obj.{u} ℂ H} (hX : localizingClosure P (Stable.mk SH X 0)) :
    Q (Stable.mk SG ((reindex.{u,w,v,v'} q hq).obj X) 0) := by
  let F := reindex.{u,w,v,v'} q hq
  let L := reindexLocus q hq Q
  let : L.IsClosedUnderIsomorphisms :=
    ⟨fun e h => hQ.prop_of_iso ((Stable.incl SG 0).mapIso (F.mapIso e)) h⟩
  have hSH := reindexLocus_susp q hq Q hQ
  have hL : IsLocalizing (Stable.liftProperty SH L) := by
    apply Stable.isLocalizing_liftProperty SH L hSH (KKCone.coneClass (𝕜:=ℂ) (G:=H))
    · exact hQ.prop_zero (Stable.isZero_mk SG (reindexZero q hq) 0)
    · intro J _ A hA
      let Y := fun i => F.obj (A i)
      let e := (Stable.incl SG 0).mapIso (reindexSum q hq A) ≪≫ PreservesCoproduct.iso (Stable.incl SG 0) Y
      exact hQ.prop_of_iso e.symm (hQ.sigma (fun i => Stable.mk SG (Y i) 0) hA)
    · intro d hd hB hC
      obtain ⟨t,⟨A,B,f,rfl⟩,⟨e⟩⟩ := hd
      have hY := ObjectProperty.IsClosedUnderIsomorphisms.of_iso (P := L) ((SH).mapIso e.β) hB
      have hc := ObjectProperty.IsClosedUnderIsomorphisms.of_iso (P := L) e.γ hC
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso (P := L) e.α.symm
        (reindexLocus_coneHom q hq Q hQ f hY hc)
  exact (Stable.liftProperty_mk SH L hSH X 0).mp (localizingClosure_le hL hP _ hX)

end Bost.MeyerNest
