module

public import Bost.MeyerNest.UniverseLocalizing
public import Bost.LocallyCompact.CompactQuotientPullback
public import Bost.Criterion.Haar.CompactInducedObjects
public import Bost.MeyerNest.DiracTriangle

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set
open scoped BoundedContinuousFunction

namespace Bost.MeyerNest

open KK KK.CoefficientUniverse KK.External Bost.Analytic Bost.Lafforgue.Dirac Bost.Criterion.Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  (e : G ≃* H) (he : Continuous e) (hei : Continuous e.symm)

local notation "q" => e.toMonoidHom

variable (K : Subgroup H) [IsClosed (K : Set H)]

def inverseComap : K →* K.comap q where
  toFun k := ⟨e.symm k,show e (e.symm k) ∈ K by rw [e.apply_symm_apply]; exact k.property⟩
  map_one' := Subtype.ext (map_one e.symm)
  map_mul' _ _ := Subtype.ext (map_mul e.symm _ _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [IsClosed (K : Set H)] in
theorem comap_inverse (k : K) : comapSubgroupHom q K (inverseComap e K k) = k :=
  Subtype.ext (e.apply_symm_apply k)

include hei in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [IsClosed (K : Set H)] in
theorem isCompact_comap_of_mulEquiv (hK : IsCompact (K : Set H)) :
    IsCompact (K.comap q : Set G) := by
  have h : (K.comap q : Set G) = e.symm '' (K : Set H) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x,hx,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      show e (e.symm y) ∈ K
      rwa [e.apply_symm_apply]
  rw [h]
  exact hK.image hei

local instance universeInducedSmallH (X : Obj.{0} ℂ H) : Small.{w} X.alg.carrier := smallOfSeparable _
local instance universeInducedSmallK (X : Obj.{0} ℂ K) : Small.{w} X.alg.carrier := smallOfSeparable _
local instance universeInducedSmallComap (X : Obj.{0} ℂ (K.comap q)) : Small.{w} X.alg.carrier := smallOfSeparable _
local instance universeInducedSmallG (X : Obj.{0} ℂ G) : Small.{w} X.alg.carrier := smallOfSeparable _

variable (B : Obj.{0} ℂ K)

abbrev reindexInducing : Obj.{max u v} ℂ (K.comap q) :=
  CoefficientUniverse.obj (B.pullback (comapSubgroupHom q K) (continuous_comapSubgroupHom q K he))

local notation "C" => B.pullback (comapSubgroupHom q K) (continuous_comapSubgroupHom q K he)
local notation "I" => (Obj.pullback q he (Obj.ind K B))

abbrev reindexInducingInd : Obj.{max u v} ℂ G :=
  letI : IsClosed (K.comap q : Set G) := (inferInstance : IsClosed (K : Set H)).preimage he
  (reindexInducing.{u,v} e he K B).ind (K.comap q)

def cosetEquiv : (G ⧸ K.comap q) ≃ₜ (H ⧸ K) :=
  comapCosetHomeomorph q K he
    (show IsOpenMap e from (⟨e.toEquiv,he,hei⟩ : G ≃ₜ H).isOpenMap) e.surjective

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [IsClosed (K : Set H)] in
@[simp] theorem cosetEquiv_mk (g : G) : cosetEquiv e he hei K (g : G ⧸ K.comap q) = (e g : H ⧸ K) :=
  rfl

def indToGroup (a : ((reindex.{0,max u v,v,0} q he).obj (B.ind K)).alg.carrier) : (reindexInducingInd.{u,v} e he K B).alg.carrier := by
  let f : Induced K B.alg.action := shrinkDown a
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => shrinkUp (f.val (e g)))
    ((coefficientIso.{0,max u v,v} C).toLinearIsometryEquiv.continuous.comp (f.val.continuous.comp he))
    ‖f‖ (fun g => ?_),?_ ,?_⟩
  · exact (norm_up C _).trans_le (f.norm_apply_le _)
  · intro g k
    change shrinkUp (f.val (e (g*k))) = action C k⁻¹ (shrinkUp (f.val (e g)))
    rw [map_mul,← up_action C]
    refine congrArg shrinkUp ((f.apply_mul (e g) (comapSubgroupHom q K k)).trans ?_)
    change _ = B.alg.action (comapSubgroupHom q K k⁻¹) (f.val (e g))
    rw [map_inv]
  · intro ε hε
    obtain ⟨S,hS,h⟩ := f.vanishes ε hε
    let φ := cosetEquiv e he hei K
    refine ⟨φ.symm '' S,hS.image φ.symm.continuous,?_⟩
    intro g hg
    refine (norm_up C _).trans_lt ?_
    exact h (e g) (fun hg' => hg ⟨φ (g : G ⧸ K.comap q),hg',φ.symm_apply_apply _⟩)

def indFromGroup (a : (reindexInducingInd.{u,v} e he K B).alg.carrier) : ((reindex.{0,max u v,v,0} q he).obj (B.ind K)).alg.carrier := by
  let f (h : H) : B.alg.carrier := shrinkDown (a.val (e.symm h))
  have hf : Continuous f := (coefficientIso.{0,max u v,v} C).toLinearIsometryEquiv.symm.continuous.comp
    (a.val.continuous.comp hei)
  have hB (h : H) : ‖f h‖ ≤ ‖a‖ := a.norm_apply_le _
  refine shrinkUp.{max u v} (X := (I).alg.carrier)
    (show Induced K B.alg.action from ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf ‖a‖ hB,?_ ,?_⟩)
  · intro h k
    change shrinkDown (a.val (e.symm (h*k))) = B.alg.action k⁻¹ (shrinkDown (a.val (e.symm h)))
    rw [map_mul]
    change shrinkDown (a.val (e.symm h * ((inverseComap e K k : K.comap q) : G))) = _
    rw [a.apply_mul]
    change shrinkDown (action C (inverseComap e K k)⁻¹ (a.val (e.symm h))) = _
    rw [down_action C]
    change B.alg.action (comapSubgroupHom q K ((inverseComap e K k)⁻¹)) _ = _
    rw [map_inv,comap_inverse e K]
    rfl
  · intro ε hε
    obtain ⟨S,hS,h⟩ := a.vanishes ε hε
    let φ := cosetEquiv e he hei K
    refine ⟨φ '' S,hS.image φ.continuous,?_⟩
    intro h' hh'
    exact h (e.symm h') (fun hx => hh' ⟨(e.symm h' : G ⧸ K.comap q),hx,by
      rw [cosetEquiv_mk,e.apply_symm_apply]⟩)

def reindexIndHom : EquivHom ((reindex.{0,max u v,v,0} q he).obj (B.ind K))
    (reindexInducingInd.{u,v} e he K B) where
  toHom :=
    { toFun := indToGroup e he hei K B
      map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun g => by
        change shrinkUp.{max u v} ((shrinkDown (0 : ((reindex.{0,max u v,v,0} q he).obj (B.ind K)).alg.carrier)).val (e g)) = 0
        rw [map_zero]
        exact map_zero shrinkUp)
      map_add' a b := Subtype.ext (BoundedContinuousFunction.ext fun g => by
        change shrinkUp.{max u v} ((shrinkDown (a+b)).val (e g)) = shrinkUp ((shrinkDown a).val (e g)) + shrinkUp ((shrinkDown b).val (e g))
        rw [map_add]
        exact map_add shrinkUp _ _)
      map_mul' a b := Subtype.ext (BoundedContinuousFunction.ext fun g => by
        change shrinkUp.{max u v} ((shrinkDown (a*b)).val (e g)) = shrinkUp ((shrinkDown a).val (e g)) * shrinkUp ((shrinkDown b).val (e g))
        rw [map_mul]
        exact map_mul shrinkUp _ _)
      map_smul' r a := Subtype.ext (BoundedContinuousFunction.ext fun g => by
        change shrinkUp.{max u v} ((shrinkDown (r • a)).val (e g)) = r • shrinkUp ((shrinkDown a).val (e g))
        rw [map_smul]
        exact map_smul shrinkUp _ _)
      map_star' a := Subtype.ext (BoundedContinuousFunction.ext fun g => by
        change shrinkUp.{max u v} ((shrinkDown (star a)).val (e g)) = star (shrinkUp ((shrinkDown a).val (e g)))
        rw [map_star]
        exact map_star shrinkUp _) }
  equivariant g a := Subtype.ext (BoundedContinuousFunction.ext fun h => by
    change shrinkUp ((shrinkDown (action I g a)).val (e h)) =
      shrinkUp ((shrinkDown a).val (e (g⁻¹*h)))
    rw [down_action I,map_mul,map_inv]
    rfl)

theorem reindexIndHom_bijective : Function.Bijective (reindexIndHom.{u,v} e he hei K B).toHom := by
  constructor
  · intro a b h
    apply (shrinkEquiv (X:=(I).alg.carrier)).injective
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro k
    have hh : shrinkUp.{max u v} ((shrinkDown a).val (e (e.symm k))) =
        shrinkUp.{max u v} ((shrinkDown b).val (e (e.symm k))) :=
      congrArg (fun x : (reindexInducingInd.{u,v} e he K B).alg.carrier => x.val (e.symm k)) h
    rw [e.apply_symm_apply] at hh
    exact (shrinkEquiv (X:=B.alg.carrier)).symm.injective hh
  · intro a
    refine ⟨indFromGroup e he hei K B a,Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)⟩
    change shrinkUp ((shrinkDown (indFromGroup e he hei K B a)).val (e g)) = a.val g
    refine (congrArg (fun x : Induced K B.alg.action => shrinkUp.{max u v} (x.val (e g))) (down_up (I) _)).trans ?_
    change shrinkUp (shrinkDown (a.val (e.symm (e g)))) = a.val g
    rw [e.symm_apply_apply,up_down C]

def reindexIndIso :
    ((reindex.{0,max u v,v,0} q he).obj (B.ind K)) ≅ reindexInducingInd.{u,v} e he K B :=
  KKCone.isoOfBijective (reindexIndHom e he hei K B) (reindexIndHom_bijective e he hei K B)

set_option hygiene false in
local notation "SH" => (KK.suspension : Obj.{0} ℂ H ⥤ Obj.{0} ℂ H)
set_option hygiene false in
local notation "SG" => (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)

local instance : Pretriangulated (Stable.Stab SH) := (KKCone.coneClass (𝕜:=ℂ) (G:=H)).pretriangulated
local instance : Pretriangulated (Stable.Stab SG) := (KKCone.coneClass (𝕜:=ℂ) (G:=G)).pretriangulated

include hei in
theorem reindex_compactInducedLocalizing {X : Obj.{0} ℂ H}
    (h : localizingClosure compactInducedComplex.{0,0} (Stable.mk SH X 0)) :
    localizingClosure compactInducedComplex.{u,v} (Stable.mk SG ((reindex.{0,max u v,v,0} q he).obj X) 0) := by
  apply reindex_localizingClosure q he _ (isLocalizing_localizingClosure compactInducedComplex.{u,v}) _ h
  rintro Y ⟨L,hL,A,⟨j⟩⟩
  let : IsClosed (L : Set H) := hL.isClosed
  have hL' : IsCompact (L.comap q : Set G) := isCompact_comap_of_mulEquiv e hei L hL
  let : IsClosed (L.comap q : Set G) := hL'.isClosed
  refine ⟨A.ind L,0,⟨j⟩,le_localizingClosure compactInducedComplex.{u,v} _ ?_⟩
  exact ⟨L.comap q,hL',reindexInducing.{u,v} e he L A,
    ⟨(Stable.incl SG 0).mapIso (reindexIndIso.{u,v} e he hei L A).symm⟩⟩

theorem reindex_weakMap {X Y : Obj.{0} ℂ H} {f : X ⟶ Y} (hf : WeakMap f) :
    WeakMap ((reindex.{0,max u v,v,0} q he).map f) := by
  intro L hL
  let : LocallyCompactSpace L := hL.isClosed.locallyCompactSpace
  let L' := L.map q
  have hL' : IsCompact (L' : Set H) := hL.image he
  let : LocallyCompactSpace L' := hL'.isClosed.locallyCompactSpace
  let p : L →* L' :=
    { toFun := fun g => ⟨e g,⟨g,g.property,rfl⟩⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' x y := Subtype.ext (map_mul e (x:G) (y:G)) }
  have hp : Continuous p := (he.comp continuous_subtype_val).subtype_mk _
  let F' := reindex.{0,max u v,v,0} p hp
  have hr : (KK.res (𝕜:=ℂ) L).map ((reindex.{0,max u v,v,0} q he).map f) = F'.map ((KK.res (𝕜:=ℂ) L').map f) := by
    obtain ⟨c,rfl⟩ := cls_surjective f
    rfl
  have := hf.restrict L' hL'
  rw [hr]
  infer_instance

def reindexRoundTrip (A : Obj.{max u v} ℂ G) :
    (reindex.{0,max u v,v,0} q he).obj ((CoefficientUniverse.obj.{max u v,0,v} A).pullback e.symm.toMonoidHom hei) ≅ A := by
  let X := (CoefficientUniverse.obj.{max u v,0,v} A).pullback e.symm.toMonoidHom hei
  let Y := X.pullback q he
  let : Small.{0} A.alg.carrier := smallOfSeparable _
  let : Small.{max u v} Y.alg.carrier := smallOfSeparable _
  let f : EquivHom ((reindex.{0,max u v,v,0} q he).obj X) A :=
    ⟨shrinkDown.{0}.comp shrinkDown.{max u v}, fun g a => by
      refine (congrArg (fun z => shrinkDown.{0} z) (down_action Y g a)).trans ?_
      change shrinkDown.{0} (action A (e.symm (e g)) (shrinkDown.{max u v} a)) =
        A.alg.action g (shrinkDown.{0} (shrinkDown.{max u v} a))
      rw [down_action A,e.symm_apply_apply]⟩
  exact KKCone.isoOfBijective f ((shrinkEquiv (X:=A.alg.carrier)).bijective.comp
    (shrinkEquiv (X:=Y.alg.carrier)).bijective)

end Bost.MeyerNest
