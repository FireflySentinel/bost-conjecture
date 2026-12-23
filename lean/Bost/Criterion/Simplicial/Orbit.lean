module

public import Bost.Criterion.Simplicial.OrbitAdjunction
public import Bost.Criterion.Haar.TopStage
public import Bost.KK.SuspensionFullyFaithful

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Topology
open scoped ZeroAtInfty Classical

namespace Bost.Simplicial

open KK Statement Analytic LocallyCompact Criterion.Haar Criterion.Haar.Top KK.Orbit
  MeyerNest.KKCone

universe u v

section Periodicity

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def suspensionNAddIso (a : ℕ) : ∀ b, suspensionN.{u,v} (𝕜 := 𝕜) (G := G) a ⋙ suspensionN b ≅
    suspensionN (a+b)
  | 0 => Functor.isoWhiskerLeft (suspensionN a) suspensionNZeroIso ≪≫ Functor.rightUnitor _
  | b+1 => Functor.isoWhiskerLeft (suspensionN a) (suspensionNCurryIso b) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (suspensionNAddIso a b) suspension ≪≫ (suspensionNCurryIso (a+b)).symm

def suspensionNPeriodIso : ∀ k, suspensionN.{u,v} (𝕜 := 𝕜) (G := G) (8*k) ≅ 𝟭 _
  | 0 => suspensionNZeroIso
  | k+1 => (suspensionNAddIso (8*k) 8).symm ≪≫
      Functor.isoWhiskerRight (suspensionNPeriodIso k) (suspensionN 8) ≪≫
      Functor.leftUnitor _ ≪≫ suspensionPeriodicity

def desuspensionIso (n : ℕ) :
    suspensionN.{u,v} (𝕜 := 𝕜) (G := G) (7*n) ⋙ suspensionN n ≅ 𝟭 _ :=
  suspensionNAddIso (7*n) n ≪≫ eqToIso (congrArg suspensionN (by omega : 7*n+n = 8*n)) ≪≫
    suspensionNPeriodIso n

theorem suspensionIterate_full (n : ℕ) :
    (functorIterate (suspension.{u,v} (𝕜 := 𝕜) (G := G)) n).Full := by
  induction n with
  | zero => exact Functor.Full.id
  | succ n ih =>
    let _ := ih
    exact Functor.Full.comp suspension (functorIterate suspension n)

instance suspensionNFull (n : ℕ) : (suspensionN.{u,v} (𝕜 := 𝕜) (G := G) n).Full := by
  let _ := suspensionIterate_full.{u,v} (𝕜 := 𝕜) (G := G) n
  exact Functor.Full.of_iso (suspensionIterateIso n).symm

instance suspensionNFaithful (n : ℕ) : (suspensionN.{u,v} (𝕜 := 𝕜) (G := G) n).Faithful :=
  Functor.Faithful.of_iso (suspensionIterateIso n).symm

def desuspensionHom (n : ℕ) (D B : Obj.{u} 𝕜 G) : (D ⟶ B.suspN (7*n)) →+ (D.suspN n ⟶ B) :=
  AddMonoidHom.mk' (fun y => (suspensionN n).map y ≫ (desuspensionIso n).hom.app B)
    fun a b => by
      rw [Functor.map_add]
      exact Preadditive.add_comp _ _ _ _ _ _

theorem desuspensionHom_bijective (n : ℕ) (D B : Obj.{u} 𝕜 G) :
    Function.Bijective (desuspensionHom n D B) := by
  refine ⟨fun a b h => (suspensionN n).map_injective
    ((cancel_mono ((desuspensionIso n).hom.app B)).mp h),fun x => ?_⟩
  refine ⟨(suspensionN n).preimage (x ≫ (desuspensionIso n).inv.app B),?_⟩
  change (suspensionN n).map ((suspensionN n).preimage (x ≫ (desuspensionIso n).inv.app B)) ≫
    (desuspensionIso n).hom.app B = x
  rw [Functor.map_preimage]
  exact (Category.assoc _ _ _).trans
    ((congrArg (x ≫ ·) ((desuspensionIso n).inv_hom_id_app B)).trans (Category.comp_id x))

def desuspensionEquiv (n : ℕ) (D B : Obj.{u} 𝕜 G) : (D ⟶ B.suspN (7*n)) ≃+ (D.suspN n ⟶ B) :=
  AddEquiv.ofBijective (desuspensionHom n D B) (desuspensionHom_bijective n D B)

theorem desuspensionEquiv_left (n : ℕ) {D D' B : Obj.{u} 𝕜 G} (f : D ⟶ D')
    (y : D' ⟶ B.suspN (7*n)) :
    desuspensionEquiv n D B (f ≫ y) = (suspensionN n).map f ≫ desuspensionEquiv n D' B y := by
  change (suspensionN n).map (f ≫ y) ≫ (desuspensionIso n).hom.app B =
    (suspensionN n).map f ≫ (suspensionN n).map y ≫ (desuspensionIso n).hom.app B
  rw [Functor.map_comp]
  exact Category.assoc _ _ _

theorem desuspensionEquiv_right (n : ℕ) {D B B' : Obj.{u} 𝕜 G} (y : D ⟶ B.suspN (7*n))
    (g : B ⟶ B') :
    desuspensionEquiv n D B' (y ≫ (suspensionN (7*n)).map g) = desuspensionEquiv n D B y ≫ g := by
  change (suspensionN n).map (y ≫ (suspensionN (7*n)).map g) ≫ (desuspensionIso n).hom.app B' =
    ((suspensionN n).map y ≫ (desuspensionIso n).hom.app B) ≫ g
  exact (congrArg (· ≫ (desuspensionIso n).hom.app B') (Functor.map_comp (suspensionN n) _ _)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg ((suspensionN n).map y ≫ ·) ((desuspensionIso n).hom.naturality g)).trans
        (Category.assoc _ _ _).symm))

end Periodicity

section Compression

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

def compressionEquiv (n : ℕ) (D : Obj.{u} 𝕜 U) (A : Obj.{u} 𝕜 G) :
    (indObj U (D.suspN n) ⟶ A) ≃+ (D ⟶ (A.res U.toSubgroup).suspN (7*n)) :=
  (KK.Orbit.adjunction U (D.suspN n) A).trans
    (desuspensionEquiv n D (A.res U.toSubgroup)).symm

theorem compressionEquiv_left (n : ℕ) {D D' : Obj.{u} 𝕜 U} {A : Obj.{u} 𝕜 G} (f : D ⟶ D')
    (x : indObj U (D'.suspN n) ⟶ A) :
    compressionEquiv U n D A (indKKMap U ((suspensionN n).map f) ≫ x) =
      f ≫ compressionEquiv U n D' A x := by
  apply (desuspensionEquiv n D (A.res U.toSubgroup)).injective
  rw [desuspensionEquiv_left]
  change desuspensionEquiv n D (A.res U.toSubgroup)
      ((desuspensionEquiv n D (A.res U.toSubgroup)).symm
        (KK.Orbit.adjunction U (D.suspN n) A (indKKMap U ((suspensionN n).map f) ≫ x))) =
    (suspensionN n).map f ≫ desuspensionEquiv n D' (A.res U.toSubgroup)
      ((desuspensionEquiv n D' (A.res U.toSubgroup)).symm (KK.Orbit.adjunction U (D'.suspN n) A x))
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  exact adjunction_left U _ x

theorem compressionEquiv_right (n : ℕ) {D : Obj.{u} 𝕜 U} {A A' : Obj.{u} 𝕜 G}
    (x : indObj U (D.suspN n) ⟶ A) (g : A ⟶ A') :
    compressionEquiv U n D A' (x ≫ g) =
      compressionEquiv U n D A x ≫ (suspensionN (7*n)).map ((KK.res U.toSubgroup).map g) := by
  apply (desuspensionEquiv n D (A'.res U.toSubgroup)).injective
  refine Eq.trans ?_ (desuspensionEquiv_right n _ _).symm
  change desuspensionEquiv n D (A'.res U.toSubgroup)
      ((desuspensionEquiv n D (A'.res U.toSubgroup)).symm
        (KK.Orbit.adjunction U (D.suspN n) A' (x ≫ g))) =
    desuspensionEquiv n D (A.res U.toSubgroup)
      ((desuspensionEquiv n D (A.res U.toSubgroup)).symm (KK.Orbit.adjunction U (D.suspN n) A x)) ≫
      (KK.res U.toSubgroup).map g
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  exact adjunction_right U x g

end Compression

section Induced

variable (𝕜 : Type) [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G)

variable {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction U Y] [ContinuousSMul U Y]
  [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
  [MulAction U Z] [ContinuousSMul U Z]

def cellEquiv (n : ℕ) (A : Obj.{u} 𝕜 G) :
    (c0Obj 𝕜 (H := G) (Induce U (CubeProduct n Y)) ⟶ A) ≃+
      (c0Obj 𝕜 (H := U) Y ⟶ (A.res U.toSubgroup).suspN (7*n)) :=
  AddEquiv.trans
    { toFun := fun x => (cellObjIso 𝕜 U n).inv ≫ x
      invFun := fun y => (cellObjIso 𝕜 U n).hom ≫ y
      left_inv := fun x => (cellObjIso 𝕜 U n).hom_inv_id_assoc x
      right_inv := fun y => (cellObjIso 𝕜 U n).inv_hom_id_assoc y
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
    (compressionEquiv U n (c0Obj 𝕜 (H := U) Y) A)

theorem cellEquiv_left (n : ℕ) (A : Obj.{u} 𝕜 G) (j : Y → Z) (hj : IsClosedEmbedding j)
    (he : ∀ (h : U) y, j (h • y) = h • j y)
    (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n Y)) ⟶ A) :
    cellEquiv 𝕜 U n A (ofHom (c0Pull 𝕜 (induceMap U n j) (isClosedEmbedding_induceMap U n hj)
        (induceMap_smul U n he)) ≫ x) =
      ofHom (c0Pull 𝕜 j hj he) ≫ cellEquiv 𝕜 U n A x := by
  change compressionEquiv U n (c0Obj 𝕜 (H := U) Z) A ((cellObjIso 𝕜 U n).inv ≫
      ofHom (c0Pull 𝕜 (induceMap U n j) (isClosedEmbedding_induceMap U n hj)
        (induceMap_smul U n he)) ≫ x) =
    ofHom (c0Pull 𝕜 j hj he) ≫ compressionEquiv U n (c0Obj 𝕜 (H := U) Y) A
      ((cellObjIso 𝕜 U n).inv ≫ x)
  rw [← compressionEquiv_left]
  refine congrArg _ ?_
  have k : (cellObjIso 𝕜 U n (Y := Z)).inv ≫
      ofHom (c0Pull 𝕜 (induceMap U n j) (isClosedEmbedding_induceMap U n hj)
        (induceMap_smul U n he)) =
      indKKMap U ((suspensionN n).map (ofHom (c0Pull 𝕜 j hj he))) ≫
        (cellObjIso 𝕜 U n (Y := Y)).inv :=
    (Iso.inv_comp_eq _).mpr (((Iso.eq_comp_inv _).mpr (cellObjIso_natural 𝕜 U n j hj he)).trans
      (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x) k).trans (Category.assoc _ _ _))

theorem cellEquiv_right (n : ℕ) {A A' : Obj.{u} 𝕜 G}
    (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n Y)) ⟶ A) (g : A ⟶ A') :
    cellEquiv 𝕜 U n A' (x ≫ g) =
      cellEquiv 𝕜 U n A x ≫ (suspensionN (7*n)).map ((KK.res U.toSubgroup).map g) := by
  change compressionEquiv U n (c0Obj 𝕜 (H := U) Y) A' ((cellObjIso 𝕜 U n).inv ≫ x ≫ g) =
    compressionEquiv U n (c0Obj 𝕜 (H := U) Y) A ((cellObjIso 𝕜 U n).inv ≫ x) ≫ _
  rw [← Category.assoc]
  exact compressionEquiv_right U n _ g

end Induced

section Cells

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction U S] [ContinuousSMul U S]

attribute [local instance] Top.group

def cellClass (n : ℕ) (A : Obj.{u} 𝕜 G) (L : CocompactSubspace U S) :
    (c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A) →+
      space S ((A.res U.toSubgroup).suspN (7*n)) :=
  (Top.stage L _).comp (cellEquiv 𝕜 U n A).toAddMonoidHom

def cellRestrict (n : ℕ) {L L' : CocompactSubspace U S} (h : L ≤ L') :
    EquivHom (c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L')))
      (c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L))) :=
  c0Pull 𝕜 (induceMap U n (CocompactSubspace.restrict h))
    (isClosedEmbedding_induceMap U n (CocompactSubspace.isClosedEmbedding_restrict h))
    (induceMap_smul U n (CocompactSubspace.restrict_smul h))

theorem cellEquiv_restrict (n : ℕ) (A : Obj.{u} 𝕜 G) {L L' : CocompactSubspace U S}
    (h : L ≤ L') (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A) :
    cellEquiv 𝕜 U n A (ofHom (cellRestrict U n h) ≫ x) =
      ofHom (Criterion.Haar.restrict (𝕜 := 𝕜) h) ≫ cellEquiv 𝕜 U n A x :=
  cellEquiv_left 𝕜 U n A _ (CocompactSubspace.isClosedEmbedding_restrict h)
    (CocompactSubspace.restrict_smul h) x

theorem cellClass_restrict (n : ℕ) (A : Obj.{u} 𝕜 G) {L L' : CocompactSubspace U S}
    (h : L ≤ L') (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A) :
    cellClass U n A L' (ofHom (cellRestrict U n h) ≫ x) = cellClass U n A L x :=
  (congrArg (Top.stage L' _) (cellEquiv_restrict U n A h x)).trans (Top.step h _).symm

theorem cellClass_surjective (n : ℕ) (A : Obj.{u} 𝕜 G)
    (z : space S ((A.res U.toSubgroup).suspN (7*n))) :
    ∃ (L : CocompactSubspace U S) (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A),
      cellClass U n A L x = z := by
  refine Top.induction (P := fun w => ∃ (L : CocompactSubspace U S)
    (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A), cellClass U n A L x = w) ?_ z
  intro L a
  exact ⟨L,(cellEquiv 𝕜 U n A).symm a,
    congrArg (Top.stage L _) ((cellEquiv 𝕜 U n A).apply_symm_apply a)⟩

theorem cellClass_eq_zero (n : ℕ) (A : Obj.{u} 𝕜 G) (L : CocompactSubspace U S)
    (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A) (hx : cellClass U n A L x = 0) :
    ∃ (L' : CocompactSubspace U S) (h : L ≤ L'), ofHom (cellRestrict U n h) ≫ x = 0 := by
  obtain ⟨L',h,hz⟩ := stage_zero _ hx
  refine ⟨L',h,(cellEquiv 𝕜 U n A).injective ?_⟩
  exact (cellEquiv_restrict U n A h x).trans (hz.trans (map_zero _).symm)

theorem cellClass_coeff (n : ℕ) {A A' : Obj.{u} 𝕜 G} (g : A ⟶ A')
    (L : CocompactSubspace U S) (x : c0Obj 𝕜 (H := G) (Induce U (CubeProduct n L)) ⟶ A) :
    cellClass U n A' L (x ≫ g) =
      Top.map S ((suspensionN (7*n)).map ((KK.res U.toSubgroup).map g))
        (cellClass U n A L x) :=
  congrArg (Top.stage L _) (cellEquiv_right 𝕜 U n x g)

end Cells

end Bost.Simplicial
