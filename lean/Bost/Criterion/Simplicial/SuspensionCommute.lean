module

public import Bost.Criterion.Simplicial.InducedSuspension
public import Bost.KK.SuspensionIteration
public import Bost.KK.Pullback

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement MeyerNest MeyerNest.ClosedInduction

universe u v v'

theorem natural_of_ofHom {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {C : Type*} [Category C]
    {U V : Obj.{u} ℂ G ⥤ C} (α : ∀ X, U.obj X ⟶ V.obj X)
    (hn : ∀ {X Y} (f : EquivHom X Y), U.map (ofHom f) ≫ α Y = α X ≫ V.map (ofHom f))
    {X Y : Obj.{u} ℂ G} (x : X ⟶ Y) : U.map x ≫ α Y = α X ≫ V.map x := by
  obtain ⟨s⟩ := nonempty_skandalisFactorization x
  have hh : U.map s.inv ≫ U.map (ofHom s.θ) = 𝟙 (U.obj X) := by
    rw [← U.map_comp, s.inv_hom, U.map_id]
  calc
    U.map x ≫ α Y = U.map s.inv ≫ U.map (ofHom s.θ) ≫ U.map x ≫ α Y := by
      rw [← Category.assoc (U.map s.inv), hh, Category.id_comp]
    _ = U.map s.inv ≫ U.map (ofHom s.η) ≫ α Y := by
      rw [← Category.assoc (U.map (ofHom s.θ)), ← U.map_comp, s.fac]
    _ = U.map s.inv ≫ α s.src ≫ V.map (ofHom s.η) := by rw [hn]
    _ = U.map s.inv ≫ α s.src ≫ V.map (ofHom s.θ) ≫ V.map x := by
      rw [← V.map_comp, s.fac]
    _ = α X ≫ V.map x := by
      rw [← Category.assoc (α s.src), ← hn s.θ, Category.assoc (U.map (ofHom s.θ)),
        ← Category.assoc (U.map s.inv), hh, Category.id_comp]

section Induced

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance suspensionCommuteLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]

omit [MeasurableSpace H] [BorelSpace H] in
theorem indHom_bijective {X Y : Obj.{max u v} ℂ H} (f : EquivHom X Y)
    (hf : Function.Bijective f.toHom) : Function.Bijective (indHom H f).toHom := by
  let g := KKCone.symmOfBijective f hf
  have l : f.comp g = EquivHom.id X := EquivHom.ext fun a =>
    (StarAlgEquiv.ofBijective f.toHom hf).symm_apply_apply a
  have r : g.comp f = EquivHom.id Y := EquivHom.ext fun a =>
    (StarAlgEquiv.ofBijective f.toHom hf).apply_symm_apply a
  refine Function.bijective_iff_has_inverse.mpr ⟨(indHom H g).toHom,fun a => ?_,fun a => ?_⟩
  · exact Subtype.ext (BoundedContinuousFunction.ext fun x =>
      congrFun (congrArg (fun m : EquivHom X X => ⇑m.toHom) l) (a.val x))
  · exact Subtype.ext (BoundedContinuousFunction.ext fun x =>
      congrFun (congrArg (fun m : EquivHom Y Y => ⇑m.toHom) r) (a.val x))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH in
theorem susp_bijective {K : Type v} [Group K] [TopologicalSpace K] {X Y : Obj.{max u v} ℂ K}
    (f : EquivHom X Y) (hf : Function.Bijective f.toHom) : Function.Bijective f.susp.toHom := by
  let g := KKCone.symmOfBijective f hf
  refine Function.bijective_iff_has_inverse.mpr ⟨g.susp.toHom,fun a => ?_,fun a => ?_⟩
  · change (show C₀(openCube 1,X.alg.carrier) from _) = (show C₀(openCube 1,X.alg.carrier) from a)
    exact ZeroAtInftyContinuousMap.ext fun t =>
      (StarAlgEquiv.ofBijective f.toHom hf).symm_apply_apply _
  · change (show C₀(openCube 1,Y.alg.carrier) from _) = (show C₀(openCube 1,Y.alg.carrier) from a)
    exact ZeroAtInftyContinuousMap.ext fun t =>
      (StarAlgEquiv.ofBijective f.toHom hf).apply_symm_apply _

def indSuspNIso : ∀ n, suspensionN.{max u v,v} (𝕜 := ℂ) (G := H) n ⋙ indFunctor.{u,v} H μ ≅
    indFunctor.{u,v} H μ ⋙ suspensionN n
  | 0 => Functor.isoWhiskerRight suspensionNZeroIso (indFunctor H μ) ≪≫
      (indFunctor H μ).leftUnitor ≪≫ (indFunctor H μ).rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft (indFunctor H μ) suspensionNZeroIso.symm
  | n+1 => Functor.isoWhiskerRight (suspensionNCurryIso n) (indFunctor H μ) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (suspensionN n) (indSuspNatIso H μ) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (indSuspNIso n) suspension ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (indFunctor H μ) (suspensionNCurryIso n).symm

theorem indSuspNIso_succ (n : ℕ) (X : Obj.{max u v} ℂ H) :
    (indSuspNIso.{u,v} H μ (n+1)).hom.app X =
      (indFunctor H μ).map ((suspensionNCurryIso n).hom.app X) ≫
        (indSuspApp H μ (X.suspN n)).hom ≫
        suspension.map ((indSuspNIso.{u,v} H μ n).hom.app X) ≫
        (suspensionNCurryIso n).inv.app ((indFunctor H μ).obj X) := by
  simp only [indSuspNIso,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
    Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,Functor.whiskerRight_app,
    Functor.whiskerLeft_app,Functor.associator_hom_app,Category.id_comp,
    Functor.associator_inv_app]
  rfl

theorem indSuspNIso_app (X : Obj.{max u v} ℂ H) (n : ℕ) :
    ∃ h : EquivHom ((X.suspN n).ind H) ((X.ind H).suspN n),
      (indSuspNIso.{u,v} H μ n).hom.app X = ofHom h ∧ Function.Bijective h.toHom ∧
      ∀ (a : ((X.suspN n).ind H).alg.carrier) (t : openCube n) (g : G),
        ((show C₀(openCube n,(X.ind H).alg.carrier) from h.toHom a) t).val g =
          (show C₀(openCube n,X.alg.carrier) from a.val g) t := by
  induction n with
  | zero =>
    have b : Function.Bijective (cubeZeroEquivHom (X.ind H)).toHom :=
      ⟨(Bost.KTheory.cubeZeroEval_isometry (𝕜 := ℂ)).injective,Bost.KTheory.cubeZeroEval_surjective (𝕜 := ℂ)⟩
    have b0 : Function.Bijective (cubeZeroEquivHom X).toHom :=
      ⟨(Bost.KTheory.cubeZeroEval_isometry (𝕜 := ℂ)).injective,
        Bost.KTheory.cubeZeroEval_surjective (𝕜 := ℂ)⟩
    refine ⟨(indHom H (cubeZeroEquivHom X)).comp (KKCone.symmOfBijective _ b),?_,
      (StarAlgEquiv.ofBijective (cubeZeroEquivHom (X.ind H)).toHom b).symm.bijective.comp
        (indHom_bijective H _ b0),fun a t g => ?_⟩
    · have e : (indSuspNIso.{u,v} H μ 0).hom.app X =
          (indFunctor H μ).map (ofHom (cubeZeroEquivHom X)) ≫
            ofHom (KKCone.symmOfBijective _ b) := by
        change (indFunctor H μ).map (ofHom (cubeZeroEquivHom X)) ≫ 𝟙 ((indFunctor H μ).obj X) ≫
          𝟙 ((indFunctor H μ).obj X) ≫ ofHom (KKCone.symmOfBijective _ b) = _
        rw [Category.id_comp,Category.id_comp]
      rw [e,ofHom_comp]
      exact congrArg (· ≫ _) (indFunctor_ofHom H μ _)
    · let w := (indHom H (cubeZeroEquivHom X)).toHom a
      let b' := (KKCone.symmOfBijective _ b).toHom w
      have k : (cubeZeroEquivHom (X.ind H)).toHom b' = w :=
        (StarAlgEquiv.ofBijective (cubeZeroEquivHom (X.ind H)).toHom b).apply_symm_apply w
      have l := congrArg (fun z : (X.ind H).alg.carrier => z.val g) k
      have t0 : t = Bost.KTheory.zeroCubePoint := Subtype.ext (funext fun i => i.elim0)
      subst t0
      exact l
  | succ n ih =>
    obtain ⟨h,hh,hb,ha⟩ := ih
    have b := cubeCurryEquivHom_bijective (X.ind H) n
    refine ⟨(indHom H (cubeCurryEquivHom X n)).comp ((indSuspHom H (X.suspN n)).comp
      (h.susp.comp (KKCone.symmOfBijective _ b))),?_,
      (((StarAlgEquiv.ofBijective (cubeCurryEquivHom (X.ind H) n).toHom b).symm.bijective.comp
        (susp_bijective h hb)).comp (indSuspHom_bijective H (X.suspN n))).comp
          (indHom_bijective H _ (cubeCurryEquivHom_bijective X n)),fun a t g => ?_⟩
    · rw [indSuspNIso_succ,hh,ofHom_comp,ofHom_comp,ofHom_comp]
      refine congr (congrArg CategoryStruct.comp (indFunctor_ofHom H μ _))
        (congr (congrArg CategoryStruct.comp rfl) ?_)
      exact congrArg (· ≫ _) (suspension_map_ofHom h)
    · let w := (h.susp).toHom ((indSuspHom H (X.suspN n)).toHom
        ((indHom H (cubeCurryEquivHom X n)).toHom a))
      let b' := (KKCone.symmOfBijective _ b).toHom w
      have k : (cubeCurryEquivHom (X.ind H) n).toHom b' = w :=
        (StarAlgEquiv.ofBijective (cubeCurryEquivHom (X.ind H) n).toHom b).apply_symm_apply w
      let t1 : openCube 1 := ⟨fun _ => t.val 0,fun ⟨_,h⟩ => t.property ⟨0,h⟩⟩
      let s : openCube n := ⟨Fin.tail t.val,fun ⟨i,h⟩ => t.property ⟨i.succ,h⟩⟩
      have c : (Fin.cons (α := fun _ => unitInterval) (t1.val 0) s.val) = t.val :=
        Fin.cons_self_tail t.val
      have l := congrArg (fun z : Susp 1 (Susp n (X.ind H).alg.carrier) => ((z t1) s).val g) k
      have l1 : ((show Susp 1 (Susp n (X.ind H).alg.carrier) from
            (cubeCurryEquivHom (X.ind H) n).toHom b') t1) s =
          (show C₀(openCube (n+1),(X.ind H).alg.carrier) from b') t := by
        refine (cubeCurry_apply (𝕜 := ℂ) n _ t1 s).trans ?_
        exact congrArg _ (Subtype.ext c)
      have l2 := ha (((show C₀(openCube 1,((X.suspN n).ind H).alg.carrier) from
        (indSuspHom H (X.suspN n)).toHom ((indHom H (cubeCurryEquivHom X n)).toHom a)) t1)) s g
      have l3 := indSuspHom_apply H (X.suspN n)
        ((indHom H (cubeCurryEquivHom X n)).toHom a) t1 g
      have l4 : ((show Susp 1 (Susp n X.alg.carrier) from
            (cubeCurryEquivHom X n).toHom (a.val g)) t1) s =
          (show C₀(openCube (n+1),X.alg.carrier) from a.val g) t := by
        refine (cubeCurry_apply (𝕜 := ℂ) n _ t1 s).trans ?_
        exact congrArg _ (Subtype.ext c)
      refine (congrArg (fun z : (X.ind H).alg.carrier => z.val g) l1).symm.trans (l.trans ?_)
      refine l2.trans ?_
      exact (congrArg (fun z : Susp n X.alg.carrier => (show C₀(openCube n,X.alg.carrier) from z) s)
        l3).trans l4

end Induced

section Pullback

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {K : Type v'} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K]
  (q : K →* G) (hq : Continuous q) (n : ℕ)

def pullSuspNHom (X : Obj.{u} ℂ G) :
    EquivHom ((X.pullback q hq).suspN n) ((X.suspN n).pullback q hq) :=
  ⟨NonUnitalStarAlgHom.id ℂ _,fun _ _ => rfl⟩

def pullSuspNApp (X : Obj.{u} ℂ G) :
    (X.pullback q hq).suspN n ≅ (X.suspN n).pullback q hq :=
  KKCone.isoOfBijective (pullSuspNHom q hq n X) Function.bijective_id

def pullSuspNIso : KK.pullback.{u} (𝕜 := ℂ) q hq ⋙ suspensionN n ≅
    suspensionN n ⋙ KK.pullback q hq :=
  NatIso.ofComponents (pullSuspNApp q hq n) fun {X Y} x => by
    refine natural_of_ofHom (U := KK.pullback.{u} (𝕜 := ℂ) q hq ⋙ suspensionN n)
      (V := suspensionN n ⋙ KK.pullback q hq) (fun X => (pullSuspNApp q hq n X).hom)
      (fun {X Y} f => ?_) x
    have l : (KK.pullback.{u} (𝕜 := ℂ) q hq ⋙ suspensionN n).map (ofHom f) =
        ofHom ((f.pullback q hq).suspN n) :=
      (congrArg (suspensionN n).map (pullback_map_ofHom q hq f)).trans (suspClassesN_ofHom n _)
    have r : (suspensionN n ⋙ KK.pullback.{u} (𝕜 := ℂ) q hq).map (ofHom f) =
        ofHom ((f.suspN n).pullback q hq) :=
      (congrArg (KK.pullback q hq).map (suspClassesN_ofHom n f)).trans (pullback_map_ofHom q hq _)
    rw [l,r]
    change ofHom _ ≫ ofHom (pullSuspNHom q hq n Y) = ofHom (pullSuspNHom q hq n X) ≫ ofHom _
    rw [← ofHom_comp,← ofHom_comp]
    exact congrArg ofHom (EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)

end Pullback

end Bost.Simplicial
