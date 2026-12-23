module

public import Bost.Criterion.Simplicial.DirectSum
public import Bost.Criterion.Simplicial.CoefficientTheory
public import Bost.Criterion.Simplicial.OrbitTop
public import Bost.Criterion.Simplicial.Colimit
public import Bost.KK.Coproduct.Universal
public import Bost.KK.Coproduct.Pullback
public import Bost.KK.SuspensionIteration
public import Bost.MeyerNest.StableLocalizing
public import Bost.Criterion.Haar.GroupCoproduct

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty DirectSum

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar

universe u v

theorem directSum_bijective_of_preserves {ι : Type} {C : Type*} [Category C]
    (F : C ⥤ AddCommGrpCat.{u}) {Y : ι → C} {P : C} (a : ∀ i, Y i ⟶ P)
    (hc : IsColimit (Cofan.mk P a)) [PreservesColimit (Discrete.functor Y) F] :
    Function.Bijective (DirectSum.toAddMonoid fun i => (F.map (a i)).hom) := by
  have h := (isColimitMapCoconeCofanMkEquiv F Y a) (isColimitOfPreserves F hc)
  let M := AddCommGrpCat.of (⨁ i, F.obj (Y i))
  let ιM (i : ι) : F.obj (Y i) ⟶ M := AddCommGrpCat.ofHom (DirectSum.of (fun i => ↑(F.obj (Y i))) i)
  have he : DirectSum.toAddMonoid (fun i => (ιM i).hom) = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i x
    exact DirectSum.toAddMonoid_of _ _ _
  have hi : IsColimit (Cofan.mk M ιM) := isColimit_additive ιM (he.symm ▸ Function.bijective_id)
  let e := hi.coconePointUniqueUpToIso h
  have hm : e.hom.hom = DirectSum.toAddMonoid (fun i => (F.map (a i)).hom) := by
    apply DirectSum.addHom_ext
    intro i x
    rw [DirectSum.toAddMonoid_of]
    exact ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom hi h ⟨i⟩) x
  rw [← hm]
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

theorem coproduct_suspension_preserves (U : Subgroup G) [LocallyCompactSpace U] (n : ℕ)
    (I : Type) [Countable I] (j : ℤ) :
    letI : (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).IsEquivalence := {}
    PreservesColimitsOfShape (Discrete I)
      (stab.{u,v} (G := G) ⋙ shiftFunctor _ j ⋙ (stab.{u,v} (G := G)).inv ⋙ KK.res U ⋙
        suspensionN n) := by
  let : (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).IsEquivalence := {}
  have h : ∀ m : ℕ, PreservesColimitsOfShape (Discrete I)
      (functorIterate (KK.suspension : Obj.{u} ℂ U ⥤ _) m) := by
    intro m
    induction m with
    | zero => rw [functorIterate]; infer_instance
    | succ m ih =>
      have : (KK.suspension : Obj.{u} ℂ U ⥤ _).IsEquivalence := {}
      rw [functorIterate]
      infer_instance
  have : PreservesColimitsOfShape (Discrete I) (suspensionN.{u,v} (𝕜 := ℂ) (G := U) n) :=
    preservesColimitsOfShape_of_natIso (suspensionIterateIso n).symm
  have : PreservesColimitsOfShape (Discrete I) (KK.res.{u} (𝕜 := ℂ) U) :=
    KK.Coproduct.restriction_preserves U
  infer_instance

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem support_of_cell {X : Total E (S := S)} {s : Finset V}
    (z : piece E X (coreType (G := G) (faceOrbit G s))) : s ∈ E.faces := by
  obtain ⟨g,hg⟩ := z.prop.1 1
  rw [image_one_smul] at hg
  have h := support_mem_faces E z.val.val.2
  have hg' : support E z.val.val.2 = s.image (g • ·) := hg.symm
  rw [hg'] at h
  have k := E.smul_face g⁻¹ _ h
  rwa [image_inv_smul_smul] at k

omit [ProperSMul G S] in
theorem cells_subsingleton (B : Obj.{u} ℂ G) {s : Finset V} (hs : s ∉ E.faces) (j : ℤ) :
    Subsingleton (cellGroup E (S := S) B (faceOrbit G s) j) := by
  have z (X : Total E (S := S))
      (a : (system E (S := S) (coreType (faceOrbit G s))).obj X ⟶ coefficient B j) : a = 0 := by
    have e : IsEmpty (piece E X (coreType (G := G) (faceOrbit G s))) :=
      ⟨fun y => hs (support_of_cell E y)⟩
    have k : 𝟙 (obj E X (coreType (faceOrbit G s))) = 0 := by
      have l : EquivHom.id (obj E X (coreType (faceOrbit G s))) = EquivHom.zero _ _ :=
        EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun y => e.elim y)
      rw [← ofHom_id,l,ofHom_zero]
    have m : 𝟙 ((system E (S := S) (coreType (faceOrbit G s))).obj X) = 0 := by
      change 𝟙 (stab.obj (obj E X (coreType (faceOrbit G s)))) = 0
      exact (stab.map_id _).symm.trans ((congrArg stab.map k).trans (stab.map_zero _ _))
    rw [← Category.id_comp a,m,zero_comp]
  have w (x : cellGroup E (S := S) B (faceOrbit G s) j) : x = 0 := by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih X a => rw [z X a,map_zero]
  exact ⟨fun a b => (w a).trans (w b).symm⟩

theorem cellColimIso_post {s : Finset V} (hs : s ∈ E.faces)
    {M M' : Stabilized.{u,v} (G := G)} (f : M ⟶ M')
    (z : (system E (S := S) (coreType (G := G) (faceOrbit G s))).Colim M) :
    cellColimIso E hs M' ((system E (coreType (faceOrbit G s))).post f z) =
      (cellSystem E (S := S) hs).post f (cellColimIso E hs M z) := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih X x =>
    change toCellColim E hs M' ((system E (coreType (faceOrbit G s))).post f
        (AddCommGroup.DirectLimit.of
          (fun l => ((system E (S := S) (coreType (faceOrbit G s))).obj l ⟶ M))
          ((system E (coreType (faceOrbit G s))).precompose M) X x)) =
      (cellSystem E (S := S) hs).post f (toCellColim E hs M
        (AddCommGroup.DirectLimit.of
          (fun l => ((system E (S := S) (coreType (faceOrbit G s))).obj l ⟶ M))
          ((system E (coreType (faceOrbit G s))).precompose M) X x))
    rw [InverseSystem.post_of,toCellColim_of,toCellColim_of,InverseSystem.post_of]
    exact congrArg _ (Category.assoc _ _ _).symm

theorem total_sum_bijective (hex : PairExcision.{u,v} G)
    (h65 : ∀ s ∈ E.faces, ∀ (I : Type) [Countable I]
      (X : I → Obj.{u} ℂ (faceStabilizer G s)),
      let : ContinuousSMul (faceStabilizer G s) S :=
        ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
      PreservesColimit (Discrete.functor X) (Top.functor (G := faceStabilizer G s) S))
    (I : Type) [Countable I] (X : I → Obj.{u} ℂ G) (K : Complex G V) (j : ℤ) :
    Function.Bijective ((sumTransformation (fun i => theory E (S := S) (X i) hex)
      (theory E (S := S) (KK.Coproduct.obj X) hex)
      (fun i => theoryMap E (ofHom (KK.Coproduct.ιHom X i)) hex)).total K j) := by
  refine SkeletalTransformation.total_bijective_of_orbits _ (fun K s _ j => ?_) K j
  by_cases hs : s ∈ E.faces
  swap
  · have k : Subsingleton ((theory E (S := S) (KK.Coproduct.obj X) hex).cells (faceOrbit G s) j) :=
      cells_subsingleton E (S := S) (KK.Coproduct.obj X) hs j
    have h (i : I) : Subsingleton ((theory E (S := S) (X i) hex).cells (faceOrbit G s) j) :=
      cells_subsingleton E (S := S) (X i) hs j
    refine ⟨fun a b _ => ?_,fun b => ⟨0,k.elim _ b⟩⟩
    have m : (show ⨁ i, cellGroup E (S := S) (X i) (faceOrbit G s) j from a) =
        (show ⨁ i, cellGroup E (S := S) (X i) (faceOrbit G s) j from b) :=
      DFinsupp.ext fun i => (h i).elim _ _
    exact m
  let : (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).IsEquivalence := {}
  let U := faceStabilizer G s
  let : LocallyCompactSpace U.toSubgroup := U.isOpen.locallyCompactSpace
  let : ContinuousSMul U S :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  let n := 7*(s.card - 1)
  let Fj : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G :=
    stab.{u,v} (G := G) ⋙ shiftFunctor _ j ⋙ (stab.{u,v} (G := G)).inv
  let ce (B : Obj.{u} ℂ G) : stab.obj (Fj.obj B) ≅ coefficient B j :=
    (stab.{u,v} (G := G)).asEquivalence.counitIso.app (coefficient B j)
  let F : Obj.{u} ℂ G ⥤ Obj.{u} ℂ U := Fj ⋙ KK.res U.toSubgroup ⋙ suspensionN n
  have : PreservesColimitsOfShape (Discrete I) F := by
    have h := coproduct_suspension_preserves.{u,v} U.toSubgroup n I j
    exact h
  have hc : IsColimit (Cofan.mk (F.obj (KK.Coproduct.obj X))
      (fun i => F.map (ofHom (KK.Coproduct.ιHom X i)))) :=
    (isColimitMapCoconeCofanMkEquiv F X (fun i => ofHom (KK.Coproduct.ιHom X i)))
      (isColimitOfPreserves F (KK.Coproduct.isColimit X))
  have : PreservesColimit (Discrete.functor fun i => F.obj (X i)) (Top.functor (G := U) S) :=
    h65 s hs I _
  have htop := directSum_bijective_of_preserves (Top.functor (G := U) S)
    (fun i => F.map (ofHom (KK.Coproduct.ιHom X i))) hc
  let eq (B : Obj.{u} ℂ G) := orbitTopEquiv E (S := S) hs (M := coefficient B j) (C := Fj.obj B) (ce B)
  have hn (i : I) (z : cellGroup E (S := S) (X i) (faceOrbit G s) j) :
      eq (KK.Coproduct.obj X) ((system E (coreType (faceOrbit G s))).post
        (coefficientMap (ofHom (KK.Coproduct.ιHom X i)) j) z) =
      Top.map (G := U) S (F.map (ofHom (KK.Coproduct.ιHom X i))) (eq (X i) z) := by
    have h : stab.map (Fj.map (ofHom (KK.Coproduct.ιHom X i))) ≫ (ce (KK.Coproduct.obj X)).hom =
        (ce (X i)).hom ≫ coefficientMap (ofHom (KK.Coproduct.ιHom X i)) j :=
      (stab.{u,v} (G := G)).asEquivalence.counitIso.hom.naturality
        (coefficientMap (ofHom (KK.Coproduct.ιHom X i)) j)
    change cellTopHom E hs (ce (KK.Coproduct.obj X))
        (cellColimIso E hs _ ((system E (coreType (faceOrbit G s))).post
          (coefficientMap (ofHom (KK.Coproduct.ιHom X i)) j) z)) = _
    rw [cellColimIso_post]
    exact cellTopHom_coefficient E hs (ce (X i)) (ce (KK.Coproduct.obj X))
      (coefficientMap (ofHom (KK.Coproduct.ιHom X i)) j) (Fj.map (ofHom (KK.Coproduct.ιHom X i)))
      h _
  let θ := (sumTransformation (fun i => theory E (S := S) (X i) hex)
    (theory E (S := S) (KK.Coproduct.obj X) hex)
    (fun i => theoryMap E (ofHom (KK.Coproduct.ιHom X i)) hex)).cells (faceOrbit G s) j
  let m : (⨁ i, cellGroup E (S := S) (X i) (faceOrbit G s) j) ≃+
      (⨁ i, Top.space (G := U) S (F.obj (X i))) :=
    DFinsupp.mapRange.addEquiv fun i => eq (X i)
  have hθ : ∀ z, eq (KK.Coproduct.obj X) (θ z) =
      (DirectSum.toAddMonoid fun i => (Top.functor (G := U) S).map
        (F.map (ofHom (KK.Coproduct.ιHom X i))) |>.hom) (m z) := by
    intro z
    refine DFunLike.congr_fun (show (eq (KK.Coproduct.obj X)).toAddMonoidHom.comp θ =
      (DirectSum.toAddMonoid fun i => (Top.functor (G := U) S).map
        (F.map (ofHom (KK.Coproduct.ιHom X i))) |>.hom).comp m.toAddMonoidHom from
          DirectSum.addHom_ext fun i y => ?_) z
    have h₁ : θ (DirectSum.of (fun k => cellGroup E (S := S) (X k) (faceOrbit G s) j) i y) =
        (system E (coreType (faceOrbit G s))).post
          (coefficientMap (ofHom (KK.Coproduct.ιHom X i)) j) y := DirectSum.toAddMonoid_of _ _ _
    have h₂ : m (DirectSum.of (fun k => cellGroup E (S := S) (X k) (faceOrbit G s) j) i y) =
        DirectSum.of (fun k => Top.space (G := U) S (F.obj (X k))) i (eq (X i) y) :=
      DFinsupp.mapRange_single (hf := fun k => map_zero (eq (X k)))
    have h₃ : (DirectSum.toAddMonoid fun i => (Top.functor (G := U) S).map
        (F.map (ofHom (KK.Coproduct.ιHom X i))) |>.hom)
        (DirectSum.of (fun k => Top.space (G := U) S (F.obj (X k))) i (eq (X i) y)) =
        Top.map (G := U) S (F.map (ofHom (KK.Coproduct.ιHom X i))) (eq (X i) y) :=
      DirectSum.toAddMonoid_of _ _ _
    exact (congrArg (eq (KK.Coproduct.obj X)) h₁).trans ((hn i y).trans
      ((congrArg _ h₂).trans h₃).symm)
  have he : ⇑θ = (eq (KK.Coproduct.obj X)).symm ∘
      ⇑(DirectSum.toAddMonoid fun i => (Top.functor (G := U) S).map
        (F.map (ofHom (KK.Coproduct.ιHom X i))) |>.hom) ∘ m := by
    funext z
    exact (eq (KK.Coproduct.obj X)).eq_symm_apply.mpr (hθ z)
  change Function.Bijective θ
  rw [he]
  exact (eq (KK.Coproduct.obj X)).symm.bijective.comp (htop.comp m.bijective)

end Bost.Simplicial
