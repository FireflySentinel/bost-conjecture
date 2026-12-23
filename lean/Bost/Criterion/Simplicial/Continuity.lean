module

public import Bost.Criterion.Simplicial.SumPreservation
public import Bost.Criterion.Simplicial.ToTop
public import Bost.KK.Excision.PairExcision

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty DirectSum

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

local instance sumContinuitySuspensionEquivalence :
    (KK.suspension : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G).IsEquivalence := {}

local instance sumContinuityModelProper : ProperSMul G (S × E.Space) := properSMul_prod

theorem prod_preserves_coproduct (h65 : ∀ s ∈ E.faces, ∀ (I : Type) [Countable I]
      (X : I → Obj.{u} ℂ (faceStabilizer G s)),
      letI : ContinuousSMul (faceStabilizer G s) S :=
        ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
      PreservesColimit (Discrete.functor X) (Top.functor (G := faceStabilizer G s) S))
    (I : Type) [Countable I] (X : I → Obj.{u} ℂ G) :
    PreservesColimit (Discrete.functor X) (Top.functor (G := G) (S × E.Space)) := by
  let ι (i : I) : X i ⟶ KK.Coproduct.obj X := ofHom (KK.Coproduct.ιHom X i)
  let φ : (⨁ i, Top.space (G := G) (S × E.Space) (X i)) →+
      Top.space (G := G) (S × E.Space) (KK.Coproduct.obj X) :=
    DirectSum.toAddMonoid fun i => Top.map (G := G) (S × E.Space) (ι i)
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => DFinsupp.ext fun j => ?_
    have h : (Top.map (G := G) (S × E.Space) (ofHom (KK.Coproduct.πHom X j))).comp φ =
        DFinsupp.evalAddMonoidHom j := by
      refine DirectSum.addHom_ext fun i z => ?_
      change Top.map (G := G) (S × E.Space) (ofHom (KK.Coproduct.πHom X j))
        (φ (DirectSum.of (fun k => Top.space (G := G) (S × E.Space) (X k)) i z)) =
        (DirectSum.of (fun k => Top.space (G := G) (S × E.Space) (X k)) i z) j
      have h₁ : φ (DirectSum.of (fun k => Top.space (G := G) (S × E.Space) (X k)) i z) =
          Top.map (G := G) (S × E.Space) (ι i) z := DirectSum.toAddMonoid_of _ _ _
      have h₂ : Top.map (G := G) (S × E.Space) (ofHom (KK.Coproduct.πHom X j))
          (Top.map (G := G) (S × E.Space) (ι i) z) =
          Top.map (G := G) (S × E.Space) (ι i ≫ ofHom (KK.Coproduct.πHom X j)) z := by
        have k := (Top.functor (G := G) (S × E.Space)).map_comp (ι i)
          (ofHom (KK.Coproduct.πHom X j))
        exact (ConcreteCategory.congr_hom k z).symm
      rw [h₁,h₂,← ofHom_comp]
      by_cases hij : i = j
      · subst j
        have e : (KK.Coproduct.ιHom X i).comp (KK.Coproduct.πHom X i) = EquivHom.id _ :=
          EquivHom.ext fun a =>
            (c0CoefficientEval_insert (𝕜 := ℂ) (A := fun k => (X k).alg.carrier) i a :)
        rw [e,ofHom_id,DirectSum.of_eq_same]
        exact ConcreteCategory.congr_hom ((Top.functor (G := G) (S × E.Space)).map_id (X i)) z
      · have e : (KK.Coproduct.ιHom X i).comp (KK.Coproduct.πHom X j) = EquivHom.zero _ _ :=
          EquivHom.ext fun a =>
            (c0CoefficientEval_insert_of_ne (𝕜 := ℂ) (A := fun k => (X k).alg.carrier)
              (Ne.symm hij) a :)
        rw [e,ofHom_zero,DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
        exact ConcreteCategory.congr_hom
          ((Top.functor (G := G) (S × E.Space)).map_zero (X i) (X j)) z
    have k := DFunLike.congr_fun h y
    change Top.map (G := G) (S × E.Space) (ofHom (KK.Coproduct.πHom X j)) (φ y) = y j at k
    rw [hy,map_zero] at k
    exact k.symm
  have hsur : Function.Surjective φ := by
    intro x
    obtain ⟨K,z,hz⟩ := toTop_surjective E (KK.Coproduct.obj X) x
    obtain ⟨w,hw⟩ := (total_sum_bijective E (S := S) KK.Excision.pairExcision.{u,v} h65 I X K 0).2 z
    have h : (toTop E (KK.Coproduct.obj X) K).comp
        ((sumTransformation (fun i => theory E (S := S) (X i) KK.Excision.pairExcision.{u,v})
          (theory E (S := S) (KK.Coproduct.obj X) KK.Excision.pairExcision.{u,v})
          (fun i => theoryMap E (ofHom (KK.Coproduct.ιHom X i)) KK.Excision.pairExcision.{u,v})).total K 0) =
        φ.comp (DirectSum.map fun i => toTop E (X i) K) := by
      refine DirectSum.addHom_ext fun i y => ?_
      have h₁ : (sumTransformation (fun i => theory E (S := S) (X i) KK.Excision.pairExcision.{u,v})
          (theory E (S := S) (KK.Coproduct.obj X) KK.Excision.pairExcision.{u,v})
          (fun i => theoryMap E (ofHom (KK.Coproduct.ιHom X i)) KK.Excision.pairExcision.{u,v})).total K 0
          (DirectSum.of (fun k => totalGroup E (S := S) (X k) K 0) i y) =
          (system E (faceType K)).post (coefficientMap (ι i) 0) y :=
        DirectSum.toAddMonoid_of _ _ _
      have h₂ : (DirectSum.map fun i => toTop E (X i) K)
          (DirectSum.of (fun k => totalGroup E (S := S) (X k) K 0) i y) =
          DirectSum.of (fun k => Top.space (G := G) (S × E.Space) (X k)) i (toTop E (X i) K y) :=
        DirectSum.map_of _ _ _
      have h₃ : φ (DirectSum.of (fun k => Top.space (G := G) (S × E.Space) (X k)) i
          (toTop E (X i) K y)) = Top.map (G := G) (S × E.Space) (ι i) (toTop E (X i) K y) :=
        DirectSum.toAddMonoid_of _ _ _
      exact (congrArg (toTop E (KK.Coproduct.obj X) K) h₁).trans
        ((toTop_natural E (X i) K (ι i) y).trans ((congrArg φ h₂).trans h₃).symm)
    refine ⟨DirectSum.map (fun i => toTop E (X i) K) w,?_⟩
    have k := DFunLike.congr_fun h w
    exact k.symm.trans ((congrArg (toTop E (KK.Coproduct.obj X) K) hw).trans hz)
  let F := Top.functor (𝕜 := ℂ) (G := G) (S × E.Space)
  have hc : IsColimit (Cofan.mk (F.obj (KK.Coproduct.obj X)) fun i => F.map (ι i)) :=
    isColimit_additive (A := fun i => F.obj (X i)) (B := F.obj (KK.Coproduct.obj X))
      (fun i => F.map (ι i)) ⟨hinj,hsur⟩
  exact preservesColimit_of_preserves_colimit_cocone (KK.Coproduct.isColimit X)
    ((isColimitMapCoconeCofanMkEquiv F X fun i => ofHom (KK.Coproduct.ιHom X i)).symm hc)

theorem preserves_coproduct (hS : IsEGModel G S) (hE : IsEGModel.{u} G (ULift.{u} E.Space))
    (h65 : ∀ s ∈ E.faces, ∀ (I : Type) [Countable I]
      (X : I → Obj.{u} ℂ (faceStabilizer G s)),
      letI : ContinuousSMul (faceStabilizer G s) S :=
        ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
      PreservesColimit (Discrete.functor X) (Top.functor (G := faceStabilizer G s) S))
    (I : Type) [Countable I] (X : I → Obj.{u} ℂ G) :
    PreservesColimit (Discrete.functor X) (Top.functor (G := G) S) := by
  have := prod_preserves_coproduct E (S := S) h65 I X
  have hT : IsEGModel G (S × E.Space) := isEGModel_prod hS hE
  let e (A : Obj.{u} ℂ G) := Top.modelEquiv (𝕜 := ℂ) hT hS A
  have hn {A A' : Obj.{u} ℂ G} (f : A ⟶ A') (x : Top.space (G := G) (S × E.Space) A) :
      e A' (Top.map (G := G) (S × E.Space) f x) = Top.map (G := G) S f (e A x) := by
    refine Top.induction (P := fun z => e A' (Top.map (G := G) (S × E.Space) f z) =
      Top.map (G := G) S f (e A z)) ?_ x
    intro Y y
    obtain ⟨Z,⟨g⟩⟩ := Top.StageMap.exists_map Y hS
    change Top.changeModel (S × E.Space) hS A' (Top.map (G := G) (S × E.Space) f
        (Top.stage Y A y)) =
      Top.map (G := G) S f (Top.changeModel (S × E.Space) hS A (Top.stage Y A y))
    rw [Top.map_stage,Top.changeModel_map hS g,Top.changeModel_map hS g,Top.map_stage,
      Category.assoc]
  let i : Top.functor (G := G) (S × E.Space) ≅ Top.functor (G := G) S :=
    NatIso.ofComponents (fun A => (e A).toAddCommGrpIso) fun {A A'} f => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      exact hn f x
  exact preservesColimit_of_natIso _ i

end Bost.Simplicial
