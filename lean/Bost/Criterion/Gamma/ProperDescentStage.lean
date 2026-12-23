module

public import Bost.Criterion.Gamma.Assembly
public import Bost.Criterion.Gamma.Continuity
public import Bost.Criterion.Gamma.ProperDescentAction

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.Criterion.Haar Bost.Criterion.Haar.Top

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {D D' E : Obj.{max u v} ℂ G}
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {X : Type (max u v)} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  (θ : CentralAction D X) (θ' : CentralAction D' X) (φ : C(X,S))
  (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (α : ∀ (E : Obj.{max u v} ℂ G) (L : CocompactSubspace G S), CentralAction E L →
    ((reducedLift.{max u v,v} μ 0).obj E →+ (spaceObj.{max u v,v} ℂ L ⟶ E)))
  (hnat : ∀ (E E' : Obj.{max u v} ℂ G) (L : CocompactSubspace G S) (σ : CentralAction E L)
    (σ' : CentralAction E' L) (f : EquivHom E E'),
    (∀ (h : C₀(L,ℂ)) (e : E.alg.carrier), f.toHom ((σ.hom h).fst e) = (σ'.hom h).fst (f.toHom e)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj E,
        α E' L σ' ((reducedLift.{max u v,v} μ 0).map (ofHom f) z) = α E L σ z ≫ ofHom f)
  (hres : ∀ (E : Obj.{max u v} ℂ G) (L M : CocompactSubspace G S) (h : L ≤ M)
    (σ : CentralAction E L) (σ' : CentralAction E M),
    (∀ a : C₀(M,ℂ), σ'.hom a = σ.hom ((restrict (𝕜 := ℂ) h).toHom a)) →
      ∀ z : (reducedLift.{max u v,v} μ 0).obj E,
        α E M σ' z = ofHom (restrict (𝕜 := ℂ) h) ≫ α E L σ z)

attribute [local instance] Top.group
attribute [local irreducible] HomotopyGroup.commGroup reducedLift reducedFamily
  OAI.WeakPureInfiniteness.spatialAmbientCStar

def pieceTarget (C : Compacts X) : CocompactSubspace G S :=
  CocompactSubspace.ofIsCompact (G := G) (C.isCompact.image φ.continuous)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace S]
  [SecondCountableTopology S] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [ContinuousSMul G X] [ProperSMul G X] [MulAction G X] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [T2Space S] [ContinuousSMul G S] [BottData ℂ] [NeZero (BottData.d ℂ)]
  [NeZero (BottData.c ℂ)] in
theorem pieceTarget_mem (C : Compacts X) :
    ∀ x ∈ (C : Set X), φ x ∈ pieceTarget (G := G) φ C := fun _ ht =>
  CocompactSubspace.subset_ofIsCompact (G := G) (C.isCompact.image φ.continuous)
    (mem_image_of_mem φ ht)

def stageOf (C : Compacts X) (L : CocompactSubspace G S) (hL : ∀ t ∈ (C : Set X), φ t ∈ L) :
    (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C) →+ Top.space S D :=
  (Top.stage L D).comp (AddMonoidHom.mk'
    (fun y => α (pieceObj (G := G) θ C) L (pieceAction θ φ hφ C L hL) y ≫
      ofHom (pieceIncl (G := G) θ C))
    fun a b => by rw [map_add, Preadditive.add_comp])

theorem stageOf_apply (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L)
    (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    stageOf θ φ hφ μ α C L hL y =
      Top.stage L D (α (pieceObj (G := G) θ C) L (pieceAction θ φ hφ C L hL) y ≫
        ofHom (pieceIncl (G := G) θ C)) := rfl

def stageValue (C : Compacts X) : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C) →+ Top.space S D :=
  stageOf θ φ hφ μ α C (pieceTarget (G := G) φ C) (pieceTarget_mem φ C)

include hres in
theorem stageOf_mono (C : Compacts X) (L M : CocompactSubspace G S) (h : L ≤ M)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    stageOf θ φ hφ μ α C M (fun t ht => h (hL t ht)) y = stageOf θ φ hφ μ α C L hL y := by
  have hact (a : C₀(M,ℂ)) : (pieceAction θ φ hφ C M (fun t ht => h (hL t ht))).hom a =
      (pieceAction θ φ hφ C L hL).hom ((restrict (𝕜 := ℂ) h).toHom a) := by
    have he (x : (pieceObj (G := G) θ C).alg.carrier) :
        ((pieceAction θ φ hφ C M (fun t ht => h (hL t ht))).hom a).fst x =
          ((pieceAction θ φ hφ C L hL).hom ((restrict (𝕜 := ℂ) h).toHom a)).fst x := by
      refine Subtype.ext (piece_apply_congr θ C _ _ (fun t ht => ?_) x.1 x.2)
      rw [pieceLift_apply φ hφ C M _ a t ht,
        pieceLift_apply φ hφ C L hL ((restrict (𝕜 := ℂ) h).toHom a) t ht]
      rfl
    exact DoubleCentralizer.ext _ _ _ _
      (Prod.ext (ContinuousLinearMap.ext he) (ContinuousLinearMap.ext he))
  have h1 := hres (pieceObj (G := G) θ C) L M h (pieceAction θ φ hφ C L hL)
    (pieceAction θ φ hφ C M (fun t ht => h (hL t ht))) hact y
  rw [stageOf_apply, stageOf_apply, h1, Category.assoc, ← Top.step h]

include hres in
theorem stageOf_eq (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    stageOf θ φ hφ μ α C L hL y = stageValue θ φ hφ μ α C y :=
  (stageOf_mono θ φ hφ μ α hres C L (L ⊔ pieceTarget (G := G) φ C) le_sup_left hL y).symm.trans
    (stageOf_mono θ φ hφ μ α hres C (pieceTarget (G := G) φ C) (L ⊔ pieceTarget (G := G) φ C)
      le_sup_right (pieceTarget_mem φ C) y)

include hnat hres in
theorem stageValue_transition {C C' : Compacts X} (h : C ≤ C')
    (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    stageValue θ φ hφ μ α C' ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ h)) y) =
      stageValue θ φ hφ μ α C y := by
  let L := pieceTarget (G := G) φ C ⊔ pieceTarget (G := G) φ C'
  have hC : ∀ t ∈ (C : Set X), φ t ∈ L := fun t ht =>
    (le_sup_left : pieceTarget (G := G) φ C ≤ L) (pieceTarget_mem φ C t ht)
  have hC' : ∀ t ∈ (C' : Set X), φ t ∈ L := fun t ht =>
    (le_sup_right : pieceTarget (G := G) φ C' ≤ L) (pieceTarget_mem φ C' t ht)
  rw [← stageOf_eq θ φ hφ μ α hres C L hC, ← stageOf_eq θ φ hφ μ α hres C' L hC']
  have hint (a : C₀(L,ℂ)) (e : (pieceObj (G := G) θ C).alg.carrier) :
      (pieceTransition θ h).toHom (((pieceAction θ φ hφ C L hC).hom a).fst e) =
        ((pieceAction θ φ hφ C' L hC').hom a).fst ((pieceTransition θ h).toHom e) := by
    have he : (θ.hom (pieceLift φ hφ C L hC a)).fst e.1 =
        (θ.hom (pieceLift φ hφ C' L hC' a)).fst e.1 := by
      refine piece_apply_congr θ C _ _ (fun t ht => ?_) e.1 e.2
      have ht' : t ∈ (univ : Set G) • (C' : Set X) := smul_subset_smul_left h ht
      rw [pieceLift_apply φ hφ C L hC a t ht, pieceLift_apply φ hφ C' L hC' a t ht']
    exact Subtype.ext ((pieceTransition_coe θ h _).trans
      ((pieceAction_coe θ φ hφ C L hC a e).trans (he.trans
        ((pieceAction_coe θ φ hφ C' L hC' a ((pieceTransition θ h).toHom e)).trans
          (congrArg _ (pieceTransition_coe θ h e))).symm)))
  have h1 := hnat _ _ L (pieceAction θ φ hφ C L hC) (pieceAction θ φ hφ C' L hC')
    (pieceTransition θ h) hint y
  rw [stageOf_apply, stageOf_apply, h1, Category.assoc, ofHom_pieceTransition]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem map_pieceIncl_transition {C C' : Compacts X} (h : C ≤ C')
    (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C')) ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ h)) y) =
      (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C)) y := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ofHom_pieceTransition]

omit [SecondCountableTopology X] [ProperSMul G X] in
theorem exists_piece (z : (reducedLift.{max u v,v} μ 0).obj D) : ∃ (C : Compacts X) (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)),
    (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C)) y = z :=
  exists_reducedLift_map_eq μ (E := fun C : Compacts X => pieceObj (G := G) θ C)
    (fun C => pieceIncl (G := G) θ C) (fun _ _ h => pieceTransition θ h)
    (pieceIncl_injective θ) (fun _ _ h => pieceIncl_transition_apply θ h) θ.dense_iUnion_supportIncl 0 z

include hnat hres in
theorem stageValue_unique (C C' : Compacts X) (y : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C))
    (y' : (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C'))
    (h : (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C)) y =
      (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ C')) y') :
    stageValue θ φ hφ μ α C y = stageValue θ φ hφ μ α C' y' := by
  have hl : C ≤ C ⊔ C' := le_sup_left
  have hr : C' ≤ C ⊔ C' := le_sup_right
  have hw : (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ (C ⊔ C')))
      ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ hl)) y -
        (reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ hr)) y') = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr ((map_pieceIncl_transition θ μ hl y).trans
      (h.trans (map_pieceIncl_transition θ μ hr y').symm)))
  obtain ⟨k, hk, hz⟩ := exists_reducedLift_transition_eq_zero μ
    (E := fun C : Compacts X => pieceObj (G := G) θ C)
    (fun C => pieceIncl (G := G) θ C) (fun _ _ h => pieceTransition θ h)
    (pieceIncl_injective θ) (fun _ _ h => pieceIncl_transition_apply θ h) θ.dense_iUnion_supportIncl 0
    (C ⊔ C') _ hw
  have hz' : (reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ hk))
        ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ hl)) y) =
      (reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ hk))
        ((reducedLift.{max u v,v} μ 0).map (ofHom (pieceTransition θ hr)) y') :=
    sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)
  rw [← stageValue_transition θ φ hφ μ α hnat hres hl y,
    ← stageValue_transition θ φ hφ μ α hnat hres hr y',
    ← stageValue_transition θ φ hφ μ α hnat hres hk, hz',
    stageValue_transition θ φ hφ μ α hnat hres hk]

abbrev pieceSum (p : Σ C : Compacts X, (reducedLift.{max u v,v} μ 0).obj (pieceObj (G := G) θ C)) :
    (reducedLift.{max u v,v} μ 0).obj D :=
  (reducedLift.{max u v,v} μ 0).map (ofHom (pieceIncl (G := G) θ p.1)) p.2

omit [SecondCountableTopology X] [ProperSMul G X] in
theorem pieceSum_surjective : Function.Surjective (pieceSum (G := G) θ μ) := fun z =>
  (exists_piece θ μ z).elim fun C hC => hC.elim fun y h => ⟨Sigma.mk C y, h⟩

end Bost.Criterion.Gamma
