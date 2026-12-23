module

public import Bost.Criterion.Gamma.DescentNaturalLemmas
public import Bost.Criterion.Gamma.DescentPush
public import Bost.Criterion.Gamma.TensorPushClass

@[expose] public noncomputable section

open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap Set
open scoped ENNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {D D' : Obj.{max u v} ℂ G} (f : EquivHom D D')
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y) (θ' : CentralAction D' Y)

local instance descentClassSourceCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local instance descentClassTargetCStar : NonUnitalCStarAlgebra (reducedCarrier μ D') :=
  universalReducedHaarCStarAlgebra D'.alg.action μ

local instance descentClassOrder (E : Obj.{max u v} ℂ G) : PartialOrder E.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance descentClassStarOrder (E : Obj.{max u v} ℂ G) : StarOrderedRing E.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

attribute [local irreducible] reducedTrivialObj

theorem descentKKClass_push
    (hθ : ∀ (h : C₀(Y,ℂ)) (d : D.alg.carrier),
      f.toHom ((θ.hom h).fst d) = (θ'.hom h).fst (f.toHom d)) :
    ofHom (tensorLeftMap (spaceObj ℂ Y) (reducedPush μ f)) ≫ descentKKClass μ D' Y θ' =
      descentKKClass μ D Y θ ≫ ofHom f := by
  let T : Space μ D →L[ℂ] (D'.alg.carrier →L[ℂ] Space μ D') :=
    (right μ D').flip.comp (mapSpace μ f)
  let N : Submodule ℂ (Space μ D') := (Submodule.span ℂ
    (Set.range fun p : Space μ D × D'.alg.carrier => T p.1 p.2)).topologicalClosure
  have hN : IsClosed (N : Set (Space μ D')) := Submodule.isClosed_topologicalClosure _
  have hT (x : Space μ D) (b : D'.alg.carrier) : right μ D' b (mapSpace μ f x) ∈ N :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,b), rfl⟩)
  have hmul (h : C₀(Y,ℂ)) (w : Space μ D') (hw : w ∈ N) : multiplyOp μ D' (θ'.hom h) w ∈ N := by
    have hle : Submodule.span ℂ (Set.range fun p : Space μ D × D'.alg.carrier => T p.1 p.2) ≤
        N.comap (multiplyOp μ D' (θ'.hom h)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x,b⟩, rfl⟩
      change multiplyOp μ D' (θ'.hom h) (right μ D' b (mapSpace μ f x)) ∈ N
      rw [multiplyOp_right, multiplyOp_mapSpace μ f (θ.hom h) (θ'.hom h) (hθ h)]
      exact hT _ _
    exact closure_minimal (SetLike.coe_subset_coe.mpr hle)
      (hN.preimage (multiplyOp μ D' (θ'.hom h)).continuous) hw
  refine cls_tensor_push (spaceObj ℂ Y) (reducedPush μ f) f (descentCycle μ D Y θ)
    (descentCycle μ D' Y θ') rfl rfl rfl rfl (essential_descentCycle μ D Y θ)
    (essential_descentCycle μ D' Y θ') T ?_ ?_ ?_ ?_
  · intro x y b b'
    exact ((coeffModule μ D').inner_right_left (mapSpace μ f x)
      (right μ D' b' (mapSpace μ f y)) b).trans
      (congrArg (star b * ·) (((coeffModule μ D').inner_right (mapSpace μ f x)
        (mapSpace μ f y) b').trans (congrArg (· * b') (pair_mapSpace μ f x y))))
  · intro k x b
    exact ((equivariant μ D').act_right k (mapSpace μ f x) b).trans
      (congrArg (right μ D' (D'.alg.action k b)) (actCLM_mapSpace μ f k x))
  · refine fun (h : C₀(Y,ℂ)) w (x : Space μ D) b => ?_
    obtain ⟨z, rfl⟩ := toTrivial_surjective μ w
    rw [reducedPush_toTrivial]
    refine (descentCycle_elementary μ D' Y θ' h _ (T x b)).trans ?_
    refine Eq.trans ?_ (congrArg (fun y => T y b) (descentCycle_elementary μ D Y θ h z x)).symm
    change multiplyOp μ D' (θ'.hom h)
        (leftOp μ D' (universalReducedHaarMap μ f.toHom f.equivariant z)
          (right μ D' b (mapSpace μ f x))) =
      right μ D' b (mapSpace μ f (multiplyOp μ D (θ.hom h) (leftOp μ D z x)))
    rw [leftOp_right, multiplyOp_right, leftOp_mapSpace,
      multiplyOp_mapSpace μ f (θ.hom h) (θ'.hom h) (hθ h)]
  · refine fun (h : C₀(Y,ℂ)) w (y : Space μ D') => ?_
    obtain ⟨z, rfl⟩ := toTrivial_surjective μ w
    rw [reducedPush_toTrivial]
    refine (congrArg (· ∈ N) (descentCycle_elementary μ D' Y θ' h _ y)).mpr (hmul h _ ?_)
    exact leftOp_push_mem μ f N hN (columnIn_diagonal_mem μ f N hN hT) z y

end Bost.Criterion.Gamma.Regular
