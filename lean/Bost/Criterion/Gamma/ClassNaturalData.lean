module

public import Bost.Criterion.Gamma.ColumnPushDense
public import Bost.Criterion.Gamma.GenericNatural
public import Bost.Criterion.Gamma.RestrictData

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D D' : Obj.{max u v} ℂ G) (f : EquivHom D D')

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem push_act (k : G) (x : Space μ D) :
    act μ D' k (push μ D D' f x) = push μ D D' f (act μ D k x) := by
  change actCLM μ D' k (push μ D D' f x) = push μ D D' f (actCLM μ D k x)
  refine columnIn_ext μ D (f := fun y => actCLM μ D' k (push μ D D' f y))
    (g := fun y => push μ D D' f (actCLM μ D k y))
    ((actCLM μ D' k).continuous.comp (push μ D D' f).continuous)
    ((push μ D D' f).continuous.comp (actCLM μ D k).continuous) (fun ζ => ?_) x
  rw [push_columnIn, actCLM_columnIn, actCLM_columnIn, push_columnIn]
  congr 1
  apply Lp.ext
  filter_upwards [translateValue_ae μ D' k (pushL2 μ D D' f ζ),
    pushL2_ae μ D D' f (translateValue μ D k ζ), translateValue_ae μ D k ζ,
    (quasiMeasurePreserving_right μ k).ae (pushL2_ae μ D D' f ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul, f.equivariant]

def reducedTrivialHom : EquivHom (reducedTrivialObj μ G D) (reducedTrivialObj μ G D') :=
  ⟨reducedPush μ D D' f, fun _ _ => rfl⟩

theorem leftOp_right (x : reducedCarrier μ D) (b : D.alg.carrier) (S : Space μ D) :
    leftOp μ D x (right μ D b S) = right μ D b (leftOp μ D x S) := by
  refine val_injective μ D ?_
  rw [val_leftOp, val_right, val_right, val_leftOp]
  rfl

theorem objRepresentation_push (q : (reducedTrivialObj μ G D).alg.carrier)
    (x : (coeffModule μ D).V) (b : D'.alg.carrier) :
    (objRepresentation μ D' ((reducedTrivialHom μ D D' f).toHom q)).val
        ((coeffModule μ D').right b (push μ D D' f x)) =
      (coeffModule μ D').right b (push μ D D' f ((objRepresentation μ D q).val x)) := by
  change leftOp μ D' (reducedPush μ D D' f q) (right μ D' b (push μ D D' f x)) =
    right μ D' b (push μ D D' f (leftOp μ D q x))
  rw [leftOp_right]
  exact congrArg (right μ D' b) (leftOp_push μ D D' f q x)

theorem objRepresentation_mem (q : (reducedTrivialObj μ G D).alg.carrier)
    (y : (coeffModule μ D').V) :
    (objRepresentation μ D' ((reducedTrivialHom μ D D' f).toHom q)).val y ∈
      imageSpan D D' (coeffModule μ D) (coeffModule μ D') (push μ D D' f) := by
  have h : pushSpan μ D D' f ≤
      imageSpan D D' (coeffModule μ D) (coeffModule μ D') (push μ D D' f) := by
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨S, b, rfl⟩
    exact ⟨(S, b), rfl⟩
  exact h (leftOp_reducedPush_mem μ D D' f q y)

variable {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  (θ : CentralAction D Y) (θ' : CentralAction D' Y)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem centralRepresentation_push
    (hθ : ∀ (h : C₀(Y,ℂ)) (d : D.alg.carrier),
      f.toHom ((θ.hom h).fst d) = (θ'.hom h).fst (f.toHom d))
    (a : C₀(Y,ℂ)) (x : (coeffModule μ D).V) (b : D'.alg.carrier) :
    (centralRepresentation μ D' θ' a).val ((coeffModule μ D').right b (push μ D D' f x)) =
      (coeffModule μ D').right b (push μ D D' f ((centralRepresentation μ D θ a).val x)) := by
  change multiplyOp μ D' (θ'.hom a) (right μ D' b (push μ D D' f x)) =
    right μ D' b (push μ D D' f (multiplyOp μ D (θ.hom a) x))
  rw [multiplyOp_right]
  exact congrArg (right μ D' b) (multiplyOp_push μ D D' f (θ.hom a) (θ'.hom a) (hθ a) x)

end Bost.Criterion.Gamma.Regular
