module

public import Bost.Criterion.Gamma.Representation
public import Bost.Criterion.Gamma.StrongContinuity
public import Bost.Criterion.Gamma.CompactAll
public import Bost.KK.Descent.Factorization.CompactRepresentation
public import Bost.Analytic.HilbertModuleSeparable
public import Bost.KK.External.TensorObject
public import Bost.Criterion.Haar.Objects

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (Y : CocompactSubspace G S) (θ : CentralAction D Y)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] in
theorem separableSpace_space : SeparableSpace (Space μ D) := by
  have : SeparableSpace D.alg.carrier := D.admissible.2.2
  have : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact (denseRange_columnIn μ D).separableSpace (columnIn μ D).continuous

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] in
theorem countablyGenerated_coeffModule : (coeffModule μ D).CountablyGenerated := by
  let : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
  have : SeparableSpace (coeffModule μ D).V := separableSpace_space μ D
  exact (coeffModule μ D).countablyGenerated_of_separableSpace

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] in
theorem act_multiplyOp (g : G) (f f' : C₀(Y,ℂ)) (hf : ∀ y, f' y = f (g⁻¹ • y))
    (x : Space μ D) :
    actCLM μ D g (multiplyOp μ D (θ.hom f) x) = multiplyOp μ D (θ.hom f') (actCLM μ D g x) := by
  refine columnIn_ext μ D (f := fun y => actCLM μ D g (multiplyOp μ D (θ.hom f) y))
    (g := fun y => multiplyOp μ D (θ.hom f') (actCLM μ D g y))
    ((actCLM μ D g).continuous.comp (multiplyOp μ D (θ.hom f)).continuous)
    ((multiplyOp μ D (θ.hom f')).continuous.comp (actCLM μ D g).continuous) (fun ζ => ?_) x
  rw [multiplyOp_columnIn, actCLM_columnIn, actCLM_columnIn, multiplyOp_columnIn]
  refine congrArg (columnIn μ D) (Lp.ext ?_)
  filter_upwards [translateValue_ae μ D g (multiply μ D (θ.hom f) ζ),
    multiply_ae μ D (θ.hom f') (translateValue μ D g ζ), translateValue_ae μ D g ζ,
    (quasiMeasurePreserving_right μ g).ae (multiply_ae μ D (θ.hom f) ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]
  exact congrArg _ (θ.equivariant g f f' hf (ζ (t*g))).symm

omit [ProperSMul G S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] in
theorem act_central_mul (g : G) (f : C₀(Y,ℂ)) (x : (reducedTrivialObj μ G D).alg.carrier)
    (S : Space μ D) :
    act μ D g ((centralRepresentation μ D θ f * objRepresentation μ D x).val (act μ D g⁻¹ S)) =
      (centralRepresentation μ D θ (Analytic.translateZeroAtInfty g f) *
        objRepresentation μ D x).val S := by
  change actCLM μ D g (multiplyOp μ D (θ.hom f) (leftOp μ D x (actCLM μ D g⁻¹ S))) =
    multiplyOp μ D (θ.hom (Analytic.translateZeroAtInfty g f)) (leftOp μ D x S)
  refine (act_multiplyOp μ D Y θ g f (Analytic.translateZeroAtInfty g f) (fun _ => rfl)
    (leftOp μ D x (actCLM μ D g⁻¹ S))).trans
    (congrArg (multiplyOp μ D (θ.hom (Analytic.translateZeroAtInfty g f))) ?_)
  have h : actCLM μ D g (actCLM μ D g⁻¹ S) = S :=
    ((actCLM_mul μ D g g⁻¹ S).symm.trans (congrArg (fun k => actCLM μ D k S)
      (mul_inv_cancel g))).trans (actCLM_one μ D S)
  exact (act_leftOp μ D g x (actCLM μ D g⁻¹ S)).trans (congrArg (leftOp μ D x) h)

theorem reducedTrivialObj_action (g : G)
    (x : (reducedTrivialObj μ G D).alg.carrier) :
    (reducedTrivialObj μ G D).alg.action g x = x := rfl

omit [SecondCountableTopology S] in
theorem compact_central_mul (f : C₀(Y,ℂ))
    (x : (reducedTrivialObj μ G D).alg.carrier) :
    (centralRepresentation μ D θ f * objRepresentation μ D x).val ∈
      (coeffModule μ D).compactOperators :=
  compact_multiply_leftOp μ D θ f x

end Bost.Criterion.Gamma.Regular
