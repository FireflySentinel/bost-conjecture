module

public import Bost.Criterion.Gamma.ProperCompact
public import Bost.Criterion.Gamma.Translate
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Criterion.Haar.Objects

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra
open TopologicalSpace

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)
  {Y : Type (max u v)} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (θ : CentralAction D Y)

local notation "B" => D.alg.carrier

local instance centralCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local instance centralCrossedSeparable : SeparableSpace (reducedCarrier μ D) :=
  separableSpace_reducedCarrier μ D

def centralRepresentation : C₀(Y,ℂ) →⋆ₙₐ[ℂ] (coeffModule μ D).adjointable :=
  (multiplyRepresentation μ D).comp θ.hom

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y]
    [ProperSMul G Y] in
theorem centralRepresentation_commute (f : C₀(Y,ℂ)) (x : reducedCarrier μ D) :
    centralRepresentation μ D θ f * representation μ D x =
      representation μ D x * centralRepresentation μ D θ f := by
  refine Subtype.ext (ContinuousLinearMap.ext fun S => ?_)
  change multiplyOp μ D (θ.hom f) (leftOp μ D x S) = leftOp μ D x (multiplyOp μ D (θ.hom f) S)
  refine commute_leftOp μ D (multiplyOp μ D (θ.hom f)) (multiply μ D (θ.hom f))
    (fun ζ => multiplyOp_columnIn μ D (θ.hom f) ζ) (fun a ζ => ?_) (fun g ζ => ?_) x S
  · rw [diagonal_apply, diagonal_apply]
    apply Lp.ext
    filter_upwards [multiply_ae μ D (θ.hom f) (diagonalValue μ D a ζ),
      diagonalValue_ae μ D a ζ, diagonalValue_ae μ D a (multiply μ D (θ.hom f) ζ),
      multiply_ae μ D (θ.hom f) ζ] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, multiplier_fst_mul]
    have h₅ (b c : B) : (θ.hom f).fst b * c = b * (θ.hom f).fst c := by
      rw [θ.central f b]
      exact (θ.hom f).central b c
    exact h₅ _ _
  · apply Lp.ext
    filter_upwards [multiply_ae μ D (θ.hom f) (shift μ D g ζ), shift_ae μ D g ζ,
      shift_ae μ D g (multiply μ D (θ.hom f) ζ),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
        (multiply_ae μ D (θ.hom f) ζ)] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]

end Bost.Criterion.Gamma.Regular
