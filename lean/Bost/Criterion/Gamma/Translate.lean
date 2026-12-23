module

public import Bost.Criterion.Gamma.Commute
public import Bost.Criterion.Gamma.Equivariant

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "H" => faithfulCoefficientHilbert D.alg.carrier
local notation "ρ" => faithfulCoefficientRepresentation D.alg.carrier
local notation "L2" => Lp D.alg.carrier 2 μ

local instance translateCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translate_diagonal (k : G) (a : B) (ζ : L2) :
    translateValue μ D k (diagonal μ D a ζ) = diagonal μ D a (translateValue μ D k ζ) := by
  rw [diagonal_apply, diagonal_apply]
  apply Lp.ext
  filter_upwards [translateValue_ae μ D k (diagonalValue μ D a ζ),
    diagonalValue_ae μ D a (translateValue μ D k ζ), translateValue_ae μ D k ζ,
    (quasiMeasurePreserving_right μ k).ae (diagonalValue_ae μ D a ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_smul_comm]
  congr 1
  refine (map_mul (D.alg.action.toMonoidHom k) _ _).trans ?_
  change D.alg.action k (D.alg.action (t*k)⁻¹ a) * D.alg.action k (ζ (t*k)) = _
  rw [← D.alg.action.mul_apply, mul_inv_rev, mul_inv_cancel_left]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translate_shift (k g : G) (ζ : L2) :
    translateValue μ D k (shift μ D g ζ) = shift μ D g (translateValue μ D k ζ) := by
  apply Lp.ext
  filter_upwards [translateValue_ae μ D k (shift μ D g ζ),
    shift_ae μ D g (translateValue μ D k ζ),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (translateValue_ae μ D k ζ),
    (quasiMeasurePreserving_right μ k).ae (shift_ae μ D g ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_assoc]

theorem act_leftOp (k : G) (x : reducedCarrier μ D) (S : Space μ D) :
    actCLM μ D k (leftOp μ D x S) = leftOp μ D x (actCLM μ D k S) :=
  commute_leftOp μ D (actCLM μ D k) (translateValue μ D k) (fun ζ => actCLM_columnIn μ D k ζ) (fun a ζ => translate_diagonal μ D k a ζ)
    (fun g ζ => translate_shift μ D k g ζ) x S

end Bost.Criterion.Gamma.Regular
