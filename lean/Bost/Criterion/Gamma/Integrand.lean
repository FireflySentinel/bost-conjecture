module

public import Bost.Criterion.Gamma.Crossed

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

local instance integrandCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem norm_columnIn_le (ζ : L2) : ‖columnIn μ D ζ‖ ≤ ‖ζ‖ := by
  rw [← val_norm, val_columnIn]
  exact ContinuousLinearMap.opNorm_le_bound (column μ D ζ) (norm_nonneg ζ) (value_norm μ D ζ)

omit [μ.InnerRegular] [SFinite μ] in
theorem integrable_columnIn_integrand (f : Lp B 1 μ) (ζ : L2) :
    Integrable (fun g => columnIn μ D (diagonal μ D (f g) (shift μ D g ζ))) μ := by
  have h₁ : AEStronglyMeasurable (fun g => diagonal μ D (f g) (shift μ D g ζ)) μ :=
    (diagonal μ D).aestronglyMeasurable_comp₂ (Lp.aestronglyMeasurable f)
      (continuous_shift μ D ζ).aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun g => columnIn μ D (diagonal μ D (f g) (shift μ D g ζ))) μ :=
    (columnIn μ D).continuous.comp_aestronglyMeasurable h₁
  refine ((L1.integrable_coeFn f).norm.mul_const ‖ζ‖).mono' hm (Eventually.of_forall fun g => ?_)
  refine (norm_columnIn_le μ D _).trans ((diagonalValue_norm μ D (f g) _).trans_eq ?_)
  exact congrArg (‖f g‖ * ·) ((shift μ D g).norm_map ζ)

def evalAt (h : faithfulCoefficientHilbert D.alg.carrier) :
    Space μ D →L[ℂ] Lp (faithfulCoefficientHilbert D.alg.carrier) 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun S => val μ D S h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖h‖ (fun S => by
      rw [mul_comm]
      exact (val μ D S).le_opNorm h)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem evalAt_apply (h : faithfulCoefficientHilbert D.alg.carrier) (S : Space μ D) :
    evalAt μ D h S = val μ D S h := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_integral_apply {f : G → Space μ D} (hf : Integrable f μ)
    (h : faithfulCoefficientHilbert D.alg.carrier) :
    val μ D (∫ g, f g ∂μ) h = ∫ g, val μ D (f g) h ∂μ := by
  rw [← evalAt_apply, ← (evalAt μ D h).integral_comp_comm hf]
  rfl

end Bost.Criterion.Gamma.Regular
