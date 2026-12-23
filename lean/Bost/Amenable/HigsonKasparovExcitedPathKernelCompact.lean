module

public import Bost.Amenable.HigsonKasparovExcitedPathRange

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v w x

local instance excitedKernelCompactOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedKernelCompactDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedKernelCompactCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local instance excitedKernelCompactBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

theorem compact_linearPathSection_kernel {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] (h : CompactWeight H)
    (U : H ≃ₗᵢ[ℝ] H) (f : C₀(ℝ, ℂ)) (p : I × DiracBase.{u}) :
    IsCompactOperator (((1 - (p.2.down.1 : ℝ) : ℝ) : ℂ) •
      ((secondQuantizationEquiv U).conjStarAlgEquiv
          (excitedSymbol h p.1 p.2.down.1 f p.2.down.2) -
        excitedSymbol h p.1 p.2.down.1 f p.2.down.2)) := by
  have hcp := compact_excitedSymbol h p.1 p.2.down.1 f p.2.down.2
  have hconj : IsCompactOperator ((secondQuantizationEquiv U).conjStarAlgEquiv
      (excitedSymbol h p.1 p.2.down.1 f p.2.down.2)) :=
    (hcp.comp_clm (secondQuantizationEquiv U).symm.toLinearIsometry.toContinuousLinearMap).clm_comp
      (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap
  exact (hconj.sub hcp).smul (((1 - (p.2.down.1 : ℝ) : ℝ) : ℂ))

end Bost.Amenable.HigsonKasparov
