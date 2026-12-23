module
public import Bost.Criterion.Haar.ReducedMatrixAssembly
public import Bost.Criterion.Haar.ReducedMatrixPlainRep
public import Bost.LocallyCompact.UniversalReducedComparisonK
public import Bost.KK.Induction
@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder
namespace Bost.Criterion.Haar
open KK Statement Analytic LocallyCompact Universal
universe u v
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G) (μ : Measure G)
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {ι : Type*} (b : HilbertBasis ι ℂ V.H) (p : ι)
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local notation "Coeff" => X.alg.carrier
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "α" => X.alg.action
local notation "β" => plainAction V X
local notation "F" => basisFamily V X b
local instance (priority := 2000) plainCoeffRealSpace : NormedSpace ℝ Coeff := NormedSpace.complexToReal
local instance plainCoeffOrder : PartialOrder Coeff := CStarAlgebra.spectralOrder _
local instance plainCoeffStarOrder : StarOrderedRing Coeff := CStarAlgebra.spectralOrderedRing _
local instance plainCompactOrder : PartialOrder K := CStarAlgebra.spectralOrder _
local instance plainCompactStarOrder : StarOrderedRing K := CStarAlgebra.spectralOrderedRing _
local notation "Bᵣ" => (UniversalReducedHaarCrossedProduct α μ)
local notation "Kᵣ" => (UniversalReducedHaarCrossedProduct β μ)
local instance plainReducedB : NonUnitalCStarAlgebra Bᵣ := universalReducedHaarCStarAlgebra α μ
local instance plainReducedK : NonUnitalCStarAlgebra Kᵣ := universalReducedHaarCStarAlgebra β μ
local notation "ρB" => reducedPlainCoeffRep V X b p
local notation "ρK" => reducedSupportedRep V X
local notation "T" => reducedPlainMatrixUnit V X b
local notation "hρB" => reducedPlainCoeffRep_injective V X b p
local notation "hρK" => reducedSupportedRep_injective V X
local notation "hI" => reducedPlainInclude_rep V X b p
local notation "hE" => reducedPlainExtract_rep V X b p

def reducedPlainFamilyData : ReducedCrossedFamilyData α β μ F (basisFamily_equivariant V X b) := by
  have result := reducedCrossedFamilyData (A := Coeff) (B := ↥K) (H := ↥(reducedSupport V X)) α β μ F (basisFamily_equivariant V X b) (ρB) (ρK)
    (hρB) (hρK)
    (fun i => (T) i p) ((T) p) ((T) p) (fun j => (T) j p)
    (hI) (hE) (basisFamily_spans V X b)
  exact result

abbrev reducedPlainFamily : MatrixFamily ℂ Bᵣ Kᵣ ι :=
  (reducedPlainFamilyData V X μ b p).family

abbrev reducedPlainFamily_include :=
  (reducedPlainFamilyData V X μ b p).include_comparison

abbrev reducedPlainFamily_spans :=
  (reducedPlainFamilyData V X μ b p).spans

variable [BottData ℂ] [NeZero (BottData.d ℂ)]
abbrev reducedPlainCorner_bijective :=
  (reducedPlainFamily V X μ b p).atCorner_bijective p (reducedPlainFamily_spans V X μ b p)

end Bost.Criterion.Haar
