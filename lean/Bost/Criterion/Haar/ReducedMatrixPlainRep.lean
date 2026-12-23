module
public import Bost.Criterion.Haar.ReducedMatrixMultipliers
public import Bost.Criterion.Haar.ReducedUntwistSupportRep
@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder
namespace Bost.Criterion.Haar
open KK Statement Analytic LocallyCompact Universal
universe u v
variable {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)
  {ι : Type*} (b : HilbertBasis ι ℂ V.H) (p : ι)
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := ℂ) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "D" => HilbertModule.adjointable M
local notation "α" => X.alg.action
local notation "β" => plainAction V X
local notation "F" => basisFamily V X b
local notation "ρD" => faithfulCoefficientRepresentation D
local instance (priority := 2000) plainRepCompactRing : NonUnitalNormedRing K := (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (compactCStarOfModule X E))
local instance (priority := 2000) plainRepCompactSpace : NormedSpace ℂ K :=
  @NonUnitalCStarAlgebra.toNormedSpace _ (compactCStarOfModule X E)
local instance (priority := 2000) plainRepCompactSemiring : NonUnitalNonAssocSemiring K :=
  @NonUnitalSemiring.toNonUnitalNonAssocSemiring _
    (@NonUnitalRing.toNonUnitalSemiring _ (@NonUnitalNormedRing.toNonUnitalRing _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (compactCStarOfModule X E))))

local instance (priority := 2000) plainRepCompactStar : Star K :=
  (@NonUnitalCStarAlgebra.toStarRing _ (compactCStarOfModule X E)).toStarMul.toInvolutiveStar.toStar
local instance (priority := 2000) plainRepCompactScalar : DistribMulAction ℂ K :=
  (@NonUnitalCStarAlgebra.toNormedSpace _ (compactCStarOfModule X E)).toModule.toDistribMulAction
local instance (priority := 2000) plainRepCoeffStar : Star B :=
  X.alg.starRing.toStarMul.toInvolutiveStar.toStar
local instance (priority := 2000) plainRepCoeffScalar : DistribMulAction ℂ B :=
  X.alg.normedSpace.toModule.toDistribMulAction

def reducedPlainSupportRep : ↥D →⋆ₙₐ[ℂ] (↥(reducedSupport V X) →L[ℂ] ↥(reducedSupport V X)) :=
  supportedRepresentation (reducedCompactIncl V X) (ρD) (reducedCompactLeftIdeal V X)
local notation "r" => reducedPlainSupportRep V X
local notation "H" => (reducedSupport V X)
local notation "ρK" => reducedSupportedRep V X
def reducedPlainCoeffRep : B →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (ρK).comp (basisCornerStar V X b p)
def reducedPlainMatrixUnit (i j : ι) : H →L[ℂ] H := (r) (basisMultiplier V X b i j)
local notation "ρB" => reducedPlainCoeffRep V X b p
local notation "T" => reducedPlainMatrixUnit V X b

theorem reducedPlainCoeffRep_injective : Function.Injective (ρB) :=
  fun _ _ h => basisCornerStar_injective V X b p
    (reducedSupportedRep_injective V X (show (ρK) (basisCornerStar V X b p _) = (ρK) (basisCornerStar V X b p _) from h))

theorem reducedPlainInclude_rep (i j : ι) (g : G) (a : B) :
    (ρK) (β g ((F).includeEntry i j a)) = (T) i p * (ρB) (α g a) * (T) p j := by
  have h := basisMultiplier_include V X b p i j (α g a)
  have he := congrArg (ρK) (basisFamily_equivariant V X b i j g a).symm
  exact he.trans ((congrArg (r) h).trans ((map_mul (r) _ _).trans
    (congrArg (fun z => z * (T) p j) (map_mul (r) _ _))))

theorem reducedPlainExtract_rep (i j : ι) (g : G) (a : K) :
    (ρB) (α g ((F).extract i j a)) = (T) p i * (ρK) (β g a) * (T) j p := by
  have h := basisMultiplier_extract V X b p i j (β g a)
  have he := congrArg (ρB) (basisExtract_equivariant V X b i j g a).symm
  exact he.trans ((congrArg (r) h).trans ((map_mul (r) _ _).trans
    (congrArg (fun z => z * (T) j p) (map_mul (r) _ _))))


end Bost.Criterion.Haar
