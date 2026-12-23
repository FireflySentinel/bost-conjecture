module

public import Bost.Criterion.Haar.CompactGreenJulgFixedModule
public import Bost.Criterion.Haar.CompactGreenJulgCorrespondence
public import Bost.Analytic.GradedMultiplierCycle

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic Statement LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local instance greenRegularFixedRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local instance greenRegularFixedBaseCStar : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic B⟩

local notation "R" => UniversalReducedHaarCrossedProduct β μ
local instance greenRegularFixedCStar : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra β μ
local instance greenRegularFixedMul : Mul ↥R :=
  @NonUnitalNonAssocRing.toMul _ (@NonUnitalRing.toNonUnitalNonAssocRing _
    (@NonUnitalNormedRing.toNonUnitalRing _ (@NonUnitalCStarAlgebra.toNonUnitalNormedRing _ (greenRegularFixedCStar (β := β) μ))))
local instance greenRegularFixedOrder : PartialOrder ↥R := CStarAlgebra.spectralOrder _
local instance greenRegularFixedStarOrder : StarOrderedRing ↥R := CStarAlgebra.spectralOrderedRing _
local notation "E" => greenRegularEquivariant β μ
local notation "J" => greenContinuousEmbed (𝕜 := ℂ) (B := B) μ
local notation "Q" => greenFixedModule μ E
local notation "N" => (HilbertModule.nonUnitalStandard (B := ↥R))

def greenRegularFixedGenerator (b : C(G,B)) : (Q).V := greenFixedVector μ E (J b)

theorem greenRegularFixedGenerator_dense : DenseRange (greenRegularFixedGenerator (β := β) μ) :=
  (greenFixedVector_dense μ E).comp (greenContinuousEmbed_dense (𝕜 := ℂ) (B := B) μ)
    (greenFixedVector_continuous μ E)

theorem greenRegularFixedGenerator_pairing (b d : C(G,B)) :
    (N).inner (greenFixedCrossedCoefficient (β := β) μ b) (greenFixedCrossedCoefficient (β := β) μ d) =
      (Q).inner (greenRegularFixedGenerator (β := β) μ b) (greenRegularFixedGenerator (β := β) μ d) := by
  have h := greenFixedVector_inner μ E (J b) (J d)
  have hPair := greenRegular_fixedPairingClass β μ b d
  rw [hPair,map_mul,map_star] at h
  exact h.symm

def greenRegularFixedEquiv : (Q).V ≃ₗᵢ[ℂ] (N).V :=
  HilbertModule.equivalenceOfSpanningFamily Q N (greenRegularFixedGenerator (β := β) μ)
    (greenFixedCrossedCoefficient (β := β) μ)
    ((greenRegularFixedGenerator_dense (β := β) μ).mono Submodule.subset_span)
    ((greenFixedCrossedCoefficient_dense (β := β) μ).mono Submodule.subset_span)
    (greenRegularFixedGenerator_pairing (β := β) μ)

theorem greenRegularFixedEquiv_apply (b : C(G,B)) :
    greenRegularFixedEquiv (β := β) μ (greenRegularFixedGenerator (β := β) μ b) =
      greenFixedCrossedCoefficient (β := β) μ b :=
  HilbertModule.equivalenceOfSpanningFamily_apply _ _ _ _ _ _ _ b

theorem greenRegularFixedEquiv_inner (x y : (Q).V) :
    (N).inner (greenRegularFixedEquiv (β := β) μ x) (greenRegularFixedEquiv (β := β) μ y) = (Q).inner x y :=
  HilbertModule.equivalenceOfSpanningFamily_inner _ _ _ _ _ _ _ x y

theorem greenRegularFixedEquiv_right (x : (Q).V) (b : ↥R) :
    greenRegularFixedEquiv (β := β) μ ((Q).right b x) =
      (N).right b (greenRegularFixedEquiv (β := β) μ x) :=
  HilbertModule.equivalenceOfSpanningFamily_right _ _ _ _ _ _ _ x b

local notation "ρ" => faithfulCoefficientRepresentation B
local notation "ρn" => NonUnitalStarAlgHom.toNonUnitalAlgHom ρ
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "hstar" => map_star ρ
local notation "hiso" => NonUnitalStarAlgHom.norm_map ρ (faithfulCoefficientRepresentation_injective B)
local notation "O" => greenReducedOperatorCLM β μ ρn hρ hstar hiso
local notation "F" => greenFixedVector μ E
local notation "e" => greenRegularFixedEquiv (β := β) μ

theorem greenRegularFixedEquiv_left (a : ↥R) (x : (E).hilbert.V) :
    e (F ((O a).val x)) = a * e (F x) := by
  let e₀ : (Q).V ≃ₗᵢ[ℂ] ↥R := e
  let f₀ : (E).hilbert.V → (Q).V := F
  let op : ↥R →L[ℂ] (E).hilbert.adjointable := O
  let U := fun p : ↥R × (E).hilbert.V => e₀ (f₀ ((op p.1).val p.2))
  let V := fun p : ↥R × (E).hilbert.V => p.1 * e₀ (f₀ p.2)
  have hU : Continuous U := e₀.continuous.comp ((greenFixedVector_continuous μ E).comp
    ((continuous_subtype_val.comp (op.continuous.comp continuous_fst)).clm_apply continuous_snd))
  have hMul : Continuous (fun p : ↥R × ↥R => p.1*p.2) :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hV : Continuous V := hMul.comp (continuous_fst.prodMk
    (e₀.continuous.comp ((greenFixedVector_continuous μ E).comp continuous_snd)))
  let aF : C(G,B) → ↥R := greenReducedCoefficient β μ ρn hρ hstar
  have hDenseA : DenseRange aF := greenReducedCoefficient_dense β μ ρn hρ hstar
  have hd := hDenseA.prodMap (greenContinuousEmbed_dense (𝕜 := ℂ) (B := B) μ)
  have hGen (p : C(G,B) × C(G,B)) : U (aF p.1,J p.2) = V (aF p.1,J p.2) := by
    rcases p with ⟨f,b⟩
    have hop : op (aF f) = greenCoeffOperator β μ f := greenReducedOperatorCLM_apply β μ ρn hρ hstar hiso f
    have hOb : (op (aF f)).val (J b) = J (greenKernelIntegral (𝕜 := ℂ) μ (greenInvariantKernel β f) b) :=
      (congrArg (fun T : (E).hilbert.adjointable => T.val (J b)) hop).trans
        (greenKernelOperator_embed μ (greenInvariantKernel β f) b)
    change e₀ (f₀ ((op (aF f)).val (J b))) = aF f * e₀ (f₀ (J b))
    refine (congrArg (fun z => e₀ (f₀ z)) hOb).trans ?_
    change e (greenRegularFixedGenerator (β := β) μ (greenKernelIntegral (𝕜 := ℂ) μ (greenInvariantKernel β f) b)) =
      aF f * e (greenRegularFixedGenerator (β := β) μ b)
    let k := greenKernelIntegral (𝕜 := ℂ) μ (greenInvariantKernel β f) b
    let C := fun f : C(G,B) => universalRegularHaarComparison β μ (compactHaarClass β μ f)
    have hCross : greenFixedCrossedCoefficient (β := β) μ k = aF f * greenFixedCrossedCoefficient (β := β) μ b :=
      (congrArg C (greenKernelIntegral_crossed β μ f b)).trans
        ((congrArg (universalRegularHaarComparison β μ) (compactHaarClass_mul β μ f (greenCrossedVector β b))).trans
          (map_mul (universalRegularHaarComparison β μ) (compactHaarClass β μ f) (compactHaarClass β μ (greenCrossedVector β b))))
    exact (greenRegularFixedEquiv_apply (β := β) μ k).trans (hCross.trans
      (congrArg (fun z : ↥R => aF f * z) (greenRegularFixedEquiv_apply (β := β) μ b).symm))
  exact isClosed_property hd (isClosed_eq hU hV) hGen (a,x)

end Bost.Criterion.Haar
