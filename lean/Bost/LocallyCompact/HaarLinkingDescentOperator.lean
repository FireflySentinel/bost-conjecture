module

public import Bost.LocallyCompact.HaarLinkingCorners
public import Bost.LocallyCompact.HaarRegularMultiplier

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "D" => E.linkingModule
local notation "K" => E.linkingModule.CompactEndomorphismAlgebra
local notation "Y" => E.linkingModule.NormContinuousEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction
local notation "λ₁" => E.linkingModule.normContinuousEndomorphismAction
local notation "ρ" => faithfulCoefficientRepresentation Y
local notation "ρₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "P" => haarRegularCovariant λ₁ μ (ρₙ) (hρ)
local notation "S" => E.reducedCompactLinkingAlgebra μ

def compactLinkingLeftLinear (T : Y) : K →ₗ[ℂ] K where
  toFun x := (D).mkCompactEndomorphism ((D).normContinuousEndomorphism T * (D).compactEndomorphism x)
    ((D).hilbert.adjointable_mul_mem_compact ((D).normContinuousEndomorphism T) ((D).compactEndomorphism_mem x))
  map_add' _ _ := (D).compactEndomorphism_injective (mul_add _ _ _)
  map_smul' r _ := (D).compactEndomorphism_injective (mul_smul_comm r _ _)

def compactLinkingLeftCLM (T : Y) : K →L[ℂ] K :=
  (E.compactLinkingLeftLinear T).mkContinuous ‖T‖ (fun x => norm_mul_le ((D).normContinuousEndomorphism T) ((D).compactEndomorphism x))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] in
theorem compactLinkingLeftCLM_inclusion (T : Y) (x : K) :
    (D).compactEndomorphismsInclusion (E.compactLinkingLeftCLM T x) = T * (D).compactEndomorphismsInclusion x :=
  (D).normContinuousEndomorphism_injective rfl

theorem regularLinkingLeftMultiplier_mem (T : Y) {x : HaarL2 (H := faithfulCoefficientHilbert Y) μ →L[ℂ]
    HaarL2 (H := faithfulCoefficientHilbert Y) μ} (hx : x ∈ S) : (P).representation T * x ∈ S :=
  regularLeftMultiplier_mem μ (D).compactEndomorphismsInclusion (D).compactEndomorphismsInclusion_equivariant (ρ) T
    (E.compactLinkingLeftCLM T) (E.compactLinkingLeftCLM_inclusion T) hx

omit [T2Space G] [LocallyCompactSpace G] [β.StronglyContinuous] [E.StronglyContinuous]
    [μ.InnerRegular] [SFinite μ] in
theorem regularLinkingLeft_eq (T : Y) (hT : E.linkingFirstMultiplier*T = T) :
    (P).representation E.linkingFirstMultiplier * (P).representation T = (P).representation T := by rw [← map_mul,hT]

omit [T2Space G] [LocallyCompactSpace G] [β.StronglyContinuous] [E.StronglyContinuous]
    [μ.InnerRegular] [SFinite μ] in
theorem regularLinkingStar_eq (T : Y) : (P).representation (star T) = star ((P).representation T) :=
  (haarRegularCovariant_star_representation λ₁ μ (ρₙ) (hρ) (map_star (ρ)) T).symm

def haarCompactLinkingLeftOperator (T : Y) (hT : E.linkingFirstMultiplier*T = T)
    (hTstar : E.linkingFirstMultiplier*star T = star T) :=
  leftMultiplierAdjointable ((P).representation E.linkingFirstMultiplier) ((P).representation E.linkingSecondMultiplier)
    (E.regularLinkingSecondProjection_star μ) (S) (E.isClosed_reducedCompactLinkingAlgebra μ) ((P).representation T)
    (E.regularLinkingLeft_eq μ T hT) (fun _ hx => E.regularLinkingLeftMultiplier_mem μ T hx)
    (by rw [← E.regularLinkingStar_eq μ T]; exact E.regularLinkingLeft_eq μ (star T) hTstar)
    (fun _ hx => by rw [← E.regularLinkingStar_eq μ T]; exact E.regularLinkingLeftMultiplier_mem μ (star T) hx)

local notation "Q" => (HilbertModule.nonUnitalStandard (B := B))

def firstLinkingOperator (T : E.hilbert.adjointable) : (D).hilbert.adjointable :=
  E.hilbert.firstCornerAdjointable Q T

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous]
    [E.StronglyContinuous] in
theorem firstLinkingOperator_left (T : E.hilbert.adjointable) :
    E.linkingFirstProjection * E.firstLinkingOperator T = E.firstLinkingOperator T := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext fun _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous]
    [E.StronglyContinuous] in
theorem firstLinkingOperator_right (T : E.hilbert.adjointable) :
    E.firstLinkingOperator T * E.linkingFirstProjection = E.firstLinkingOperator T := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext fun _ => rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem firstLinkingOperator_continuous (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) : E.firstLinkingOperator T ∈ (D).normContinuousEndomorphisms := by
  change Continuous fun g : G => (D).translate g (E.firstLinkingOperator T)
  have h : Continuous fun g : G => (E.firstLinkingOperator (E.translate g T)).val :=
    (E.hilbert.firstCornerOperatorCLM Q).continuous.comp (continuous_subtype_val.comp hT)
  have hc : Continuous fun g : G => ((D).translate g (E.firstLinkingOperator T)).val :=
    h.congr fun g => congrArg Subtype.val
      (HilbertModule.translate_firstCornerAdjointable E (HilbertModule.standardEquivariant (β := β)) g T).symm
  exact hc.subtype_mk _

def firstLinkingMultiplier (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) : Y :=
  (D).mkNormContinuousEndomorphism (E.firstLinkingOperator T) (E.firstLinkingOperator_continuous T hT)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem firstLinkingMultiplier_left (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) :
    E.linkingFirstMultiplier * E.firstLinkingMultiplier T hT = E.firstLinkingMultiplier T hT :=
  (D).normContinuousEndomorphism_injective (E.firstLinkingOperator_left T)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem firstLinkingMultiplier_right (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) :
    E.firstLinkingMultiplier T hT * E.linkingFirstMultiplier = E.firstLinkingMultiplier T hT :=
  (D).normContinuousEndomorphism_injective (E.firstLinkingOperator_right T)

def haarDescendAdjointable (T : E.hilbert.adjointable) (hT : Continuous fun g : G => E.translate g T) :=
  E.haarCompactLinkingLeftOperator μ (E.firstLinkingMultiplier T hT)
    (E.firstLinkingMultiplier_left T hT) (by
      simpa only [star_mul,E.linkingFirstMultiplier_star.star_eq] using
        congrArg star (E.firstLinkingMultiplier_right T hT))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous]
    [E.StronglyContinuous] in
private theorem firstLinkingOperator_creation (T : E.hilbert.adjointable) (x : E.hilbert.V) :
    E.firstLinkingOperator T * (show (D).hilbert.adjointable from E.hilbert.linkingCreation x) =
      E.hilbert.linkingCreation (T.val x) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  let R := E.hilbert.directSumCoordinates Q
  apply R.injective
  change (T.val (E.hilbert.right (R z).2 x), (0 : B)) = (E.hilbert.right (R z).2 (T.val x),0)
  exact Prod.ext ((E.hilbert.isAdjoint_star T).rightLinear x (R z).2) rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous] in
theorem compactLinkingLeftCLM_creation (T : E.hilbert.adjointable)
    (hT : Continuous fun g : G => E.translate g T) (x : E.hilbert.V) :
    E.compactLinkingLeftCLM (E.firstLinkingMultiplier T hT) (E.linkingCreationCompact x) =
      E.linkingCreationCompact (T.val x) :=
  (D).compactEndomorphism_injective (E.firstLinkingOperator_creation T x)

local notation "ι" => E.linkingModule.compactEndomorphismsInclusion
local notation "ρ₀" => NonUnitalStarAlgHom.comp (ρ) (ι)
local notation "ρ₀ₙ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ₀)
local notation "hρ₀" => NonUnitalStarAlgHom.norm_apply_le (ρ₀)
local notation "R" => haarRegularCovariant λ₀ μ (ρ₀ₙ) (hρ₀)

private theorem multipliedLinkingCoefficients (T : E.hilbert.adjointable) (hT : Continuous fun g : G => E.translate g T)
    (x : Lp E.hilbert.V 1 μ) :
    leftMultiplierL1 μ (E.compactLinkingLeftCLM (E.firstLinkingMultiplier T hT)) (E.haarLinkingCoefficients μ x) =
      E.haarLinkingCoefficients μ (T.val.compLpL 1 μ x) := by
  apply HaarCrossedProduct.ext
  let S₀ := E.compactLinkingLeftCLM (E.firstLinkingMultiplier T hT)
  let f := E.haarLinkingCoefficients μ x
  let y := T.val.compLpL 1 μ x
  have h₁ := (HaarCrossedProduct.coe_ofIntegrable (α := λ₀) (fun g => S₀ (f g)) (S₀.integrable_comp f.integrable)).trans
    ((E.haarLinkingCoefficients_ae μ x).fun_comp S₀)
  have h₂ := (E.haarLinkingCoefficients_ae μ y).trans
    ((T.val.coeFn_compLpL x).fun_comp E.linkingCreationCompact)
  have h₃ : (fun g => S₀ (E.linkingCreationCompact (x g))) =ᵐ[μ]
      (fun g => E.linkingCreationCompact (T.val (x g))) :=
    ae_of_all _ fun g => E.compactLinkingLeftCLM_creation T hT (x g)
  exact h₁.trans (h₃.trans h₂.symm)

theorem haarDescendAdjointable_integratedValue (T : E.hilbert.adjointable) (hT : Continuous fun g : G => E.translate g T)
    (x : Lp E.hilbert.V 1 μ) :
    (P).representation (E.firstLinkingMultiplier T hT) * (E.haarCompactLinkingRectangularVector μ x).val =
      (E.haarCompactLinkingRectangularVector μ (T.val.compLpL 1 μ x)).val := by
  let b := E.firstLinkingMultiplier T hT
  let S₀ := E.compactLinkingLeftCLM b
  rw [E.haarCompactLinkingRectangularVector_val μ x, E.haarCompactLinkingRectangularVector_val μ (T.val.compLpL 1 μ x)]
  rw [← regularLeftMultiplier_integrated μ (ι) (D).compactEndomorphismsInclusion_equivariant (ρ) b S₀
    (E.compactLinkingLeftCLM_inclusion b), E.multipliedLinkingCoefficients μ T hT]

end Bost.Analytic.EquivariantHilbertModule
