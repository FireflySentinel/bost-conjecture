module

public import Bost.Analytic.DenseUnitizedProjectionK
public import Bost.LocallyCompact.CompactInducedHaarSandwich
public import Bost.LocallyCompact.UniversalReducedCrossedProduct
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

noncomputable section
open WithLp Set Bost.Analytic Bost.Spec Bost.TopK
open MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator
open scoped CStarAlgebra ComplexOrder ZeroAtInfty

namespace Bost.LocallyCompact

variable {𝕜 : Type} [RCLike 𝕜]

private theorem reference_idealZero {E : Type*} [NonUnitalNormedRing E] [NormedSpace 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (i j : ι ⊕ ι) : (ofLp ((reference (BanachUnitization 𝕜 E) ι).val i j)).snd = 0 := by
  rcases i with i | i <;> rcases j with j | j <;> simp [reference, base, Matrix.one_apply]
  all_goals split <;> rfl

private theorem scalarSection_reference {E Q : Type*} [NonUnitalNormedRing E] [NonUnitalNormedRing Q]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 Q] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q] {ι : Type} [Fintype ι] [DecidableEq ι] :
    matrixAlgebraMap (scalarSection 𝕜 (I := E)).toAlgHom
      (matrixAlgebraMap (scalarQuotient 𝕜 (I := Q)).toAlgHom (reference (BanachUnitization 𝕜 Q) ι).val) =
      (reference (BanachUnitization 𝕜 E) ι).val := by
  have hQ : matrixAlgebraMap (scalarQuotient 𝕜 (I := Q)).toAlgHom
      (reference (BanachUnitization 𝕜 Q) ι).val = (reference 𝕜 ι).val :=
    congrArg Subtype.val (onProj_ref (scalarQuotient 𝕜 (I := Q)))
  have hE : matrixAlgebraMap (scalarSection 𝕜 (I := E)).toAlgHom
      (reference 𝕜 ι).val = (reference (BanachUnitization 𝕜 E) ι).val :=
    congrArg Subtype.val (onProj_ref (scalarSection 𝕜 (I := E)))
  rw [hQ, hE]

section AbstractLifts

variable {E R : Type*} [NonUnitalNormedRing E] [NonUnitalNormedRing R]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [CompleteSpace E]
    (F : E →ₙₐ[𝕜] R) (hF : Continuous F)

theorem hasRelativeProjectionLifts_of_denseSandwich (hd : DenseRange F)
    (S₀ : Set E) (hS₀ : Dense S₀)
    (hpair : ∀ d ∈ S₀, ∀ e ∈ S₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * e)‖ ≤ C * ‖F a‖) :
    HasRelativeProjectionLifts (unitizedComparisonContinuous F hF) := by
  intro ι Z _ _ _ _ _ p hp hi S hS href ε hε
  classical
  let V₀ := BanachUnitization 𝕜 E
  let W₀ := BanachUnitization 𝕜 R
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let q (_ : Z) := (reference V₀ ι).val
    refine ⟨q,continuous_const,fun _ => (reference V₀ ι).property,fun _ _ => rfl,fun z => ?_⟩
    have he : matrixAlgebraMap (unitizedComparison F) (q z) - p z = 0 := by
      apply Matrix.ext
      intro i j
      exact i.elim (fun i => (h.false i).elim) (fun i => (h.false i).elim)
    change ‖matrixAlgebraMap (unitizedComparison F) (q z) - p z‖ < ε
    rw [he,norm_zero]
    exact hε
  | inr h =>
    let : Nonempty ι := h
    have hzero (z : Z) (hz : z ∈ S) (i j : ι ⊕ ι) : (ofLp (p z i j)).snd = 0 :=
      (congrArg (fun m : Matrix (ι ⊕ ι) (ι ⊕ ι) W₀ => (ofLp (m i j)).snd) (href z hz)).trans
        (reference_idealZero i j)
    obtain ⟨q,hq,hqi,_,hqb,hclose⟩ :=
      exists_unitizedIdempotentLift_of_sandwich (ι := ι ⊕ ι) F hF hd hS₀ hpair p hp hi hS hzero hε
    refine ⟨q,hq,hqi,fun z hz => (hqb z hz).trans ?_,hclose⟩
    rw [href z hz]
    exact scalarSection_reference (𝕜 := 𝕜) (E := E) (Q := R) (ι := ι)

variable [CompleteSpace R] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def unitizedSandwichComparison_of_denseSandwich (hd : DenseRange F)
    (S₀ : Set E) (hS₀ : Dense S₀)
    (hpair : ∀ d ∈ S₀, ∀ e ∈ S₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * e)‖ ≤ C * ‖F a‖) :
    UnitizedSandwichComparison F where
  continuous := hF
  denseRange := hd
  kernels := S₀
  denseKernels := hS₀
  sandwich := hpair
  relativeLifts := hasRelativeProjectionLifts_of_denseSandwich F hF hd S₀ hS₀ hpair

end AbstractLifts

set_option backward.isDefEq.respectTransparency false

variable {G A : Type*} [NonUnitalCStarAlgebra A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {K : Subgroup G} (β : IsometricAction ℂ K A) [β.PreservesStar]
    [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

local notation "D" => CompactInducedCoefficients β
local notation "α" => compactInducedCoefficientAction β

local instance compactInducedUniversalCStar : NonUnitalCStarAlgebra (CompactInducedCoefficients β) :=
  let : IsClosed (compactInducedCoefficientSubalgebra β : Set C₀(G, A)) :=
    isClosed_compactInducedCoefficientSubalgebra β
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (compactInducedCoefficientSubalgebra β)

local notation "ρ" => faithfulCoefficientRepresentation D
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le (ρ)
local notation "rρ" => NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)
local notation "B" => HaarCrossedProduct α μ
local notation "R" => UniversalReducedHaarCrossedProduct α μ
local notation "F" => NonUnitalStarAlgHom.toNonUnitalAlgHom (universalRegularHaarComparison α μ)

local instance compactInducedSourceRing : NonUnitalNormedRing B :=
  HaarCrossedProduct.instNonUnitalNormedRing («α» := α) (μ := μ)

local instance compactInducedSourceSpace : NormedSpace ℂ B :=
  HaarCrossedProduct.instNormedSpace («α» := α) (μ := μ)

local instance compactInducedSourceAction : DistribMulAction ℂ B :=
  (compactInducedSourceSpace (β := β) (μ := μ)).toModule.toDistribMulAction

local instance compactInducedTargetRing : NonUnitalNormedRing ↥R :=
  NonUnitalSubalgebra.nonUnitalNormedRing (R).toNonUnitalSubalgebra

local instance compactInducedTargetSpace : NormedSpace ℂ ↥R :=
  Submodule.normedSpace (R).toNonUnitalSubalgebra.toSubmodule

local instance compactInducedTargetAdd : AddCommMonoid ↥R :=
  (compactInducedTargetRing (β := β) (μ := μ)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance compactInducedTargetAction : DistribMulAction ℂ ↥R :=
  (compactInducedTargetSpace (β := β) (μ := μ)).toModule.toDistribMulAction

local instance compactInducedTargetSemiring : NonUnitalNonAssocSemiring ↥R :=
  (compactInducedTargetRing (β := β) (μ := μ)).toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring

local instance compactInducedTargetMul : Mul ↥R :=
  (compactInducedTargetSemiring (β := β) (μ := μ)).toMul

local instance compactInducedTargetScalar : SMul ℂ ↥R :=
  (compactInducedTargetAction (β := β) (μ := μ)).toSMul

local instance compactInducedTargetTower : IsScalarTower ℂ ↥R ↥R where
  smul_assoc c a b := Subtype.ext (smul_assoc c a.val b.val)

local instance compactInducedTargetComm : SMulCommClass ℂ ↥R ↥R where
  smul_comm c a b := Subtype.ext (smul_comm c a.val b.val)

def universalRegularCompactInducedComparisonData (hK : IsCompact (K : Set G)) :
    UnitizedSandwichComparison (E := B) («R» := ↥R) F := by
  have hi : ∀ a, ‖ρ a‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map (ρ) (faithfulCoefficientRepresentation_injective D)
  let S : Set B := compactEndpointHaarKernels β μ
  have hD : Dense S := dense_inducedHaarSupportedKernels β μ hK
  have hpair (d : B) (hd : d ∈ S) (e : B) (he : e ∈ S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * e)‖ ≤ C * ‖F a‖ :=
    exists_norm_inducedHaar_sandwich_le β μ rρ hρ (map_star (ρ)) hi hK hd he
  exact unitizedSandwichComparison_of_denseSandwich (E := B) («R» := ↥R)
    F (AddMonoidHomClass.continuous_of_bound F 1 fun a =>
      (norm_universalRegularHaarComparison_le α μ a).trans_eq (one_mul _).symm)
    (denseRange_universalRegularHaarComparison α μ) S hD hpair

end Bost.LocallyCompact
