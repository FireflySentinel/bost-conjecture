module

public import Bost.KK.Graded.ConnectionSelection
public import Bost.KK.Graded.ConnectionWeights
public import Bost.KK.Graded.WeightInputs
public import Bost.KK.Graded.AutomorphismEvenPartition
public import Bost.KK.Graded.AutomorphismProductContinuity
public import Bost.KK.Existence.Separable

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.KK.Uniqueness Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  [β.PreservesStar] [γ.PreservesStar]
  (d : GradedKasparovCycle (CoefficientGrading.trivial α) κB)
  (c : GradedKasparovCycle κB κC)

local notation "M" => d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "D" => HilbertModule.adjointable (M)
local notation "L" => HilbertModule.adjointable (H)
local notation "amp" => c.correspondence.tensorAmpHom (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "gradingConjugation" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "σ" => d.moduleGrading.gradeConjHom
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)

local instance productSourceReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ ℂ _
local instance productTargetReal : NormedAlgebra ℝ L := NormedAlgebra.restrictScalars ℝ ℂ _
local instance productSourceTower : IsScalarTower ℝ ℂ D := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productTargetTower : IsScalarTower ℝ ℂ L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productQuotientReal : NormedAlgebra ℝ (J).Quotient := familyCalkinRealAlgebra (E)
local instance productQuotientTower : IsScalarTower ℝ ℂ (J).Quotient :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance productTargetOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance productTargetStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _

def productAmpReal : D →⋆ₐ[ℝ] L := (amp).restrictScalars ℝ

def productSourceGradeReal : D →⋆ₐ[ℝ] D := (σ).restrictScalars ℝ

local notation "φ" => productAmpReal d c
local notation "Γ" => productSourceGradeReal d

def productFamilyAction : FamilyActionData (E) (φ) (Γ) where
  sigma g := (d.E.conjugationStarAlgHom g).restrictScalars ℝ
  inv g S := by
    change d.E.translate g (d.E.translate g⁻¹ S)=S
    rw [← d.E.adjointableTranslate_assoc,mul_inv_cancel,d.E.adjointableTranslate_one]
  grade g S := d.moduleGrading.gradeConj_translate g S
  equiv g S := c.correspondence.tensorAmp_translate d.correspondence g S

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fact (IsCStar ℂ B)] [β.PreservesStar] in
theorem productRep_continuous : Continuous (d.correspondence.repAdj) := by
  let R := d.correspondence.correspondenceAdjRep
  let f : A →ₗ[ℂ] D :=
    { toFun := R
      map_add' := R.map_add'
      map_smul' := R.map_smul' }
  exact (f.mkContinuous 1 (fun a => (d.representation_bound a).trans_eq (one_mul _).symm)).continuous

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productAmp_continuous : Continuous (amp) :=
  AddMonoidHomClass.continuous_of_bound (amp) 1
    (fun S => (c.correspondence.tensorAmp_norm_le (M) S).trans_eq (one_mul _).symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productAmp_orbit (S : D) (hS : Continuous fun g : G => d.E.translate g S) :
    amp S ∈ (E).normContinuousEndomorphisms :=
  ((productAmp_continuous d c).comp hS).congr
    (fun g => (c.correspondence.tensorAmp_translate d.correspondence g S).symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [PartialOrder C] [StarOrderedRing C] [β.PreservesStar] [γ.PreservesStar] in
theorem productRep_orbit (a : A) : (π) a ∈ (E).normContinuousEndomorphisms := by
  apply productAmp_orbit d c
  have h := (productRep_continuous d).comp (d.continuous_domain.continuous_orbit a)
  exact h.congr (fun g => (Subtype.ext (d.representation_equivariant g a)).symm)

def productAmplifiedCompacts : Set L :=
  {z | ∃ S : D, S.val ∈ (M).compactOperators ∧ amp S=z}

abbrev homFamilyProductPartition {Gr Ix Dm Rn : Type*} [CStarAlgebra Dm] [PartialOrder Dm]
    [CStarAlgebra Rn] (τ : Gr → Dm →⋆ₐ[ℂ] Dm) (p : Dm →⋆ₐ[ℂ] Rn) (Γ₀ : Dm →⋆ₐ[ℂ] Dm) (P₀ Q₀ : Dm)
    (π₀ : Ix → Dm) (K : Set Dm) :=
  AutomorphismProductPartition (fun g => (τ g : Dm → Dm)) p Γ₀ P₀ Q₀ π₀ K

abbrev gradedProductPartition (Q : L) :=
  homFamilyProductPartition (E).conjugationStarAlgHom
    (q) (gradingConjugation) (P) Q (π) (productAmplifiedCompacts d c)

end Bost.Analytic.GradedKasparovCycle
