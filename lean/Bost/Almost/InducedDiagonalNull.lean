module

public import Bost.Almost.InducedCoefficients
public import Bost.KK.InductionNull
public import Bost.KK.Zero
public import Bost.KK.Pullback
public import Bost.KK.SuspensionAlgebra

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty
open Bost.Analytic Bost.Statement Bost.KK Bost.LocallyCompact

namespace Bost.Lafforgue.Dirac


variable {H : Type} [Group H] [TopologicalSpace H]
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
    (α : IsometricAction ℂ H N) [α.PreservesStar] [α.StronglyContinuous]

def actionObject : Obj.{0} ℂ H where
  alg := GAlgebra.ofCStar N α
  admissible := GAlgebra.ofCStar_admissible N α
  continuous := ‹α.StronglyContinuous›

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]

abbrev selfIdentityCycle : (actionObject α).Cycle (actionObject α) :=
  selfCycle (EquivHom.id (actionObject α))

theorem selfIdentityCycle_class : cls (selfIdentityCycle α) = 𝟙 (actionObject α) :=
  (ofHom_eq_cls_selfCycle (EquivHom.id (actionObject α))).symm.trans (ofHom_id _)

variable (K : Subgroup H) [hK : IsClosed (K : Set H)]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]

local notation "βK" => α.pullbackGroup K.subtype
local instance : (βK).PreservesStar := ⟨fun k a => IsometricAction.PreservesStar.map_star (α := α) (k:H) a⟩
local instance : (βK).StronglyContinuous := IsometricAction.StronglyContinuous.pullbackGroup inferInstance K.subtype continuous_subtype_val
local instance : LocallyCompactSpace K := hK.locallyCompactSpace

local notation "I" => actionObject (inducedAction K βK)
local notation "X" => actionObject (diagonalC0Action (X := H ⧸ K) α)

instance c0Coefficient_separable : SeparableSpace C₀(H ⧸ K,N) := by
  let : SecondCountableTopology N := UniformSpace.secondCountable_of_separable N
  infer_instance

def globalInducedKKHom : EquivHom X I := ⟨globalInducedHom K α,globalInducedHom_equivariant K α⟩

def globalUninducedKKHom : EquivHom I X where
  toHom := (globalInducedEquiv K α).symm.toNonUnitalStarAlgHom
  equivariant g a := by
    apply (globalInducedEquiv K α).injective
    change (globalInducedEquiv K α) ((globalInducedEquiv K α).symm (inducedAction K βK g a)) =
      globalInducedHom K α (diagonalC0Action α g ((globalInducedEquiv K α).symm a))
    rw [StarAlgEquiv.apply_symm_apply,globalInducedHom_equivariant]
    congr 1
    exact ((globalInducedEquiv K α).apply_symm_apply a).symm

def globalInducedKKIso : X ≅ I where
  hom := ofHom (globalInducedKKHom α K)
  inv := ofHom (globalUninducedKKHom α K)
  hom_inv_id := by
    rw [← ofHom_comp,← ofHom_id]
    congr 1
    exact EquivHom.ext fun a => (globalInducedEquiv K α).symm_apply_apply a
  inv_hom_id := by
    rw [← ofHom_comp,← ofHom_id]
    congr 1
    exact EquivHom.ext fun a => (globalInducedEquiv K α).apply_symm_apply a

include μ in
theorem diagonalObject_isZero (h : IsZero ((actionObject α).res K)) : IsZero X :=
  (Obj.ind_isZero K μ (actionObject βK) h).of_iso (globalInducedKKIso α K)

end Bost.Lafforgue.Dirac
