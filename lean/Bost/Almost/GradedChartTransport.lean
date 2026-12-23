module

public import Bost.Almost.Clifford
public import Bost.LieQuotient.SymmetricChart

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bost.LocallyCompact Bost.Lafforgue Bost.Lafforgue.Dirac
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.LocallyCompact

def sectionTransportAlong {G Q X B : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
    [TopologicalSpace X] [MulAction Q X] [MulAction G X] [NonUnitalCStarAlgebra B]
    (T : SectionTransport Q X B) (φ : G →* Q) (hφ : Continuous φ) (hact : ∀ (g : G) (x : X), g • x = φ g • x) :
    SectionTransport G X B where
  transport g x := T.transport (φ g) x
  transport_one x b := by rw [map_one]; exact T.transport_one x b
  transport_mul g h x b := by
    rw [map_mul,hact,map_inv]
    exact T.transport_mul (φ g) (φ h) x b
  transport_norm g x b := T.transport_norm (φ g) x b
  continuous_transport := T.continuous_transport.comp
    (((hφ.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)

end Bost.LocallyCompact

namespace Bost.LieQuotient.SymmetricModel

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)

local notation "V" => M.rangeSymGroup.V
local notation "C" => M.chart
local notation "φ" => M.toChartGroup
local notation "hφ" => M.continuous_toChartGroup
local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local instance : CStarAlgebra CF := cliffordFibreCStar V
local instance : SecondCountableTopology CF :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : CF → (Lam V →L[ℂ] Lam V))).secondCountableTopology

local instance chartPullbackAction : MulAction H V := MulAction.compHom V (φ)
local instance chartPullbackContinuous : ContinuousSMul H V :=
  MulAction.continuousSMul_compHom (X := V) (f := φ) hφ

def chartCliffordTransport : SectionTransport H V CF :=
  sectionTransportAlong (C).cliffordSectionTransport (φ) (hφ) (fun _ _ => rfl)

def chartCliffordCoset : H ⧸ M.Ktilde ≃ₜ V :=
  M.chartCosetHomeomorph.trans M.chartHomeomorph.symm

omit [T2Space H] in
theorem chartCliffordCoset_equivariant (g : H) (x : H ⧸ M.Ktilde) :
    M.chartCliffordCoset (g • x) = g • M.chartCliffordCoset x := by
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective x
  change M.chartHomeomorph.symm (M.chartCosetHomeomorph (QuotientGroup.mk (g*h))) =
    (φ) g • M.chartHomeomorph.symm (M.chartCosetHomeomorph (QuotientGroup.mk h))
  rw [M.chartCosetHomeomorph_mk,M.chartCosetHomeomorph_mk,M.chartHomeomorph_symm_mk,
    M.chartHomeomorph_symm_mk,map_mul,mul_smul]

local notation "T" => M.chartCliffordTransport
local notation "θ" => cliffordGrade V

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] in
theorem chartCliffordTransport_comm (g : H) (x : V) (b : CF) :
    (θ).toNonUnitalStarAlgHom ((T).transport g x b) =
      (T).transport g x ((θ).toNonUnitalStarAlgHom b) := (C).cliffordTransport_grade ((φ) g) x b

end Bost.LieQuotient.SymmetricModel
