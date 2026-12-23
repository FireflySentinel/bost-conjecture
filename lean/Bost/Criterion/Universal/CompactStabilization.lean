module

public import Bost.Criterion.Universal.CompactStabilizationCompact
public import Bost.Criterion.Universal.CompactGeneration
public import Bost.Criterion.Universal.CompactStabilizationEquiv

@[expose] public noncomputable section
open scoped Classical InnerProductSpace TensorProduct Topology
open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.Criterion.Universal.CompactStabilization

open Analytic Statement KK KK.Factorization KK.Uniqueness RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V]
  (hE : E.hilbert.CountablyGenerated) (V : GHilbertSpace 𝕜 G)


local notation "N" => E.hilbert
local notation "K" => compact E
local notation "L" => compactObj E
local instance : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance : Fact (IsCStar 𝕜 K) := ⟨compact_isCStar E⟩
local notation "c" => compactCycle E hE
local notation "F" => stabilizationModule V L
local notation "M" => EquivariantHilbertModule.hilbert F
local notation "I" => KasparovCycle.tensorHilbert c M
local notation "T" => KasparovCycle.generalTensorCreation c M
local notation "D" => HilbertTensor.equivariant V E
local notation "P" => EquivariantHilbertModule.hilbert D
local notation "U" => moduleEquiv E hE V
local notation "mt" => tmul (𝕜 := 𝕜) K V.H
local notation "pt" => HilbertTensor.tmul E.hilbert V.H
local notation "aM" => amp E hE V
local notation "R" => HilbertModule.adjointableRankOne M

local notation "C" => compactAmp E hE V


def equivariantCompactAmp : EquivHom (stabilization V L) (compactObj D) where
  toHom := C
  equivariant g S := Subtype.ext (amp_equivariant E hE V g S.val)

def compactAmpInverse := inverseStarHom C
  ⟨(compactAmp_isometry E hE V).injective,compactAmp_surjective E hE V⟩

def equivariantCompactAmpInverse := equivHomInverse (equivariantCompactAmp E hE V)
  ⟨(compactAmp_isometry E hE V).injective,compactAmp_surjective E hE V⟩

def iso := starIsoOfBijective (equivariantCompactAmp E hE V)
  ⟨(compactAmp_isometry E hE V).injective,compactAmp_surjective E hE V⟩

def isoOfSeparable := iso E (compactModule_countablyGenerated E) V

end Bost.Criterion.Universal.CompactStabilization
