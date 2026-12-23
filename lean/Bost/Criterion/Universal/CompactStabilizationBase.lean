module

public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Criterion.Universal.CompactNondegenerate
public import Bost.Criterion.Universal.Stabilization
public import Bost.KK.Descent.Factorization.QuasihomHomotopy
public import Bost.KK.Existence.TensorRepresentation
public import Bost.KK.Uniqueness.Module

@[expose] public noncomputable section
open scoped InnerProductSpace TensorProduct Topology
open ContinuousLinearMap TopologicalSpace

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

def compactCycle : KasparovCycle (compactAction E) X.alg.action :=
  compactRepCycle E hE (NonUnitalStarSubalgebraClass.subtype (compact E))
    (fun _ => le_rfl) (fun _ _ => rfl) (fun a => a.property)

local notation "c" => compactCycle E hE
local notation "F" => stabilizationModule V L
local notation "M" => EquivariantHilbertModule.hilbert F
local notation "I" => KasparovCycle.tensorHilbert c M
local notation "T" => KasparovCycle.generalTensorCreation c M
local notation "P" => HilbertTensor.hilb E.hilbert V.H

def sourceVector (p : V.H × K × (N).V) : (I).V :=
  T (tmul (𝕜 := 𝕜) K V.H p.1 p.2.1) p.2.2

def targetVector (p : V.H × K × (N).V) : (P).V :=
  HilbertTensor.tmul E.hilbert V.H p.1 (p.2.1.val.val p.2.2)

theorem sourceVector_dense : Dense (Submodule.span 𝕜 (Set.range (sourceVector E hE V)) : Set (I).V) := by
  let S := Submodule.span 𝕜 (Set.range (sourceVector E hE V))
  have h (m : (M).V) (y : (N).V) : T m y ∈ S.topologicalClosure := by
    let U := (T).flip y
    have hi : Submodule.span 𝕜 (Set.range fun p : V.H × K => tmul (𝕜 := 𝕜) K V.H p.1 p.2) ≤
        S.topologicalClosure.comap (U).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨v,a⟩,rfl⟩
      exact Submodule.le_topologicalClosure S (Submodule.subset_span ⟨(v,a,y),rfl⟩)
    exact closure_minimal hi (S.isClosed_topologicalClosure.preimage (U).continuous)
      (dense_span_tmul (𝕜 := 𝕜) K V.H m)
  intro z
  change z ∈ S.topologicalClosure
  apply closure_minimal _ S.isClosed_topologicalClosure ((c).generalTensorCreation_dense M z)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨m,y⟩,rfl⟩
  exact h m y

omit [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem targetVector_dense : Dense (Submodule.span 𝕜 (Set.range (targetVector E V)) : Set (P).V) := by
  let S := Submodule.span 𝕜 (Set.range (targetVector E V))
  have h (v : V.H) (y : (N).V) : HilbertTensor.tmul E.hilbert V.H v y ∈ S.topologicalClosure := by
    let U := HilbertTensor.tmul E.hilbert V.H v
    exact closure_minimal (fun _ hy => by
      obtain ⟨a,rfl⟩ := hy
      exact Submodule.le_topologicalClosure S (Submodule.subset_span ⟨(v,a,y),rfl⟩))
      (S.isClosed_topologicalClosure.preimage (U).continuous) (compact_action_dense E y)
  intro z
  change z ∈ S.topologicalClosure
  apply closure_minimal _ S.isClosed_topologicalClosure (HilbertTensor.dense_span_tmul E.hilbert V.H z)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v,y⟩,rfl⟩
  exact h v y

end Bost.Criterion.Universal.CompactStabilization
