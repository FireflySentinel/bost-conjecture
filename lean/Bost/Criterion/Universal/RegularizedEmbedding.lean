module

public import Bost.Criterion.Universal.L2Embedding
public import Bost.Criterion.Universal.L2TensorEquivariant
public import Bost.LocallyCompact.KasparovGroupRestriction

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u
variable {𝕜 : Type} [RCLike 𝕜] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Obj.{u} 𝕜 G} (E N : EquivariantHilbertModule.{u} X.alg.action)
  [E.StronglyContinuous] [N.StronglyContinuous] (K : PositiveCompacts G)
  (A : E.hilbert.V →L[𝕜] N.hilbert.V) (S : N.hilbert.V →L[𝕜] E.hilbert.V)
  (ha : ∀ x y, N.hilbert.inner (A x) y=E.hilbert.inner x (S y))
  (hi : Function.LeftInverse S A)

local instance regularizedEmbeddingCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "μ" => haarMeasure K

set_option backward.isDefEq.respectTransparency false

def regularizedModuleEmbedding : ModuleEmbedding (L2Module.equiv E μ) (L2Module.equiv N μ) where
  map := L2Module.regularized E N μ A S ha hi
  adjoint := L2Module.regularizedAdjoint E N μ A S ha hi
  adjoint_inner := L2Module.regularized_adjoint E N μ A S ha hi
  left_inverse := L2Module.regularized_inverse E N μ A S ha hi
  equivariant := L2Module.regularized_equivariant E N μ A S ha hi

def regularizedTensorEmbedding : ModuleEmbedding
    (HilbertTensor.equivariant (regularHilbert (𝕜:=𝕜) K) E)
    (HilbertTensor.equivariant (regularHilbert (𝕜:=𝕜) K) N) :=
  (L2GeneralTensor.fromTensorEmbedding E K).comp
    ((regularizedModuleEmbedding E N K A S ha hi).comp (L2GeneralTensor.toTensorEmbedding N K))

end Bost.Criterion.Universal
