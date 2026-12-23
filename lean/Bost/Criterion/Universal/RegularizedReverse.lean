module

public import Bost.Criterion.Universal.RegularizedEmbeddingAny
public import Bost.Criterion.Universal.StabilizationFrame
public import Bost.Criterion.Universal.SelfTensor
public import Bost.Criterion.Universal.SelfCompact

@[expose] public noncomputable section

open TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action) [E.StronglyContinuous]
  [SeparableSpace E.hilbert.V]


local instance regularReverseCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "T" => infiniteTrivial (𝕜:=𝕜) G
local notation "R" => regularAny (𝕜:=𝕜) G
local notation "E'" => HilbertTensor.equivariant (T) E
local notation "M'" => HilbertTensor.equivariant (T) (selfEquivariantModule X.alg.action)
local notation "N" => EquivariantHilbertModule.hilbert E'
local notation "P" => hilb (𝕜:=𝕜) X.alg.carrier (GHilbertSpace.H T)

set_option backward.isDefEq.respectTransparency false

theorem exists_regularizedReverse : Nonempty (ModuleEmbedding
    (HilbertTensor.equivariant (R) (E')) (HilbertTensor.equivariant (R) (M'))) := by
  let : (selfEquivariantModule X.alg.action).StronglyContinuous := selfEquivariantContinuous X
  let : (HilbertTensor.equivariant (infiniteTrivial (𝕜:=𝕜) G) (selfEquivariantModule X.alg.action)).StronglyContinuous := HilbertTensor.moduleContinuous (infiniteTrivial (𝕜:=𝕜) G) (selfEquivariantModule X.alg.action)
  obtain ⟨A,S,ha,hi⟩ := exists_adjointable_isometry X (N) (T) (infiniteBasis (𝕜:=𝕜))
  let A' := (fromSelfTensor X (T)).comp A
  let S' := S.comp (toSelfTensor X (T))
  have ha' (x : (N).V) (y : (M').hilbert.V) :
      (M').hilbert.inner (A' x) y=(N).inner x (S' y) := by
    change (M').hilbert.inner (fromSelfTensor X (T) (A x)) y=(N).inner x (S (toSelfTensor X (T) y))
    rw [selfTensor_adjoint,ha]
  have hi' : Function.LeftInverse S' A' := by
    intro x
    change S (toSelfTensor X (T) (fromSelfTensor X (T) (A x)))=x
    rw [selfTensor_left_inverse,hi]
  exact ⟨regularizedTensorEmbeddingAny (E') (M') A' S' ha' hi'⟩

end Bost.Criterion.Universal
