module

public import Definitions.Statement.Assembly

public import Bost.Statement.Cocompact
public import Bost.Analytic.IdempotentKZero
public import Bost.KK.Relations
public import Bost.KK.Descent.PushWitness

@[expose] public section

noncomputable section
open scoped Classical Pointwise ZeroAtInfty Topology
open Set Filter MeasureTheory MeasureTheory.Measure WithLp Bost.TopK Bost.Spec

namespace Bost.Statement

universe u v

section Bundles

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

instance functionAlgebra_preservesStar (Y : CocompactSubspace G X) :
    (functionAlgebra 𝕜 Y).action.PreservesStar where
  map_star _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

instance GAlgebra.susp_preservesStar (A : GAlgebra.{u} 𝕜 G) [A.action.PreservesStar] (m : ℕ) :
    (A.susp m).action.PreservesStar where
  map_star g f := ZeroAtInftyContinuousMap.ext fun x =>
    IsometricAction.PreservesStar.map_star (α := A.action) g ((show Susp m A.carrier from f) x)

omit [ContinuousConstSMul G X] in
theorem restrictHom_norm_le {Y Y' : CocompactSubspace G X} (h : Y ≤ Y') (f : C₀(Y', 𝕜)) :
    ‖restrictHom h f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ =>
    f.toBCF.norm_coe_le_norm _

theorem restrictHom_equivariant {Y Y' : CocompactSubspace G X} (h : Y ≤ Y') (g : G)
    (f : C₀(Y', 𝕜)) :
    restrictHom h ((functionAlgebra 𝕜 Y').action g f) =
      (functionAlgebra 𝕜 Y).action g (restrictHom h f) :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

end Bundles

section Cubes

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]

variable {G : Type v} [Group G] {B : Type u} [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [StarRing B] [ContinuousStar B]

omit [StarRing B] [ContinuousStar B] in
theorem evalAt_norm_le {m : ℕ} (t : Fin m → unitInterval) (f : Susp m B) : ‖evalAt t f‖ ≤ ‖f‖ := by
  unfold evalAt
  split_ifs
  · exact f.toBCF.norm_coe_le_norm _
  · simp

omit [BottData 𝕜] in
theorem evalHom_equivariant {m : ℕ} (β : IsometricAction 𝕜 G B) (t : Fin m → unitInterval)
    (g : G) (f : Susp m B) :
    evalHom (𝕜 := 𝕜) t (suspensionAction β m g f) = β g (evalHom (𝕜 := 𝕜) t f) := by
  change evalAt t (suspensionAction β m g f) = β g (evalAt t f)
  unfold evalAt
  split_ifs
  · rfl
  · simp

end Cubes

section Uncurry

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_evalComp {A B : GAlgebra.{u} 𝕜 G} (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier)
    (hι : ∀ b, ‖ι b‖ ≤ ‖b‖) {m : ℕ} (t : Fin m → unitInterval) :
    Continuous ((ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom) :=
  AddMonoidHomClass.continuous_of_bound (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom 1
    fun f => by
      rw [one_mul]
      exact (hι _).trans (evalAt_norm_le t f)

omit [BottData 𝕜] in
omit [NeZero (BottData.d 𝕜)] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem evalComp_equivariant {A B : GAlgebra.{u} 𝕜 G} (ι : B.carrier →⋆ₙₐ[𝕜] A.carrier)
    (he : ∀ (g : G) b, ι (B.action g b) = A.action g (ι b)) {m : ℕ} (t : Fin m → unitInterval)
    (g : G) (f : Susp m B.carrier) :
    (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom ((B.susp m).action g f) =
      A.action g ((ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom f) := by
  change ι (evalHom (𝕜 := 𝕜) t (suspensionAction B.action m g f)) = _
  rw [evalHom_equivariant, he]
  rfl

end Uncurry

section Main

variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def BostTheorem : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G],
    EGModelExists.{u} G ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (X : Type u) [TopologicalSpace X] [MulAction G X]
      [ContinuousSMul G X] [ProperSMul G X] [T2Space X] [LocallyCompactSpace X]
      [SecondCountableTopology X], IsEGModel G X →
    ∀ (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous], A.action.PreservesStar →
      IsCStar 𝕜 A.carrier → ∀ j : ℤ,
      (∃ F : Descent.{u,v} 𝕜 μ, IsDescent μ F) ∧
      ∀ F : Descent.{u,v} 𝕜 μ, IsDescent μ F →
        ∃ m : Ktop.{u, v, u} 𝕜 X A j → Analytic.NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j,
          IsAssembly μ A j F m ∧ Function.Bijective m

end Main

end Bost.Statement
