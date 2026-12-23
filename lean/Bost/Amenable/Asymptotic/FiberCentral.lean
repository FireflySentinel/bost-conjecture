module

public import Bost.Amenable.Asymptotic.FiberPathClass
public import Bost.Amenable.Asymptotic.CentralUniqueness

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace ModuleFiber

variable {B : Obj.{u} ℂ G} {P : HilbertObj B.path} {t : I} {E : HilbertObj B}
  (F : ModuleFiber P t E)

local instance fiberCentralCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance fiberCentralPathCoefficient : Fact (IsCStar ℂ B.path.alg.carrier) :=
  ⟨B.path.admissible.2.1⟩

local instance fiberCentralCompacts : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance fiberCentralPathCompacts : NonUnitalCStarAlgebra P.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra P.compacts.alg

theorem isCentralMorphism_compHom {A : Type*} [NonUnitalCStarAlgebra A]
    {αA : IsometricAction ℂ G A} (u : Set.Ici (1 : ℝ) → P.compacts.alg.carrier)
    (hu : ∀ i, IsSelfAdjoint (u i)) (s : A → P.module.hilbert.adjointable)
    (φ : AsymptoticMorphism (suspensionAction αA 1) P.compacts.alg.action)
    (hφ : IsCentralMorphism P.compactsInclusion u s φ) :
    IsCentralMorphism E.compactsInclusion (fun i => F.compactsHom (u i))
      (fun a => F.operatorHom (s a)) (F.morphism φ) := by
  intro f a
  have h0 := (F.continuous_operatorHom.tendsto 0).comp (hφ f a)
  rw [map_zero] at h0
  refine h0.congr fun i => ?_
  have hsa : IsSelfAdjoint (P.compactsInclusion (u i)) := (hu i).map P.compactsInclusion
  have hcfc : F.operatorHom (cfc (extendZero cubeCoordinate f) (P.compactsInclusion (u i))) =
      cfc (extendZero cubeCoordinate f) (F.operatorHom (P.compactsInclusion (u i))) :=
    StarAlgHom.map_cfc (S := ℂ) F.operatorHom (extendZero cubeCoordinate f)
      (P.compactsInclusion (u i))
      (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f).continuousOn
      F.continuous_operatorHom hsa.isStarNormal (hsa.map F.operatorHom).isStarNormal
  refine (map_sub F.operatorHom _ _).trans (congrArg₂ (fun x y => x - y) rfl ?_)
  exact (map_mul F.operatorHom _ _).trans (congrArg (fun x => x * F.operatorHom (s a)) hcfc)

end ModuleFiber

end Bost.Asymptotic
