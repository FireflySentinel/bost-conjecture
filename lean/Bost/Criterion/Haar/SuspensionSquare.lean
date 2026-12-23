module

public import Bost.Criterion.Haar.Lift
public import Bost.KTheory.HaarUncurrying
public import Bost.Criterion.Naturality
public import Bost.KK.Suspension

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK KTheory LocallyCompact.CellBoundary
open scoped Classical unitInterval ZeroAtInfty

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

omit [T2Space G] in
theorem crossed_ae (f : EquivHom X Y) (x : GAlgebra.Crossed μ X.alg) :
    (crossed μ f x) =ᵐ[μ] fun g => f.toHom (x g) :=
  HaarCrossedProduct.coe_mapCoefficients (α := X.alg.action) (β := Y.alg.action) (μ := μ)
    f.toHom.toNonUnitalAlgHom (continuous f) f.equivariant x

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem eval_susp (f : EquivHom X Y) (t : Fin 1 → I) (x : Susp 1 X.alg.carrier) :
    evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 1) t
      (show Susp 1 Y.alg.carrier from f.susp.toHom x) =
    f.toHom (evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 1) t x) :=
  evaluateInterior_suspensionMap f.toHom.toNonUnitalAlgHom (continuous f) 1 t x

omit [T2Space G] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem cube_square (f : EquivHom X Y) :
    (haarCubeComparison Y.alg.action μ 1).comp (crossed μ f.susp) =
      (suspensionMap (crossed μ f) (continuous_crossed μ f) 1).comp
        (haarCubeComparison X.alg.action μ 1) := by
  apply NonUnitalAlgHom.ext
  intro x
  apply cube_evaluate_injective (𝕜 := 𝕜) 1
  intro t
  change evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 1) t
      (haarCubeComparison Y.alg.action μ 1 (crossed μ f.susp x)) =
    evaluateInterior (𝕜 := 𝕜) (isOpen_cubeInterior (Fin 1)) t
      (suspensionMap (crossed μ f) (continuous_crossed μ f) 1
        (haarCubeComparison X.alg.action μ 1 x))
  refine Eq.trans ?_ (evaluateInterior_suspensionMap (crossed μ f) (continuous_crossed μ f) 1 t
    (haarCubeComparison X.alg.action μ 1 x)).symm
  apply HaarCrossedProduct.ext
  refine (haarCubeComparison_eval Y.alg.action μ 1 t (crossed μ f.susp x)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (crossed_ae μ f _).symm
  have h₁ := crossed_ae μ f.susp x
  have h₂ := haarCubeComparison_eval X.alg.action μ 1 t x
  filter_upwards [h₁, h₂] with g hg hg'
  exact (congrArg (evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 1) t) hg).trans
    ((eval_susp f t (x g)).trans (congrArg f.toHom hg'.symm))

end Bost.Criterion.Haar
