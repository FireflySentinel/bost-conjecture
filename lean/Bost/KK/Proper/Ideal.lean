module

public import Bost.Criterion.Haar.Stages
public import Bost.Criterion.Haar.Objects
public import Mathlib.GroupTheory.GroupAction.SubMulAction

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

variable (𝕜 : Type) [RCLike 𝕜] (R : SubMulAction G Y)

def supported : NonUnitalStarSubalgebra 𝕜 C₀(Y, 𝕜) where
  carrier := { f | ∀ y : Y, y ∉ R → f y = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg y hy := by simp [hf y hy,hg y hy]
  mul_mem' hf _ y hy := by simp [hf y hy]
  smul_mem' a _ hf y hy := by simp [hf y hy]
  star_mem' hf y hy := by simp [hf y hy]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [ContinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem closed_supported : IsClosed (supported 𝕜 R : Set C₀(Y, 𝕜)) := by
  rw [show (supported 𝕜 R : Set C₀(Y, 𝕜)) = ⋂ (y : Y) (_ : y ∉ R), {f | f y = 0} by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq ((BoundedContinuousFunction.evalCLM 𝕜 y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous) continuous_const

def functions (G : Type v) [Group G] (Y : Type u) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] : GAlgebra.{u} 𝕜 G where
  carrier := C₀(Y,𝕜)
  action := zeroAtInftyAction

instance functions_continuous : (functions 𝕜 G Y).action.StronglyContinuous :=
  inferInstanceAs (zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := Y) (A := 𝕜)).StronglyContinuous

instance functions_star : (functions 𝕜 G Y).action.PreservesStar where
  map_star _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

instance functions_cstar : Fact (IsCStar 𝕜 (functions 𝕜 G Y).carrier) :=
  ⟨Suspension.isCStar_c0 (scalar_isCStar 𝕜)⟩

def stage : SeparableCoefficientStage (functions 𝕜 G Y).action where
  algebra := supported 𝕜 R
  closed := closed_supported 𝕜 R
  separable := IsSeparable.of_separableSpace (α := C₀(Y,𝕜)) _
  invariant g _ hf y hy := hf (g⁻¹ • y) (fun h => hy (by simpa using R.smul_mem' g h))

def ideal : Obj.{u} 𝕜 G := Stages.obj (A := functions 𝕜 G Y) (stage 𝕜 R)

end Bost.KK.Proper
