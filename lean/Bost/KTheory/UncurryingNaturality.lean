module

public import Bost.KTheory.UncurryingCubes
public import Bost.KTheory.Suspension
public import Bost.LocallyCompact.HaarHomotopyFamily
public import Bost.LocallyCompact.HaarCoefficientComposition
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open MeasureTheory MeasureTheory.Measure Bost.LocallyCompact
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement
open Bost.LocallyCompact.CellBoundary Bost.LocallyCompact.HaarCrossedProduct
open Bost.Period (changeAxes)

namespace Bost.KTheory


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]


section CrossedNaturality

universe u v
variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  {A C : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous]
  (ι : C.carrier →⋆ₙₐ[𝕜] A.carrier) (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
  (he : ∀ (g : G) b, ι (C.action g b) = A.action g (ι b))
  {j : ℤ} [(C.susp (degreeDim 𝕜 j)).action.StronglyContinuous]
  [(A.susp (degreeDim 𝕜 j)).action.StronglyContinuous]

local notation "dim" => degreeDim 𝕜 j
local notation "P" => GAlgebra.Crossed μ (C.susp dim)
local notation "PA" => GAlgebra.Crossed μ (A.susp dim)
local notation "Q" => GAlgebra.Crossed μ A
local notation "IdA" => NonUnitalStarAlgHom.id 𝕜 A.carrier
local notation "F" => NonUnitalStarAlgHom.toNonUnitalAlgHom (suspHom ι hι dim)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [A.action.StronglyContinuous] [(C.susp dim).action.StronglyContinuous] [(A.susp dim).action.StronglyContinuous] in
theorem continuous_suspendedCoefficient :
    Continuous (F) := by
  apply AddMonoidHomClass.continuous_of_bound _ 1
  intro f
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  exact (hι (f x)).trans (f.toBCF.norm_coe_le_norm x)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [A.action.StronglyContinuous]
    [(C.susp dim).action.StronglyContinuous] [(A.susp dim).action.StronglyContinuous] in
include he in
theorem suspendedCoefficient_equivariant (g : G) (a : Susp dim C.carrier) :
    F ((C.susp dim).action g a) = (A.susp dim).action g (F a) :=
  ZeroAtInftyContinuousMap.ext fun x => he g (a x)

def crossedSuspendedCoefficient : P →ₙₐ[𝕜] PA :=
  mapCoefficients (α := (C.susp dim).action) (β := (A.susp dim).action) (μ := μ) F
    (continuous_suspendedCoefficient ι hι (j := j)) (suspendedCoefficient_equivariant ι hι he (j := j))

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [A.action.StronglyContinuous] in
theorem continuous_crossedSuspendedCoefficient :
    Continuous (crossedSuspendedCoefficient μ ι hι he (j := j)) :=
  continuous_mapCoefficients (α := (C.susp dim).action) (β := (A.susp dim).action) (μ := μ) F
    (continuous_suspendedCoefficient ι hι (j := j)) (suspendedCoefficient_equivariant ι hι he (j := j))

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem evalCrossed_factor (t : Fin dim → I) :
    evalCrossed μ ι hι he t =
      (evalCrossed μ IdA (fun _ => le_rfl) (fun _ _ => rfl) t).comp
        (crossedSuspendedCoefficient μ ι hι he (j := j)) := by
  let F' := ((IdA).comp (evalHom (𝕜 := 𝕜) (B := A.carrier) t)).toNonUnitalAlgHom
  have h : (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom = F'.comp F := by
    apply NonUnitalAlgHom.ext
    intro a
    change ι (evalAt t a) = evalAt t (F a)
    by_cases ht : t ∈ openCube dim
    · unfold evalAt
      rw [dite_eq_left ht,dite_eq_left ht]
      rfl
    · unfold evalAt
      rw [dite_eq_right ht,dite_eq_right ht,map_zero]
  let hf := continuous_suspendedCoefficient ι hι (j := j)
  let hg := continuous_evalComp IdA (fun _ => le_rfl) t
  let cf := suspendedCoefficient_equivariant ι hι he (j := j)
  let cg := evalComp_equivariant IdA (fun _ _ => rfl) t
  exact (Bost.LocallyCompact.HaarCrossedProduct.mapCoefficients_congr
    (α := (C.susp dim).action) (β := A.action) (μ := μ) h
    (continuous_evalComp ι hι t) (hg.comp hf) (evalComp_equivariant ι he t)
    (fun g a => (congrArg F' (cf g a)).trans (cg g (F a)))).trans
      (Bost.LocallyCompact.HaarCrossedProduct.mapCoefficients_comp
        (α := (C.susp dim).action) (β := (A.susp dim).action) (γ := A.action) (μ := μ)
        F F' hf hg cf cg)

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem crossedUncurrying_factor :
    crossedUncurrying μ ι hι he (j := j) =
      (crossedUncurrying μ IdA (fun _ => le_rfl) (fun _ _ => rfl) (j := j)).comp
        (crossedSuspendedCoefficient μ ι hι he (j := j)) := by
  apply NonUnitalAlgHom.ext
  intro x
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact DFunLike.congr_fun (evalCrossed_factor μ ι hι he t.val) x


end CrossedNaturality

end Bost.KTheory
