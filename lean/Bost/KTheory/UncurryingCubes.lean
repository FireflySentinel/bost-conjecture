module

public import Bost.KTheory.UncurryingAxes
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
section CrossedCubes

universe u v

variable [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  {A C : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous]
  (ι : C.carrier →⋆ₙₐ[𝕜] A.carrier)
  (hι : ∀ b, ‖ι b‖ ≤ ‖b‖)
  (he : ∀ (g : G) b, ι (C.action g b) = A.action g (ι b))
  {j : ℤ} [(C.susp (degreeDim 𝕜 j)).action.StronglyContinuous]

local notation "dim" => degreeDim 𝕜 j
local notation "P" => GAlgebra.Crossed μ (C.susp dim)
local notation "Q" => GAlgebra.Crossed μ A
local notation "V" => BanachUnitization 𝕜 P
local notation "W" => BanachUnitization 𝕜 Q
local notation "E" => evalCrossed μ (m := dim) ι hι he

def uncurryCoefficient (t : Fin dim → I) : Susp dim C.carrier →ₙₐ[𝕜] A.carrier :=
  (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom

omit [NeZero (BottData.d 𝕜)] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [A.action.StronglyContinuous]
    [(C.susp dim).action.StronglyContinuous] in
include hι in
theorem continuous_uncurryCoefficient :
    Continuous fun z : (Fin dim → I) × Susp dim C.carrier => uncurryCoefficient ι (j := j) z.1 z.2 := by
  apply (AddMonoidHomClass.continuous_of_bound ι 1
    (fun x => by rw [one_mul]; exact hι x)).comp
  refine (continuous_evaluateInterior (𝕜 := 𝕜) (isOpen_cubeInterior (Fin dim))).congr ?_
  rintro ⟨t, x⟩
  rfl

omit [NeZero (BottData.d 𝕜)] in
theorem evalCrossed_boundary (t : Fin dim → I) (ht : t ∈ Cube.boundary (Fin dim)) :
    (E) t = 0 := by
  apply NonUnitalAlgHom.ext
  intro x
  change (E) t x = (0 : Q)
  apply Bost.LocallyCompact.HaarCrossedProduct.ext
  filter_upwards [coe_mapCoefficients (α := (C.susp dim).action) (β := A.action) (μ := μ)
    ((ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom) (continuous_evalComp ι hι t)
    (evalComp_equivariant ι he t) x, coe_zero (α := A.action) (μ := μ)] with g hg hz
  unfold evalCrossed
  have hzero : (ι.comp (evalHom (𝕜 := 𝕜) t)).toNonUnitalAlgHom (x g) = 0 := by
    change ι (evalAt t (x g)) = 0
    have hn : t ∉ openCube dim := fun h => h ht
    unfold evalAt
    rw [dite_eq_right hn, map_zero]
  exact hg.trans (hzero.trans hz.symm)

omit [NeZero (BottData.d 𝕜)] in
theorem continuous_uncurryingEval_apply (x : P) : Continuous fun t : Fin dim → I => E t x :=
  continuous_familyAt_apply (α := (C.susp dim).action) (β := A.action) (μ := μ)
    (uncurryCoefficient ι (j := j)) (continuous_uncurryCoefficient ι hι (j := j))
    (fun t b => (hι _).trans (evalAt_norm_le t b)) (evalComp_equivariant ι he) x

def crossedEvaluationSection (x : P) : C(Fin dim → I, Q) :=
  ⟨fun t => E t x, continuous_uncurryingEval_apply μ ι hι he (j := j) x⟩

omit [NeZero (BottData.d 𝕜)] in
theorem crossedEvaluationSection_off (x : P) (t : Fin dim → I)
    (ht : t ∉ cubeInterior (Fin dim)) : crossedEvaluationSection μ ι hι he (j := j) x t = 0 := by
  change E t x = 0
  exact DFunLike.congr_fun (evalCrossed_boundary μ ι hι he (j := j) t (mem_boundary_of_notMem ht)) x

def crossedUncurrying : P →ₙₐ[𝕜] C₀(cubeInterior (Fin dim), Q) where
  toFun x := restrictInterior (crossedEvaluationSection μ ι hι he (j := j) x)
    (crossedEvaluationSection_off μ ι hι he (j := j) x)
  map_zero' := ZeroAtInftyContinuousMap.ext fun t => map_zero (E t.val)
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun t => map_add (E t.val) _ _
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun t => map_mul (E t.val) _ _
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun t => map_smul (E t.val) _ _

omit [NeZero (BottData.d 𝕜)] in
theorem crossedUncurrying_eval (t : Fin dim → I) (x : P) :
    evaluateInterior (𝕜 := 𝕜) (isOpen_cubeInterior (Fin dim)) t
      (crossedUncurrying μ ι hι he (j := j) x) = E t x :=
  evaluateInterior_restrictInterior _ (crossedEvaluationSection μ ι hι he (j := j) x)
    (crossedEvaluationSection_off μ ι hι he (j := j) x) t

omit [NeZero (BottData.d 𝕜)] in
theorem continuous_crossedUncurrying : Continuous (crossedUncurrying μ ι hι he (j := j)) := by
  apply AddMonoidHomClass.continuous_of_bound _ 1
  intro x
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
  intro t
  exact norm_mapCoefficients_le (α := (C.susp dim).action) (β := A.action) (μ := μ) _ (continuous_evalComp ι hι t.val)
    (evalComp_equivariant ι he t.val) (fun b => (hι _).trans (evalAt_norm_le t.val b)) x

local notation "F" => unitizedComparisonContinuous
  (crossedUncurrying μ ι hι he (j := j)) (continuous_crossedUncurrying μ ι hι he (j := j))

omit [NeZero (BottData.d 𝕜)] in
theorem uncurryCube_source_normalized {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Cubes V κ (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := P)) p) :
    IsNormalized (scalarQuotient 𝕜 («I» := C₀(cubeInterior (Fin dim), Q))) (onCubes (F) p) := by
  intro z
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  exact (unitizedComparison_square (crossedUncurrying μ ι hι he (j := j)) ((p z).val i k)).trans
    (congrArg (fun w : Proj 𝕜 κ => w.val i k) (hp z))

def uncurryCube {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Cubes V κ (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := P)) p) :
    Cubes W κ (axis 𝕜 j (a + 1)) :=
  changeAxes (uncurryingAxes 𝕜 j (a + 1))
    (ev dim (onCubes (F) p) (uncurryCube_source_normalized μ ι hι he (j := j) p hp))

omit [NeZero (BottData.d 𝕜)] in
theorem uncurryCube_value {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Cubes V κ (axis 𝕜 0 (a + 1))) (hp : IsNormalized (scalarQuotient 𝕜 («I» := P)) p)
    (t : Fin dim → I) (s : axis 𝕜 0 (a + 1) → I) :
    (uncurryCube μ ι hι he (j := j) p hp (axisJoin 𝕜 j t (a + 1) s)).val =
      (p s).val.map (unitizedComparison (E t)) := by
  have h := axisJoin_uncurryingAxes 𝕜 j (a + 1) t s
  change (ev dim (onCubes (F) p) (uncurryCube_source_normalized μ ι hι he (j := j) p hp)
    (axisJoin 𝕜 j t (a + 1) s ∘ uncurryingAxes 𝕜 j (a + 1))).val = _
  rw [h, ev_apply]
  apply Matrix.ext
  intro i k
  apply WithLp.ofLp_injective 1
  change WithLp.ofLp ((unitizedComparison _) (F ((p s).val i k))) =
    WithLp.ofLp (unitizedComparison (E t) ((p s).val i k))
  change WithLp.ofLp (unitizedComparison _ (unitizedComparison _ ((p s).val i k))) = _
  simp only [unitizedComparison_apply]
  apply Unitization.ext
  · rfl
  · exact crossedUncurrying_eval μ ι hι he (j := j) t _

omit [NeZero (BottData.d 𝕜)] in
theorem uncurryCube_spec {a r : ℕ} (p : Cubes V (Fin r) (axis 𝕜 0 (a + 1)))
    (hp : IsNormalized (scalarQuotient 𝕜 («I» := P)) p) :
    IsUncurrying μ ι hι he p (uncurryCube μ ι hι he (j := j) p hp) :=
  uncurryCube_value μ ι hι he (j := j) p hp

end CrossedCubes


end Bost.KTheory
