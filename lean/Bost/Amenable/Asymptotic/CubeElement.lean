module

public import Definitions.Statement.OpenCube
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval ComplexConjugate

namespace Bost.Asymptotic

open Statement

section Cube

variable {X : Type*} [NormedAddCommGroup X]

theorem tendsto_cube (g : C(I, X)) (h0 : g 0 = 0) (h1 : g 1 = 0) :
    Tendsto (fun x : openCube 1 => g (x.val 0)) (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let f : (Fin 1 → I) → X := fun y => g (y 0)
  have hf : Continuous f := g.continuous.comp (continuous_apply 0)
  have hK : IsCompact {y : Fin 1 → I | ε ≤ ‖f y‖} :=
    (isClosed_le continuous_const hf.norm).isCompact
  have hsub : {y : Fin 1 → I | ε ≤ ‖f y‖} ⊆ openCube 1 := by
    intro y hy
    change ¬ ∃ i, y i = 0 ∨ y i = 1
    rintro ⟨i, hi⟩
    rw [Subsingleton.elim i 0] at hi
    have h : f y = 0 := by
      rcases hi with h | h
      · change g (y 0) = 0
        rw [h, h0]
      · change g (y 0) = 0
        rw [h, h1]
    change ε ≤ ‖f y‖ at hy
    rw [h, norm_zero] at hy
    exact not_lt.mpr hy hε
  have hc : IsCompact ((Subtype.val : openCube 1 → (Fin 1 → I)) ⁻¹' {y | ε ≤ ‖f y‖}) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
  filter_upwards [hc.compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  exact not_le.mp hx

theorem continuous_cubeCoordinateValue : Continuous fun x : openCube 1 => x.val 0 :=
  (continuous_apply 0).comp continuous_subtype_val

def cubeElem (g : C(I, X)) (h0 : g 0 = 0) (h1 : g 1 = 0) : C₀(openCube 1, X) :=
  ⟨⟨fun x => g (x.val 0), g.continuous.comp continuous_cubeCoordinateValue⟩, tendsto_cube g h0 h1⟩

theorem cubeElem_apply (g : C(I, X)) (h0 : g 0 = 0) (h1 : g 1 = 0) (x : openCube 1) :
    cubeElem g h0 h1 x = g (x.val 0) := rfl

theorem norm_cubeElem_sub_le (g g' : C(I, X)) (h0 : g 0 = 0) (h1 : g 1 = 0) (h0' : g' 0 = 0)
    (h1' : g' 1 = 0) : ‖cubeElem g h0 h1 - cubeElem g' h0' h1'‖ ≤ ‖g - g'‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
    (g - g').norm_coe_le_norm (x.val 0)

end Cube

structure SquareFunction where
  map : C(I × I, ℂ)
  left (x : I) : map (0, x) = 0
  right (x : I) : map (1, x) = 0
  bottom (r : I) : map (r, 0) = 0
  top (r : I) : map (r, 1) = 0

namespace SquareFunction

def slice (f : SquareFunction) (r : I) : C₀(openCube 1, ℂ) :=
  cubeElem (f.map.curry r) (f.bottom r) (f.top r)

theorem continuous_slice (f : SquareFunction) : Continuous f.slice := by
  refine continuous_iff_continuousAt.mpr fun r₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (f.map.curry.continuous.tendsto r₀))
  exact norm_cubeElem_sub_le _ _ _ _ _ _

def elem (f : SquareFunction) : C₀(openCube 1, C₀(openCube 1, ℂ)) :=
  cubeElem ⟨f.slice, f.continuous_slice⟩
    (ZeroAtInftyContinuousMap.ext fun _ => f.left _)
    (ZeroAtInftyContinuousMap.ext fun _ => f.right _)

theorem elem_apply (f : SquareFunction) (y x : openCube 1) :
    f.elem y x = f.map (y.val 0, x.val 0) := rfl

theorem norm_elem_sub_le (f g : SquareFunction) : ‖f.elem - g.elem‖ ≤ ‖f.map - g.map‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y =>
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      (f.map - g.map).norm_coe_le_norm (y.val 0, x.val 0)

end SquareFunction

end Bost.Asymptotic
