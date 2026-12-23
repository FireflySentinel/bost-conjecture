module

public import Bost.KK.Coproduct.Object
public import Bost.LocallyCompact.C0DiagonalAction
public import Bost.KK.SuspensionAlgebra

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Filter

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : Type) [TopologicalSpace T] [DiscreteTopology T] [Countable T]
  [MulAction G T] [ContinuousSMul G T] (X : Obj.{u} 𝕜 G)

def algebra : GAlgebra.{u} 𝕜 G where
  carrier := C₀(T, X.alg.carrier)
  action := diagonalC0Action X.alg.action

def obj : Obj.{u} 𝕜 G where
  alg := algebra T X
  admissible := by
    have := UniformSpace.secondCountable_of_separable X.alg.carrier
    exact ⟨inferInstanceAs (diagonalC0Action (X := T) X.alg.action).PreservesStar,
      Suspension.isCStar_c0 X.admissible.2.1,
      inferInstanceAs (TopologicalSpace.SeparableSpace C₀(T, X.alg.carrier))⟩
  continuous := inferInstanceAs (diagonalC0Action (X := T) X.alg.action).StronglyContinuous

abbrev copies : T → Obj.{u} 𝕜 G := fun _ => X

local notation "C" => C₀(T, X.alg.carrier)
local notation "L" => lp (fun _ : T => X.alg.carrier) ∞

def bounded (f : C) : L :=
  ⟨(fun i => f i), memℓp_infty_iff.mpr ⟨‖f‖, by rintro _ ⟨i,rfl⟩; exact f.toBCF.norm_coe_le_norm i⟩⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [Countable T] [MulAction G T] [ContinuousSMul G T] in
theorem bounded_mem (f : C) :
    bounded T X f ∈ c0CoefficientSum (𝕜 := 𝕜) (A := fun _ : T => X.alg.carrier) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.1 f.zero_at_infty' (ε/2) (by positivity)
  rw [cocompact_eq_cofinite] at h
  have hs : Set.Finite {i | ¬ ‖f i‖ < ε/2} := by
    simpa only [dist_zero_right, eventually_cofinite] using! h
  refine ⟨boundedTruncate hs.toFinset (bounded T X f), ⟨hs.toFinset,?_⟩,?_⟩
  · intro i hi
    simp only [boundedTruncate, ite_eq_right hi]
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : 0 ≤ ε/2) ?_) (by linarith)
    intro i
    change ‖f i - (if i ∈ hs.toFinset then f i else 0)‖ ≤ ε/2
    split
    · rw [sub_self, norm_zero]
      positivity
    · rename_i hi
      rw [sub_zero]
      exact le_of_lt (by simpa using hi)

def asSum : (obj T X).alg.carrier →⋆ₙₐ[𝕜] (Coproduct.obj (copies T X)).alg.carrier where
  toFun f := (⟨bounded T X f, bounded_mem T X f⟩ :
    ↥(c0CoefficientSum (𝕜 := 𝕜) (A := fun _ : T => X.alg.carrier)))
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := Subtype.ext (lp.ext (funext (fun _ => rfl)))

theorem asSum_norm (f : C) : ‖asSum T X f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (f := bounded T X f) (norm_nonneg f) (fun i => f.toBCF.norm_coe_le_norm i)

end Bost.KK.Orbit
