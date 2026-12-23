module

public import Bost.Amenable.Asymptotic.BottValues

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval ComplexConjugate

namespace Bost.Asymptotic

open Statement Analytic

attribute [local irreducible] bottHomotopyValue

theorem bottHomotopyValue_boundary_I (i j : Fin 2) (s : ℝ) (r x : I)
    (h : (r = 0 ∨ r = 1) ∨ (x = 0 ∨ x = 1)) : bottHomotopyValue i j s r x = 0 := by
  refine bottHomotopyValue_boundary i j s ?_
  rcases h with (h | h) | (h | h) <;> rw [h]
  · exact Or.inl (Or.inl Set.Icc.coe_zero)
  · exact Or.inl (Or.inr Set.Icc.coe_one)
  · exact Or.inr (Or.inl Set.Icc.coe_zero)
  · exact Or.inr (Or.inr Set.Icc.coe_one)

def bottSquare (s : I) (i j : Fin 2) : SquareFunction where
  map := ⟨fun z => bottHomotopyValue i j s z.1 z.2,
    (continuous_bottHomotopyValue i j).comp (continuous_const.prodMk continuous_id)⟩
  left x := bottHomotopyValue_boundary_I i j _ 0 x (Or.inl (Or.inl rfl))
  right x := bottHomotopyValue_boundary_I i j _ 1 x (Or.inl (Or.inr rfl))
  bottom r := bottHomotopyValue_boundary_I i j _ r 0 (Or.inr (Or.inl rfl))
  top r := bottHomotopyValue_boundary_I i j _ r 1 (Or.inr (Or.inr rfl))

def bottHomotopy (s : I) (i j : Fin 2) : Susp 1 (Susp 1 ℂ) := (bottSquare s i j).elem

theorem bottHomotopy_apply (s : I) (i j : Fin 2) (y x : openCube 1) :
    bottHomotopy s i j y x = bottHomotopyValue i j s (y.val 0 : ℝ) (x.val 0 : ℝ) := rfl

theorem continuous_bottHomotopy (i j : Fin 2) : Continuous fun s : I => bottHomotopy s i j := by
  let F : C(I × (I × I), ℂ) :=
    ⟨fun z => bottHomotopyValue i j z.1 z.2.1 z.2.2, continuous_bottHomotopyValue i j⟩
  refine continuous_iff_continuousAt.mpr fun s₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (F.curry.continuous.tendsto s₀))
  exact SquareFunction.norm_elem_sub_le _ _

theorem bottHomotopy_entries (s : I) : ProjectionEntries (bottHomotopy s) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · refine ZeroAtInftyContinuousMap.ext fun y => ZeroAtInftyContinuousMap.ext fun x => ?_
    exact bottHomotopyValue_star i j _ _ _
  · refine ZeroAtInftyContinuousMap.ext fun y => ZeroAtInftyContinuousMap.ext fun x => ?_
    have hv (p : Prop) [Decidable p] (e : Susp 1 (Susp 1 ℂ)) :
        (if p then e else 0 : Susp 1 (Susp 1 ℂ)) y x = if p then e y x else 0 := by
      split <;> rfl
    change bottHomotopy s i 0 y x * bottHomotopy s 0 j y x +
      bottHomotopy s i 1 y x * bottHomotopy s 1 j y x +
      (if i = 1 then bottHomotopy s i j else 0 : Susp 1 (Susp 1 ℂ)) y x +
      (if j = 1 then bottHomotopy s i j else 0 : Susp 1 (Susp 1 ℂ)) y x = bottHomotopy s i j y x
    rw [hv, hv]
    simp only [bottHomotopy_apply]
    exact bottHomotopyValue_idempotent i j (bottRadius_pos s.property.1 s.property.2
      (y.val 0).property.1 (y.val 0).property.2 (x.val 0).property.1
      (x.val 0).property.2).ne'

end Bost.Asymptotic
