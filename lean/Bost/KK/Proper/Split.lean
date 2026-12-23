module

public import Bost.KK.Proper.Division

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open unitInterval MeyerNest.Loop MeyerNest.KKCone Factorization

variable {𝕜 : Type} [RCLike 𝕜] {R A B : SubMulAction G Y}

namespace Division

variable (d : Division R A B)

def center : EquivHom (ideal 𝕜 R).susp (ideal 𝕜 (A ⊓ B)) :=
  evaluate d.time (ContinuousMap.id I) d.invariant d.toBoth

def part (t : I) : EquivHom (ideal 𝕜 R).susp (prodObj (ideal 𝕜 A) (ideal 𝕜 B)) :=
  prodLift _ _ (evaluate d.time (leftTime t) d.invariant (d.toLeft t))
    (evaluate d.time (rightTime t) d.invariant (d.toRight t))

variable (x : (ideal 𝕜 R).susp.alg.carrier)

theorem part_continuous : Continuous (fun t => (d.part t).toHom x) :=
  (continuous_evaluate d.time d.invariant leftTime leftTime.continuous d.toLeft x).prodMk
    (continuous_evaluate d.time d.invariant rightTime rightTime.continuous d.toRight x)

theorem part_zero : (d.part 0).toHom x = 0 := by
  apply Prod.ext
  · apply forget_ext (R := A) (𝕜 := 𝕜)
    intro y
    change values x (cut (0 - 1 + (d.time y).val)) y = 0
    have h : cut (0 - 1 + (d.time y).val) = 0 :=
      Set.projIcc_of_le_left _ (by linarith [(d.time y).prop.2])
    rw [h,values_zero]
  · apply forget_ext (R := B) (𝕜 := 𝕜)
    intro y
    change values x (cut (1 - 0 + (d.time y).val)) y = 0
    have h : cut (1 - 0 + (d.time y).val) = 1 :=
      Set.projIcc_of_right_le _ (by linarith [(d.time y).prop.1])
    rw [h,values_one]

theorem part_one : (d.part 1).toHom x = (common 𝕜 A B).toHom (d.center.toHom x) := by
  apply Prod.ext
  · apply forget_ext (R := A) (𝕜 := 𝕜)
    intro y
    change values x (cut (1 - 1 + (d.time y).val)) y = values x (d.time y) y
    rw [sub_self,zero_add,cut_coe]
  · apply forget_ext (R := B) (𝕜 := 𝕜)
    intro y
    change values x (cut (1 - 1 + (d.time y).val)) y = values x (d.time y) y
    rw [sub_self,zero_add,cut_coe]

def toCone (d : Division R A B) :
    EquivHom (ideal 𝕜 R).susp (obj (common 𝕜 A B)) :=
  intoCone _ d.center d.part d.part_continuous d.part_zero d.part_one

theorem eval_toCone (t : I) :
    (eval (common 𝕜 A B) t).toHom (d.toCone.toHom x) = (d.part t).toHom x := rfl

end Division

end Bost.KK.Proper
