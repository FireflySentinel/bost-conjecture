module

public import Mathlib.Analysis.CStarAlgebra.Multiplier
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped MultiplierAlgebra

namespace Bost.Asymptotic

section Coe

variable {D : Type*} [NonUnitalCStarAlgebra D]

theorem eq_of_forall_mul_left {a b : D} (h : ∀ z : D, z * a = z * b) : a = b := by
  have h0 : star (a - b) * (a - b) = 0 := by
    rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp h0)

theorem eq_of_forall_mul_right {a b : D} (h : ∀ z : D, a * z = b * z) : a = b := by
  have h0 : (a - b) * star (a - b) = 0 := by
    rw [sub_mul, h, sub_self]
  exact sub_eq_zero.mp (mul_star_self_eq_zero.mp h0)

theorem multiplier_fst_mul (m : 𝓜(ℂ, D)) (a b : D) : m.fst (a * b) = m.fst a * b := by
  refine eq_of_forall_mul_left fun z => ?_
  rw [← m.central, ← mul_assoc, m.central, mul_assoc]

theorem multiplier_snd_mul (m : 𝓜(ℂ, D)) (a b : D) : m.snd (a * b) = a * m.snd b := by
  refine eq_of_forall_mul_right fun z => ?_
  rw [m.central, mul_assoc, ← m.central, ← mul_assoc]

theorem multiplier_mul_coe (m : 𝓜(ℂ, D)) (d : D) : m * (d : 𝓜(ℂ, D)) = (m.fst d : 𝓜(ℂ, D)) := by
  refine DoubleCentralizer.ext _ _ _ _ (Prod.ext ?_ ?_)
  · refine ContinuousLinearMap.ext fun x => ?_
    change m.fst (d * x) = m.fst d * x
    exact multiplier_fst_mul m d x
  · refine ContinuousLinearMap.ext fun x => ?_
    change m.snd x * d = x * m.fst d
    exact m.central x d

theorem coe_mul_multiplier (d : D) (m : 𝓜(ℂ, D)) : (d : 𝓜(ℂ, D)) * m = (m.snd d : 𝓜(ℂ, D)) := by
  refine DoubleCentralizer.ext _ _ _ _ (Prod.ext ?_ ?_)
  · refine ContinuousLinearMap.ext fun x => ?_
    change d * m.fst x = m.snd d * x
    exact (m.central d x).symm
  · refine ContinuousLinearMap.ext fun x => ?_
    change m.snd (x * d) = x * m.snd d
    exact multiplier_snd_mul m x d

theorem coeHom_injective :
    Function.Injective (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := D)) := fun a b h => by
  refine eq_of_forall_mul_right fun z => ?_
  exact congrArg (fun m : 𝓜(ℂ, D) => m.fst z) h

end Coe

end Bost.Asymptotic
