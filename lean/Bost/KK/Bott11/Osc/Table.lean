module

public import Bost.KK.Bott11.Osc.Core

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology
open ContinuousLinearMap MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

def tableFun (s : Occ) (α : Level) (a b : Fin 2) : Plane.Euc → ℝ := spinTable s a b • hermD α

def ladderForm (k : Fin 2 → Fin 2 → ℝ) (α : Level) (x : Plane.Euc) : Fin 2 → Fin 2 → ℝ :=
  let A := raise 0 α x
  let B := lower 0 α x
  let C := (-1) ^ (α 1) * raise 1 α x
  let D := (-1) ^ (α 1) * lower 1 α x
  ![![A * (k 1 0 + k 0 1) + B * (k 1 0 - k 0 1) + C * (k 1 0 - k 0 1) + D * (k 1 0 + k 0 1),
      A * (k 1 1 - k 0 0) + B * (k 1 1 + k 0 0) + C * (k 1 1 - k 0 0) + D * (k 1 1 + k 0 0)],
    ![A * (k 0 0 - k 1 1) + B * (k 0 0 + k 1 1) + C * (k 1 1 - k 0 0) - D * (k 0 0 + k 1 1),
      A * (k 0 1 + k 1 0) + B * (k 0 1 - k 1 0) + C * (k 1 0 - k 0 1) - D * (k 0 1 + k 1 0)]]

theorem diracFun_table (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) :
    diracFun (tableFun s α 0 0) (tableFun s α 0 1) (tableFun s α 1 0) (tableFun s α 1 1) a b x =
      ladderForm (fun a b => spinTable s a b) α x a b := by
  have hm (a b : Fin 2) : mirF (tableFun s α a b) x =
      spinTable s a b * ((-1) ^ (α 1) * hermD α x) := by
    change spinTable s a b * hermD α (Plane.mirror x) = _
    rw [hermD_mirror]
  have hv (a b : Fin 2) : tableFun s α a b x = spinTable s a b * hermD α x := rfl
  have hd (a b j : Fin 2) (y : Plane.Euc) :
      dF j (tableFun s α a b) y = spinTable s a b * dF j (hermD α) y :=
    dF_smul _ (hermD_mem α) j y
  have hmd (a b j : Fin 2) : mirF (dF j (tableFun s α a b)) x =
      spinTable s a b * mirF (dF j (hermD α)) x := hd a b j _
  have h00 := coord_hermD 0 α x
  have h11 := coord_hermD 1 α x
  have h0 : dF 0 (hermD α) x = lower 0 α x - raise 0 α x := dF_hermD 0 α x
  have h1 := mirF_dF_one α x
  fin_cases a
  · fin_cases b
    · change x 0 * tableFun s α 1 0 x + x 1 * mirF (tableFun s α 1 0) x +
        (-dF 0 (tableFun s α 0 1) x - mirF (dF 1 (tableFun s α 0 1)) x) = _
      rw [hv, hm, hd, hmd, h0, h1]
      change _ = raise 0 α x * (spinTable s 1 0 + spinTable s 0 1) +
        lower 0 α x * (spinTable s 1 0 - spinTable s 0 1) +
        (-1) ^ (α 1) * raise 1 α x * (spinTable s 1 0 - spinTable s 0 1) +
        (-1) ^ (α 1) * lower 1 α x * (spinTable s 1 0 + spinTable s 0 1)
      linear_combination (spinTable s 1 0) * h00 + (spinTable s 1 0 * (-1) ^ (α 1)) * h11
    · change x 0 * tableFun s α 1 1 x + x 1 * mirF (tableFun s α 1 1) x +
        (dF 0 (tableFun s α 0 0) x - mirF (dF 1 (tableFun s α 0 0)) x) = _
      rw [hv, hm, hd, hmd, h0, h1]
      change _ = raise 0 α x * (spinTable s 1 1 - spinTable s 0 0) +
        lower 0 α x * (spinTable s 1 1 + spinTable s 0 0) +
        (-1) ^ (α 1) * raise 1 α x * (spinTable s 1 1 - spinTable s 0 0) +
        (-1) ^ (α 1) * lower 1 α x * (spinTable s 1 1 + spinTable s 0 0)
      linear_combination (spinTable s 1 1) * h00 + (spinTable s 1 1 * (-1) ^ (α 1)) * h11
  · fin_cases b
    · change x 0 * tableFun s α 0 0 x - x 1 * mirF (tableFun s α 0 0) x +
        (dF 0 (tableFun s α 1 1) x + mirF (dF 1 (tableFun s α 1 1)) x) = _
      rw [hv, hm, hd, hmd, h0, h1]
      change _ = raise 0 α x * (spinTable s 0 0 - spinTable s 1 1) +
        lower 0 α x * (spinTable s 0 0 + spinTable s 1 1) +
        (-1) ^ (α 1) * raise 1 α x * (spinTable s 1 1 - spinTable s 0 0) -
        (-1) ^ (α 1) * lower 1 α x * (spinTable s 0 0 + spinTable s 1 1)
      linear_combination (spinTable s 0 0) * h00 - (spinTable s 0 0 * (-1) ^ (α 1)) * h11
    · change x 0 * tableFun s α 0 1 x - x 1 * mirF (tableFun s α 0 1) x +
        (-dF 0 (tableFun s α 1 0) x + mirF (dF 1 (tableFun s α 1 0)) x) = _
      rw [hv, hm, hd, hmd, h0, h1]
      change _ = raise 0 α x * (spinTable s 0 1 + spinTable s 1 0) +
        lower 0 α x * (spinTable s 0 1 - spinTable s 1 0) +
        (-1) ^ (α 1) * raise 1 α x * (spinTable s 1 0 - spinTable s 0 1) -
        (-1) ^ (α 1) * lower 1 α x * (spinTable s 0 1 + spinTable s 1 0)
      linear_combination (spinTable s 0 1) * h00 - (spinTable s 0 1 * (-1) ^ (α 1)) * h11

theorem terms_table (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) :
    termZero s α a b x + termOne s α a b x =
      ladderForm (fun a b => spinTable s a b) α x a b := by
  have e2 : insert (1 : Fin 2) ({0} : Occ) = {0, 1} := by decide
  have e3 : ({0, 1} : Occ).erase 0 = {1} := by decide
  have e4 : ({0, 1} : Occ).erase 1 = {0} := by decide
  have e5 : ({0} : Occ).erase 0 = ∅ := by decide
  have e6 : ({1} : Occ).erase 1 = ∅ := by decide
  have m1 : (0 : Fin 2) ∉ ({1} : Occ) := by decide
  have m2 : (1 : Fin 2) ∉ ({0} : Occ) := by decide
  have m3 : (0 : Fin 2) ∈ ({0, 1} : Occ) := by decide
  have m4 : (1 : Fin 2) ∈ ({0, 1} : Occ) := by decide
  have m5 : (0 : Fin 2) ∈ ({0} : Occ) := by decide
  have m6 : (1 : Fin 2) ∈ ({1} : Occ) := by decide
  have i0 : insert (0 : Fin 2) (∅ : Occ) = {0} := rfl
  have i1 : insert (1 : Fin 2) (∅ : Occ) = {1} := rfl
  have n0 : (0 : Fin 2) ∉ (∅ : Occ) := Finset.notMem_empty 0
  have n1 : (1 : Fin 2) ∉ (∅ : Occ) := Finset.notMem_empty 1
  have s0 : sign 1 (∅ : Occ) = 1 := by simp [sign]
  have s1 : sign 1 ({1} : Occ) = 1 := by simp [sign, m1]
  have s2 : sign 1 ({0} : Occ) = -1 := by simp [sign]
  have s3 : sign 1 ({0, 1} : Occ) = -1 := by simp [sign]
  rcases occ_cases s with rfl | rfl | rfl | rfl
  · simp only [termZero, termOne, n0, n1, i0, i1, s0, ite_false, spinTable_empty, spinTable_zero,
      spinTable_one]
    fin_cases a <;> fin_cases b <;> simp [ladderForm] <;> ring
  · simp only [termZero, termOne, m5, m2, e2, e5, s2, ite_true, ite_false, spinTable_empty,
      spinTable_zero, spinTable_both]
    fin_cases a <;> fin_cases b <;> simp [ladderForm] <;> ring
  · simp only [termZero, termOne, m1, m6, e6, s1, ite_true, ite_false, spinTable_empty,
      spinTable_one, spinTable_both]
    fin_cases a <;> fin_cases b <;> simp [ladderForm] <;> ring
  · simp only [termZero, termOne, m3, m4, e3, e4, s3, ite_true, spinTable_zero, spinTable_one,
      spinTable_both]
    fin_cases a <;> fin_cases b <;> simp [ladderForm] <;> ring

theorem table_identity (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) :
    termZero s α a b x + termOne s α a b x =
      diracFun (tableFun s α 0 0) (tableFun s α 0 1) (tableFun s α 1 0) (tableFun s α 1 1)
        a b x := by
  rw [terms_table, diracFun_table]

end Bost.KK.Bott11.Osc
