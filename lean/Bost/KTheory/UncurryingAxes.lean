module

public import Bost.Statement.Assembly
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


variable (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]

theorem axisSize_degreeDim (j : ℤ) (a : ℕ) :
    degreeDim 𝕜 j + axisSize 𝕜 0 a = axisSize 𝕜 j a := by
  induction a with
  | zero =>
      change degreeDim 𝕜 j + (0 + (bdim 𝕜 : ℤ) * |0|).toNat = degreeDim 𝕜 j
      simp
  | succ a ih =>
      change degreeDim 𝕜 j + (axisSize 𝕜 0 a + bdim 𝕜) = axisSize 𝕜 j a + bdim 𝕜
      rw [← Nat.add_assoc, ih]

def uncurryingAxes (j : ℤ) (a : ℕ) :
    Fin (degreeDim 𝕜 j) ⊕ axis 𝕜 0 a ≃ axis 𝕜 j a :=
  shiftAxes _ (axisSize_degreeDim 𝕜 j a)

theorem uncurryingAxes_succ (j : ℤ) (a : ℕ) :
    (Equiv.sumAssoc (Fin (degreeDim 𝕜 j)) (axis 𝕜 0 a) (B 𝕜)).trans
      (uncurryingAxes 𝕜 j (a + 1)) =
    Equiv.sumCongr (uncurryingAxes 𝕜 j a) (Equiv.refl (B 𝕜)) :=
  shiftAxes_next _ (axisSize_degreeDim 𝕜 j a) (axisSize_degreeDim 𝕜 j (a + 1))

theorem axisJoin_uncurryingAxes (j : ℤ) (a : ℕ) (t : Fin (degreeDim 𝕜 j) → I)
    (s : axis 𝕜 0 a → I) :
    axisJoin 𝕜 j t a s ∘ uncurryingAxes 𝕜 j a = Sum.elim t s := by
  induction a with
  | zero =>
      funext i
      rcases i with i | i
      · have h : uncurryingAxes 𝕜 j 0 (Sum.inl i) = i := Fin.ext
          (shiftAxes_val _ (axisSize_degreeDim 𝕜 j 0) (Sum.inl i))
        exact congrArg t h
      · have h : (0 + (bdim 𝕜 : ℤ) * |0|).toNat = 0 := by simp
        exact Fin.elim0 (Fin.cast h i)
  | succ a ih =>
      funext i
      have he (x : Fin (degreeDim 𝕜 j) ⊕ axis 𝕜 0 a ⊕ B 𝕜) :
          uncurryingAxes 𝕜 j (a + 1) x =
            (Equiv.sumCongr (uncurryingAxes 𝕜 j a) (Equiv.refl (B 𝕜)))
              ((Equiv.sumAssoc _ _ _).symm x) := by
        have h := DFunLike.congr_fun (uncurryingAxes_succ 𝕜 j a)
          ((Equiv.sumAssoc (Fin (degreeDim 𝕜 j)) (axis 𝕜 0 a) (B 𝕜)).symm x)
        exact ((congrArg (uncurryingAxes 𝕜 j (a + 1))
          ((Equiv.sumAssoc (Fin (degreeDim 𝕜 j)) (axis 𝕜 0 a) (B 𝕜)).apply_symm_apply x)).symm).trans h
      change axisJoin 𝕜 j t (a + 1) s (uncurryingAxes 𝕜 j (a + 1) i) = Sum.elim t s i
      exact (congrArg (axisJoin 𝕜 j t (a + 1) s) (he i)).trans (by
        rcases i with i | i | i
        · exact congrFun (ih (s ∘ Sum.inl)) (Sum.inl i)
        · exact congrFun (ih (s ∘ Sum.inl)) (Sum.inr i)
        · rfl)

theorem axisJoin_surjective (j : ℤ) (a : ℕ) (z : axis 𝕜 j a → I) :
    ∃ t s, axisJoin 𝕜 j t a s = z := by
  let e := uncurryingAxes 𝕜 j a
  refine ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), ?_⟩
  funext x
  obtain ⟨i, rfl⟩ := e.surjective x
  have h := congrFun (axisJoin_uncurryingAxes 𝕜 j a
    (fun i => z (e (.inl i))) (fun i => z (e (.inr i)))) i
  exact h.trans (by cases i <;> rfl)

variable {𝕜}


end Bost.KTheory
