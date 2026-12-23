module

public import Bost.Almost.PairScalarSplit

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair ContinuousLinearMap

namespace Bost.Lafforgue

set_option Elab.async false

variable {E M : BanachPair ℂ ℂ}

theorem ScalarPairRetract.compress_left_in (T : ScalarPairRetract E M) (Γ : E.Operator)
    (h : composeOperator (T).projection Γ = composeOperator Γ (T).projection) (v : M.Left) :
    T.leftIn (((T).compress Γ).1 v) = Γ.1 (T.leftIn v) := by
  have hv := congrArg (fun O : E.Operator => O.1 (T.leftIn v)) h
  change Γ.1 (T.leftIn (T.leftOut (T.leftIn v))) = T.leftIn (T.leftOut (Γ.1 (T.leftIn v))) at hv
  exact hv.symm.trans (congrArg (fun w => Γ.1 (T.leftIn w)) (T.left_split v))

theorem ScalarPairRetract.compress_right_in (T : ScalarPairRetract E M) (Γ : E.Operator)
    (h : composeOperator (T).projection Γ = composeOperator Γ (T).projection) (v : M.Right) :
    T.rightIn (((T).compress Γ).2 v) = Γ.2 (T.rightIn v) := by
  have hv := congrArg (fun O : E.Operator => O.2 (T.rightIn v)) h
  change T.rightIn (T.rightOut (Γ.2 (T.rightIn v))) = Γ.2 (T.rightIn (T.rightOut (T.rightIn v))) at hv
  exact hv.trans (congrArg (fun w => Γ.2 (T.rightIn w)) (T.right_split v))

variable
    (l : (ℂ × M.Left) ≃L[ℂ] E.Left) (r : (ℂ × M.Right) ≃L[ℂ] E.Right)
    (h : ∀ a b, E.pairing (l a) (r b) = (1/2 : ℂ)*(a.1*b.1+M.pairing a.2 b.2))
    (Γ F : E.Operator)

local notation "T" => @scalarSplitRetract E M l r h
local notation "P" => @ScalarPairRetract.projection E M T

theorem scalarSplit_grade_left (hLΓ : Γ.1 (l (2,0)) = -l (2,0))
    (hPΓ : composeOperator (E := E) (T).projection Γ = composeOperator (E := E) Γ (T).projection)
    (a : ℂ × M.Left) : Γ.1 ((2:ℂ) • l a) = (2:ℂ) • l (-a.1,((T).compress Γ).1 a.2) := by
  have hs (a : ℂ × M.Left) : (2 : ℂ) • l a = a.1 • l (2,0)+(T).leftIn a.2 := by
    change (2:ℂ) • l a = a.1 • l (2,0)+(2:ℂ) • l (0,a.2)
    rw [← map_smul,← map_smul,← map_smul,← map_add]
    congr 1
    exact Prod.ext (by simp [smul_eq_mul,mul_comm]) (by simp)
  calc
    _ = (Γ).1 (a.1 • l (2,0)+(T).leftIn a.2) := congrArg (Γ).1 (hs a)
    _ = a.1 • (Γ).1 (l (2,0))+(Γ).1 ((T).leftIn a.2) := by rw [map_add,map_smul]
    _ = (-a.1) • l (2,0)+(T).leftIn (((T).compress Γ).1 a.2) := by
      have hi := @ScalarPairRetract.compress_left_in E M T Γ hPΓ a.2
      exact congrArg₂ (· + ·) ((congrArg (a.1 • ·) hLΓ).trans ((smul_neg _ _).trans (neg_smul _ _).symm)) hi.symm
    _ = _ := (hs (-a.1,((T).compress Γ).1 a.2)).symm

theorem scalarSplit_grade_right (hRΓ : Γ.2 (r (1,0)) = -r (1,0))
    (hPΓ : composeOperator (E := E) (T).projection Γ = composeOperator (E := E) Γ (T).projection)
    (b : ℂ × M.Right) : Γ.2 (r b) = r (-b.1,((T).compress Γ).2 b.2) := by
  have hs (b : ℂ × M.Right) : r b = b.1 • r (1,0)+(T).rightIn b.2 := by
    change r b = b.1 • r (1,0)+r (0,b.2)
    rw [← map_smul,← map_add]
    congr 1
    simp [smul_eq_mul]
  calc
    _ = (Γ).2 (b.1 • r (1,0)+(T).rightIn b.2) := congrArg (Γ).2 (hs b)
    _ = b.1 • (Γ).2 (r (1,0))+(Γ).2 ((T).rightIn b.2) := by rw [map_add,map_smul]
    _ = (-b.1) • r (1,0)+(T).rightIn (((T).compress Γ).2 b.2) := by
      have hi := @ScalarPairRetract.compress_right_in E M T Γ hPΓ b.2
      exact congrArg₂ (· + ·) ((congrArg (b.1 • ·) hRΓ).trans ((smul_neg _ _).trans (neg_smul _ _).symm)) hi.symm
    _ = _ := (hs (-b.1,((T).compress Γ).2 b.2)).symm

theorem scalarSplit_op_left (a : ℂ × M.Left) : (composeOperator P (composeOperator F P)).1 ((2:ℂ) • l a) = (2:ℂ) • l (0,((T).compress F).1 a.2) := by
  change (P).1 ((F).1 ((P).1 ((2:ℂ) • l a))) = (2:ℂ) • l (0,((T).compress F).1 a.2)
  rw [map_smul,scalarSplit_projection_left]
  rfl

theorem scalarSplit_op_right (b : ℂ × M.Right) : (composeOperator P (composeOperator F P)).2 (r b) = r (0,((T).compress F).2 b.2) := by
  change (P).2 ((F).2 ((P).2 (r b))) = r (0,((T).compress F).2 b.2)
  rw [scalarSplit_projection_right]
  rfl

end Bost.Lafforgue
