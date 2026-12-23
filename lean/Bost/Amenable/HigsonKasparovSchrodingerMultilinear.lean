module

public import Bost.Amenable.HigsonKasparovSchrodingerLinear

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

variable {m : ℕ}

def createLinear (g : RealVec m → ℝ) : RealVec m →ₗ[ℝ] (RealVec m → ℝ) where
  toFun w := create w g
  map_add' a b := create_add_left a b g
  map_smul' c a := create_smul_left c a g

theorem bosonFn_succ {k : ℕ} (u : Fin (k+1) → RealVec m) :
    bosonFn u=create (u 0) (bosonFn (Fin.tail u)) := rfl

theorem bosonFn_update_add : ∀ {k : ℕ} (u : Fin k → RealVec m) (i : Fin k) (a b : RealVec m),
    bosonFn (Function.update u i (a+b))=
      bosonFn (Function.update u i a)+bosonFn (Function.update u i b)
  | 0,_,i,_,_ => i.elim0
  | k+1,u,i,a,b => by
    cases i using Fin.cases with
    | zero =>
      rw [bosonFn_succ,bosonFn_succ,bosonFn_succ (Function.update u 0 b),Function.update_self,
        Function.update_self,Function.update_self,Fin.tail_update_zero,Fin.tail_update_zero,
        Fin.tail_update_zero]
      exact create_add_left _ _ _
    | succ i =>
      rw [bosonFn_succ,bosonFn_succ (Function.update u i.succ a),
        bosonFn_succ (Function.update u i.succ b),
        Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,Fin.tail_update_succ,
        Fin.tail_update_succ,bosonFn_update_add (Fin.tail u) i a b]
      exact create_add_right _ (differentiable_bosonFn _) (differentiable_bosonFn _)

theorem bosonFn_update_smul : ∀ {k : ℕ} (u : Fin k → RealVec m) (i : Fin k) (c : ℝ)
    (a : RealVec m),bosonFn (Function.update u i (c • a))=c • bosonFn (Function.update u i a)
  | 0,_,i,_,_ => i.elim0
  | k+1,u,i,c,a => by
    cases i using Fin.cases with
    | zero =>
      rw [bosonFn_succ,bosonFn_succ (Function.update u 0 a),Function.update_self,
        Function.update_self,Fin.tail_update_zero,Fin.tail_update_zero]
      exact create_smul_left _ _ _
    | succ i =>
      rw [bosonFn_succ,bosonFn_succ (Function.update u i.succ a),
        Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,Fin.tail_update_succ,
        bosonFn_update_smul (Fin.tail u) i c a]
      exact create_smul_right _ _ (differentiable_bosonFn _)

def bosonMultilinear (m : ℕ) (k : ℕ) :
    MultilinearMap ℝ (fun _ : Fin k => RealVec m) (RealVec m → ℝ) where
  toFun u := bosonFn u
  map_update_add' := by
    intro inst u i a b
    have h : inst=instDecidableEqFin k := Subsingleton.elim _ _
    subst h
    exact bosonFn_update_add u i a b
  map_update_smul' := by
    intro inst u i c a
    have h : inst=instDecidableEqFin k := Subsingleton.elim _ _
    subst h
    exact bosonFn_update_smul u i c a

end Bost.Amenable.HigsonKasparov.Schrodinger
