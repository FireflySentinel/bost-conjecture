module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction
public import Bost.KK.Descent.Factorization.CycleAlgebraCompressionCore

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

local instance cycleDiagonalFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleDiagonalNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleDiagonalStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem cycleDiag_mul (i : Fin 2) (a b : X.alg.carrier) :
    graphLift c hc (matrixUnit i i (a*b)) =
      graphLift c hc (matrixUnit i i a) * graphLift c hc (matrixUnit i i b) := by
  apply Subtype.ext; apply Prod.ext
  · apply Matrix2.entry_ext; intro m n
    change Matrix2.entry X (matrixUnit i i (a*b)) m n=Matrix2.entry X (matrixUnit i i a*matrixUnit i i b) m n
    rw [Matrix2.entry_mul,Fin.sum_univ_two]
    fin_cases i <;> fin_cases m <;> fin_cases n <;> simp [entry_matrixUnit]
  · change liftMatrix c (matrixUnit i i (a*b))=liftMatrix c (matrixUnit i i a)*liftMatrix c (matrixUnit i i b)
    calc
      _ = liftedEntry c i i (a*b) := liftMatrix_matrixUnit c i i (a*b)
      _ = liftedEntry c i i a * liftedEntry c i i b := diagRep_mul c i a b
      _ = _ := congrArg₂ (fun x y : D => x*y)
        (liftMatrix_matrixUnit c i i a).symm (liftMatrix_matrixUnit c i i b).symm

theorem cycleDiag_equivariant (i : Fin 2) (g : G) (a : X.alg.carrier) :
    graphLift c hc (matrixUnit i i (X.alg.action g a)) =
      (cycleObject c hc).alg.action g (graphLift c hc (matrixUnit i i a)) := by
  apply Subtype.ext; apply Prod.ext
  · apply Matrix2.entry_ext; intro m n
    change Matrix2.entry X (matrixUnit i i (X.alg.action g a)) m n=
      Matrix2.entry X ((Matrix2.obj X).alg.action g (matrixUnit i i a)) m n
    rw [Matrix2.entry_equivariant]
    by_cases h : m=i ∧ n=i <;> simp [entry_matrixUnit,h]
  · change liftMatrix c (matrixUnit i i (X.alg.action g a))=translateAction c g (liftMatrix c (matrixUnit i i a))
    calc
      _ = liftedEntry c i i (X.alg.action g a) := liftMatrix_matrixUnit c i i (X.alg.action g a)
      _ = translateAction c g (liftedEntry c i i a) := by
        rw [liftedEntry_diag, liftedEntry_diag, map_mul, translate_liftedProjection, translate_rep]
      _ = _ := congrArg (fun z : D => translateAction c g z) (liftMatrix_matrixUnit c i i a).symm

def cycleDiag (i : Fin 2) : EquivHom X (cycleObject c hc) where
  toHom :=
    { toFun := fun a => graphLift c hc (matrixUnit i i a)
      map_zero' := by
        apply Subtype.ext; apply Prod.ext
        · apply Matrix2.entry_ext
          intro m n
          change Matrix2.entry X (matrixUnit i i 0) m n = Matrix2.entry X 0 m n
          simp [entry_matrixUnit,Matrix2.entry_zero]
        · change liftMatrix c (matrixUnit i i 0)=0
          rw [liftMatrix_matrixUnit,map_zero]
      map_add' a b := by
        apply Subtype.ext; apply Prod.ext
        · apply Matrix2.entry_ext; intro m n
          change Matrix2.entry X (matrixUnit i i (a+b)) m n=Matrix2.entry X (matrixUnit i i a+matrixUnit i i b) m n
          rw [Matrix2.entry_add]
          by_cases h : m=i ∧ n=i <;> simp [entry_matrixUnit,h]
        · change liftMatrix c (matrixUnit i i (a+b))=liftMatrix c (matrixUnit i i a)+liftMatrix c (matrixUnit i i b)
          rw [liftMatrix_matrixUnit c i i (a+b), liftMatrix_matrixUnit c i i a, liftMatrix_matrixUnit c i i b, map_add]
      map_smul' r a := by
        apply Subtype.ext; apply Prod.ext
        · apply Matrix2.entry_ext; intro m n
          change Matrix2.entry X (matrixUnit i i (r • a)) m n=Matrix2.entry X (r • matrixUnit i i a) m n
          rw [Matrix2.entry_smul]
          by_cases h : m=i ∧ n=i <;> simp [entry_matrixUnit,h]
        · change liftMatrix c (matrixUnit i i (r • a))=r • liftMatrix c (matrixUnit i i a)
          rw [liftMatrix_matrixUnit c i i (r • a), liftMatrix_matrixUnit c i i a, map_smul]
      map_mul' := cycleDiag_mul c hc i
      map_star' a := by
        apply Subtype.ext; apply Prod.ext
        · apply Matrix2.entry_ext; intro m n
          change Matrix2.entry X (matrixUnit i i (star a)) m n=Matrix2.entry X (star (matrixUnit i i a)) m n
          rw [Matrix2.entry_star]
          by_cases hm : m=i <;> by_cases hn : n=i <;> simp [entry_matrixUnit,hm,hn]
        · change liftMatrix c (matrixUnit i i (star a))=star (liftMatrix c (matrixUnit i i a))
          rw [liftMatrix_matrixUnit c i i (star a), liftMatrix_matrixUnit c i i a, diagRep_star] }
  equivariant := cycleDiag_equivariant c hc i

end Bost.KK.Factorization
