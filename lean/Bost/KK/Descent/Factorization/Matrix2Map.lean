module

public import Bost.KK.Descent.Factorization.CycleAlgebraCompressionCore

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X X' : Obj.{u} 𝕜 G} (f : EquivHom X X')

set_option backward.isDefEq.respectTransparency false

local notation "K" => compact (Matrix2.E X)
local notation "K'" => compact (Matrix2.E X')

def matrix2MapFun (T : K) : K' := Matrix2.ofEntries X' (fun i j => f.toHom (Matrix2.entry X T i j))

theorem matrix2MapFun_entry (T : K) (i j : Fin 2) :
    Matrix2.entry X' (matrix2MapFun f T) i j = f.toHom (Matrix2.entry X T i j) :=
  Matrix2.entry_ofEntries X' _ _ _

theorem matrix2MapFun_zero : matrix2MapFun f 0 = 0 := by
  apply Matrix2.entry_ext X'
  intro i j
  calc
    _ = f.toHom (Matrix2.entry X 0 i j) := matrix2MapFun_entry f 0 i j
    _ = 0 := (congrArg f.toHom (Matrix2.entry_zero X i j)).trans (map_zero f.toHom)
    _ = _ := (Matrix2.entry_zero X' i j).symm

theorem matrix2MapFun_add (T U : K) : matrix2MapFun f (T+U) = matrix2MapFun f T + matrix2MapFun f U := by
  apply Matrix2.entry_ext X'
  intro i j
  calc
    _ = f.toHom (Matrix2.entry X (T+U) i j) := matrix2MapFun_entry f (T+U) i j
    _ = f.toHom (Matrix2.entry X T i j + Matrix2.entry X U i j) := congrArg f.toHom (Matrix2.entry_add X T U i j)
    _ = f.toHom (Matrix2.entry X T i j) + f.toHom (Matrix2.entry X U i j) := map_add f.toHom _ _
    _ = Matrix2.entry X' (matrix2MapFun f T) i j + Matrix2.entry X' (matrix2MapFun f U) i j :=
      congrArg₂ (fun a b : X'.alg.carrier => a+b) (matrix2MapFun_entry f T i j).symm (matrix2MapFun_entry f U i j).symm
    _ = _ := (Matrix2.entry_add X' _ _ i j).symm

theorem matrix2MapFun_smul (r : 𝕜) (T : K) : matrix2MapFun f (r • T) = r • matrix2MapFun f T := by
  apply Matrix2.entry_ext X'
  intro i j
  calc
    _ = f.toHom (Matrix2.entry X (r • T) i j) := matrix2MapFun_entry f (r • T) i j
    _ = f.toHom (r • Matrix2.entry X T i j) := congrArg f.toHom (Matrix2.entry_smul X r T i j)
    _ = r • f.toHom (Matrix2.entry X T i j) := map_smul f.toHom r _
    _ = r • Matrix2.entry X' (matrix2MapFun f T) i j :=
      congrArg (fun z : X'.alg.carrier => r • z) (matrix2MapFun_entry f T i j).symm
    _ = _ := (Matrix2.entry_smul X' r _ i j).symm

theorem matrix2MapFun_mul (T U : K) : matrix2MapFun f (T*U) = matrix2MapFun f T*matrix2MapFun f U := by
  apply Matrix2.entry_ext X'
  intro i j
  calc
    _ = f.toHom (Matrix2.entry X (T*U) i j) := matrix2MapFun_entry f (T*U) i j
    _ = f.toHom (∑ k : Fin 2, Matrix2.entry X T i k * Matrix2.entry X U k j) :=
      congrArg f.toHom (Matrix2.entry_mul X T U i j)
    _ = ∑ k : Fin 2, f.toHom (Matrix2.entry X T i k * Matrix2.entry X U k j) := map_sum f.toHom _ _
    _ = ∑ k : Fin 2, Matrix2.entry X' (matrix2MapFun f T) i k * Matrix2.entry X' (matrix2MapFun f U) k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (map_mul f.toHom _ _).trans (congrArg₂ (fun a b : X'.alg.carrier => a*b)
        (matrix2MapFun_entry f T i k).symm (matrix2MapFun_entry f U k j).symm)
    _ = _ := (Matrix2.entry_mul X' _ _ i j).symm

theorem matrix2MapFun_star (T : K) : matrix2MapFun f (star T) = star (matrix2MapFun f T) := by
  apply Matrix2.entry_ext X'
  intro i j
  calc
    _ = f.toHom (Matrix2.entry X (star T) i j) := matrix2MapFun_entry f (star T) i j
    _ = f.toHom (star (Matrix2.entry X T j i)) := congrArg f.toHom (Matrix2.entry_star X T i j)
    _ = star (f.toHom (Matrix2.entry X T j i)) := map_star f.toHom _
    _ = star (Matrix2.entry X' (matrix2MapFun f T) j i) := congrArg star (matrix2MapFun_entry f T j i).symm
    _ = _ := (Matrix2.entry_star X' _ i j).symm

theorem matrix2MapFun_equivariant (g : G) (T : K) :
    matrix2MapFun f ((compactAction (Matrix2.E X)) g T) = (compactAction (Matrix2.E X')) g (matrix2MapFun f T) := by
  apply Matrix2.entry_ext X'
  intro i j
  calc
    _ = f.toHom (Matrix2.entry X ((compactAction (Matrix2.E X)) g T) i j) := matrix2MapFun_entry f _ i j
    _ = f.toHom (X.alg.action g (Matrix2.entry X T i j)) := congrArg f.toHom (Matrix2.entry_equivariant X T g i j)
    _ = X'.alg.action g (f.toHom (Matrix2.entry X T i j)) := f.equivariant g _
    _ = X'.alg.action g (Matrix2.entry X' (matrix2MapFun f T) i j) :=
      congrArg (X'.alg.action g) (matrix2MapFun_entry f T i j).symm
    _ = _ := (Matrix2.entry_equivariant X' (matrix2MapFun f T) g i j).symm

set_option backward.isDefEq.respectTransparency true in
def matrix2Map : EquivHom (Matrix2.obj X) (Matrix2.obj X') where
  toHom :=
    { toFun := matrix2MapFun f
      map_zero' := matrix2MapFun_zero f
      map_add' := matrix2MapFun_add f
      map_smul' := matrix2MapFun_smul f
      map_mul' := matrix2MapFun_mul f
      map_star' := matrix2MapFun_star f }
  equivariant := matrix2MapFun_equivariant f

theorem matrix2Map_entry (T : K) (i j : Fin 2) :
    Matrix2.entry X' ((matrix2Map f).toHom T) i j = f.toHom (Matrix2.entry X T i j) :=
  matrix2MapFun_entry f T i j

theorem matrix2Map_left (T : K) :
    (matrix2Map f).toHom (Matrix2.leftProjection X T) =
      Matrix2.leftProjection X' ((matrix2Map f).toHom T) := by
  apply Matrix2.entry_ext X'
  intro i j
  rw [matrix2Map_entry,Matrix2.entry_leftProjection,Matrix2.entry_leftProjection,matrix2Map_entry]
  by_cases h : i=0 <;> simp [h]

theorem matrix2Map_right (T : K) :
    (matrix2Map f).toHom (Matrix2.rightProjection X T) =
      Matrix2.rightProjection X' ((matrix2Map f).toHom T) := by
  apply Matrix2.entry_ext X'
  intro i j
  rw [matrix2Map_entry,Matrix2.entry_rightProjection,Matrix2.entry_rightProjection,matrix2Map_entry]
  by_cases h : j=0 <;> simp [h]

theorem matrix2Map_unit (i j : Fin 2) (a : X.alg.carrier) :
    (matrix2Map f).toHom (matrixUnit i j a) = matrixUnit i j (f.toHom a) := by
  apply Matrix2.entry_ext X'
  intro m n
  rw [matrix2Map_entry]
  simp only [entry_matrixUnit]
  by_cases h : m=i ∧ n=j <;> simp [h]

end Bost.KK.Factorization
