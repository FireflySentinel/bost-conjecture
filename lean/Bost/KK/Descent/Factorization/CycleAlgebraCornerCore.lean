module

public import Bost.KK.Descent.Factorization.CycleAlgebraCornerMultiplier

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

local instance cycleCornerCoreFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleCornerCoreNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleCornerCoreStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem graphMatrixUnit_mem_right (i : Fin 2) (a : X.alg.carrier) :
    graphLift c hc (matrixUnit i 0 a) ∈ (cycleCorner c hc).moduleSub := by
  apply ((cycleCorner c hc).mem_moduleSub _).mpr
  apply Subtype.ext
  apply Prod.ext
  · apply Matrix2.entry_ext
    intro m n
    change Matrix2.entry X (Matrix2.rightProjection X (matrixUnit i 0 a)) m n = Matrix2.entry X (matrixUnit i 0 a) m n
    rw [Matrix2.entry_rightProjection,entry_matrixUnit]
    by_cases hn : n=0 <;> simp [hn]
  · change liftMatrix c (matrixUnit i 0 a)*P=liftMatrix c (matrixUnit i 0 a)
    rw [liftMatrix_matrixUnit,liftedEntry_right_zero]

abbrev cycleCornerObj := (cycleCorner c hc).cornerObject

def cycleCornerSection (a : X.alg.carrier) : (cycleCorner c hc).cornerAlgebra :=
  ⟨graphLift c hc (matrixUnit 0 0 a),by
    change cycleLeft c hc _=_ ∧ cycleRight c hc _=_
    constructor
    · apply Subtype.ext; apply Prod.ext
      · apply Matrix2.entry_ext
        intro m n
        change Matrix2.entry X (Matrix2.leftProjection X (matrixUnit 0 0 a)) m n = Matrix2.entry X (matrixUnit 0 0 a) m n
        rw [Matrix2.entry_leftProjection,entry_matrixUnit]
        by_cases hm : m=0 <;> simp [hm]
      · change P*liftMatrix c (matrixUnit 0 0 a)=liftMatrix c (matrixUnit 0 0 a)
        rw [liftMatrix_matrixUnit,liftedEntry_left_zero]
    · exact ((cycleCorner c hc).mem_moduleSub _).mp (graphMatrixUnit_mem_right c hc 0 a)⟩

theorem cornerEntry_eq (z : (cycleCorner c hc).cornerAlgebra) (i j : Fin 2) :
    Matrix2.entry X z.val.val.1 i j = if i=0 ∧ j=0 then Matrix2.entry X z.val.val.1 0 0 else 0 := by
  have hl := congrArg (fun a : A => Matrix2.entry X a.val.1 i j) z.property.1
  have hr := congrArg (fun a : A => Matrix2.entry X a.val.1 i j) z.property.2
  change Matrix2.entry X (Matrix2.leftProjection X z.val.val.1) i j = _ at hl
  change Matrix2.entry X (Matrix2.rightProjection X z.val.val.1) i j = _ at hr
  rw [Matrix2.entry_leftProjection] at hl
  rw [Matrix2.entry_rightProjection] at hr
  by_cases hi : i=0
  · by_cases hj : j=0
    · subst i; subst j; simp
    · simpa only [hi,hj,ite_false,and_false] using hr.symm
  · simpa only [hi,ite_false,false_and] using hl.symm

theorem cornerEntry_mul (z w : (cycleCorner c hc).cornerAlgebra) :
    Matrix2.entry X (z*w).val.val.1 0 0 =
      Matrix2.entry X z.val.val.1 0 0*Matrix2.entry X w.val.val.1 0 0 := by
  change Matrix2.entry X (z.val.val.1 * w.val.val.1) 0 0 = _
  rw [Matrix2.entry_mul,Fin.sum_univ_two,cornerEntry_eq c hc z 0 1]
  simp

def cycleCornerQuotient : EquivHom (cycleCornerObj c hc) X where
  toHom :=
    { toFun := fun z => Matrix2.entry X z.val.val.1 0 0
      map_zero' := Matrix2.entry_zero X 0 0
      map_add' a b := Matrix2.entry_add X a.val.val.1 b.val.val.1 0 0
      map_smul' r a := Matrix2.entry_smul X r a.val.val.1 0 0
      map_mul' := cornerEntry_mul c hc
      map_star' a := Matrix2.entry_star X a.val.val.1 0 0 }
  equivariant g z := Matrix2.entry_equivariant X z.val.val.1 g 0 0

end Bost.KK.Factorization
