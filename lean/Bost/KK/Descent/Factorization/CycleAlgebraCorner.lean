module

public import Bost.KK.Descent.Factorization.CycleAlgebraDiagonal
public import Bost.KK.Descent.Factorization.CycleAlgebraCornerCore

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

local instance cycleCornerFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleCornerNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleCornerStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def cycleCornerSplit : EquivHom X (cycleCornerObj c hc) where
  toHom :=
    { toFun := cycleCornerSection c hc
      map_zero' := Subtype.ext (map_zero (cycleDiag c hc 0).toHom)
      map_add' a b := Subtype.ext (map_add (cycleDiag c hc 0).toHom a b)
      map_smul' r a := Subtype.ext (map_smul (cycleDiag c hc 0).toHom r a)
      map_mul' a b := Subtype.ext (map_mul (cycleDiag c hc 0).toHom a b)
      map_star' a := Subtype.ext (map_star (cycleDiag c hc 0).toHom a) }
  equivariant g a := Subtype.ext ((cycleDiag c hc 0).equivariant g a)

theorem cycleCornerQuotient_split (a : X.alg.carrier) :
    (cycleCornerQuotient c hc).toHom ((cycleCornerSplit c hc).toHom a)=a := by
  change Matrix2.entry X (matrixUnit 0 0 a) 0 0=a
  simp [entry_matrixUnit]


theorem cycleDiag_zero : cycleDiag c hc 0=(cycleCornerSplit c hc).comp (cycleCorner c hc).cornerInclusion :=
  EquivHom.ext (fun _=>rfl)

end Bost.KK.Factorization
