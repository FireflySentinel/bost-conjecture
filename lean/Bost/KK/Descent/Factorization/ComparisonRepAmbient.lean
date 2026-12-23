module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction
public import Bost.KK.Descent.Factorization.ComparisonRepEven

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => (EquivariantHilbertModule.hilbert (TripleModule.equiv c.E))

local instance cycleComparisonRepAmbientCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleComparisonRepAmbientRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleComparisonRepAmbientRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def comparisonAmbientHom : cycleAmbient c →⋆ₙₐ[𝕜] Matrix (Fin 3) (Fin 3) D :=
  comparisonBlockHom (𝕜' := 𝕜) (L := ↥(Criterion.Universal.compact (Matrix2.E X))) (C := X.alg.carrier) (D' := ↥D)
    (Matrix2.entry X) (Matrix2.entry_zero X) (Matrix2.entry_add X)
    (Matrix2.entry_mul X) (Matrix2.entry_smul X) (Matrix2.entry_star X) (evenRepHom c)

def comparisonRepMatrix (a : A) : Matrix (Fin 3) (Fin 3) D :=
  comparisonAmbientHom c a.val

theorem comparisonRepMatrix_apply (a : A) :
    comparisonRepMatrix c hc a=comparisonRep a.val.2
      (evenRep c (Matrix2.entry X a.val.1 0 0)) (evenRep c (Matrix2.entry X a.val.1 0 1))
      (evenRep c (Matrix2.entry X a.val.1 1 0)) (evenRep c (Matrix2.entry X a.val.1 1 1)) := rfl



end Bost.KK.Factorization
