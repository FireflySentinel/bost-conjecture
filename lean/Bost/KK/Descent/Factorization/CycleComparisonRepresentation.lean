module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction
public import Bost.KK.Descent.Factorization.ComparisonRepAmbient
public import Bost.KK.Descent.Factorization.ComparisonGraphRepresentation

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

local instance cycleComparisonAdjRepCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleComparisonAdjRepRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleComparisonAdjRepRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def comparisonAdjRep : A →⋆ₙₐ[𝕜] ↥((W).adjointable) :=
  tripleGraphRep (M) (cycleAlgebra c hc) (comparisonAmbientHom c)

theorem comparisonAdjRep_norm (a : A) : ‖comparisonAdjRep c hc a‖≤‖a‖ :=
  tripleGraphRep_norm (M) (cycleAlgebra c hc) (comparisonAmbientHom c) a

end Bost.KK.Factorization
