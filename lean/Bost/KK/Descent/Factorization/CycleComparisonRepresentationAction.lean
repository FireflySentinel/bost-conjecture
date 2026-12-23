module

public import Bost.KK.Descent.Factorization.CycleComparisonRepresentation
public import Bost.KK.Descent.Factorization.ComparisonMatrixCongr

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => (EquivariantHilbertModule.hilbert (TripleModule.equiv c.E))

set_option backward.isDefEq.respectTransparency false

local instance cycleComparisonActionCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleComparisonActionRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleComparisonActionRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem comparisonRepMatrix_equivariant (g : G) (a : A) :
    (comparisonRepMatrix c hc a).map (c.E.translate g) = comparisonRepMatrix c hc (cycleAction c hc g a) := by
  have h₁ (i j : Fin 2) : Matrix2.entry X ((cycleAction c hc g a).val.1) i j =
      X.alg.action g (Matrix2.entry X a.val.1 i j) := Matrix2.entry_equivariant X a.val.1 g i j
  have h₂ : (cycleAction c hc g a).val.2=translateAction c g a.val.2 := rfl
  have he (i j : Fin 2) : translateAction c g (evenRep c (Matrix2.entry X a.val.1 i j)) =
      evenRep c (Matrix2.entry X (cycleAction c hc g a).val.1 i j) :=
    (evenRep_equivariant c g _).trans (congrArg (evenRep c) (h₁ i j).symm)
  let f := (translateAction c g).toRingHom
  let r (b : A) (i j : Fin 2) := evenRep c (Matrix2.entry X b.val.1 i j)
  let b := cycleAction c hc g a
  change (comparisonRepMatrix c hc a).map f = comparisonRepMatrix c hc b
  calc
    _ = (comparisonRep a.val.2 (r a 0 0) (r a 0 1) (r a 1 0) (r a 1 1)).map f :=
      congrArg (fun T : Matrix (Fin 3) (Fin 3) D => T.map f) (comparisonRepMatrix_apply c hc a)
    _ = comparisonRep (f a.val.2) (f (r a 0 0)) (f (r a 0 1)) (f (r a 1 0)) (f (r a 1 1)) :=
      comparisonRep_map f _ _ _ _ _
    _ = comparisonRep b.val.2 (r b 0 0) (r b 0 1) (r b 1 0) (r b 1 1) :=
      comparisonRep_congr h₂.symm (he 0 0) (he 0 1) (he 1 0) (he 1 1)
    _ = _ := (comparisonRepMatrix_apply c hc b).symm

theorem comparisonAdjRep_equivariant (g : G) (a : A) :
    (TripleModule.equiv c.E).translate g (comparisonAdjRep c hc a) =
      comparisonAdjRep c hc (cycleAction c hc g a) := by
  change (TripleModule.equiv c.E).translate g (matrix (M) (comparisonRepMatrix c hc a)) =
    matrix (M) (comparisonRepMatrix c hc (cycleAction c hc g a))
  exact (matrix_translate c.E g _).trans (congrArg (matrix (M)) (comparisonRepMatrix_equivariant c hc g a))

end Bost.KK.Factorization
