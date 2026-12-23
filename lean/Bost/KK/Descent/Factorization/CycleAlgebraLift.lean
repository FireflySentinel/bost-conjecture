module

public import Bost.KK.Descent.Factorization.CycleMatrix
public import Bost.KK.Descent.Factorization.Matrix2

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "B" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency false

local instance cycleAlgebraLiftCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleAlgebraLiftRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleAlgebraLiftRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

abbrev q := (cycleCompactIdeal c).quotientStarHom

def liftedProjection (i : Fin 2) : D := if i=0 then evenProjection c else 1-evenProjection c

def liftedSwitch (i j : Fin 2) : D := if i=j then 1 else c.operator

def repCLM : X.alg.carrier →L[𝕜] ↥(c.E.hilbert.adjointable) :=
  (repHom c : X.alg.carrier →ₗ[𝕜] D).mkContinuous 1 (fun a => by rw [one_mul]; exact c.representation_bound a)

def liftedEntry (i j : Fin 2) : X.alg.carrier →L[𝕜] ↥(c.E.hilbert.adjointable) :=
  ((ContinuousLinearMap.mul 𝕜 ↥(c.E.hilbert.adjointable)).flip (liftedSwitch c i j)).comp
    ((ContinuousLinearMap.mul 𝕜 ↥(c.E.hilbert.adjointable) (liftedProjection c i)).comp (repCLM c))

theorem liftedEntry_apply (i j : Fin 2) (a : X.alg.carrier) : liftedEntry c i j a =
    liftedProjection c i * repHom c a * liftedSwitch c i j := rfl

def liftMatrix : B →L[𝕜] ↥(c.E.hilbert.adjointable) :=
  ∑ i : Fin 2, ∑ j : Fin 2, (liftedEntry c i j).comp (Matrix2.entryCLM X i j)

theorem liftMatrix_apply (a : B) : liftMatrix c a = ∑ i : Fin 2, ∑ j : Fin 2,
    liftedEntry c i j (Matrix2.entry X a i j) := by
  simp only [liftMatrix,sum_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem quotient_liftedEntry (i j : Fin 2) (a : X.alg.carrier) :
    q c (liftedEntry c i j a) = (quotientPair c hc).matrixEntry i j a := by
  have hi : q c (liftedProjection c i) = (quotientPair c hc).projection i := by
    unfold liftedProjection MatrixPair.projection
    split_ifs
    · rfl
    · rw [map_sub,map_one]
      rfl
  have hij : q c (liftedSwitch c i j) = (quotientPair c hc).switch i j := by
    unfold liftedSwitch MatrixPair.switch
    split_ifs
    · exact map_one _
    · rfl
  rw [liftedEntry_apply,map_mul,map_mul,hi,hij]
  rfl

theorem quotient_liftMatrix (a : B) : q c (liftMatrix c a) = ∑ i : Fin 2, ∑ j : Fin 2,
    (quotientPair c hc).matrixEntry i j (Matrix2.entry X a i j) := by
  rw [liftMatrix_apply]
  simp only [map_sum,quotient_liftedEntry c hc]

include hc in
theorem q_liftMatrix_mul (a b : B) : q c (liftMatrix c (a*b)) = q c (liftMatrix c a)*q c (liftMatrix c b) := by
  simp only [quotient_liftMatrix c hc]
  rw [← (quotientPair c hc).matrixEntry_sum_mul (Matrix2.entry X a) (Matrix2.entry X b)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg ((quotientPair c hc).matrixEntry i j) (Matrix2.entry_mul X a b i j)

include hc in
theorem q_liftMatrix_star (a : B) : q c (liftMatrix c (star a)) = star (q c (liftMatrix c a)) := by
  simp only [quotient_liftMatrix c hc,star_sum,MatrixPair.matrixEntry_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg ((quotientPair c hc).matrixEntry j i) (Matrix2.entry_star X a j i)

end Bost.KK.Factorization
