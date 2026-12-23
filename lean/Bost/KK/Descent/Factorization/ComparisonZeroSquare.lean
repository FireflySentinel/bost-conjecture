module

public import Bost.KK.Descent.Factorization.ComparisonEndpointRep
public import Bost.KK.Descent.Factorization.CycleAlgebraDiagonal
public import Bost.KK.Descent.Factorization.ComparisonPerturbation
public import Bost.KK.Unit
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance comparisonZeroSquareCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency true

private theorem square_sub_mul_zero {R : Type*} [Ring R] (a b : R) (h : a*a*b=b) :
    (a*a-1)*b=0 := by rw [sub_mul,one_mul,h,sub_self]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonZero_square (a : X.alg.carrier) :
    (comparisonOp c*comparisonOp c-1)*comparisonAdjRep c hc ((cycleDiag c hc 0).toHom a)=0 := by
  have hp : P*evenRep c a=evenRep c a := (positive_projection c a).1
  have hq : Q*evenRep c a=0 := (positive_projection c a).2.2.1
  have hs : star Q=Q := by rw [star_sub,star_one,evenProjection_star]
  have h := comparison_zero_square P Q c.operator (evenRep c a) (evenProjection_star c) hs hp hq
    (projection_cross_zero c).2 hc
  let R := comparisonRepMatrix c hc ((cycleDiag c hc 0).toHom a)
  let T := comparisonOpMatrix c
  change (matrix (M) T*matrix (M) T-1)*matrix (M) R=0
  have hR : R=comparisonRep (evenRep c a) (evenRep c a) 0 0 0 := comparisonDiag_rep_zero c hc a
  have hm : T*T*R=R :=
    (congrArg (fun x => T*T*x) hR).trans (h.trans hR.symm)
  have hmul : matrix (M) T*matrix (M) T*matrix (M) R=matrix (M) R :=
    (congrArg (fun x => x*matrix (M) R) (matrix_mul (M) T T).symm).trans
      ((matrix_mul (M) (T*T) R).symm.trans (congrArg (matrix (M)) hm))
  exact square_sub_mul_zero (matrix (M) T) (matrix (M) R) hmul

end Bost.KK.Factorization
