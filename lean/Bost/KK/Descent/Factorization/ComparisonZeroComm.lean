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

local instance comparisonZeroCommCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency true

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonZero_comm (a : X.alg.carrier) :
    comparisonOp c*comparisonAdjRep c hc ((cycleDiag c hc 0).toHom a) =
      comparisonAdjRep c hc ((cycleDiag c hc 0).toHom a)*comparisonOp c := by
  have hp : P*evenRep c a=evenRep c a := (positive_projection c a).1
  have hp' : evenRep c a*P=evenRep c a := (positive_projection c a).2.1
  have hq : Q*evenRep c a=0 := (positive_projection c a).2.2.1
  have hq' : evenRep c a*Q=0 := (positive_projection c a).2.2.2
  have hs : star Q=Q := by rw [star_sub,star_one,evenProjection_star]
  have h := comparison_zero_comm P Q c.operator (evenRep c a) (evenProjection_star c) hs hp hp' hq hq'
  let R := comparisonRepMatrix c hc ((cycleDiag c hc 0).toHom a)
  let T := comparisonOpMatrix c
  change matrix (M) T*matrix (M) R=matrix (M) R*matrix (M) T
  have hR : R=comparisonRep (evenRep c a) (evenRep c a) 0 0 0 := comparisonDiag_rep_zero c hc a
  have hm : T*R=R*T :=
    (congrArg (fun x => T*x) hR).trans (h.trans (congrArg (fun x => x*T) hR).symm)
  exact ((matrix_mul (M) T R).symm).trans
    ((congrArg (matrix (M)) hm).trans (matrix_mul (M) R T))

end Bost.KK.Factorization
