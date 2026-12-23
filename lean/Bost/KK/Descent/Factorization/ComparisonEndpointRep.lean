module

public import Bost.KK.Descent.Factorization.CycleComparison
public import Bost.KK.Descent.Factorization.ComparisonLeftProduct
public import Bost.KK.Descent.Factorization.CycleAlgebraDiagonal
public import Bost.KK.Descent.Factorization.ComparisonPerturbation
public import Bost.KK.Unit
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group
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

local instance comparisonEndpointRepCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

abbrev comparisonDiagCycle (i : Fin 2) : X.Cycle Y :=
  (comparisonCycle c hc).homPullback (cycleDiag c hc i).toHom (cycleDiag c hc i).norm_le (cycleDiag c hc i).equivariant

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonDiag_rep_zero (a : X.alg.carrier) :
    comparisonRepMatrix c hc ((cycleDiag c hc 0).toHom a)=
      comparisonRep (evenRep c a) (evenRep c a) 0 0 0 := by
  rw [comparisonRepMatrix_apply]
  change comparisonRep (liftMatrix c (matrixUnit 0 0 a))
    (evenRep c (Matrix2.entry X (matrixUnit 0 0 a) 0 0))
    (evenRep c (Matrix2.entry X (matrixUnit 0 0 a) 0 1))
    (evenRep c (Matrix2.entry X (matrixUnit 0 0 a) 1 0))
    (evenRep c (Matrix2.entry X (matrixUnit 0 0 a) 1 1))=_
  rw [liftMatrix_matrixUnit,liftedEntry_diag]
  simp [entry_matrixUnit,liftedProjection,evenRep]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonDiag_rep_one (a : X.alg.carrier) :
    comparisonRepMatrix c hc ((cycleDiag c hc 1).toHom a)=
      comparisonRep (Q*repHom c a) 0 0 0 (evenRep c a) := by
  rw [comparisonRepMatrix_apply]
  change comparisonRep (liftMatrix c (matrixUnit 1 1 a))
    (evenRep c (Matrix2.entry X (matrixUnit 1 1 a) 0 0))
    (evenRep c (Matrix2.entry X (matrixUnit 1 1 a) 0 1))
    (evenRep c (Matrix2.entry X (matrixUnit 1 1 a) 1 0))
    (evenRep c (Matrix2.entry X (matrixUnit 1 1 a) 1 1))=_
  rw [liftMatrix_matrixUnit,liftedEntry_diag]
  simp [entry_matrixUnit,liftedProjection,evenRep]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem projection_cross_zero : P*Q=0 ∧ Q*P=0 := by
  constructor
  · rw [mul_sub,mul_one,evenProjection_sq,sub_self]
  · rw [sub_mul,one_mul,evenProjection_sq,sub_self]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem positive_projection (a : X.alg.carrier) :
    P*evenRep c a=evenRep c a ∧ evenRep c a*P=evenRep c a ∧
      Q*evenRep c a=0 ∧ evenRep c a*Q=0 := by
  have h0 : P*evenRep c a=evenRep c a := by rw [evenRep,← mul_assoc,evenProjection_sq]
  have h1 : evenRep c a*P=evenRep c a := by rw [evenRep,mul_assoc,← evenProjection_comm,← mul_assoc,evenProjection_sq]
  exact ⟨h0,h1,by rw [sub_mul,one_mul,h0,sub_self],by rw [mul_sub,mul_one,h1,sub_self]⟩


end Bost.KK.Factorization
