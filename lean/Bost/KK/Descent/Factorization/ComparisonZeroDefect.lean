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

local instance comparisonZeroDefectCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency true

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comparisonZero_defect (a : X.alg.carrier) (g : G) :
    ((TripleModule.equiv c.E).translate g (comparisonOp c)-comparisonOp c)*
      comparisonAdjRep c hc ((cycleDiag c hc 0).toHom a)=0 := by
  rw [comparison_defect_formula]
  have h : ((cycleDiag c hc 0).toHom a).val.2=evenRep c a := by
    change liftMatrix c (matrixUnit 0 0 a)=_
    rw [liftMatrix_matrixUnit,liftedEntry_diag]; rfl
  have hz : comparisonOpDefect c g*evenRep c a=0 := by
    rw [comparisonOpDefect,mul_assoc,(positive_projection c a).2.2.1,mul_zero]
  have hentry (j : Fin 2) : Matrix2.entry X ((cycleDiag c hc 0).toHom a).val.1 1 j=0 := by
    change Matrix2.entry X (matrixUnit 0 0 a) 1 j=0
    simp [entry_matrixUnit]
  unfold comparisonDefectMatrix
  rw [h,hz,hentry,hentry,evenRep_zero,mul_zero]
  exact matrix_zero (M)

end Bost.KK.Factorization
